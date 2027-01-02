/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* The test of functions_c28x.py: runs a function's lifted instructions and
 * its C, from the same state, and compares what they do.
 *
 * Both use MEM (c28x_mem.h). The lifted code says when it reads and writes;
 * in the C, gcc's thread sanitizer puts a call before each access, for which
 * the functions are here. So a page of memory can be made when it is first
 * touched, and a device answers each read with the next random number. */
#include <setjmp.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <sys/time.h>
#include <unistd.h>
#include "c28x_mem.h"
#include "lifted.h"
#include "functions_c28x.h"

enum { PAGE = 256, WORDS = 0x400000, PAGES = WORDS / PAGE, EVENTS = 20000, REGS = 128, CALLS = 4096 };
/* Reserved addresses of these chips: the stack of the lifted code (and of
 * every callee), and the frames of the C. */
enum { STACK = 0x2100, STACKS = 0x2000, FRAMES = 0x3000, STACKS_END = 0x4000 };
enum { BLOCKS = 20000, INSIDE = 2000 };

extern u64 R_SP, R_ACC, R_P, R_XAR4, R_R0H;
uint16_t *rt_frames;
/* The C's shared stack (frames whose address escapes): the upper half of its
 * frames', by addresses, growing up. */
volatile uint32_t stack_sp;

static uint16_t *image;
static uint32_t base, image_words;

static u64 seed;
static unsigned run;                            /* counts the runs of either */
static unsigned made[PAGES];                    /* the run a page was made in */
static uint32_t reads[0x8000];
static uint16_t kept[WORDS];
static unsigned char have[PAGES];

enum kind { NONE, READ, WRITE, GOES, CONTROLS };
static const char *kinds[] = { "nothing more", "read", "write", "call", "CPU" };
struct event { enum kind kind; int bits; uint32_t at; u64 value; const char *what; u64 cycles, insns; };
struct side { struct event log[EVENTS]; int events; const char *end; u64 acc, p, xar4, r0h, control[8]; };
static struct side sides[2], *now;
static struct event store;                      /* a write to a device, its value not yet there */
static int depth, fuel, unknowns, outs;
static sigjmp_buf out_of_it, out_of_callee;
static int inside;                              /* blocks the callee ran */

static u64 registers[CALLS][REGS];              /* as the lifted code had them at its calls */
static int calls, called;
static u64 start[REGS];
static uint16_t start_stack[PAGE];

static struct { int count, bits; u64 values[8]; } returned;
static unsigned char seen[1 << 20];             /* lines of the lifted code */

static u64 mix(u64 x, u64 y)
{
    x = (x ^ y) * 0x9e3779b97f4a7c15ull;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ull;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebull;
    return x ^ (x >> 31);
}

/* A 32-bit number of the kind programs have. */
static uint32_t number(u64 h)
{
    static const uint32_t edges[] = { 0xffffffff, 0x80000000, 0x7fffffff, 0xffff, 0x8000, 0x7fff, 0x10000, 100 };
    static const float floats[] = { 1.0f, -1.0f, 0.5f, 100.25f, -3.75f, 1e6f, 1e-3f, 50.0f };
    unsigned k = h % 100;
    uint32_t v = (uint32_t)(h >> 16), r;
    if (k < 35) return v % 4;
    if (k < 50) return v % 256;
    if (k < 65) return 0x8000 + v % 0x6000 * 2 % 0xc000;
    if (k < 72) return edges[v % 8];
    if (k < 80) { memcpy(&r, &floats[v % 8], 4); return r; }
    if (k < 92) return v & 0xffff;
    return v;
}

static int device(uint32_t at) { return (at >= 0x800 && at < STACKS) || (at >= STACKS_END && at < 0x8000); }
static int on_stack(u64 at) { return at >= STACKS && at < STACKS_END; }

static void stop(const char *why)
{
    now->end = why;
    siglongjmp(out_of_it, 1);
}

static void make(uint32_t page)
{
    uint32_t at = page * PAGE;
    if (made[page] == run) return;
    made[page] = run;
    for (uint32_t i = 0; i < PAGE; i += 2) {
        u64 h = mix(seed, at + i);
        uint32_t v = number(h);
        if ((h >> 62 & 3) == 3) v = (v & 0xffff) | number(mix(h, 1)) << 16;
        /* (what a frame has before it is set: the same everywhere) */
        if (at >= STACK && at < STACKS_END) v = (uint32_t)(seed % 7 * 0x10001);
        MEM[at + i] = (uint16_t)v;
        MEM[at + i + 1] = (uint16_t)(v >> 16);
    }
    for (uint32_t i = 0; i < PAGE; i++)
        if (at + i >= base && at + i < base + image_words) MEM[at + i] = image[at + i - base];
}

static u64 peek(uint32_t at, int bits)
{
    u64 v = 0;
    for (int i = 0; i < (bits + 15) / 16; i++) v |= (u64)MEM[(at + i) & 0x3fffff] << 16 * i;
    return v & MASK(bits);
}

static void poke(uint32_t at, int bits, u64 v)
{
    for (int i = 0; i < (bits + 15) / 16; i++) MEM[(at + i) & 0x3fffff] = (uint16_t)(v >> 16 * i);
}

/* ---- time: the cycles of the lifted code (time_c28x.py) ----
 *
 * RT_TIME names a table that time_c28x.py made of lifted.c, a line each:
 *   B line cycles instructions taken-line taken not-taken    a block
 *   S line cycles instructions                               a statement
 * What a block costs is counted as it goes, up to the instruction of each
 * access or call (S: what is before that instruction in the block), and the
 * rest when it is left; a conditional branch at its end by where it went.
 * RT_TIME_OUT gets, for each test, what the lifted code took: its own and
 * with its callees, and each event with when it was. */
struct cost { int cycles, insns, taken_line, taken, not_taken; };
static struct cost *costs;
static int (*before)[2];
static struct { int line, cycles, insns; } frame[256];
static u64 cycles, insns, own_cycles, own_insns;
static FILE *timed;

static void spend(int c, int i)
{
    cycles += c, insns += i;
    if (!depth) own_cycles += c, own_insns += i;
}
static void leave(int next)
{
    int line = frame[depth & 255].line;
    if (!line) return;
    const struct cost *k = &costs[line];
    spend(k->cycles - frame[depth & 255].cycles, k->insns - frame[depth & 255].insns);
    if (k->taken || k->not_taken) spend(next == k->taken_line ? k->taken : k->not_taken, 0);
    frame[depth & 255].line = 0;
}
static void timed_block(int line)
{
    if (!costs) return;
    leave(line & 0xfffff);
    frame[depth & 255].line = line & 0xfffff, frame[depth & 255].cycles = frame[depth & 255].insns = 0;
}
void rt_line(int line)
{
    if (!costs || !frame[depth & 255].line) return;
    int *b = before[line & 0xfffff];
    if (b[0] > frame[depth & 255].cycles || b[1] > frame[depth & 255].insns) {
        spend(b[0] - frame[depth & 255].cycles, b[1] - frame[depth & 255].insns);
        frame[depth & 255].cycles = b[0], frame[depth & 255].insns = b[1];
    }
}
static void timing(void)
{
    const char *table = getenv("RT_TIME"), *out = getenv("RT_TIME_OUT");
    FILE *f = table ? fopen(table, "r") : 0;
    if (!f) return;
    costs = calloc(1 << 20, sizeof *costs), before = calloc(1 << 20, sizeof *before);
    char kind;
    int line, a, b, c, d, e;
    while (fscanf(f, " %c %d", &kind, &line) == 2) {
        line &= 0xfffff;
        if (kind == 'B' && fscanf(f, "%d %d %d %d %d", &a, &b, &c, &d, &e) == 5) costs[line] = (struct cost){ a, b, c, d, e };
        else if (kind == 'S' && fscanf(f, "%d %d", &a, &b) == 2) before[line][0] = a, before[line][1] = b;
        else break;
    }
    fclose(f);
    timed = out ? fopen(out, "w") : 0;
}

static void note(struct event e)
{
    if (now->events == EVENTS) stop("goes on");
    if (e.kind != WRITE) e.cycles = cycles, e.insns = insns;
    now->log[now->events++] = e;
}

static void stored(void)
{
    if (store.kind) {
        store.value = peek(store.at, store.bits);
        note(store);
        store.kind = NONE;
    }
}

static void touch(uint32_t at, int bits, int writes)
{
    stored();
    /* (a loop that comes through here from one side: the stacks of the two
     * are not the same) */
    if ((at >= STACKS && at < STACK - 0x40) || (at >= STACKS_END - 0x40 && at < STACKS_END)) stop("runs over the stack");
    make(at / PAGE);
    make(((at + (bits - 1) / 16) & 0x3fffff) / PAGE);
    if (!device(at)) return;
    if (writes) {
        store = (struct event){ WRITE, bits, at, 0, 0, cycles, insns };
    } else {
        /* (the k-th read of an address: not the k-th read of all, so that
         * two reads in another order are only that) */
        u64 h = mix(mix(seed, at), ++reads[at]), v = h & 3 ? mix(h, 2) : h & 4 ? ~0ull : 0;
        poke(at, bits, v);
        note((struct event){ READ, bits, at, v & MASK(bits), 0 });
    }
}

/* ---- the lifted code ---- */

/* An address register has 32 bits, of which 22 reach memory. The C's
 * pointers have them all: there is nothing behind MEM. */
static void in_memory(u64 at, int bits) { if (at + (bits - 1) / 16 >= WORDS) stop("access outside memory"); }

void rt_block(int line)
{
    timed_block(line);
    if (!depth) seen[line & 0xfffff] = 1;
    if (depth && !costs && ++inside > INSIDE) siglongjmp(out_of_callee, 1);
    if (--fuel < 0) stop("goes on");
}
u64 rt_load(int bits, u64 at)
{
    in_memory(at, bits);
    touch(at, bits, 0);
    return peek(at, bits);
}
void rt_store(int bits, u64 at, u64 value)
{
    in_memory(at, bits);
    touch(at, bits, 1);
    poke(at, bits, value);
}
void rt_cpu(const char *what)
{
    /* (what the compiler puts into each interrupt handler, the C has as
     * the word __interrupt) */
    static const char *handlers[] = { "ASP", "NASP", "CLRC(PAGE0)", "C28ADDR", "IRET" };
    for (int i = 0; i < 5; i++)
        if (!strcmp(what, handlers[i])) return;
    stored();
    note((struct event){ CONTROLS, 0, 0, 0, what });
}
u64 rt_unknown(const char *what) { (void)what; unknowns++; return 0; }
void rt_hole(const char *what) { stop(what); }

static const struct lifted_function *function(u64 at)
{
    for (const struct lifted_function *f = lifted_functions; f->run; f++)
        if (f->at == (at & 0x3fffff)) return f;
    return 0;
}

/* Functions moved elsewhere in the image (anamorph replace): a call to
 * where one is now is a call to it. RT_MOVED is {now, was}, ... */
#ifndef RT_MOVED
#define RT_MOVED
#endif
static const uint32_t moved[][2] = { RT_MOVED { 0, 0 } };

static u64 was(u64 at)
{
    for (int i = 0; moved[i][0]; i++)
        if ((at & 0x3fffff) == moved[i][0]) return moved[i][1];
    return at;
}

/* What the compiler added with a function put back (its helpers: division,
 * ...): a part of that function, which the C does itself. RT_INNER is
 * addresses, ... */
#ifndef RT_INNER
#define RT_INNER
#endif
static const uint32_t inner[] = { RT_INNER 0 };

static int added(u64 at)
{
    for (int i = 0; inner[i]; i++)
        if ((at & 0x3fffff) == inner[i]) return 1;
    return 0;
}

/* What the function under test calls may wait for memory that nobody here
 * changes: after INSIDE blocks it counts as having returned, with what it
 * has in the registers then, and those a callee keeps as they were. Both
 * ran it as the same lifted code from the same state, so this is the same
 * for both. (Not where time is counted.) */
static void go_in(u64 at);
static void go(u64 at)
{
    static const char *keeps[] = { "SP", "XAR1", "XAR2", "XAR3", "R4H", "R5H", "R6H", "R7H" };
    static u64 was_in[8];
    if (depth) { go_in(at); return; }
    /* (a part of the function under test, not a callee: what it calls is
     * compared, and it may run as long) */
    if (added(at) && !costs) { function(at)->run(); return; }
    for (int k = 0; k < 8; k++)
        for (int i = 0; lifted_registers[i].name; i++)
            if (!strcmp(lifted_registers[i].name, keeps[k])) was_in[k] = *lifted_registers[i].value;
    inside = 0;
    if (!sigsetjmp(out_of_callee, 0)) { go_in(at); return; }
    depth = 0;
    stored();
    note((struct event){ GOES, 0, at & 0x3fffff, 2, 0 });
    for (int k = 0; k < 8; k++)
        for (int i = 0; lifted_registers[i].name; i++)
            if (!strcmp(lifted_registers[i].name, keeps[k])) *lifted_registers[i].value = was_in[k];
}

static void go_in(u64 at)
{
    const struct lifted_function *f = function(at);
    if (f) {
        if (depth > 200) stop("goes on");
        depth++;
        f->run();
        if (costs) leave(0);
        depth--;
    } else {
        /* out of the image: the same answer for both. (P: what nobody knows
         * to be a result, the C has as a variable never set, which is 0) */
        stored();
        note((struct event){ GOES, 0, at & 0x3fffff, 1, 0 });
        R_ACC = R_XAR4 = R_R0H = number(mix(seed, 1000000 + ++outs));
        R_P = 0;
    }
}

void rt_lifted_call(u64 at)
{
    at = was(at);
    if (!depth && !added(at)) {
        stored();
        note((struct event){ GOES, 0, at & 0x3fffff, 0, 0 });
        if (calls == CALLS) stop("goes on");
        for (int i = 0; lifted_registers[i].name; i++) registers[calls][i] = *lifted_registers[i].value;
        calls++;
    }
    u64 sp = R_SP;
    go(at);
    if (R_SP != sp) stop("a callee goes on on another stack");
}

/* ---- the C ---- */

static u64 *reg(const char *name)
{
    for (int i = 0; lifted_registers[i].name; i++)
        if (!strcmp(lifted_registers[i].name, name)) return lifted_registers[i].value;
    fprintf(stderr, "no register %s\n", name);
    exit(2);
}

u64 rt_start(const char *name, int at, int bits)
{
    u64 *r = reg(name);
    for (int i = 0; lifted_registers[i].name; i++)
        if (lifted_registers[i].value == r) return start[i] >> at & MASK(bits);
    return 0;
}
u64 rt_start_stack(int n, int bits)
{
    u64 v = 0;
    for (int i = 0; i < bits / 16; i++) v |= (u64)start_stack[PAGE - n + i] << 16 * i;
    return v;
}
void rt_return(int count, int bits, const u64 *values)
{
    returned.count = count, returned.bits = bits;
    for (int i = 0; i < count; i++) returned.values[i] = values[i];
}

/* What a register that is not among the parameters holds, the C cannot
 * know, and some functions depend on it (a variable never set): it has what
 * the lifted code had at this call. */
void rt_call_begin(uint32_t at)
{
    stored();
    note((struct event){ GOES, 0, at & 0x3fffff, 0, 0 });
    if (called < calls)
        for (int i = 0; lifted_registers[i].name; i++) *lifted_registers[i].value = registers[called][i];
    called++;
    R_SP = STACK + 0x80;
    make(R_SP / PAGE);
}
void rt_set(const char *name, int at, int bits, u64 v)
{
    u64 *r = reg(name);
    PUT(*r, at, bits, v);
}
void rt_set_stack(int n, int bits, u64 v) { poke((uint32_t)R_SP - n, bits, v); }
void rt_call_run(uint32_t at) { depth = 0; go(at); depth = 0; }
u64 rt_get(const char *name, int at, int bits) { return *reg(name) >> at & MASK(bits); }

#define HOOK(name, bytes, writes) \
    void __tsan_##name(void *p) { uintptr_t a = (uintptr_t)p - (uintptr_t)MEM; if (a < 2 * WORDS) touch((uint32_t)(a / 2), 8 * (bytes) < 16 ? 16 : 8 * (bytes), writes); }
#define HOOKS(n) \
    HOOK(read##n, n, 0) HOOK(write##n, n, 1) HOOK(volatile_read##n, n, 0) HOOK(volatile_write##n, n, 1) \
    HOOK(unaligned_read##n, n, 0) HOOK(unaligned_write##n, n, 1) HOOK(unaligned_volatile_read##n, n, 0) HOOK(unaligned_volatile_write##n, n, 1)
HOOKS(1) HOOKS(2) HOOKS(4) HOOKS(8) HOOKS(16)
static void range(void *p, unsigned long bytes, int writes)
{
    for (unsigned long i = 0; i < bytes; i += 2) {
        uintptr_t a = (uintptr_t)p + i - (uintptr_t)MEM;
        if (a < 2 * WORDS) touch((uint32_t)(a / 2), 16, writes);
    }
}
void __tsan_read_range(void *p, unsigned long bytes) { range(p, bytes, 0); }
void __tsan_write_range(void *p, unsigned long bytes) { range(p, bytes, 1); }
void __tsan_init(void) {}
void __tsan_func_entry(void *p) { (void)p; }
void __tsan_func_exit(void) {}
/* (also called before main) */
void __sanitizer_cov_trace_pc(void) { if (now && --fuel < 0) stop("goes on"); }

/* ---- the test ---- */

static void fault(int s)
{
    if (!now) _exit(3);
    stop(s == SIGABRT ? "unknown value" : s == SIGVTALRM ? "goes on" : "access outside memory");
}

static void running(struct side *s, void (*f)(void))
{
    now = s;
    s->events = 0, s->end = 0;
    run++;
    memset(reads, 0, sizeof reads);
    store.kind = NONE;
    depth = outs = 0;
    rt_frames = MEM + FRAMES;
    stack_sp = (FRAMES + STACKS_END) / 2;
    make(stack_sp / PAGE), make(stack_sp / PAGE - 1);
    cycles = insns = own_cycles = own_insns = 0;
    memset(frame, 0, sizeof frame);
    for (int i = 0; lifted_registers[i].name; i++) *lifted_registers[i].value = start[i];
    /* (gcc does not count the turns of an empty loop) */
    setitimer(ITIMER_VIRTUAL, &(struct itimerval){ .it_value = { 1, 0 } }, 0);
    if (!sigsetjmp(out_of_it, 1)) {
        f();
        if (costs) depth = 0, leave(0);
        stored();
        s->end = "returns";
    }
    now = 0;
    s->acc = R_ACC, s->p = R_P, s->xar4 = R_XAR4, s->r0h = R_R0H;
}

static int by_address(const void *x, const void *y)
{
    const struct event *a = x, *b = y;
    return a->at != b->at ? (a->at < b->at ? -1 : 1) : a < b ? -1 : a > b;
}

/* C does not say which side of an operator is read first. */
static void in_order(struct side *s, int n)
{
    for (int i = 0, j; i < n; i = j + 1) {
        for (j = i; j < n && s->log[j].kind == READ; j++) {}
        /* (insertion: stable) */
        for (int k = i + 1; k < j; k++)
            for (int l = k; l > i && by_address(&s->log[l], &s->log[l - 1]) < 0 && s->log[l].at != s->log[l - 1].at; l--) {
                struct event t = s->log[l];
                s->log[l] = s->log[l - 1], s->log[l - 1] = t;
            }
    }
}

static int alike(u64 x, u64 y, int bits)
{
    if (x == y || (on_stack(x) && on_stack(y))) return 1;
    /* (which NaN is not said) */
    return bits == 32 && f_(x) != f_(x) && f_(y) != f_(y);
}

static int same_event(const struct event *a, const struct event *b)
{
    return a->kind == b->kind && a->at == b->at && a->bits == b->bits && alike(a->value, b->value, a->bits)
        && (a->kind != CONTROLS || !strcmp(a->what, b->what));
}

static void tell(char *o, const struct event *e)
{
    if (e->kind == READ || e->kind == WRITE) sprintf(o, "%s %#x (%d bits) %#llx", kinds[e->kind], e->at, e->bits, (unsigned long long)e->value);
    else if (e->kind == GOES) sprintf(o, "call %#x%s", e->at, e->value == 2 ? " (goes on: counts as returned)" : e->value ? " (out of the image)" : "");
    else sprintf(o, "%s %s", kinds[e->kind], e->what ? e->what : "");
}

static void show(const char *who, const struct side *s)
{
    char o[200];
    printf("%s\n", who);
    for (int i = 0; i < s->events; i++) { tell(o, &s->log[i]); printf("  %s\n", o); }
    printf("  %s: ACC %#llx P %#llx XAR4 %#llx R0H %#llx\n", s->end, (unsigned long long)s->acc, (unsigned long long)s->p, (unsigned long long)s->xar4, (unsigned long long)s->r0h);
}

/* What one test shows: 0 if the same. Where a result is, the C does not
 * say, its callers do; without any, it must be in one place in all tests. */
static const char *difference(unsigned *where, int *reordered)
{
    static char o[700];
    char x[200], y[200];
    struct side *a = &sides[0], *b = &sides[1];
    static const struct event none;
    int on = !strcmp(a->end, "goes on") || !strcmp(b->end, "goes on");
    int n = a->events > b->events ? a->events : b->events;
    if (on) {
        n = a->events < b->events ? a->events : b->events;
        while (n && (a->log[n - 1].kind == READ || b->log[n - 1].kind == READ)) n--;
    }
    for (int i = 0; i < n && !*reordered; i++)
        *reordered = !(i < a->events && i < b->events && same_event(&a->log[i], &b->log[i]));
    in_order(a, n < a->events ? n : a->events);
    in_order(b, n < b->events ? n : b->events);
    for (int i = 0; i < n; i++) {
        const struct event *e = i < a->events ? &a->log[i] : &none, *f = i < b->events ? &b->log[i] : &none;
        if (!same_event(e, f)) {
            tell(x, e), tell(y, f);
            sprintf(o, "event %d: %s, C: %s", i, x, y);
            return o;
        }
    }
    if (on) return 0;
    if (strcmp(a->end, b->end)) {
        sprintf(o, "%s, C: %s", a->end, b->end);
        return o;
    }
    for (int i = 0; i < 5; i++)
        if (a->control[i] != b->control[i]) {
            sprintf(o, "control register %d: %#llx, C: %#llx", i, (unsigned long long)a->control[i], (unsigned long long)b->control[i]);
            return o;
        }
    for (uint32_t p = 0; p < PAGES; p++) {
        if (!(have[p] || made[p] == run) || on_stack(p * PAGE) || device(p * PAGE)) continue;
        make(p);
        for (uint32_t i = p * PAGE; i < (p + 1) * PAGE; i++)
            /* (a page only the C touched: as it was made) */
            if (have[p] && kept[i] != MEM[i] && !alike(kept[i], MEM[i], 16)
                && !alike(kept[i] | (u64)kept[i ^ 1] << 16, MEM[i] | (u64)MEM[i ^ 1] << 16, 32)
                && !alike(kept[i ^ 1] | (u64)kept[i] << 16, MEM[i ^ 1] | (u64)MEM[i] << 16, 32)) {
                sprintf(o, "memory %#x: %#x, C: %#x", i, kept[i], MEM[i]);
                return o;
            }
    }
    u64 places[] = { a->acc, a->p, a->xar4, a->r0h, a->acc >> 16, a->p >> 16, a->p | a->acc << 32 };
    for (int i = 0; i < returned.count; i++) {
        for (int k = 0; k < 7; k++) {
            int bits = returned.bits ? returned.bits : returned.values[i] >> 16 ? 32 : 16;
            if (k == 6 ? bits != 64 : bits == 64) where[i] &= ~(1u << k);
            else if (!alike(places[k] & MASK(bits), returned.values[i] & MASK(bits), bits)) where[i] &= ~(1u << k);
        }
        if (!where[i]) {
            sprintf(o, "result %d: ACC %#llx P %#llx XAR4 %#llx R0H %#llx, C: %#llx", i, (unsigned long long)a->acc, (unsigned long long)a->p,
                    (unsigned long long)a->xar4, (unsigned long long)a->r0h, (unsigned long long)returned.values[i]);
            return o;
        }
    }
    return 0;
}

static void controls(struct side *s)
{
    static const char *names[] = { "IER", "IFR", "ST1", "DBGIER", "RPC" };
    for (int i = 0; i < 5; i++) s->control[i] = *reg(names[i]);
}

/* functions_c28x IMAGE BASE FUNCTION TESTS PARAMETERS(,REGISTER=BITS...) [TEST to show] */
int main(int argc, char **argv)
{
    if (argc < 6) return 2;
    uint32_t at = strtoul(argv[3], 0, 16);
    int tests = atoi(argv[4]), only = argc > 6 ? atoi(argv[6]) : -1;
    base = strtoul(argv[2], 0, 16);
    FILE *f = fopen(argv[1], "rb");
    image = calloc(WORDS, 2);
    if (!f || !image) return 2;
    image_words = fread(image, 2, WORDS - base, f);
    /* (as the decompiler reads it: the high byte first) */
    for (uint32_t i = 0; i < image_words; i++) image[i] = __builtin_bswap16(image[i]);
    if (mmap(MEM, 2 * WORDS, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED, -1, 0) != (void *)MEM) return 2;
    static char other_stack[1 << 16];
    stack_t alternative = { .ss_sp = other_stack, .ss_size = sizeof other_stack };
    sigaltstack(&alternative, 0);
    struct sigaction act = { .sa_handler = fault, .sa_flags = SA_ONSTACK | SA_NODEFER };
    sigaction(SIGSEGV, &act, 0), sigaction(SIGBUS, &act, 0), sigaction(SIGABRT, &act, 0), sigaction(SIGFPE, &act, 0), sigaction(SIGTRAP, &act, 0), sigaction(SIGILL, &act, 0), sigaction(SIGVTALRM, &act, 0);

    timing();
    const struct lifted_function *lifted = function(at);
    const struct drive *d = drives;
    while (d->run && d->at != at) d++;
    if (!lifted || !d->run) { printf("not tested: not there\n"); return 0; }
    int returns = 0, on = 0, not = 0, reordered = 0, reached = 0;
    const char *why = "";
    unsigned where[8];
    memcpy(where, d->where, sizeof where);
    for (int t = only < 0 ? 0 : only; t < (only < 0 ? tests : only + 1); t++) {
        seed = mix(mix(at, 77), t);
        for (int i = 0; lifted_registers[i].name; i++) {
            u64 taken = 0;
            for (const char *p = argv[5]; (p = strchr(p, ',')); p++) {
                size_t n = strlen(lifted_registers[i].name);
                if (!strncmp(p + 1, lifted_registers[i].name, n) && p[n + 1] == '=') taken |= strtoull(p + n + 2, 0, 16);
            }
            /* (the C starts a variable that is read before it is set at 0) */
            start[i] = number(mix(seed, 3000000 + i)) & taken;
            if (lifted_registers[i].value == &R_SP) start[i] = STACK;
        }
        calls = called = unknowns = 0;
        returned.count = 0;
        fuel = BLOCKS;
        run++;
        make(STACK / PAGE - 1);
        memcpy(start_stack, MEM + STACK - PAGE, sizeof start_stack);
        running(&sides[0], lifted->run);
        controls(&sides[0]);
        if (timed) {
            fprintf(timed, "test %d %s|%llu %llu %llu %llu\n", t, sides[0].end, (unsigned long long)own_cycles, (unsigned long long)own_insns,
                    (unsigned long long)cycles, (unsigned long long)insns);
            for (int i = 0; i < sides[0].events; i++) {
                const struct event *e = &sides[0].log[i];
                fprintf(timed, "  %s %#x %d %llu %llu\n", e->kind == READ ? "read" : e->kind == WRITE ? "write" : e->kind == GOES ? "call" : "cpu",
                        e->at, e->bits, (unsigned long long)e->cycles, (unsigned long long)e->insns);
            }
        }
        for (uint32_t p = 0; p < PAGES; p++)
            if ((have[p] = made[p] == run)) memcpy(kept + p * PAGE, MEM + p * PAGE, 2 * PAGE);
        int stops = strcmp(sides[0].end, "returns") && strcmp(sides[0].end, "goes on");
        fuel = 4 * BLOCKS;
        if (!stops) running(&sides[1], d->run), controls(&sides[1]);
        if (only >= 0) { show("lifted:", &sides[0]); if (!stops) show("C:", &sides[1]); }
        if (stops || (strcmp(sides[1].end, "returns") && strcmp(sides[1].end, "goes on") && strcmp(sides[1].end, "unknown value"))) { not++; why = stops ? sides[0].end : sides[1].end; continue; }
        /* (a test that does not count says nothing of where the result is) */
        unsigned was_where[8];
        memcpy(was_where, where, sizeof where);
        const char *bad = difference(where, &reordered);
        if (bad && unknowns) { memcpy(where, was_where, sizeof where); not++; why = "depends on a value that is not known"; continue; }
        if (bad) { printf("DIFFERS: test %d: %s\n", t, bad); return 0; }
        if (!strcmp(sides[0].end, "returns")) returns++; else on++;
    }
    for (int i = d->lines[0]; i < d->lines[1]; i++) reached += seen[i & 0xfffff];
    if (!returns && !on) printf("not tested: no input it takes: %s\n", why);
    else printf("%s: returns %d, goes on %d, not comparable %d; blocks %d\n", reordered ? "same but for the order of reads" : "same", returns, on, not, reached);
    return 0;
}
