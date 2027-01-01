/* Two volatile loads whose values nobody reads: clang puts both in one
 * packet with overlapping destinations (r0 and r1:0), which the CPU refuses
 * (README.md). */
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>

__attribute__((noinline)) void loads(volatile short *p, volatile long long *q)
{
    *p;
    *q;
}

static void refused(int sig)
{
    printf("signal %d: BUG\n", sig);
    exit(1);
}

int main(void)
{
    static volatile short s;
    static volatile long long l;
    signal(SIGILL, refused);
    signal(SIGSEGV, refused);
    signal(SIGBUS, refused);
    loads(&s, &l);
    printf("ok\n");
    return 0;
}
