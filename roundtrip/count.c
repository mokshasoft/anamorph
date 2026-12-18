/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* A qemu plugin: how many times each instruction ran. At the end it writes
 * "ADDRESS COUNT" lines, in hex and decimal, to the file given as out=FILE. */
#include <qemu-plugin.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

QEMU_PLUGIN_EXPORT int qemu_plugin_version = QEMU_PLUGIN_VERSION;

/* one per translation of an instruction: a block may be translated again */
struct counter { uint64_t at, n; struct counter *next; };
static struct counter *all;
static const char *out = "counts.txt";

static void ran(unsigned int cpu, void *c) { (void)cpu; ((struct counter *)c)->n++; }

static void translated(struct qemu_plugin_tb *tb, void *p)
{
    (void)p;
    for (size_t i = 0; i < qemu_plugin_tb_n_insns(tb); i++) {
        struct qemu_plugin_insn *insn = qemu_plugin_tb_get_insn(tb, i);
        struct counter *c = calloc(1, sizeof *c);
        c->at = qemu_plugin_insn_vaddr(insn);
        c->next = all;
        all = c;
        qemu_plugin_register_vcpu_insn_exec_cb(insn, ran, QEMU_PLUGIN_CB_NO_REGS, c);
    }
}

static void ended(void *p)
{
    (void)p;
    FILE *f = fopen(out, "w");
    if (!f) return;
    for (struct counter *c = all; c; c = c->next)
        if (c->n) fprintf(f, "%llx %llu\n", (unsigned long long)c->at, (unsigned long long)c->n);
    fclose(f);
}

QEMU_PLUGIN_EXPORT int qemu_plugin_install(qemu_plugin_id_t id, const qemu_info_t *info, int argc, char **argv)
{
    (void)info;
    for (int i = 0; i < argc; i++)
        if (strncmp(argv[i], "out=", 4) == 0) out = argv[i] + 4;
    qemu_plugin_register_vcpu_tb_trans_cb(id, translated, NULL);
    qemu_plugin_register_atexit_cb(id, ended, NULL);
    return 0;
}
