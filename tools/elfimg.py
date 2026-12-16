#!/usr/bin/env python3
# Copyright (C) 2026 Jonas Claeson
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Flatten an ELF executable (32 or 64 bits) into a raw image, and list its symbols.

    elfimg.py image  <elf> <out.bin> [limit]
                                       -> prints the base address (hex)
    elfimg.py syms   <elf>             -> "value size type bind file name" per symbol
    elfimg.py segs   <elf>             -> "vaddr filesz memsz flags offset" per PT_LOAD

The image covers every PT_LOAD segment from the lowest address, gaps and
.bss zero-filled (with a limit, only what is below that address: the
code under test without the libraries and data after it), so addresses in it are the program's run-time addresses.
Only the standard library is used.
"""
import struct
import sys


def read(path):
    with open(path, 'rb') as f:
        return f.read()


def is64(b):
    return b[4] == 2


def header(b):
    if b[:4] != b'\x7fELF' or b[4] not in (1, 2) or b[5] != 1:
        sys.exit('not a little-endian ELF file')
    (e_type, e_machine, _v, e_entry, e_phoff, e_shoff, _fl, _eh, e_phentsize, e_phnum,
     e_shentsize, e_shnum, e_shstrndx) = struct.unpack_from(
        '<HHIQQQIHHHHHH' if is64(b) else '<HHIIIIIHHHHHH', b, 16)
    return dict(phoff=e_phoff, phentsize=e_phentsize, phnum=e_phnum, shoff=e_shoff,
                shentsize=e_shentsize, shnum=e_shnum, shstrndx=e_shstrndx, entry=e_entry)


def segments(b):
    h = header(b)
    out = []
    for i in range(h['phnum']):
        at = h['phoff'] + i * h['phentsize']
        if is64(b):
            p_type, p_flags, p_offset, p_vaddr, _pa, p_filesz, p_memsz, _al = struct.unpack_from('<IIQQQQQQ', b, at)
        else:
            p_type, p_offset, p_vaddr, _pa, p_filesz, p_memsz, p_flags, _al = struct.unpack_from('<IIIIIIII', b, at)
        if p_type == 1:
            out.append((p_vaddr, p_filesz, p_memsz, p_flags, p_offset))
    return out


def sections(b):
    h = header(b)
    secs = []
    for i in range(h['shnum']):
        secs.append(struct.unpack_from('<IIQQQQIIQQ' if is64(b) else '<IIIIIIIIII', b, h['shoff'] + i * h['shentsize']))
    return secs


def symbols(b):
    secs = sections(b)
    out = []
    for s in secs:
        if s[1] != 2:            # SHT_SYMTAB
            continue
        strtab = secs[s[6]]
        off, size, ent = s[4], s[5], s[9]
        cur_file = ''
        for k in range(size // ent):
            if is64(b):
                st_name, st_info, _o, st_shndx, st_value, st_size = struct.unpack_from('<IBBHQQ', b, off + k * ent)
            else:
                st_name, st_value, st_size, st_info, _o, st_shndx = struct.unpack_from('<IIIBBH', b, off + k * ent)
            name = b[strtab[4] + st_name:].split(b'\0', 1)[0].decode('latin-1')
            typ, bind = st_info & 15, st_info >> 4
            if typ == 4:          # STT_FILE
                cur_file = name
                continue
            if bind != 0:         # global/weak symbols are not tied to the preceding FILE
                fname = '-'
            else:
                fname = cur_file or '-'
            out.append((st_value, st_size, typ, bind, st_shndx, fname, name))
    return out


def main():
    if len(sys.argv) < 3:
        sys.exit(__doc__)
    cmd, path = sys.argv[1], sys.argv[2]
    b = read(path)
    if cmd == 'image':
        limit = int(sys.argv[4], 0) if len(sys.argv) > 4 else 1 << 64
        segs = [s for s in segments(b) if s[0] < limit]
        base = min(v for v, *_ in segs)
        end = min(limit, max(v + m for v, _f, m, *_ in segs))
        img = bytearray(end - base)
        for v, f, _m, _fl, o in segs:
            part = b[o:o + min(f, end - v)]
            img[v - base:v - base + len(part)] = part
        with open(sys.argv[3], 'wb') as out:
            out.write(img)
        print(hex(base))
    elif cmd == 'syms':
        for v, s, t, bd, sh, fn, nm in symbols(b):
            if nm and sh != 0:
                print(f'{v:x} {s} {t} {bd} {fn} {nm}')
    elif cmd == 'segs':
        for v, f, m, fl, o in segments(b):
            print(f'{v:x} {f} {m} {fl} {o}')
    else:
        sys.exit(__doc__)


if __name__ == '__main__':
    main()
