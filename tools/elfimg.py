#!/usr/bin/env python3
# Copyright (C) 2026 Jonas Claeson
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Flatten an ELF executable (32 or 64 bits) into a raw image, and list its symbols.

    elfimg.py image  <elf> <out.bin> [code end] [--fill HEX] [--from-data]
                                       -> prints the base address (hex)
    elfimg.py syms   <elf>             -> "value size type bind file name" per symbol
    elfimg.py segs   <elf>             -> "vaddr filesz memsz flags offset" per PT_LOAD

The image covers every PT_LOAD segment from the lowest address, gaps and
.bss zero-filled, so addresses in it are the program's run-time addresses.
With a code end, the code from that address on (the libraries) is --fill
over and over (else all ones), while the constants stay: a table of handlers
there says what is called through it. The filler should be no instruction of
the target. (Ones are one on Thumb-2, and it goes on to the next: a call
into them was a function of all that follows.) And it ends at a gap of more than 1 MB (the RAM of a
microcontroller, far from its flash).
It starts at the first code, or with --from-data at the first section of
the program's bytes (Hexagon's linker puts the constants, jump tables
among them, before the code).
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
        args = [a for a in sys.argv[4:] if a != '--from-data']
        fill = b'\xff'
        if '--fill' in args:
            i = args.index('--fill')
            fill = bytes.fromhex(args[i + 1])
            del args[i:i + 2]
        code_end = int(args[0], 0) if args else None
        segs = sorted(segments(b))
        # From the first code on: the ELF headers and symbol tables before it
        # are no part of a firmware image, and full of bytes that look like
        # calls. (Or from the first allocated PROGBITS section: the constants.)
        if '--from-data' in sys.argv[4:]:
            base = min(s[3] for s in sections(b) if s[1] == 1 and s[2] & 2 and s[3])   # SHT_PROGBITS, SHF_ALLOC
        else:
            base = min((s[3] for s in sections(b) if s[2] & 4), default=segs[0][0])      # SHF_EXECINSTR
        if code_end is not None:
            for i in range(1, len(segs)):
                if segs[i][0] - (segs[i - 1][0] + segs[i - 1][2]) > 1 << 20:
                    segs = segs[:i]
                    break
        # (nor is memory that starts as zeros)
        end = max(v + f for v, f, *_ in segs)
        img = bytearray(end - base)
        for v, f, _m, _fl, o in segs:
            skip = max(0, base - v)
            part = b[o + skip:o + min(f, end - v)]
            img[v + skip - base:v + skip - base + len(part)] = part
        for s in sections(b) if code_end is not None else []:
            lo, hi = max(s[3], code_end), min(s[3] + s[5], end)
            if s[2] & 4 and lo < hi:           # SHF_EXECINSTR
                if (lo - base) % len(fill):
                    sys.exit(f'the code end {lo:#x} is not at an instruction')
                img[lo - base:hi - base] = (fill * ((hi - lo) // len(fill) + 1))[:hi - lo]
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
