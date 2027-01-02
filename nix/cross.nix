# Copyright (C) 2026 Jonas Claeson
# SPDX-License-Identifier: AGPL-3.0-or-later
#
# The compilers of the architectures that have a Linux port in nixpkgs, each
# as two commands with plain names: <name>-gcc and <name>-clang. Both make
# static programs for qemu-user, from the same C library and libgcc.
#
# nixpkgs' wrappers add flags that change the code (fortify, stack protector,
# zeroed registers, pie): GCC's is told to add none, and clang is the
# unwrapped one, shown where the library is.
{ lib, pkgs }:

let
  clang = "${pkgs.clang.cc}/bin/clang -resource-dir ${pkgs.clang}/resource-root";
  lld = "${pkgs.llvmPackages.lld}/bin/ld.lld";

  # NAME, the package set that has its compiler, and the flags that say
  # which variant (for both compilers).
  tools = name: cross: flags:
    let
      cc = cross.stdenv.cc;
      gcc = "${cc}/bin/${cc.targetPrefix}gcc";
      target = cross.stdenv.hostPlatform.config;
      libc = cross.stdenv.cc.libc;
      static = libc.static or libc;
    in [
      (pkgs.writeShellScriptBin "${name}-gcc" ''
        export NIX_HARDENING_ENABLE=
        exec ${gcc} ${flags} -fno-pie -no-pie -static -L${static}/lib "$@"
      '')
      (pkgs.writeShellScriptBin "${name}-clang" ''
        crt=$(dirname "$(${cc.cc}/bin/${cc.targetPrefix}gcc ${flags} -print-libgcc-file-name)")
        exec ${clang} --target=${target} ${flags} --gcc-install-dir="$crt" \
          -isystem ${lib.getDev libc}/include -B${libc}/lib -L${static}/lib -L${libc}/lib \
          --ld-path=${lld} -fno-pie -no-pie -static \
          -Wno-unused-command-line-argument "$@"
      '')
    ];
in
lib.concatLists [
  (tools "aarch64" pkgs.pkgsCross.aarch64-multiplatform-musl "-march=armv8-a")
  (tools "i686" pkgs.pkgsCross.musl32 "-march=i686")
  (tools "riscv32" pkgs.pkgsCross.riscv32 "")
  (tools "riscv64" pkgs.pkgsCross.riscv64-musl "")
]
