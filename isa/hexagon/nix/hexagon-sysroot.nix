# Copyright (C) 2026 Jonas Claeson
# SPDX-License-Identifier: AGPL-3.0-or-later
#
# A sysroot for Linux programs on Hexagon: musl, its Linux headers and
# compiler-rt's builtins, as Qualcomm builds them for their toolchain
# (github.com/qualcomm/toolchain_for_hexagon; BSD-3-Clause, musl's MIT, the
# kernel's headers GPL-2.0 with the syscall note). Of the Debian packages in
# the release's hexagon-debs tarball only these three, which hold no
# programs: nixpkgs' clang and lld build with them, and qemu-hexagon runs
# what they build (the dev shell's hexagon-clang). nixpkgs has no Hexagon
# target of its own, and upstream musl no Hexagon port.
#
# The sysroot is $out/usr/hexagon-unknown-linux-musl.
{ lib, stdenvNoCC, fetchurl, binutils, zstd }:

stdenvNoCC.mkDerivation rec {
  pname = "hexagon-sysroot";
  version = "23.1.6";

  src = fetchurl {
    url = "https://artifacts.codelinaro.org/artifactory/codelinaro-toolchain-for-hexagon/${version}/hexagon-debs-${version}.tar.gz";
    hash = "sha256-fwMCIk6+QdunBuxIimlSswIA5m2Q0QS9ir0k1TuTRMw=";
  };

  nativeBuildInputs = [ binutils zstd ];
  sourceRoot = ".";
  dontConfigure = true;
  dontBuild = true;
  dontFixup = true;

  installPhase = ''
    runHook preInstall
    mkdir -p $out
    for p in musl-dev linux-libc-dev libclang-rt-23-builtins; do
      mkdir unpack
      (cd unpack && ar x ../$p-hexagon-cross_${version}_all.deb && tar --zstd -xf data.tar.zst -C $out)
      rm -rf unpack
    done
    test -f $out/usr/hexagon-unknown-linux-musl/usr/lib/libc.a
    test -f $out/usr/hexagon-unknown-linux-musl/usr/lib/libclang_rt.builtins-hexagon.a
    runHook postInstall
  '';

  meta = {
    description = "musl, Linux headers and compiler-rt builtins for Hexagon (from Qualcomm's toolchain)";
    homepage = "https://github.com/qualcomm/toolchain_for_hexagon";
    license = with lib.licenses; [ bsd3 mit gpl2Only ];
    platforms = lib.platforms.all;
  };
}
