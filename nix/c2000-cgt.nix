# Copyright (C) 2026 Jonas Claeson
# SPDX-License-Identifier: AGPL-3.0-or-later
#
# TI's C2000 code generation tools (cl2000, lnk2000, ofd2000), for the C28x
# round trip. Unfree: fetched from TI, never part of this repository, and
# allowed by name only (flake.nix). TI's installer runs in the build
# sandbox; nothing is installed outside the Nix store.
{ lib, stdenv, fetchurl, patchelf, autoPatchelfHook }:

stdenv.mkDerivation rec {
  pname = "ti-cgt-c2000";
  version = "22.6.1.LTS";

  src = fetchurl {
    url = "https://dr-download.ti.com/software-development/ide-configuration-compiler-or-debugger/MD-xqxJ05PLfM/${version}/ti_cgt_c2000_${version}_linux-x64_installer.bin";
    hash = "sha256-h+exdlyD7Bj3LZTDVME8jHesInaUUUUmFiIKJR+rM9o=";
  };

  nativeBuildInputs = [ patchelf autoPatchelfHook ];
  buildInputs = [ stdenv.cc.cc.lib ];
  dontUnpack = true;
  dontStrip = true;

  installPhase = ''
    runHook preInstall
    cp $src installer && chmod u+wx installer
    patchelf --set-interpreter "$(cat $NIX_CC/nix-support/dynamic-linker)" installer
    export HOME=$TMPDIR
    ./installer --mode unattended --prefix $TMPDIR/cgt
    mkdir -p $out
    mv $TMPDIR/cgt/ti-cgt-c2000_*/* $out/
    rm -rf $out/*ninstall* $out/doc
    runHook postInstall
  '';

  meta = {
    description = "TI C2000 C/C++ code generation tools";
    homepage = "https://www.ti.com/tool/C2000-CGT";
    license = lib.licenses.unfree;
    platforms = [ "x86_64-linux" ];
    sourceProvenance = [ lib.sourceTypes.binaryNativeCode ];
  };
}
