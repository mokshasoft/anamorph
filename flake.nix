{
  description = "Anamorph: a layered, typed decompiler (x86-64, ARM Thumb-2, TI C28x)";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
    flake-utils.url = "github:numtide/flake-utils";
  };

  outputs = { self, nixpkgs, flake-utils }:
    flake-utils.lib.eachDefaultSystem (system:
      let
        pkgs = nixpkgs.legacyPackages.${system};
        hlib = pkgs.haskell.lib.compose;
        haskellPackages = pkgs.haskellPackages;

        # TI's C28x compiler, for the C28x round trip only: the one unfree
        # package, allowed by name. Nothing else here needs it.
        c2000-cgt = (import nixpkgs {
          inherit system;
          config.allowUnfreePredicate = p: pkgs.lib.getName p == "ti-cgt-c2000";
        }).callPackage ./isa/c28x/nix/c2000-cgt.nix { };

        # musl and compiler-rt for Hexagon Linux, so that clang and lld make
        # programs qemu-hexagon runs (the Hexagon lifter against qemu).
        hexagon-sysroot = pkgs.callPackage ./isa/hexagon/nix/hexagon-sysroot.nix { };

        # Only what the package is built from: no plans, docs or build output.
        src = pkgs.lib.fileset.toSource {
          root = ./.;
          fileset = pkgs.lib.fileset.unions [
            ./anamorph.cabal ./LICENSE ./README.md
            ./app ./core ./src ./isa
            ./test ./include ./roundtrip ./tools
            ./formal/hs ./formal/ghc
          ];
        };

        # The tools the tests call: clang with UBSan (P3, the C printer),
        # cc for the x86 CPU oracle (P4), gcc and clang for the round trip;
        # for ARM the same with a Cortex-M3 target (gcc-arm-embedded has
        # newlib for every core, nixpkgs' own cross gcc only for one) and
        # qemu to run it. LLVM's tools (llvm-objdump, llvm-mc, llvm-objcopy) of
        # the same release as clang: the listings the ARMv7-A and Hexagon
        # decoders are compared with (isa/armv7a/tools/a32_check.py,
        # isa/hexagon/tools/hexagon_check.py).
        # hexagon-clang builds static Linux programs for Hexagon with lld.
        testTools = [ pkgs.clang pkgs.gcc armClang pkgs.gcc-arm-embedded pkgs.qemu-user pkgs.llvmPackages.llvm
                      pkgs.llvmPackages.lld hexagonClang ] ++ cross;

        # <arch>-gcc and <arch>-clang, for those nixpkgs has a Linux port of.
        cross = import ./nix/cross.nix { inherit (pkgs) lib; inherit pkgs; };

        # clang without nixpkgs' wrapper, which adds flags for the host.
        armClang = pkgs.writeShellScriptBin "arm-clang" ''
          exec ${pkgs.clang.cc}/bin/clang -resource-dir ${pkgs.clang}/resource-root "$@"
        '';

        hexagonClang = pkgs.writeShellScriptBin "hexagon-clang" ''
          exec ${pkgs.clang.cc}/bin/clang --target=hexagon-unknown-linux-musl \
            -resource-dir ${pkgs.clang}/resource-root \
            --sysroot=${hexagon-sysroot}/usr/hexagon-unknown-linux-musl \
            -fuse-ld=lld --ld-path=${pkgs.llvmPackages.lld}/bin/ld.lld -rtlib=compiler-rt "$@"
        '';

        base = haskellPackages.callCabal2nix "anamorph" src { };

        # The package, built without its tests (they are the `props` check).
        anamorph = hlib.dontCheck base;

        # The property tests, run in the build sandbox with the pinned tools.
        # The proofs (formal/): Agda's standard library and
        # agda2hs's base, read by agda2hs from the store; formal/check.sh.
        agda2hs = pkgs.haskellPackages.agda2hs;
        agdaLibs = pkgs.writeText "anamorph-agda-libraries" ''
          ${pkgs.agdaPackages.standard-library}/standard-library.agda-lib
          ${pkgs.agdaPackages.agda2hs-base}/base.agda-lib
        '';
        formal = pkgs.runCommand "anamorph-formal" {
          nativeBuildInputs = [ agda2hs haskellPackages.ghc pkgs.python3 ];
          ANAMORPH_AGDA_LIBS = agdaLibs;
          # formal/hs, committed, must be what the Agda gives
          ANAMORPH_FORMAL_VERIFY = "1";
        } ''
          cp -r ${./formal} formal && chmod -R u+w formal
          mkdir tools && cp ${./tools/fmt-imports.py} tools/fmt-imports.py
          bash formal/check.sh > summary.txt 2>&1 || { cat summary.txt; exit 1; }
          mkdir -p $out && cp summary.txt $out/
        '';

        props = hlib.overrideCabal (old: {
          testToolDepends = (old.testToolDepends or [ ]) ++ testTools;
          # the default case counts; plenty for a check, a few minutes
          testFlags = [ "+RTS" "-M1500m" "-RTS" ];
        }) (hlib.doCheck base);

        # The round trips: the C programs x gcc/clang x O0/O1/O2/Os,
        # decompiled with the built executable and recompiled.
        roundtripOn = arch: pkgs.runCommand "anamorph-roundtrip-${arch}" {
          nativeBuildInputs = testTools ++ [ pkgs.python3 ];
        } ''
          cp -r ${src} src && chmod -R u+w src && cd src
          ANAMORPH=${anamorph}/bin/anamorph ARM_CLANG=arm-clang \
            python3 -I roundtrip/run.py --arch ${arch} --out "$TMPDIR/rt" --jobs $NIX_BUILD_CORES \
            | tee summary.txt
          grep -q '^summary: ok \([0-9]*\)  (of \1)$' summary.txt
          # every function as assembly
          ANAMORPH=${anamorph}/bin/anamorph ARM_CLANG=arm-clang \
            python3 -I roundtrip/run.py --arch ${arch} --assembly --opt O1,Os --out "$TMPDIR/as" --jobs $NIX_BUILD_CORES \
            | tee assembly.txt
          grep -q '^summary: ok \([0-9]*\)  (of \1)$' assembly.txt
          mkdir -p $out && cp summary.txt assembly.txt $out/
        '';

        # The same on the C28x: TI's compiler x its optimisation levels. The
        # decompiled C runs on the host (the script says how). clang is the
        # unwrapped one: the reference uses its MSP430 front end.
        roundtripC28x = pkgs.runCommand "anamorph-roundtrip-c28x" {
          nativeBuildInputs = [ pkgs.clang.cc pkgs.gcc pkgs.python3 ];
        } ''
          cp -r ${src} src && chmod -R u+w src && cd src
          ANAMORPH=${anamorph}/bin/anamorph C2000_CGT=${c2000-cgt} \
            python3 -I roundtrip/run_c28x.py --out "$TMPDIR/rt" --jobs $NIX_BUILD_CORES \
            | tee summary.txt
          grep -q '^summary: ok \([0-9]*\)  (of \1)$' summary.txt
          ANAMORPH=${anamorph}/bin/anamorph C2000_CGT=${c2000-cgt} \
            python3 -I roundtrip/decode_c28x.py --out "$TMPDIR/dec"
          # each function alone, against its lifted instructions
          for d in "$TMPDIR"/rt/*.2; do
            ANAMORPH=${anamorph}/bin/anamorph python3 -I roundtrip/functions_c28x.py "$d/ref.bin" \
              --base 0x3d8000 --dec "$d/dec" --jobs $NIX_BUILD_CORES
          done
          mkdir -p $out && cp summary.txt $out/
        '';
      in
      {
        packages = {
          default = anamorph;
          inherit anamorph c2000-cgt hexagon-sysroot;
          cross-tools = pkgs.symlinkJoin { name = "anamorph-cross-tools"; paths = cross ++ [ pkgs.qemu-user ]; };
        };

        apps.default = {
          type = "app";
          program = "${anamorph}/bin/anamorph";
        };

        checks = {
          inherit props formal;
          roundtrip = roundtripOn "x86";
          roundtrip-arm = roundtripOn "arm";
        } // pkgs.lib.optionalAttrs (system == "x86_64-linux") {
          roundtrip-c28x = roundtripC28x;      # (TI has no other Linux build)
        };

        devShells.default = pkgs.mkShell {
          buildInputs = [
            haskellPackages.ghc
            haskellPackages.cabal-install
            haskellPackages.haskell-language-server
            # (unicorn: an emulator, for roundtrip/functions.py)
            (pkgs.python3.withPackages (p: [ p.unicorn ]))
            agda2hs
            (pkgs.agda.withPackages (p: [ p.standard-library p.agda2hs-base ]))
          ] ++ testTools;
          # (the package with its tests: the shell has the test suite's
          # packages, which ./build.sh builds against, offline)
          inputsFrom = [ props.env ];
          ANAMORPH_AGDA_LIBS = agdaLibs;
          ARM_CLANG = "arm-clang";
          # for roundtrip/count.c, the qemu plugin of roundtrip/time.py
          QEMU_PLUGIN_INCLUDE = "${pkgs.qemu-user}/include";
          GLIB_CFLAGS = "-I${pkgs.glib.dev}/include/glib-2.0 -I${pkgs.glib.out}/lib/glib-2.0/include";
        };
      });
}
