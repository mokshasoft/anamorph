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

        # Only what the package is built from: no plans, docs or build output.
        src = pkgs.lib.fileset.toSource {
          root = ./.;
          fileset = pkgs.lib.fileset.unions [
            ./anamorph.cabal ./LICENSE ./README.md
            ./app ./core ./src ./isa-x86 ./isa-thumb2 ./isa-c28x
            ./test ./include ./roundtrip ./tools
          ];
        };

        # The tools the tests call: clang with UBSan (P3, the C printer),
        # cc for the x86 CPU oracle (P4), gcc and clang for the round trip;
        # for ARM the same with a Cortex-M3 target (gcc-arm-embedded has
        # newlib for every core, nixpkgs' own cross gcc only for one) and
        # qemu to run it.
        testTools = [ pkgs.clang pkgs.gcc armClang pkgs.gcc-arm-embedded pkgs.qemu-user ];

        # clang without nixpkgs' wrapper, which adds flags for the host.
        armClang = pkgs.writeShellScriptBin "arm-clang" ''
          exec ${pkgs.clang.cc}/bin/clang -resource-dir ${pkgs.clang}/resource-root "$@"
        '';

        base = haskellPackages.callCabal2nix "anamorph" src { };

        # The package, built without its tests (they are the `props` check).
        anamorph = hlib.dontCheck base;

        # The property tests, run in the build sandbox with the pinned tools.
        props = hlib.overrideCabal (old: {
          testToolDepends = (old.testToolDepends or [ ]) ++ testTools;
          # the default case counts; plenty for a check, a few minutes
          testFlags = [ "+RTS" "-M1500m" "-RTS" ];
        }) (hlib.doCheck base);

        # The round trips: 51 C programs x gcc/clang x O0/O1/O2/Os,
        # decompiled with the built executable and recompiled.
        roundtripOn = arch: pkgs.runCommand "anamorph-roundtrip-${arch}" {
          nativeBuildInputs = testTools ++ [ pkgs.python3 ];
        } ''
          cp -r ${src} src && chmod -R u+w src && cd src
          ANAMORPH=${anamorph}/bin/anamorph ARM_CLANG=arm-clang \
            python3 -I roundtrip/run.py --arch ${arch} --out "$TMPDIR/rt" --jobs $NIX_BUILD_CORES \
            | tee summary.txt
          grep -q '^summary: ok \([0-9]*\)  (of \1)$' summary.txt
          mkdir -p $out && cp summary.txt $out/
        '';
      in
      {
        packages = {
          default = anamorph;
          inherit anamorph;
        };

        apps.default = {
          type = "app";
          program = "${anamorph}/bin/anamorph";
        };

        checks = {
          inherit props;
          roundtrip = roundtripOn "x86";
          roundtrip-arm = roundtripOn "arm";
        };

        devShells.default = pkgs.mkShell {
          buildInputs = [
            haskellPackages.ghc
            haskellPackages.cabal-install
            haskellPackages.haskell-language-server
            pkgs.python3
          ] ++ testTools;
          inputsFrom = [ anamorph.env ];
          ARM_CLANG = "arm-clang";
        };
      });
}
