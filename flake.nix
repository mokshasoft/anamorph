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
        # cc for the x86 CPU oracle (P4), gcc and clang for the round trip.
        testTools = [ pkgs.clang pkgs.gcc ];

        base = haskellPackages.callCabal2nix "anamorph" src { };

        # The package, built without its tests (they are the `props` check).
        anamorph = hlib.dontCheck base;

        # The property tests, run in the build sandbox with the pinned tools.
        props = hlib.overrideCabal (old: {
          testToolDepends = (old.testToolDepends or [ ]) ++ testTools;
          # the default case counts; plenty for a check, a few minutes
          testFlags = [ "+RTS" "-M1500m" "-RTS" ];
        }) (hlib.doCheck base);

        # The x86-64 round trip: 50 C programs x gcc/clang x O0/O1/O2/Os,
        # decompiled with the built executable and recompiled.
        roundtrip = pkgs.runCommand "anamorph-roundtrip" {
          nativeBuildInputs = testTools ++ [ pkgs.python3 ];
        } ''
          cp -r ${src} src && chmod -R u+w src && cd src
          ANAMORPH=${anamorph}/bin/anamorph \
            python3 -I roundtrip/run.py --out "$TMPDIR/rt" --jobs $NIX_BUILD_CORES \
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
          inherit props roundtrip;
        };

        devShells.default = pkgs.mkShell {
          buildInputs = [
            haskellPackages.ghc
            haskellPackages.cabal-install
            haskellPackages.haskell-language-server
            pkgs.python3
            pkgs.qemu
            # plan 0.4: the ARM round trip compiles for Cortex-M3
            pkgs.pkgsCross.arm-embedded.buildPackages.gcc
          ] ++ testTools;
          inputsFrom = [ anamorph.env ];
        };
      });
}
