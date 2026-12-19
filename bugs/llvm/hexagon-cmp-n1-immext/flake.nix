{
  description = "Reproducer: llvm-objdump drops the immext of Hexagon compare-with-#-1-and-jump";

  # The nixpkgs that has LLVM 21.1.8 (the version the bug was found with).
  inputs.nixpkgs.url = "github:NixOS/nixpkgs/a349d4b3ce421fa2a68b233bf13609665ebf0884";

  outputs = { self, nixpkgs }:
    let
      forAll = f: nixpkgs.lib.genAttrs [ "x86_64-linux" "aarch64-linux" "x86_64-darwin" "aarch64-darwin" ]
        (system: f nixpkgs.legacyPackages.${system});
      script = pkgs: pkgs.writeShellApplication {
        name = "reproduce";
        runtimeInputs = [ pkgs.llvmPackages.llvm ];
        text = ''
          work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
          llvm-mc --version | grep -i 'llvm version'
          llvm-mc -triple=hexagon -filetype=obj ${./repro.s} -o "$work/repro.o"
          llvm-objdump -d --no-show-raw-insn "$work/repro.o" | sed -n '/<f>:/,$p' | tee "$work/out"
          # The packet at 0x0 jumps to 0x0 + 0x12345678 (as the #0 one at 0x8
          # goes to 0x8 + 0x12345678 = 0x12345680).
          if grep -q 'cmp.eq(r1,#-0x1); if (p0.new) jump:nt 0x12345678 ' "$work/out"; then
            echo "FIXED: the extender of the compare with -1 is applied"
          else
            echo "BUG: the extender of the compare with -1 is dropped (expected jump:nt 0x12345678 at 0x4)"
            exit 1
          fi
        '';
      };
    in {
      packages = forAll (pkgs: { default = script pkgs; });
      apps = forAll (pkgs: { default = { type = "app"; program = "${script pkgs}/bin/reproduce"; }; });
    };
}
