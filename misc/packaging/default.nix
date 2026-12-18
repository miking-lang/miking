import <nixpkgs> {
  overlays =
    [ (pkgs-self: pkgs-super:
      { ocamlPackages =
          if pkgs-super.stdenv.isDarwin then
            pkgs-super.ocaml-ng.ocamlPackages_5_0.overrideScope' (ocaml-self: ocaml-super: {
              ocaml = ocaml-super.ocaml.overrideAttrs (finalAttrs: previousAttrs: {
                preConfigure = ''AS="cc -c" ASPP="cc -c"'';
              });
            })
          else
            pkgs-super.ocaml-ng.ocamlPackages_5_0;
        miking = with pkgs-self; callPackage (import ./miking.nix) {};
        miking-shell = pkgs-super.mkShell {
          buildInputs = [ pkgs-self.miking ];
        };
      })
    ];
}
