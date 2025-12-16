{
  pkgs ? import <nixpkgs> {}
}:

pkgs.mkShell {
  packages = with pkgs; [
    elan
    (vscode-with-extensions.override {
      vscode = vscodium;
      vscodeExtensions = with vscode-extensions; [
        (vscode-utils.extensionFromVscodeMarketplace {
          name = "lean4";
          publisher = "leanprover";
          version = "0.0.203";
          sha256 = "EA/m4l4TRnq002e6DZerXJhnOnyF628mqBjm+kiiElA=";
        })
      ];
    })
  ];
}
