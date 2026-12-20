# Keep the exact upstream compiler build so Mathlib's binary cache is usable.
{ system ? builtins.currentSystem }:
let
  pkgs = import (builtins.fetchTarball {
    url = "https://releases.nixos.org/nixpkgs/nixpkgs-27.05pre1144026.1e69be93f906/nixexprs.tar.zst";
    sha256 = "sha256-TqYGLvvevR9E1EF4SG3Juq2yTNZ3bhzbSDR5BchNoX4=";
  }) { inherit system; };
  release = {
    aarch64-darwin = [ "darwin_aarch64" "c2873ef9f2c3432ce57ae33a5a177cc5bb3a1e7d566c154ba3af5b85f0c68676" ];
    x86_64-darwin = [ "darwin" "2d127193f96664b160b56e6f90e94c054e3835f068161a3c38eeb055f8802c20" ];
    aarch64-linux = [ "linux_aarch64" "fa099aaa5180a3fe5ee9765eacab0db88f4c7c510b39fe01d03095643fef0483" ];
    x86_64-linux = [ "linux" "7b808df6098591a7f3ce1d473e7a6d55043683fc9fb35242db744ce871f25a43" ];
  }.${system};
  version = "4.37.0";
  file = "lean-${version}-${builtins.head release}.tar.zst";
  toolchain = pkgs.stdenvNoCC.mkDerivation {
    pname = "lean";
    inherit version;
    src = pkgs.fetchurl {
      url = "https://github.com/leanprover/lean4/releases/download/v${version}/${file}";
      sha256 = builtins.elemAt release 1;
    };
    nativeBuildInputs = [ pkgs.zstd ] ++ pkgs.lib.optional pkgs.stdenv.hostPlatform.isLinux pkgs.autoPatchelfHook;
    buildInputs = pkgs.lib.optionals pkgs.stdenv.hostPlatform.isLinux [ pkgs.stdenv.cc.cc.lib pkgs.gmp pkgs.zlib ];
    dontConfigure = true;
    dontBuild = true;
    dontStrip = true;
    installPhase = "mkdir -p $out; cp -a . $out/";
  };
in pkgs.mkShellNoCC {
  packages = [ toolchain ];
  passthru = { inherit toolchain; };
}
