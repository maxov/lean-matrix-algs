# Keep the exact upstream compiler build so Mathlib's binary cache is usable.
{ system ? builtins.currentSystem }:
let
  pkgs = import (builtins.fetchTarball {
    url = "https://releases.nixos.org/nixpkgs/nixpkgs-27.05pre1144026.1e69be93f906/nixexprs.tar.zst";
    sha256 = "sha256-TqYGLvvevR9E1EF4SG3Juq2yTNZ3bhzbSDR5BchNoX4=";
  }) { inherit system; };
  release = {
    aarch64-darwin = [ "darwin_aarch64" "4d013a28da7ca7d445fb55e37cc51468265e74bf9483d3c50d9b3e42c3fc458e" ];
    x86_64-darwin = [ "darwin" "dd83f82c7bf438f2ed58ebe9ec6ae1c49815c893c9deb1a94d3d8267c7fdc449" ];
    aarch64-linux = [ "linux_aarch64" "c795708fb7fe89ff7e5f293cf62cf2bdad2df26ad0bc9ec70172a1beda52d418" ];
    x86_64-linux = [ "linux" "9d576f554d5134bb491d7c5acc3a024b447d2ac1b8123fcd899ef4462e162f4b" ];
  }.${system};
  version = "4.26.0-rc2";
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
