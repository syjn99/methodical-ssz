#!/bin/sh
# Put the EthLib sources at the commit that fv/kraken/lean pins into .lake/ethlib.
# The library EthLib of lakefile.toml reads them there. Lake does not require EthLib as a package,
# because EthLib requires Mathlib, which this toolchain does not build.
set -eu
cd "$(dirname "$0")"
rev=$(awk '/^name = "EthLib"/{f=1} f && /^rev = /{gsub(/"/, "", $3); print $3; exit}' ../../kraken/lean/lakefile.toml)
[ -d .lake/ethlib ] || git clone -q --filter=blob:none --no-checkout https://github.com/ethereum/EthLib.git .lake/ethlib
git -C .lake/ethlib fetch -q origin "$rev"
git -C .lake/ethlib checkout -q --detach "$rev"
echo "EthLib $rev"
