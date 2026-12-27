#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp Statement.lean ThreeColours.lean Count.lean CheckNumbers.lean EdgeCheck.cpp compare.py "$tmp"
here=$PWD
cd "$tmp"
export LEAN_PATH="$tmp"
lean --version
lean -DwarningAsError=true -o Statement.olean Statement.lean
lean -DwarningAsError=true -o ThreeColours.olean ThreeColours.lean
lean -DwarningAsError=true Count.lean
lean -DwarningAsError=true CheckNumbers.lean
g++ -std=c++17 -Wall -Wextra -O3 EdgeCheck.cpp -o edgecheck
./edgecheck > counts.csv
cmp counts.csv "$here/counts.csv"
python3 compare.py
