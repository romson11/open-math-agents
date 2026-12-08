#!/bin/sh
# Run from a configured checkout of formal-conjectures using its pinned Lean.
set -eu
if [ "$#" -ne 2 ]; then
    echo "Usage: $0 /path/to/formal-conjectures /path/to/statements/oeis-a355814.lean" >&2
    exit 2
fi
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
formal_conjectures=$(CDPATH= cd -- "$1" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/OMAStatements"
cp "$2" "$work/OMAStatements/S_oeis_a355814.lean"
cp "$here/Verification.lean" "$work/"
cd "$formal_conjectures"
lake env sh -eu -c '
    cd "$1"
    export LEAN_PATH="$PWD:${LEAN_PATH:-}"
    lean -o OMAStatements/S_oeis_a355814.olean OMAStatements/S_oeis_a355814.lean
    lean Verification.lean
' verify "$work"
