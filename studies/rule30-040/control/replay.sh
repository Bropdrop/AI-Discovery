#!/usr/bin/env bash
set -euo pipefail
study=$(cd "$(dirname "$0")" && pwd)
kit=$(cd "${1:?supply a pinned official kit checkout}" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$kit"
git rev-parse HEAD
bin="$(lake env lean --print-prefix)/bin"
export PATH="$bin:$PATH"
export LEAN_PATH="$work:$(lake env printenv LEAN_PATH)"
cp "$study/Interior.lean" "$work/"
cd "$work"
"$bin/lean" --version
sha256sum Interior.lean
"$bin/lean" -o Interior.olean Interior.lean
"$bin/leanchecker" Interior
echo 'Standalone control replay passed.'
