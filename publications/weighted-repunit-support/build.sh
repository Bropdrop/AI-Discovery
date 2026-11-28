#!/bin/sh
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT HUP INT TERM
export SOURCE_DATE_EPOCH=1795824000 FORCE_SOURCE_DATE=1 TZ=UTC LC_ALL=C
for pass in 1 2; do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory="$work" weighted-support.tex > "$work/run.log" || { cat "$work/run.log"; exit 1; }
done
if grep -E 'undefined|Overfull|Rerun to get' "$work/weighted-support.log"; then exit 1; fi
cp "$work/weighted-support.pdf" weighted-support.pdf
sha256sum weighted-support.pdf
