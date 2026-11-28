#!/bin/sh
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT HUP INT TERM
export SOURCE_DATE_EPOCH=1795824000 FORCE_SOURCE_DATE=1 TZ=UTC LC_ALL=C
for paper in identifiability dyadic-truncations; do
    for pass in 1 2; do
        pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory="$out" "$paper.tex" > "$out/run.log" || { cat "$out/run.log"; exit 1; }
    done
    if grep -E 'undefined|Overfull|Rerun to get' "$out/$paper.log"; then exit 1; fi
    cp "$out/$paper.pdf" "$paper.pdf"
    sha256sum "$paper.pdf"
done
