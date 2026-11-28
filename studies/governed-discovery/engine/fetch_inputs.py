"""Fetch pinned public inputs and extract the catalog's OEIS records for the full scan."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import tarfile
from urllib.request import urlopen

CATALOG_COMMIT = "738f7fc3f583c63f8be17d069927ee9c1aa64363"
OEIS_COMMIT = "091a90f51479669655f4e46343867ea2abd5d4ff"
CATALOG_SHA256 = "ea45c5801cc49213881fffd8b3efe19c3620ae7d454a2750629463c5d9e51744"
ARCHIVE_SHA256 = "ab268ca7f246152a07864452246fa413585d587d2e2085ddd1ce6cbd05222993"
CATALOG_URL = f"https://raw.githubusercontent.com/GuillaumeBAUD-coder/open-math-agents/{CATALOG_COMMIT}/data/extra2.json"
OEIS_URL = f"https://codeload.github.com/oeis/oeisdata/tar.gz/{OEIS_COMMIT}"


def verified_download(url, target, expected):
    temporary = target.with_suffix(target.suffix + ".partial")
    if not target.exists():
        with urlopen(url, timeout=90) as response, temporary.open("wb") as output:
            shutil.copyfileobj(response, output)
        candidate = temporary
    else:
        candidate = target
    digest = hashlib.sha256()
    with candidate.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024*1024), b""):
            digest.update(chunk)
    if digest.hexdigest() != expected:
        raise ValueError(f"SHA-256 mismatch for {candidate.name}: {digest.hexdigest()}")
    if candidate != target:
        candidate.replace(target)


def fetch(destination):
    destination.mkdir(parents=True, exist_ok=True)
    catalog = destination / "catalog.json"
    archive = destination / "oeisdata.tar.gz"
    verified_download(CATALOG_URL, catalog, CATALOG_SHA256)
    verified_download(OEIS_URL, archive, ARCHIVE_SHA256)
    rows = json.loads(catalog.read_text())["rows"]
    ids = {r[0][-7:].upper() for r in rows if re.fullmatch(r"oeis-a\d{6}", r[0])}
    members = {f"oeisdata-{OEIS_COMMIT}/seq/{s[:4]}/{s}.seq": s for s in ids}
    with tarfile.open(archive, "r|gz") as source:
        for item in source:
            seq = members.pop(item.name, None)
            if seq is None:
                continue
            if not item.isfile():
                raise ValueError(f"Expected regular file for {seq}")
            path = destination / "seq" / seq[:4] / (seq + ".seq")
            path.parent.mkdir(exist_ok=True, parents=True)
            with source.extractfile(item) as stream:
                data = stream.read()
            if path.exists() and path.read_bytes() != data:
                raise ValueError(f"Conflicting existing snapshot for {seq}")
            path.write_bytes(data)
    if members:
        raise ValueError(f"{len(members)} expected records absent from the archive")
    print(f"Verified both downloads and extracted {len(ids)} pinned OEIS records.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path)
    fetch(parser.parse_args().destination)
