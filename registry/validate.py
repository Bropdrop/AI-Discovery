#!/usr/bin/env python3
"""Validate the public registry against the archived Lean declaration replay."""

import hashlib
import json
import re
from pathlib import Path
from urllib.parse import urlsplit


ROOT = Path(__file__).resolve().parents[1]
VALIDITY = {"FORMALLY_PROVED", "DISPROVED", "OPEN"}
ORIGINALITY = {"KNOWN", "INDEPENDENTLY_REDISCOVERED", "NEW_FORMALIZATION",
               "POTENTIALLY_ORIGINAL", "OPEN"}
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def repository_file(relative):
    require(isinstance(relative, str) and relative, "Expected a relative file path")
    relative_path = Path(relative)
    require(not relative_path.is_absolute() and ".." not in relative_path.parts,
            f"Invalid repository path {relative}")
    path = ROOT / relative_path
    require(path.resolve().is_relative_to(ROOT) and path.is_file(), f"Missing file {relative}")
    return path


def validate():
    registry = json.loads((ROOT / "registry" / "claims.json").read_text())
    require(registry["schema_version"] == 1, "Unsupported schema")
    transcript = repository_file(registry["verification_transcript"]).read_text()
    require(re.search(r"\| PASS \| \d+ modules independently replayed\s*$", transcript),
            "Missing successful final replay verdict")
    audited = {}
    for module, name, axioms in re.findall(r"^(\w+) \| (\S+) \| #\[(.*?)\]$", transcript, re.M):
        audited[module, name] = {a.strip() for a in axioms.split(",") if a.strip()}
    replayed = set(re.findall(r"^replaying (\w+)$", transcript, re.M))
    source_hashes = dict((name, digest) for digest, name in
                         re.findall(r"^([a-f0-9]{64}) ([\w.]+\.lean)$", transcript, re.M))

    ids = set()
    linked_modules = set()
    checked_names = set()
    for claim in registry["claims"]:
        claim_id = claim["id"]
        require(isinstance(claim_id, str) and claim_id and claim_id not in ids,
                f"Missing or repeated claim ID {claim_id}")
        ids.add(claim_id)
        for field in ("claim", "scope", "attribution", "limits"):
            require(isinstance(claim[field], str) and claim[field].strip(), f"{claim_id}: {field}")
        require(claim["validity"] in VALIDITY and claim["originality"] in ORIGINALITY,
                f"{claim_id}: invalid status")
        require(bool(claim["lean"]) == (claim["validity"] != "OPEN"),
                f"{claim_id}: inconsistent formal evidence")
        if claim["validity"] == "DISPROVED":
            require(bool(claim.get("refutation")), f"{claim_id}: missing counterexample")
        for reference in claim["related_reading"]:
            repository_file(reference)
        for source in claim["public_sources"]:
            url = urlsplit(source)
            require(url.scheme == "https" and url.hostname and url.username is None,
                    f"{claim_id}: invalid source URL")
        for declaration in claim["lean"]:
            path = repository_file(declaration["module"])
            module = path.stem
            name = declaration["name"]
            require(module in replayed, f"{claim_id}: module lacks independent replay")
            require((module, name) in audited, f"{claim_id}: missing audited declaration {name}")
            require(audited[module, name] <= ALLOWED_AXIOMS, f"{claim_id}: unapproved axiom")
            linked_modules.add(declaration["module"])
            checked_names.add(name)
    require(linked_modules == set(registry["lean_source_sha256"]), "Source manifest coverage mismatch")
    for relative, digest in registry["lean_source_sha256"].items():
        path = repository_file(relative)
        require(hashlib.sha256(path.read_bytes()).hexdigest() == digest == source_hashes.get(path.name),
                f"Archived source hash mismatch: {relative}")
    print(f"Validated {len(ids)} claims, {len(checked_names)} audited declarations "
          f"and {len(linked_modules)} replayed source modules.")


if __name__ == "__main__":
    validate()
