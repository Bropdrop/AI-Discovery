"""Validate and report seven independent qualification axes from a separately pinned evidence ledger."""
import argparse
import hashlib
import json
import re
from pathlib import Path


AXES = ("mathematical_validity", "formal_verification", "semantic_correspondence",
        "historical_originality", "independent_reproduction", "human_mathematical_review",
        "publication_authorization")
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
ROLES = {"mathematics": "assessor", "formal": "checker", "semantics": "assessor",
         "history": "historian", "reproduction": "checker", "human": "human_reviewer", "authorization": "owner"}


def require(value, message):
    if not value:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def fingerprint(claim):
    keys = ("id", "proposition", "model_proposition", "revision")
    require(all(isinstance(claim.get(k), str) and claim[k].strip() for k in ("id","proposition","revision")), "Incomplete claim identity")
    require(claim.get("model_proposition") is None or isinstance(claim.get("model_proposition"),str), "Invalid model description")
    payload = {k: claim.get(k) for k in keys}
    return sha(json.dumps(payload, ensure_ascii=False, separators=(",", ":"), sort_keys=True).encode())


def choice(value, allowed, field):
    require(value in allowed, f"Invalid {field}: {value!r}")
    return value


def scoped_file(directory, relative):
    require(isinstance(relative, str) and bool(relative), "Missing evidence path")
    p = Path(relative)
    require(not p.is_absolute() and ".." not in p.parts, f"Invalid relative path: {relative}")
    final = (directory / p).resolve()
    require(final.is_relative_to(directory.resolve()) and final.is_file(), f"Missing evidence: {relative}")
    return final


def evidence_paths(root, ledger):
    paths = {}
    for name, row in ledger["objects"].items():
        p = scoped_file(root, row["path"])
        require(sha(p.read_bytes()) == row["sha256"], f"Evidence object digest mismatch: {name}")
        paths[name] = p
    return paths


def qualify(claim, ledger, files):
    require(set(claim) <= {"id","proposition","model_proposition","revision","destination","receipts","asserted"}, "Unsupported top-level claim field; assertions must match derived gates")
    fp = fingerprint(claim)
    actors = ledger["actors"]
    rec = {}
    cited = claim["receipts"]
    require(len(cited) == len(set(cited)), "Duplicate evidence reference")
    for rid in cited:
        require(rid in ledger["receipts"], f"Unknown receipt {rid}")
        event = ledger["receipts"][rid]
        kind = choice(event["kind"], ROLES, "evidence type")
        require(event["claim_fingerprint"] == fp, f"Claim/version/statement mismatch: {rid}")
        who = event["actor"]
        require(who in actors and ROLES[kind] in actors[who]["roles"], f"Untrusted issuer or role: {rid}")
        refs = event["objects"]
        require(refs and all(x in files for x in refs), f"Missing evidence object: {rid}")
        require(kind not in rec, f"Conflicting {kind} receipts must be reconciled explicitly")
        rec[kind] = (rid, event)

    m = rec.get("mathematics", (None, {}))[1]
    truth = choice(m.get("finding", "UNASSESSED"), {"SUPPORTED", "REFUTED", "OPEN", "UNASSESSED"}, "mathematics")
    if m:
        require(m.get("scope")=="SOURCE" and bool(m.get("basis")), "Mathematical assessment must address the source claim")
    s = rec.get("semantics", (None, {}))[1]
    semantics = choice(s.get("relation", "UNCHECKED"), {"EXACT", "CONDITIONAL", "MISMATCH", "UNCHECKED"}, "semantics")
    if s:
        require(bool(s.get("bridge")) and bool(s.get("scope")), "Semantic assessment must state the bridge and domain")
    h = rec.get("history", (None, {}))[1]
    history = choice(h.get("finding", "UNASSESSED"), {"PRIOR_RESULT", "TARGETED_SEARCH_NO_MATCH", "UNDETERMINED", "UNASSESSED"}, "historical evidence")
    if h:
        require(h.get("source") and h.get("extent"), "Historical assessment missing source or search scope")

    fid, proof = rec.get("formal", (None, {}))
    formal = "NOT_VERIFIED"
    scope = polarity = None
    if proof:
        scope = choice(proof["scope"], {"SOURCE", "MODEL"}, "formal scope")
        require(scope=="SOURCE" or bool(claim.get("model_proposition")), "Model certificate has no defined model")
        polarity = choice(proof["polarity"], {"PROOF", "REFUTATION"}, "formal polarity")
        source_file = proof["lean_source"]
        transcript = proof["transcript"]
        require(source_file in proof["objects"] and transcript in proof["objects"], "Missing proof or transcript binding")
        source_bytes = files[source_file].read_bytes()
        name, module = proof["declaration"], proof["module"]
        require(re.fullmatch(r'[\w.\']+', name) and module == files[source_file].stem,
                "Invalid named declaration or module")
        short = name.rsplit('.', 1)[-1]
        require(re.search(r"(?m)^\s*(?:(?:private|protected)\s+)?(?:theorem|lemma)\s+(?:[\w.]+\.)?"+re.escape(short)+r"(?=\s|:)", source_bytes.decode()),
                "No such source theorem")
        lines = files[transcript].read_text().splitlines()
        match = [re.fullmatch(r'(\w+) \| (\S+) \| #\[(.*?)\]', x) for x in lines]
        ax = [set(a.strip() for a in v[3].split(',') if a.strip()) for v in match if v and (v[1],v[2]) == (module,name)]
        require(len(ax)==1 and ax[0] <= ALLOWED_AXIOMS, "Absent or forbidden transitive axioms")
        require(any(line.split() == [sha(source_bytes),module+'.lean'] for line in lines), "Replay did not bind these source bytes")
        require(f"replaying {module}" in lines and bool(lines) and re.search(r'\bPASS\b.*independently replayed\s*$',lines[-1]), "Missing complete separate kernel replay")
        formal = f"{scope}_{polarity}_VERIFIED"
        if scope == "SOURCE":
            require(not (polarity=="PROOF" and truth=="REFUTED" or polarity=="REFUTATION" and truth=="SUPPORTED"),
                    "Source-level formal evidence contradicts the truth judgment")

    rid, rep = rec.get("reproduction", (None, {}))
    reproduced = "NOT_ESTABLISHED"
    if rep:
        require(proof and rep["formal_receipt"] == fid and rep["scope"]==scope, "Reproduction points at a different formal result")
        independent_actor, first_actor = actors[rep["actor"]].get("principal"), actors[proof["actor"]].get("principal")
        require(independent_actor and first_actor and independent_actor != first_actor and rep["run_id"] != proof["run_id"], "Need a separately identified verifier and run")
        require(rep["declaration"]==proof["declaration"] and rep["source_sha256"]==sha(files[proof["lean_source"]].read_bytes()),
                "Reproduction targets different source or declaration")
        require(rep['replay_evidence'] in rep['objects'], "Missing reproduction transcript")
        log = files[rep['replay_evidence']].read_text().splitlines()
        final = log[:-1] if log and log[-1].startswith("End-to-end proof verification wall seconds ") else log
        passed = final and (re.search(r'\bPASS\b.*(?:independently replayed|modules)\s*$', final[-1]) or
                            re.fullmatch(r"All [1-9]\d* modules passed independent leanchecker replay\.", final[-1]))
        require(passed and f"replaying {proof['module']}" in log, "Reproduction incomplete")
        require(rep['source_manifest'] in rep['objects'] and
                json.loads(files[rep['source_manifest']].read_text()).get(proof['module']+'.lean') == rep['source_sha256'],
                "Reproduction manifest does not bind the source bytes")
        reproduced = f"{scope}_{polarity}_REPRODUCED"

    human = rec.get("human", (None, {}))[1]
    human_status = "PENDING"
    if human:
        a = actors[human["actor"]]
        require(a.get("kind")=="human" and a.get("display_name") and a.get("identity_evidence") and human.get("record_url"), "Human review requires a named human and independently bound record")
        choice(human["scope"], {"SOURCE", "MODEL"}, "human review scope")
        decision = choice(human["decision"], {"APPROVED","REQUESTED_CHANGES","REJECTED"}, "human review conclusion")
        choice(human["polarity"], {"PROOF","REFUTATION"}, "review polarity")
        human_status = human['scope']+'_'+human['polarity']+'_'+decision

    auth = rec.get("authorization", (None, {}))[1]
    authorization = "NOT_GRANTED"
    if auth:
        require(auth["actor"] == ledger["owner"], "Only the designated owner may authorize publication")
        require(auth["destination"] == claim["destination"] and auth["revision"] == claim["revision"], "Authorization differs in venue or revision")
        choice(auth["scope"], {"SOURCE","MODEL"}, "authorization scope")
        authorization = choice(auth["level"], {"DRAFT_ONLY","PUBLIC_RELEASE"}, "authorization level")
        choice(auth["polarity"], {"PROOF","REFUTATION"}, "release polarity")

    supported_direction = truth == "SUPPORTED" and polarity == "PROOF" or truth == "REFUTED" and polarity == "REFUTATION"
    source_verified = bool(supported_direction and scope == "SOURCE" and semantics == "EXACT")
    eligible = bool(source_verified and reproduced == f"SOURCE_{polarity}_REPRODUCED"
                    and human_status == f"SOURCE_{polarity}_APPROVED" and authorization == "PUBLIC_RELEASE"
                    and auth["scope"] == "SOURCE" and auth["polarity"] == polarity and history != "UNASSESSED")
    result = dict(zip(AXES,(truth,formal,semantics,history,reproduced,human_status,authorization)))
    result.update(source_result_formally_verified=source_verified, qualified_public_release_eligible=eligible)
    # No evidence item here can establish actual external publication, platform acceptance, or global priority.
    requested=claim.get("asserted", {})
    require(set(requested) <= set(result), "Unrecognized assertion marker")
    for field, expected in requested.items():
        require(type(expected)==type(result[field]) and expected==result[field], f"Unsupported progression for {field}")
    return result


def evaluate(record_path, ledger_path, expected_hash):
    ledger_raw = ledger_path.read_bytes()
    require(re.fullmatch(r"[a-f0-9]{64}", expected_hash) and sha(ledger_raw)==expected_hash, "Untrusted evidence ledger digest")
    ledger = json.loads(ledger_raw)
    files = evidence_paths(ledger_path.parent,ledger)
    records = json.loads(record_path.read_text())
    require(ledger.get('schema_version')==1 and records.get('schema_version')==1, 'Unsupported schema')
    ids = [r['id'] for r in records['claims']]
    require(len(ids)==len(set(ids)), 'Duplicate claims')
    return {r['id']:qualify(r, ledger,files) for r in records['claims']}

if __name__ == '__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('claims',type=Path);p.add_argument('ledger',type=Path)
    p.add_argument('--trusted-sha256',required=True,help='Evidence ledger digest obtained from an independent trusted manifest.')
    a=p.parse_args()
    try: print(json.dumps(evaluate(a.claims,a.ledger,a.trusted_sha256),indent=2,sort_keys=True))
    except (ValueError,KeyError,TypeError,OSError) as e: p.exit(1, f'INVALID: {e}\n')
