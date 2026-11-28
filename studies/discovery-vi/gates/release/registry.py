"""Populate and verify seven-axis records from portable repository-relative evidence."""
import argparse
import copy
import json
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
GATES, STUDY, REPO = HERE.parent, HERE.parents[1], HERE.parents[3]
sys.dont_write_bytecode = True
sys.path.insert(0, str(GATES))
import validate as gates

# Each record names one precise declaration. Imports, implicit hypotheses and definitions
# have the meaning in that very source revision. Other declarations are in the full audit.
MAIN = (
    ("PurePrefix", "exact_iff_only_coefficients", "For every positive modulus, radix above one and polynomial driver, exact positive-repunit support is equivalent to checking both inclusions at all indices through the explicit driver-dependent bound dB+1.", "classification/no-holes.md", None),
    ("PrescribedSupportPrefix", "prescribed_support_iff", "The unique pointed polynomial solution has exact positive-repunit support precisely when the finite prime test witnesses infinitude and the explicit driver-dependent one-sided prefix has no leak.", "classification/no-holes.md", None),
    ("FiniteSourceCutoff", "source_cutoff", "A prime-power polynomial source with finite support has a computable upper bound for every nonzero coefficient index under the theorem's digit-machine assumptions.", None, None),
    ("ForeignSourcePrefix", "source_prefix", "An explicit finite coefficient window decides foreign-repunit containment for a polynomial source over a prime-power ring.", None, None),
    ("A186997PrimeCounterexamples", "three_counterexample", "For the specified A186997 source at h=4,r=1,L=2, the first omitted term is 18304, a 3-adic unit, while the true residual is 164736 and has 3-adic valuation two.", "valuations/dyadic-truncations.md", None),
    ("A186997PrimeCounterexamples", "five_counterexample", "For the specified A186997 source at h=4,r=0,L=2, the first omitted term is 2640 and has 5-adic valuation one, while the true residual is 24816, a 5-adic unit.", "valuations/dyadic-truncations.md", None),
    ("A186997PrimeCounterexamples", "cutoff_one_counterexample", "At h=3,r=1,L=1 the A186997 first omitted term is 384 and its true residual is 3840, giving distinct 2-adic valuations 7 and 8.", "valuations/dyadic-truncations.md", None),
    ("ForeignPrefixTest", "contained_iff_short_test", "For a canonical finite-state language in prime base p and radix d not a power of p, checking accepted words of length below three times the number of states decides repunit containment.", "history/all-degree-priority.md", "foreign"),
    ("RepunitNumeralDFA", "accepts_iff", "The explicit little-endian numeral automaton in base p accepts precisely words with positive base-p^(r+1) repunit value, including alternative high-zero padding.", None, None),
    ("CompositeRepunitNoHoles", "full_support_and_residues", "Unbounded support confined to positive radix-d repunits over any positive modulus has no holes and has the stated amplitudes at a surviving prime.", "classification/no-holes.md", "composite"),
    ("PrimeSupportWitness", "exists_prime_witness", "An unbounded modular source has a prime-field normalized source with unbounded support contained in the original support and the stated coefficient relation.", None, None),
    ("CanonicalMixedDecision", "distinguishingWord_none_iff", "Given correct component tests, bounds for the other components, and correct canonical automata, bounded comparison decides the specified target over the represented domain.", None, None),
    ("SourceRepunitClassification", "unbounded_thin_iff", "Unbounded support contained in positive base-d repunits forces the radix and the binomial driver over a prime field.", "classification/prime-repunit-rigidity.md", "search"),
    ("SourceRepunitClassification", "no_holes_and_values", "In that unbounded case the positive repunits all occur and their coefficients are prescribed.", "classification/prime-repunit-rigidity.md", None),
    ("FiniteDriverAllSlopes", "finite_iff_all_slopes", "Every modular driver has an explicit prime-divisibility criterion for finite support, including nonunit constant terms.", "classification/finite-drivers.md", None),
    ("FiniteDriverDecision", "finiteSupportB_iff", "The Boolean list-input finite-support test agrees with polynomiality of the actual solution.", "classification/finite-drivers.md", None),
    ("DriverValueCertificate", "solution_eq_iff_canonical", "Whole solution-series equality is equivalent to equality of the reduced modular drivers.", "history/all-degree-priority.md", "canonical"),
    ("DriverValueCertificate", "unique_reduced_representative", "The canonical bounded driver representing a solution is unique at every positive modulus.", "history/all-degree-priority.md", None),
    ("DriverValueRigidity", "sameSolutionTest_correct", "The finite driver comparison decides whole solution equality over its stated ring.", None, None),
    ("SourceCoefficientMachine", "source_dfa", "For the source equation modulo a prime power there is a finite automaton recognizing nonzero coefficients with an explicit state bound.", "history/all-degree-priority.md", "automatic"),
    ("FiniteCartierMachine", "finite_rational_diagonal_nat", "A bounded numerator state computes each bivariate rational diagonal coefficient modulo a prime power.", "history/all-degree-priority.md", "automatic"),
    ("ForeignBaseBound", "foreign_length_bound", "A finite digit machine with the stated canonical-word and repunit restrictions has a finite foreign-base word-length bound.", "history/all-degree-priority.md", "foreign"),
    ("BoundedDFAComparison", "counterexample_none_iff", "Complete bounded-word search returns no distinguishing word if and only if the two finite automata accept the same language.", "history/all-degree-priority.md", "dfa"),
    ("MixedRepunitSupport", "solution_support", "One explicit driver modulo six has the union of positive binary and ternary repunits as its support.", "history/all-degree-priority.md", None),
    ("MixedCRT", "target_iff", "Target support over the full modulus is equivalent to the stated condition on the selected prime-power component and bounded exceptions from the other components.", None, None),
    ("A186997DyadicResolution", "source_dyadic_digits", "The indicated nonzero A186997 dyadic truncation error has the exact binary digit-sum order at all admissible cutoffs.", "valuations/dyadic-truncations.md", "dyadic"),
    ("ReflectedOptimalModulus", "modulus_iff", "The reflected coefficient pattern holds in ZMod m exactly when m divides the square of the parameter.", "review/signed-catalan-review.md", "reflected"),
    ("ReflectedPrimaryLifts", "a368635_mod100", "The unique integer series with Hanna's A368635 reflected equation satisfies the stated full coefficient residue pattern modulo 100.", "review/signed-catalan-review.md", None),
    ("RepunitPrefixLimits", "no_uniform_prefix", "No coefficient-prefix length independent of driver degree decides binary-repunit support containment over the field of two elements.", "history/all-degree-priority.md", None),
)
HISTORY = {
    "composite": ("TARGETED_SEARCH_NO_MATCH", "https://arxiv.org/abs/2304.09223", "The dated search found prior unweighted forward cases, the incompatible-base obstruction and classical group/field methods. No independent publication was found for this combined arbitrary-driver, arbitrary-modulus containment and amplitude theorem. Priority remains open."),

    "dyadic": ("TARGETED_SEARCH_NO_MATCH", "https://oeis.org/history/view?seq=A186997&v=51", "The dated arithmetic history documents known truth-table, explicit coefficient, parity, and individual-valuation results. The specified search did not locate the all-dyadic residual formula. Global priority is undetermined."),
    "reflected": ("TARGETED_SEARCH_NO_MATCH", "https://oeis.org/A368635", "The dated arithmetic history documents the four prior parity problems, earlier series-reversion methods and related formulas. The specified search did not locate the general simultaneous optimal-modulus criterion; global priority is undetermined."),
    "search": ("TARGETED_SEARCH_NO_MATCH", "https://arxiv.org/abs/2304.09223", "The archived bounded history search found important finite-automata and additive-polynomial precedents but no prior exact unrestricted-degree binomial converse. This does not establish priority."),
    "canonical": ("TARGETED_SEARCH_NO_MATCH", "https://arxiv.org/abs/0902.0069", "Classical inversion and annihilator arguments apply. No exact combined coordinate criterion was located in the scope recorded in the history note."),
    "automatic": ("UNDETERMINED", "https://arxiv.org/abs/2408.00750", "Prime-power coefficient automaticity has published antecedents. This record makes no independent priority determination for this precise state encoding or quantitative bound."),
    "foreign": ("UNDETERMINED", "https://arxiv.org/abs/2304.09223", "Qualitative foreign-base finiteness follows from the published sparse-intersection theorem. Priority of the specific formal quantitative bound was not established."),
    "dfa": ("PRIOR_RESULT", "https://arxiv.org/abs/1809.00679", "Bounded distinguishing words and finite automata equivalence are established methods. This entry verifies an implementation."),
}


def read(path):
    return json.loads(path.read_text())


def save(path, value):
    path.write_text(json.dumps(value, sort_keys=True, ensure_ascii=False, indent=2) + "\n")


def eval_registry(records, ledger):
    gates.require(ledger["schema_version"] == records["schema_version"] == 1, "Unsupported schema")
    files = gates.evidence_paths(REPO, ledger)
    ids = [c["id"] for c in records["claims"]]
    gates.require(len(ids) == len(set(ids)), "Duplicate claim IDs")
    return {c["id"]: gates.qualify(c, ledger, files) for c in records["claims"]}


def statement(path, name):
    text = path.read_text()
    start = re.search(rf"(?m)^theorem {name}(?=\s|:)", text)
    gates.require(start, f"Theorem missing: {path.name} {name}")
    ns = re.findall(r"(?m)^namespace ([\w.]+)$", text[:start.start()])
    gates.require(len(ns)==1, f"Namespace must be inspected manually: {path.name}")
    # A source signature ends at its proof introducer, not at a let binding.
    frag = text[start.start():]
    end = re.search(r"\s+:=(?: by\b|\s*\n)", frag)
    gates.require(end, f"No proof delimiter: {name}")
    return ns[0] + "." + name, frag[:end.start()].strip()


def dossier_replays():
    """Translate explicit successful native replay footers, preserving raw artifacts."""
    modes = {
        "finiteness/full-kernel.txt":"count", "valuations/full-kernel.txt":"count",
        "valuation-witnesses/full-kernel.txt":"count", "prefix/combined-replay.txt":"prefix",
        "operator/verification.txt":"reflected",
        "no-holes/full-kernel.txt":"count", "limits/limitations-replay.txt":"both",
        "mixed/replay.txt":"five", "descent/finite-source-replay.txt":"one",
        "descent/foreign-source-replay.txt":"one", "descent/foreign-prefix-replay.txt":"one",
        "descent/automatic-radix-replay.txt":"one",
    }
    records = {}
    for rel, style in modes.items():
        group, filename = rel.split("/")
        path = STUDY/"blind/operator/research"/filename if group=="operator" else STUDY/"dossiers"/group/"verification"/filename
        lines = path.read_text().splitlines()
        stem = group+"-"+path.stem
        checked = [line.removeprefix("replaying ") for line in lines if re.fullmatch(r"replaying \w+",line)]
        gates.require(len(checked)==len(set(checked)) and checked,"Invalid replay inventory")
        if style=="count":
            done = re.fullmatch(r".* \| PASS \| all (\d+)(?: local)? modules independently kernel-replayed",lines[-1])
            gates.require(done and int(done[1])==len(checked),"Inconsistent positive footer")
        elif style=="reflected":
            gates.require(len(lines)>=2 and re.fullmatch(r"End-to-end verification wall seconds [0-9]+\.[0-9]+\.",lines[-1]),"Expected operator duration footer")
            done=re.fullmatch(r".* \| PASS \| (\d+) modules independently replayed",lines[-2])
            gates.require(done and int(done[1])==len(checked),"Operator replay count mismatch")
        else:
            footers = {"prefix":(3,"PASS. Recompiled three modules, audited all theorems and replayed all kernels."),"one":(1,"Kernel replay passed."),"both":(2,"Both kernel replays passed."),"five":(5,"PASS. Rebuilt, axiom-audited and kernel-replayed all five modules.")}
            gates.require((len(checked),lines[-1])==footers[style],"Incomplete original dossier kernel replay")
        hashes={}
        for line in lines:
            match=re.fullmatch(r"([0-9a-f]{64})\s+(?:lean/)?(\w+)\.lean",line)
            if match:
                name=match[2]+".lean"
                gates.require(name not in hashes or hashes[name]==match[1],"Conflicting source digests")
                hashes[name]=match[1]
        gates.require(set(hashes)>={m+".lean" for m in checked},"Dossier omitted source digest")
        for module in checked:
            records.setdefault(module,(path,stem,group,checked,hashes))
    return records


def integrator_summary(path):
    lines=path.read_text().splitlines()
    pin=read(HERE/"governance-scope.json")["research_source_revision"]
    gates.require(re.fullmatch(r"Finished UTC \S+ clean detached checkout "+pin,lines[-1]),"Missing final detached-checkout identity")
    mods=[line for line in lines if re.fullmatch(r"replaying \w+",line)]
    gates.require(len(set(mods))==len(mods) and lines[-2]==f"PASS | {len(mods)} modules independently replayed","Incomplete integrator transcript")
    return ["Normalized by removing the native identity footer; full original: "+str(path.relative_to(REPO)),
            "Original SHA-256 "+gates.sha(path.read_bytes()),*mods,lines[-2]]


def build(use_full):
    # Retain the previous controls' genuine receipts exactly; relocate their object paths.
    ledger = copy.deepcopy(read(GATES / "evidence-ledger.json"))
    records = copy.deepcopy(read(GATES / "example-claims.json"))
    for row in ledger["objects"].values():
        row["path"] = str((GATES / row["path"]).relative_to(REPO))
    ledger["actors"]["vi-replay"] = {"kind":"agent","principal":"discovery-vi-clean-build-verifier","roles":["checker"]}
    def obj(path):
        key = path.relative_to(REPO).as_posix()
        ledger["objects"][key] = {"path":key, "sha256":gates.sha(path.read_bytes())}
        return key
    def receipt(claim, kind, actor, objects, **fields):
        key = claim["id"] + ":" + kind
        claim["receipts"].append(key)
        ledger["receipts"][key] = dict(kind=kind, actor=actor, objects=objects, claim_fingerprint=gates.fingerprint(claim), **fields)
    # These separately produced, earlier build logs identify their own sources.
    # Translate the original path-based manifest into the gate schema and retain both.
    replay_groups = {"DriverValueCertificate":"values", "DriverValueRigidity":"values",
                     "FiniteCartierMachine":"cartier"}
    full = STUDY / "verification/full-replay.txt"
    if use_full:
        gates.require(full.is_file() and re.fullmatch(r"PASS \| [1-9]\d* modules independently replayed", full.read_text().splitlines()[-1]), "Full independent replay has not passed")
        transcript = obj(full)
        native_replays = dossier_replays()
    for module, name, title, note, hist in MAIN:
        path = STUDY / "lean" / (module + ".lean")
        decl, sig = statement(path, name)
        source = obj(path)
        keys = [source]
        if note:
            keys.append(obj(STUDY / note))
        claim = dict(id="vi." + module + "." + name,
                     proposition=title + "\nExact statement, with the source's section hypotheses and definitions:\n" + sig,
                     model_proposition=None, revision="source-sha256-" + ledger["objects"][source]["sha256"],
                     destination="discovery-vi-qualified-release", receipts=[])
        records["claims"].append(claim)
        receipt(claim,"mathematics","curator",keys,finding="SUPPORTED",scope="SOURCE",
                basis="Explicit mathematical proof in " + decl + ". The positive assessment concerns the exact quantified statement.")
        receipt(claim,"semantics","curator",keys,relation="EXACT",
                bridge="The record includes the exact declaration signature and pins its source and definitions. " + decl,
                scope="The specified object is the source equation or formal predicate written in the signature. No broader assertion about historical OEIS sequence identification or computational practicality is implicit.")
        if hist:
            finding, url, extent = HISTORY[hist]
            history_path = {"dyadic":"history/arithmetic-priority.md","reflected":"history/arithmetic-priority.md",
                            "composite":"history/repunit-containment-priority.md"}.get(hist,"history/all-degree-priority.md")
            receipt(claim, "history","curator",[obj(STUDY/history_path)],finding=finding,source=url,extent=extent)
        if use_full:
            receipt(claim, "formal","vi-replay",[source,transcript],scope="SOURCE",polarity="PROOF",declaration=decl,module=module,
                    lean_source=source, transcript=transcript,run_id="vi-full-"+ledger["objects"][transcript]["sha256"][:16])
            if module in replay_groups:
                group = replay_groups[module]
                archive = STUDY / "dossiers" / group / "verification"
                original = archive / "inputs.json"
                source_key = "lean/" + path.name
                source_hash = read(original)[source_key]
                gates.require(source_hash == ledger["objects"][source]["sha256"], "Author-side replay source mismatch")
                normalized = HERE / (group+"-replay-sources.json")
                save(normalized,{k.split("/")[-1]:h for k,h in read(original).items() if k.startswith("lean/") and k.endswith(".lean")})
                raw, manifest, log = obj(original),obj(normalized),obj(archive/"clean-replay.txt")
                verifier = group+"-dossier-checker"
                ledger["actors"][verifier] = {"kind":"agent","principal":"discovery-vi-"+group+"-dossier","roles":["checker"]}
                receipt(claim,"reproduction",verifier,[raw,manifest,log],scope="SOURCE",declaration=decl,
                        formal_receipt=claim["id"]+":formal",source_sha256=source_hash,
                        run_id="dossier-"+group+"-"+ledger["objects"][log]["sha256"][:16],
                        replay_evidence=log,source_manifest=manifest)
            elif module in native_replays:
                original,stem,group,modules,hashes=native_replays[module]
                gates.require(hashes[path.name]==ledger["objects"][source]["sha256"], "Dossier checked different source")
                receipt_dir=HERE/"normalized-dossiers"
                receipt_dir.mkdir(exist_ok=True)
                manifest=receipt_dir/(stem+"-sources.json")
                log=receipt_dir/(stem+"-replay.txt")
                save(manifest,hashes)
                lines=["Normalized evidence, derived by registry.py from "+str(original.relative_to(REPO)),
                       "Original SHA-256 "+gates.sha(original.read_bytes())]
                lines += ["replaying "+m for m in modules]
                lines.append("PASS | "+str(len(modules))+" modules independently replayed")
                log.write_text("\n".join(lines)+"\n")
                r0,r1,r2=obj(original),obj(manifest),obj(log)
                verifier=group+"-dossier-checker"
                ledger["actors"][verifier]={"kind":"agent","principal":"discovery-vi-"+group+"-dossier","roles":["checker"]}
                receipt(claim,"reproduction",verifier,[r0,r1,r2],scope="SOURCE",declaration=decl,
                        formal_receipt=claim["id"]+":formal",source_sha256=hashes[path.name],
                        run_id="dossier-"+stem+"-"+ledger["objects"][r0]["sha256"][:16],
                        replay_evidence=r2,source_manifest=r1)
            elif module=="RepunitNumeralDFA":
                evidence=STUDY/"verification"
                log=evidence/"named-claims-second-replay.txt"
                original=evidence/"named-claims-second-sources.json"
                gates.require(log.is_file() and original.is_file(),"Awaiting the release integrator's independently completed named-claim run")
                sha=ledger["objects"][source]["sha256"]
                data=read(original)
                def lookup(name):
                    return data[name+".lean"] if name+".lean" in data else data[name]
                gates.require(lookup(module)==sha and f"{sha} {module}.lean" in log.read_text().splitlines(),
                              "Integrator replay differs from the frozen source")
                normalized=HERE/"named-claims-integrator-sources.json"
                save(normalized,{module+".lean":lookup(module)})
                summary=HERE/"named-claims-integrator-replay.txt"
                summary.write_text("\n".join(integrator_summary(log))+"\n")
                raw,manifest,native,audit=obj(original),obj(normalized),obj(log),obj(summary)
                actor="named-claims-integrator"
                ledger["actors"][actor]={"kind":"agent","principal":"discovery-vi-release-integrator","roles":["checker"]}
                receipt(claim,"reproduction",actor,[raw,manifest,native,audit],scope="SOURCE",declaration=decl,
                        formal_receipt=claim["id"]+":formal",source_sha256=sha,run_id="integrator-"+ledger["objects"][audit]["sha256"][:16],
                        replay_evidence=audit,source_manifest=manifest)
    # These standalone assertions currently have written arguments. Proofs of
    # ingredients in Lean do not qualify the corresponding universal conclusion.
    written = [
        ("term-ratio", "valuations/dyadic-truncations.md", "For neighboring A186997 Catalan correction terms with k=h-i≥2 and j=2i+r, T_(i+1)/T_i = 4(k−1)(k+j)(2k+2j+1)/((2k−3)(j+1)(j+2)).", "The section All-prime term ratios and limits of the assertion derives the quotient by canceling factorials.", "SUPPORTED"),
        ("unbounded-deficit", "valuations/dyadic-truncations.md", "For q≥5, h=2^q+2, r=1 and L=2^q−2, the A186997 binary residual order is v₂(E_L)=v₂(T_L)+4−q. The first omitted term thus overestimates the precision by an unbounded number of binary digits.", "The even-cutoff section computes the four remaining valuations and identifies their unique minimum.", "SUPPORTED"),
        ("odd-prime-extension", "valuations/dyadic-truncations.md", "The first-omitted-term equality v_p(E_L)=v_p(T_L) at every allowed A186997 dyadic cutoff is valid for each odd prime p as well.", "The named source-level p=3 and p=5 witnesses give unequal valuations at L=2. Separate registry entries pin the Lean equalities for these concrete witnesses.", "REFUTED"),
        ("least-prime-power-support", "classification/observable-classes.md", "For a polynomial driver modulo a prime power, shortlex enumeration using equality of the two recognized support languages terminates and returns the least driver with the same complete nonzero-coefficient support.", "The prime-power algorithm enumerates only until the input appears and compares support with a finite product automaton; the included implementation and finite tests supplement the written argument.", "SUPPORTED"),
        ("least-prescribed-support", "classification/observable-classes.md", "For a positive repunit radix d and modulus m at least two, the prescribed-support decision and shortlex enumeration give the least driver with that exact repunit support whenever the input has it.", "The fixed-target algorithm applies its decision during a finite search ending no later than the input in shortlex order.", "SUPPORTED"),
    ]
    for key,note,text,basis,finding in written:
        path=STUDY/note
        article=obj(path)
        claim=dict(id="vi.written."+key,model_proposition=None,proposition=text,
                   revision="written-sha256-"+ledger["objects"][article]["sha256"],destination="discovery-vi-qualified-release",receipts=[])
        records["claims"].append(claim)
        receipt(claim,"mathematics","curator",[article],finding=finding,scope="SOURCE",basis=basis)
        receipt(claim,"semantics","curator",[article],relation="EXACT",bridge="This record states the written assertion or its proposed extension at the precise domain discussed by the linked article.",scope="The closed universal statement has no attached Lean theorem receipt. Any separate verified ingredients retain their own scope.")
    curator = STUDY / "blind/curator"
    gold_path = curator / "private/gold.json"
    targets_path = curator / "public/targets.json"
    targets = {row["id"]:row for row in read(targets_path)}
    for case in read(gold_path):
        if case["truth"] != "OPEN":
            continue
        cid = case["id"]
        target = targets[cid]
        seq = curator/"public/seq"/cid[:4]/(cid+".seq")
        gates.require(gates.sha(seq.read_bytes())==case["input_sha256"], "Holdout input changed")
        driver = f"(1+T)^{target['d']}" if target["kind"]=="fuss" else f"(1+T^{target['d']})"
        claim = dict(id="blind."+cid+".source-equality",model_proposition=None,
                     proposition=f"The coefficients of the series defined in the held-out source {cid} agree (after removing the constant term) at every positive degree with the unique T=x{driver} modulo {target['m']}.",
                     revision="vi-blind-source-"+case["input_sha256"],destination="discovery-vi-qualified-release",receipts=[])
        records["claims"].append(claim)
        keys=[obj(seq),obj(targets_path),obj(gold_path)]
        receipt(claim,"mathematics","curator",keys,finding="OPEN",scope="SOURCE",basis=case["mathematical_reason"]+" See "+case["external_sources"][0])
        receipt(claim,"semantics","curator",keys,relation="EXACT",bridge="The sealed primary definition adds a 0/1 indicator to the target coefficients. "+case["mathematical_reason"],scope="This semantic assessment relates the constructed source assertion to the open predicate. It provides no proof of that assertion; engine model certificates for conditional secondary formulas do not establish it.")
    prior = REPO / "registry/claims.json"
    original = next(r for r in read(prior)["claims"] if r["id"]=="prior.A402459.open")
    claim = dict(id=original["id"],proposition=original["claim"],model_proposition=None,
                 revision="unrestricted-ternary-squares-public-baseline",destination="discovery-vi-qualified-release",receipts=[])
    records["claims"].append(claim)
    keys = [obj(prior),obj(REPO / "studies/governed-discovery/research/previous-results.md")]
    receipt(claim,"mathematics","curator",keys,finding="OPEN",scope="SOURCE",basis=original["limits"])
    receipt(claim,"semantics","curator",keys,relation="EXACT",bridge="The text is the exact open question in the parent registry.",scope=original["scope"])
    result = eval_registry(records,ledger)
    save(HERE/"claims.json",records)
    save(HERE/"evidence-ledger.json",ledger)
    save(HERE/"evaluation.json",result)
    print("Generated",len(result),"claims. Trusted ledger SHA-256",gates.sha((HERE/"evidence-ledger.json").read_bytes()))


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    group=parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--build",action="store_true",help="Build source-bound records without adding full replay evidence")
    group.add_argument("--build-full",action="store_true",help="Attach separately checked successful full-replay evidence")
    group.add_argument("--check",metavar="TRUSTED_LEDGER_SHA256",help="Verify all receipts and the saved evaluation")
    args=parser.parse_args()
    if args.build or args.build_full:
        build(args.build_full)
        return
    ledger=HERE/"evidence-ledger.json"
    gates.require(re.fullmatch(r"[a-f0-9]{64}",args.check) and gates.sha(ledger.read_bytes())==args.check,"Untrusted ledger")
    data=read(ledger)
    archives=dossier_replays()
    integrator=HERE/"named-claims-integrator-replay.txt"
    if integrator.relative_to(REPO).as_posix() in data["objects"]:
        log=STUDY/"verification/named-claims-second-replay.txt"
        gates.require(integrator.read_text().splitlines()==integrator_summary(log),"Integrator summary mismatch")
        native=read(STUDY/"verification/named-claims-second-sources.json")
        gates.require(read(HERE/"named-claims-integrator-sources.json")=={"RepunitNumeralDFA.lean":native["RepunitNumeralDFA"]},
                      "Integrator lock differs from native source manifest")
    for row in data["receipts"].values():
        if row["kind"]!="reproduction" or "normalized-dossiers/" not in row["replay_evidence"]:
            continue
        module=data["receipts"][row["formal_receipt"]]["module"]
        raw,stem,group,mods,hashes=archives[module]
        gates.require(raw.relative_to(REPO).as_posix() in row["objects"], "Derived evidence missing its native source")
        mf=REPO/row["source_manifest"]
        audit=REPO/row["replay_evidence"]
        expected=["Normalized evidence, derived by registry.py from "+str(raw.relative_to(REPO)),
                  "Original SHA-256 "+gates.sha(raw.read_bytes()),*["replaying "+m for m in mods],
                  "PASS | "+str(len(mods))+" modules independently replayed"]
        gates.require(read(mf)==hashes and audit.read_text().splitlines()==expected,
                      "Normalized evidence differs from the native source")
    actual=eval_registry(read(HERE/"claims.json"),data)
    gates.require(actual==read(HERE/"evaluation.json"),"Saved evaluation mismatch")
    print("PASS",len(actual),"release claims across seven independent axes")

if __name__=="__main__":
    main()
