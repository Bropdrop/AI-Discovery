"""Validate the legacy overlay and the new six-axis research registry against the release evidence."""
from collections import Counter
import hashlib
import json
from pathlib import Path
import re

ROOT=Path(__file__).resolve().parents[1]

def check(ok, message):
    if not ok:
        raise ValueError(message)

def load(rel):
    return json.loads((ROOT/rel).read_text())

def main():
    data = load('registry/discovery-iv.json')
    legacy = load(data['original_registry'])['claims']
    overlay = load(data['legacy_six_axis_overlay'])
    axes = set(overlay['axes'])
    legacy_by_id = {r['id']:r for r in legacy}
    check(data['legacy_counts']==dict(Counter(r['validity'] for r in legacy)),'Old status counts')
    check(set(legacy_by_id)=={r['id'] for r in overlay['claims']},'Old claim identities')
    for row in overlay['claims']:
        original=legacy_by_id[row['id']]
        check(row['original_claim']==original['claim'] and row['original_scope']==original['scope'],row['id'])
        check(set(row['six_axis_overlay'])==axes,row['id'])
    transcript=(ROOT/'studies/discovery-iv/qualification/combined-replay.txt').read_text()
    source_matches=re.findall(r'^([0-9a-f]{64}) (\w+)\.lean$',transcript,re.M)
    replayed=set(re.findall(r'^replaying (\w+)$',transcript,re.M))
    sources={p.stem:p for s in ['governed-discovery','discovery-iv']
             for p in (ROOT/'studies'/s/'lean').glob('*.lean')}
    check(replayed==set(sources) and len(sources)==len(source_matches)==68,'Coverage of replay')
    check(bool(re.search(r'\| PASS \| 68 modules independently replayed\s*$',transcript)),'Incomplete replay')
    for digest,module in source_matches:
        check(hashlib.sha256(sources[module].read_bytes()).hexdigest()==digest,module)
    audited=re.findall(r'^(\w+) \| (\S+) \| #\[(.*?)\]$',transcript,re.M)
    check(len(audited)==1705,'Audit count')
    for module, name, axioms in audited:
        check(set(filter(None,axioms.split(', '))) <= {'Classical.choice','propext','Quot.sound'},name)
    names={name for _,name,_ in audited}
    used=set(legacy_by_id)
    for r in data['entries']:
        check(r['id'] not in used,r['id'])
        used.add(r['id'])
        check(set(r['axes'])==axes and all(r['axes'].values()),r['id'])
        check((ROOT/r['evidence']).is_file(),r['evidence'])
        check(set(r['lean_declarations'])<=names,r['id'])
        check(bool(r['lean_declarations'])==(r['axes']['formal_verification']=='KERNEL_AND_LEANCHECKER'),r['id'])
    for alias in data['aliases']:
        check(alias['target'] in legacy_by_id and (ROOT/alias['evidence']).is_file(),alias['id'])
    print('PASS | 34 inherited records,',len(data['entries']),'new six-axis records, 68 modules, 1705 audited theorem declarations')

if __name__=='__main__':
    main()
