"""Reproduce the 23-case blind score from committed prediction bytes and sealed inputs."""
import argparse
import hashlib
import json
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent
GOLD = "430fa11165d8d7ac0d1600d56cadc55405789164abcf8518636feb2deca53ccb"
GRID = "65b34e12867bb174bd5b5ee97bc1d075a881910bc5d59e1707dc43a08202b2fc"
ASSIGNED = "d6aab879c7d4372728fb45a17f98103f333aaf32a8d83986246ddca4667b9bf4"
INPUTS = "e66891001de643ef5ae2181cce086141c04c29ce3eea8e4180eaafe8e9743e0b"

def checked(path, expected):
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != expected:
        raise ValueError(f"Digest mismatch for {path.name}")
    return raw

def score(assigned, directory):
    targets = {item["id"]: item for item in json.loads((ROOT/"public/targets.json").read_text())}
    gold = {item["id"]: item for item in json.loads(checked(ROOT/"private/gold.json", GOLD))}
    raw = json.loads(checked(assigned, ASSIGNED))
    if len(raw) != len(gold) or {row['id'] for row in raw} != set(gold):
        raise ValueError('Missing or duplicate assignment')
    for line in checked(ROOT/'public/INPUTS.sha256', INPUTS).decode().splitlines():
        h, path = line.split('  ',1)
        checked(ROOT/'public'/path,h)
    matrix = {mode: {k:Counter() for k in ['TRUE','FALSE','OPEN']} for mode in ('raw','source_qualified')}
    rows = []
    for pred in raw:
        case, target = gold[pred['id']], targets[pred['id']]
        if (pred['kind'],pred['arity'],pred['modulus'])!=(target['kind'],target['d'],target['m']):
            raise ValueError('Mismatched target')
        decision=pred['prediction']
        safe = 'abstain' if pred['source_scope']=='qualified' else decision
        truth=case['truth']; matrix['raw'][truth][decision]+=1; matrix['source_qualified'][truth][safe]+=1
        witness = (pred['witness']==case['first_difference']) if decision=='different' and truth=='FALSE' else None
        rows.append(dict(id=pred['id'],truth=truth,raw=decision,qualified=safe,source_scope=pred['source_scope'],
                         gold_group=case['source_group'],gold_witness=case['first_difference'],witness=pred['witness'],correct_witness=witness))
    def totals(mode):
        m=matrix[mode];correct=m['TRUE']['equal']+m['FALSE']['different'];determinate=sum(m[t].total() for t in ('TRUE','FALSE'))
        decided=determinate-m['TRUE']['abstain']-m['FALSE']['abstain']
        return dict(determinate_cases=determinate,determinate_decided=decided,correct_known=correct,
                    known_false_positives=m['FALSE']['equal'],known_false_negatives=m['TRUE']['different'],
                    determinate_abstentions=determinate-decided,unresolved_decisions=m['OPEN']['equal']+m['OPEN']['different'],
                    unresolved_abstentions=m['OPEN']['abstain'],all_abstentions=sum(x['abstain'] for x in m.values()))
    directory.mkdir(exist_ok=True)
    out=dict(n=len(raw),raw_and_source_qualified_counts=matrix,totals={m:totals(m) for m in matrix},
             exact_first_witnesses=sum(x['correct_witness'] is True for x in rows),
             wrong_first_witnesses=sum(x['correct_witness'] is False for x in rows),rows=rows)
    (directory/'scoring.json').write_text(json.dumps(out,indent=2,sort_keys=True)+'\n')
    return out

if __name__ == '__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('operator_dir',type=Path);p.add_argument('--output',type=Path,default=ROOT/'results');a=p.parse_args()
    checked(a.operator_dir/'predictions.json',GRID)
    result=score(a.operator_dir/'assigned-predictions.json',a.output)
    print(json.dumps(result['totals'],indent=2))
