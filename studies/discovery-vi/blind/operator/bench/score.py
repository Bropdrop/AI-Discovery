"""Compare the frozen preassigned predictions with the curator's committed ternary gold."""
from collections import Counter
import hashlib
import json
from pathlib import Path

ROOT=Path(__file__).resolve().parent.parent
GOLD='430fa11165d8d7ac0d1600d56cadc55405789164abcf8518636feb2deca53ccb'
PRED='d6aab879c7d4372728fb45a17f98103f333aaf32a8d83986246ddca4667b9bf4'

def load(p,digest):
    data=p.read_bytes()
    if hashlib.sha256(data).hexdigest()!=digest:raise ValueError(f'Unexpected hash: {p}')
    return json.loads(data)

def adjudicate(g,p,scope):
    answer=p['prediction']; source=p['source_scope']
    if answer in ('abstain','ambiguous'):return 'abstain'
    if scope=='flagged' and source=='qualified':return 'conditional'
    if scope=='name_only' and source!='name':return 'conditional'
    if g['truth']=='OPEN':return 'unsupported_on_open'
    if answer=='equal':return 'correct_equal' if g['truth']=='TRUE' else 'false_equal'
    if g['truth']=='TRUE':return 'false_different'
    return 'correct_different' if g['first_difference']==p['witness'] else 'wrong_witness'

def totals(cases,mode):
    matrix={t:Counter() for t in ['TRUE','FALSE','OPEN']}
    for row in cases:matrix[row['truth']][row[mode]]+=1
    return matrix

def main():
    pred=load(ROOT/'heldout/assigned-predictions.json',PRED)
    gold=load(ROOT/'evaluation/gold.json',GOLD)
    by_id={x['id']:x for x in gold}
    base=json.loads((ROOT/'heldout/inputs.json').read_text())
    if set(by_id)!={x['id'] for x in pred} or len(by_id)!=len(pred):
        raise ValueError('Cases differ between sealed files')
    cases=[]
    for p in pred:
        sid=p['id'];g=by_id[sid]
        if base[f'seq/{sid[:4]}/{sid}.seq']!=g['input_sha256']:raise ValueError(sid)
        row=dict(p,truth=g['truth'],expected_witness=g['first_difference'],group=g['source_group'])
        for scope in ('raw','flagged','name_only'):row[scope]=adjudicate(g,p,scope)
        cases.append(row)
    (ROOT/'evaluation/case-verdicts.json').write_text(json.dumps(cases,indent=2)+'\n')
    summary={s:totals(cases,s) for s in ('raw','flagged','name_only')}
    (ROOT/'evaluation/score.json').write_text(json.dumps(summary,indent=2)+'\n')
    print(json.dumps(summary,indent=2))

if __name__=='__main__':main()
