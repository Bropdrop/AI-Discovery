"""Summarize the integer ledger and check that all input outcomes are accounted for."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
from discover import save_json

def measure(ledger, summary):
    by_dim={k:Counter() for k in ('univariate','bivariate')}
    sources=Counter(); matching_ids=[]; first_degree=Counter()
    for record in ledger:
        matches=False
        for form in record['forms']:
            group=by_dim['univariate' if len(form['rows'])==1 else 'bivariate']
            sources['name_field' if any(e['field']=='%N' for e in form['evidence']) else 'formula_only']+=1
            group['maps']+=1
            for _,_,_,first in form['models']:
                if first is None:
                    group['identical']+=1; matches=True
                else:
                    group['refuted']+=1;first_degree[first[0]]+=1
        if matches: matching_ids.append(record['id'])
    if sum(d['identical'] for d in by_dim.values())!=summary['comparison_counts']['identical']:
        raise ValueError('invalid equality count')
    if sum(first_degree.values())!=summary['comparison_counts']['refuted']:
        raise ValueError('invalid first-difference count')
    if summary['accepted_lines']+sum(summary['rejected_lines'].values())!=summary['preselected_lines']:
        raise ValueError('invalid source-line count')
    return {'by_dimension':by_dim,'supported_equation_source':sources,'ids_with_equal_model':matching_ids,
            'refutations_by_first_degree':dict(sorted(first_degree.items()))}

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('results',type=Path)
    a=p.parse_args()
    data=measure(json.loads((a.results/'ledger.json').read_text()),json.loads((a.results/'summary.json').read_text()))
    save_json(a.results/'metrics.json',data)
