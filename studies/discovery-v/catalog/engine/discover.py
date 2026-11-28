"""Scan pinned catalog entries and certify proposed polynomial-model identities."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
from polymaps import Unsupported, discrepancy, normalize, target

MODULI = (2, 3, 4, 5, 8, 9)
ARITIES = (2, 3, 4, 5, 7, 8)
KINDS = ("fuss", "shifted")

def split_equation(field):
    if re.search(r'\b(?:e|l)\.g\.f\.|exponential generating', field, re.I):
        raise Unsupported("nonordinary generating function")
    candidate = re.split(r'\s+-\s+_|\s+\[', field)[0].rstrip().rstrip('.').strip()
    conditional = bool(re.search(r'conjectur|empiric|apparently|seems|appears|assuming', field, re.I))
    candidate = re.sub(r'^(?:Conjecture(?:d)?\b\s*:?\s*)', '', candidate, flags=re.I)
    candidate = re.sub(r'^\(\d+[a-z]?\)\s*','',candidate)
    candidate = re.sub(r'^.*?\b(?:satisfying|satisfies|defined by)\s*:?\s*', '', candidate, count=1, flags=re.I)
    candidate = re.sub(r'^(?:Expansion of\s+)?(?:o\.)?g\.f\.(?:\s+is)?\s*:?\s*', '', candidate, flags=re.I)
    parts = re.split(r'(?<![<>=!])=(?!=)', candidate)
    if len(parts)<2:
        raise Unsupported("no isolated equality")
    eq = '='.join(parts[:2]).strip()
    if eq.count('=')!=1: raise Unsupported('additional relational operator')
    if 'A(x)' not in eq:
        raise Unsupported("no ordinary A(x) in selected equality")
    return eq, conditional

def source_terms(lines):
    fields={}
    for line in lines:
        if len(line)>11:
            fields.setdefault(line[1],[]).append(line[11:])
    if not fields.get('O') or int(fields['O'][0].split(',')[0])!=0:
        raise Unsupported("nonzero or missing offset")
    tags='VWX' if 'V' in fields else 'STU'
    items=','.join(x for tag in tags for x in fields.get(tag,[])).replace(',,',',').strip(',')
    try: terms=[int(x.strip()) for x in items.split(',')]
    except ValueError: raise Unsupported("missing usable term list") from None
    if len(terms)<4:
        raise Unsupported("fewer than four archived terms")
    return terms

def convolution(a,b,n):
    return [sum(a[i]*b[k-i] for i in range(max(0,k-len(b)+1), min(k+1,len(a)))) for k in range(n)]

def next_coefficient(rows, prefix, n):
    powers=[[1]+[0]*(n-1)]
    for _ in range(max(map(len,rows))-1):
        powers.append(convolution(powers[-1], prefix,n))
    return sum(c*powers[j][n-1-i] for i,row in enumerate(rows[:n]) for j,c in enumerate(row))

def matches_prefix(rows, terms):
    difference=[0,*terms[1:]]
    return all(next_coefficient(rows,difference[:n],n)==difference[n] for n in range(1,len(terms)))

def scan(catalog, seqroot):
    ids=sorted({r[0][-7:].upper() for r in json.loads(catalog.read_text())['rows']
                if re.fullmatch(r'oeis-a\d{6}',r[0])})
    rejected=Counter(); classes=Counter(); comparison=Counter()
    processed=0; tested=0; ledger=[]
    for sid in ids:
        path=seqroot/sid[:4]/(sid+'.seq')
        raw=path.read_bytes(); lines=raw.decode().splitlines()
        forms={}
        try: terms=source_terms(lines)
        except Unsupported as exc: record_error=str(exc); terms=None
        for line in lines:
            if not line.startswith(('%N ','%F ')) or 'A(x)' not in line or '=' not in line: continue
            tested+=1
            try:
                if terms is None: raise Unsupported(record_error)
                equation, conditional=split_equation(line[11:])
                rows, factor=normalize(equation,terms[0])
                if not matches_prefix(rows,terms[:min(9,len(terms))]):
                    raise Unsupported("normalized map fails archived term cross-check")
            except Unsupported as exc:
                rejected[str(exc)]+=1
                continue
            processed+=1
            key=tuple(map(tuple,rows))
            form=forms.setdefault(key,{'rows':rows,'evidence':[]})
            form['evidence'].append({'field':line[:2],'text':line[11:],'equation':equation,
                                     'canceled':factor,'qualified_wording':conditional})
        if not forms: continue
        for form in forms.values():
            rows=form['rows']; classes['univariate' if len(rows)==1 else 'bivariate']+=1
            form['models']=[]
            for kind in KINDS:
                for d in ARITIES:
                    for m in MODULI:
                        first,_=discrepancy(rows,target(d,kind,m),m)
                        form['models'].append([kind,d,m,list(first) if first else None])
                        comparison['refuted' if first else 'identical']+=1
        ledger.append({'id':sid,'sha256':hashlib.sha256(raw).hexdigest(),'initial':terms[0],
                       'archived_terms_checked':min(9,len(terms)), 'forms':list(forms.values())})
    return {'catalog_records':len(ids),'records_with_normalized_map':len(ledger),
            'records_without_normalized_map':len(ids)-len(ledger),'preselected_lines':tested,
            'accepted_lines':processed, 'rejected_lines':dict(sorted(rejected.items())),
            'normalized_maps':dict(classes),'comparison_counts':dict(comparison)},ledger

def save_json(path, data, compact=False):
    path.write_text(json.dumps(data, separators=(',', ':') if compact else None,
                               indent=None if compact else 2,ensure_ascii=False)+'\n')

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('catalog',type=Path); parser.add_argument('seqroot',type=Path)
    parser.add_argument('output',type=Path)
    a=parser.parse_args(); a.output.mkdir(parents=True,exist_ok=True)
    summary, ledger=scan(a.catalog,a.seqroot)
    save_json(a.output/'summary.json',summary)
    save_json(a.output/'ledger.json',ledger,True)
    print(json.dumps(summary,indent=2))
