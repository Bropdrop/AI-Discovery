"""Emit executable Lean certificates from the normalized ledger. Requires only Python."""
import argparse
import json
from pathlib import Path
from polymaps import discrepancy, target, tidy

SAMPLE = [
    ('A001764','fuss',3,8), ('A002293','shifted',4,2), ('A002294','fuss',5,5),
    ('A006318','fuss',2,8), ('A080243','fuss',2,4), ('A106228','shifted',3,2),
    ('A363560','fuss',7,3), ('A363560','shifted',7,3), ('A363560','shifted',7,9),
]

def literal(xs, modulus):
    return '('+str(xs)+f' : List (ZMod {modulus}))'

def declaration(sid, rows, kind, d, m, recorded):
    if len(rows)!=1: raise ValueError('generator requires an x-independent map')
    right=target(d,kind,m)
    first,_=discrepancy(rows,right,m)
    if (list(first) if first else None)!=recorded:
        raise ValueError('ledger witness failed recomputation')
    name=f'{sid}_{kind}_{d}_mod_{m}'
    n=max(len(rows[0]),len(right))
    a=literal(rows[0]+[0]*(n-len(rows[0])),m); b=literal(right+[0]*(n-len(right)),m)
    left=f'solution (ofList {a})'; right=f'solution (ofList {b})'
    if first is None:
        proof=f'''theorem {name} : {left} = {right} := by
  have h : {a} = {b} := by decide
  rw [h]
'''
    else:
        k,c=first;j=k-1
        proof=f'''theorem {name} :
    (∀ i ≤ {j}, PowerSeries.coeff i ({left}) = PowerSeries.coeff i ({right})) ∧
    PowerSeries.coeff {k} ({left}) - PowerSeries.coeff {k} ({right}) = {c} := by
  exact certify_difference {a} {b} {j} {c} (by decide) (by decide) (by decide)
'''
    return proof

def render(ledger,cases):
    out=['import A363560Source\n\nnamespace GovernedDiscovery.GeneratedPolynomialCertificates\n'
         'open GovernedDiscovery.PolynomialRigidity GovernedDiscovery.PolynomialMapCertificate\n']
    included=set()
    for item in ledger:
        for form in item['forms']:
            if len(form['rows'])!=1: continue
            for kind,d,m,first in form['models']:
                key=(item['id'],kind,d,m)
                if cases is not None and key not in cases: continue
                if key in included: raise ValueError('identifier has more than one normalized univariate map')
                included.add(key)
                out.append(declaration(item['id'],form['rows'],kind,d,m,first))
    if cases is not None and set(cases)!=included:
        raise ValueError(f'missing requested cases: {set(cases)-included}')
    if ('A363560','shifted',7,3) in included:
        out.append('''/-- A generated all-coefficient identity tied directly to the cubic defining equation. -/
theorem A363560_original_mod_three (A : PowerSeries ℤ) (h0 : A.constantCoeff = 1)
    (hA : A^3 = 1 + PowerSeries.X*(A+A^2+A^9)) :
    PowerSeries.map (Int.castRingHom (ZMod 3)) A - 1 =
      solution (ofList ([1,0,0,0,0,0,0,1] : List (ZMod 3))) :=
  (GovernedDiscovery.A363560.original_to_integral_list A h0 hA).trans A363560_shifted_7_mod_3
#print axioms A363560_original_mod_three
''')
    out.append('end GovernedDiscovery.GeneratedPolynomialCertificates\n')
    return '\n'.join(out)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('ledger',type=Path);p.add_argument('output',type=Path)
    p.add_argument('--all',action='store_true', help='emit every x-independent map comparison')
    p.add_argument('--case',action='append',help='select ID,kind,arity,modulus, repeatable')
    a=p.parse_args()
    if a.all and a.case:p.error('--case and --all are mutually exclusive')
    cases=SAMPLE
    if a.all: cases=None
    if a.case:
        cases=[]
        for case in a.case:
            seq,kind,d,m=case.split(',')
            cases.append((seq,kind,int(d),int(m)))
    a.output.write_text(render(json.loads(a.ledger.read_text()),cases))
