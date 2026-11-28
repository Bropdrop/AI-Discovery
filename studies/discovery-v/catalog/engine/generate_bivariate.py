"""Emit bivariate first-difference or equality proofs from exact integer row lists."""
import argparse
import json
from pathlib import Path
from polymaps import discrepancy, target

SAMPLE={('A119370','fuss',2,4),('A168505','fuss',2,2),('A186997','fuss',2,2),
        ('A368633','fuss',2,4),('A368634','shifted',2,4),('A369083','shifted',2,3)}

def render(item,case=None):
    header='''import BivariateMapCertificate
import Mathlib.Data.ZMod.Basic
namespace GovernedDiscovery.GeneratedBivariateCertificates
open GovernedDiscovery.BivariateRigidity GovernedDiscovery.BivariateMapCertificate
open GovernedDiscovery.PolynomialMapCertificate GovernedDiscovery.PolynomialRigidity
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
'''
    declarations=[]
    for form_index,form in enumerate(item['forms']):
        rows=form['rows'];D=len(rows)-1
        if D==0: continue
        for kind,d,m,first in form['models']:
            key=(item['id'],kind,d,m)
            if case is not None and key not in case:continue
            g=target(d,kind,m); witness,_=discrepancy(rows,g,m)
            if (list(witness) if witness else None)!=first:
                raise ValueError(f'corrupt first coefficient for {key}')
            name=f"{item['id']}_map{form_index}_{kind}_{d}_mod_{m}"
            r=f'({rows} : List (List (ZMod {m})))';p=f'({g} : List (ZMod {m}))'
            hyp=f'(U : PowerSeries (ZMod {m}))\n    (hU : U = PowerSeries.X*rowValue (rowAt {r}) {D} U)'
            if first is None:
                statement=f'U = solution (ofList {p})'
                body=f'certify_equal {r} {p} {D} U hU (by decide) (by decide)'
            else:
                n,c=first;j=n-1
                v=f'(solution (ofList {p}))'
                statement=(f'(∀ i ≤ {j}, PowerSeries.coeff i U = PowerSeries.coeff i {v}) ∧\n'
                           f'    PowerSeries.coeff {n} U - PowerSeries.coeff {n} {v} = {c}')
                body=(f'certify_first {r} {p} {D} U hU (by decide) {j} {c} '
                      '(by decide) (by decide)')
            declarations.append(f'theorem {name} {hyp} :\n    {statement} :=\n  {body}\n')
    if not declarations: return None
    return header+'\n'+'\n'.join(declarations)+'\nend GovernedDiscovery.GeneratedBivariateCertificates\n'

def generate(ledger,output,cases=None):
    output.mkdir(exist_ok=True,parents=True)
    n=0
    for item in ledger:
        text=render(item,cases)
        if text:
            (output/(item['id']+'Generated.lean')).write_text(text)
            n+=text.count('\ntheorem ')
    return n

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('ledger',type=Path);p.add_argument('output',type=Path)
    p.add_argument('--all',action='store_true')
    a=p.parse_args()
    n=generate(json.loads(a.ledger.read_text()),a.output,None if a.all else SAMPLE)
    print(f'Generated {n} bivariate theorem declarations.')
