"""Screen pinned OEIS catalog rows, then inspect original name, offset and statement fields."""
import argparse
import hashlib
import json
from pathlib import Path
import re

ARITHMETIC = re.compile(r'adic (?:valuation|order)|valuation[_ (]|\bv_[{(]?[p235]|exponent of (?:the (?:highest|largest) power of )?[23]|highest exponent of [23]|binary digit sum',re.I)
DEFINITION = re.compile(r'coefficient|convolution|factorial|powers? of|product|real part|imaginary part|generating function|g\.f\.|gcd of|valuation of A\d{6}',re.I)
CANDIDATES={'A402341','A402435','A363410','A334958','A155200'}

def screen(catalog,seq_root):
    raw=catalog.read_bytes()
    d=json.loads(raw)
    found=[]
    for row in d['rows']:
        if not re.fullmatch('oeis-a[0-9]{6}',row[0]) or not ARITHMETIC.search(row[4]):
            continue
        ident=row[0][-7:].upper()
        text=(seq_root/ident[:4]/(ident+'.seq')).read_text()
        defs=[s.split(' ',2)[2] for s in text.splitlines() if s.startswith('%N ')]
        offset=next(s.split(' ',2)[2].split(',')[0] for s in text.splitlines() if s.startswith('%O '))
        if DEFINITION.search(' '.join(defs)) and re.search('conjectur|we conjecture|appears',text,re.I):
            found.append(dict(id=ident,definition=defs[0],offset=int(offset)))
    return dict(catalog_sha256=hashlib.sha256(raw).hexdigest(),oeis_revision='091a90f51479669655f4e46343867ea2abd5d4ff',
        catalog_distinct_ids=len({x[0] for x in d['rows'] if re.fullmatch('oeis-a[0-9]{6}',x[0])}),
        matched=sorted(found,key=lambda x:x['id']),reviewed_ids=sorted(CANDIDATES),outside_screen_controls=["A066357"])
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('catalog',type=Path);p.add_argument('seq_root',type=Path)
    a=p.parse_args();print(json.dumps(screen(a.catalog,a.seq_root),indent=2))
