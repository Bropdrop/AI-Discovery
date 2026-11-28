"""Screen primary OEIS generating-function equations for pointed residue laws.

Usage: discover.py --catalog PATH --seq-root PATH --output-dir PATH
The root contains A000/A000001.seq etc. Only catalog-listed records are read.
All source expressions go through a restricted syntax tree, never Python eval.
"""

import argparse
import ast
from collections import Counter
import hashlib
import json
from math import comb
from pathlib import Path
import re

FIELDS = re.compile(r"^%([NFOSTV]) (A\d{6}) (.*)$")
INVERSE = re.compile(r"^A\(x-x\*A\(([1-9]\d*)\*x\)/([1-9]\d*)\)=x$")
CALL = re.compile(r"A\(\s*([+-]?x(?:\s*\^\s*\d+)?|[+-]?\d+\s*\*\s*x)\s*\)")
LANG = re.compile(r"^[\s0-9xY()+*^/\-]+$")
MAX_DEGREE = 120
MAX_TERMS = 2400


class Unsupported(ValueError):
    pass


class Field:
    """Sparse polynomials in x and Y, reduced during every operation."""
    def __init__(self, p):
        self.p = p
        self.one = {(0, 0): 1}

    def add(self, a, b, sign=1):
        c = a.copy()
        for e, value in b.items():
            c[e] = (c.get(e, 0) + sign * value) % self.p
            if not c[e]:
                del c[e]
        return c

    def mul(self, a, b):
        if len(a) * len(b) > 5 * MAX_TERMS:
            raise Unsupported("term budget")
        c = {}
        for (i, j), u in a.items():
            for (h, k), v in b.items():
                if max(i+h, j+k) > MAX_DEGREE:
                    raise Unsupported("degree budget")
                e = i+h, j+k
                c[e] = (c.get(e, 0) + u*v) % self.p
        return {e:v for e,v in c.items() if v}

    def power(self, a, n):
        out = self.one
        while n:
            if n % 2:
                out = self.mul(out, a)
            n //= 2
            if n:
                a = self.mul(a, a)
        return out

    def expression(self, source, initial):
        def call(match):
            argument = match[1].replace(" ", "")
            if argument in ("x", "+x"):
                return "Y"
            if argument == "-x" and self.p == 2:
                return "Y"
            if argument.startswith("x^"):
                power = int(argument[2:])
                e = power
                while e > 1 and e % self.p == 0:
                    e //= self.p
                if e == 1 and power <= MAX_DEGREE:
                    return "(Y^%d)" % power
            if "*" in argument:
                multiplier = int(argument.split("*")[0]) % self.p
                if multiplier == 1:
                    return "Y"
                if multiplier == 0:
                    return str(initial)
            raise Unsupported("dilation")
        source = CALL.sub(call, source)
        if not source or len(source)>500 or not LANG.fullmatch(source):
            raise Unsupported("syntax")
        try:
            node = ast.parse(source.replace("^","**").strip(), mode="eval").body
        except (SyntaxError, ValueError):
            raise Unsupported("syntax") from None
        def walk(n):
            if isinstance(n, ast.Constant) and type(n.value) is int:
                return ({(0,0):n.value % self.p} if n.value % self.p else {}), self.one
            if isinstance(n, ast.Name) and n.id in ("x", "Y"):
                return ({(1,0) if n.id=="x" else (0,1):1}, self.one)
            if isinstance(n, ast.UnaryOp) and isinstance(n.op,(ast.USub,ast.UAdd)):
                a,b=walk(n.operand)
                return (self.add({},a,-1) if isinstance(n.op,ast.USub) else a),b
            if not isinstance(n,ast.BinOp):
                raise Unsupported("syntax")
            a,b=walk(n.left)
            if isinstance(n.op,ast.Pow):
                if not isinstance(n.right,ast.Constant) or type(n.right.value) is not int or not 0<=n.right.value<=MAX_DEGREE:
                    raise Unsupported("exponent")
                return self.power(a,n.right.value), self.power(b,n.right.value)
            c,d=walk(n.right)
            if isinstance(n.op,(ast.Add,ast.Sub)):
                return self.add(self.mul(a,d),self.mul(b,c),1 if isinstance(n.op,ast.Add) else -1), self.mul(b,d)
            if isinstance(n.op, ast.Mult):
                return self.mul(a,c),self.mul(b,d)
            if isinstance(n.op, ast.Div):
                if sum(v*initial**j for (i,j),v in c.items() if i==0)%self.p == 0:
                    raise Unsupported("nonunit denominator")
                return self.mul(a,d), self.mul(b,c)
            raise Unsupported("operator")
        return walk(node)

    def implicit(self, equation, initial):
        left, right = equation.split("=")
        a,b = self.expression(left, initial)
        c,d = self.expression(right, initial)
        return self.add(self.mul(a,d),self.mul(c,b),-1)

    def obstruction(self, polynomial, shift):
        """Clear denominators for P((Y−1)/Y^p, x^shift Y) over F_p."""
        shifted = {(i+shift*j,j):v for (i,j),v in polynomial.items()}
        degree = max((i for i,j in shifted),default=0)
        numerator = {}
        for (i,j), value in shifted.items():
            for k in range(i+1):
                index = self.p*(degree-i)+j+k
                numerator[index]=(numerator.get(index,0)+value*comb(i,k)*(-1)**(i-k))%self.p
        numerator = {e:v for e,v in numerator.items() if v}
        if not numerator:
            return None
        for r in range(max(numerator)+1):
            c=sum(v*comb(e,r) for e,v in numerator.items() if e>=r)%self.p
            if c:
                return r,c
        raise ArithmeticError("nonzero translated numerator has no coefficient")

def source_equations(line):
    """Only an explicit equation for A is harvested. Remove source attribution only."""
    line=line.split(" - _")[0].strip()
    if re.search(r"\b(?:e\.g\.f\.|l\.g\.f\.|conjectur\w*|empiric\w*|apparently|assuming|seems?)",line,re.I):
        return
    line=re.sub(r"^\(\d+\)\s*", "", line).rstrip(".").strip()
    line=re.sub(r"^(?:ordinary )?(?:g\.f\.|generating function)\s*:?\s*", "", line,flags=re.I)
    line=re.sub(r"^A\(x\)\s+(?:satisfies|is (?:the )?solution (?:to|of))\s*:?\s*", "",line,flags=re.I)
    line=re.sub(r"^satisfies\s*:?\s*", "",line,flags=re.I)
    if line.count("=")==1 and "A(" in line and len(line)<=500:
        yield line

def fields(raw):
    out = {}
    for line in raw.decode("utf-8").splitlines():
        m=FIELDS.match(line)
        if m: out.setdefault(m[1],[]).append(m[3])
    return out

def discover(catalog, seq_root, out, primes, declared_revision=None):
    data=json.loads(catalog.read_text())
    entries={r[0][-7:].upper():r for r in data["rows"] if re.fullmatch(r"oeis-a\d{6}",r[0])}
    corpus_hash=hashlib.sha256()
    counts=Counter()
    outcomes=Counter()
    records=[]
    source_ids=set()
    parsed_ids=set()
    for ident, row in sorted(entries.items()):
        path=seq_root/ident[:4]/(ident+".seq")
        if not path.exists():
            counts["unavailable_primary_record"]+=1
            continue
        counts["primary_records_read"]+=1
        raw=path.read_bytes()
        corpus_hash.update(ident.encode("ascii") + b" " + hashlib.sha256(raw).digest())
        d=fields(raw)
        offset=int(d["O"][0].split(",")[0])
        if offset<0:
            counts["negative_offset_excluded"]+=1
            continue
        if offset>0: first=0
        else:
            values=d.get("V") or d.get("S") or []
            m=re.match(r"-?\d+",values[0]) if values else None
            if not m:
                counts["missing_constant"]+=1
                continue
            first=int(m[0])
        seen=set()
        for tag in ("N","F"):
            for original in d.get(tag,[]):
                for equation in source_equations(original):
                    if equation in seen: continue
                    seen.add(equation)
                    counts["source_equations_harvested"]+=1
                    source_ids.add(ident)
                    base=dict(id=ident,field=tag,source=original,equation=equation,offset=offset)
                    inverse=INVERSE.fullmatch(re.sub(r"\s+","",equation))
                    if inverse and inverse[1]==inverse[2] and offset==1:
                        k=int(inverse[1])
                        records.append(dict(**base,rule="scaled_inversion",parameter=k,catalog_claim=row[4]))
                        counts["scaled_inverse_matches"]+=1
                        parsed_ids.add(ident)
                        continue
                    for p in primes:
                        ring=Field(p)
                        initial=first%p
                        try: poly=ring.implicit(equation,initial)
                        except Unsupported as e:
                            outcomes[(p,str(e))]+=1
                            continue
                        parsed_ids.add(ident)
                        if not poly:
                            outcomes[(p,"zero identity")]+=1
                            continue
                        shift=0 if initial==1 else (1 if initial==0 else None)
                        if shift is None:
                            outcomes[(p,"incompatible constant")]+=1
                            continue
                        witness=ring.obstruction(poly,shift)
                        if witness is not None:
                            outcomes[(p,"nonvanishing certificate")]+=1
                            continue
                        derivative=sum(j*a*initial**(j-1) for (i,j),a in poly.items() if i==0 and j>0)%p
                        rule="simple_root" if derivative else "branch_unresolved"
                        outcomes[(p,rule)]+=1
                        records.append(dict(**base,rule=rule,p=p,shift=shift,derivative=derivative,
                                            polynomial=[[i,j,c] for (i,j),c in sorted(poly.items())],
                                            catalog_claim=row[4]))
    out.mkdir(parents=True,exist_ok=True)
    (out/"matches.jsonl").write_text("".join(json.dumps(r,ensure_ascii=False,sort_keys=True)+"\n" for r in records))
    summary=dict(declared_oeis_revision=declared_revision,records_sha256=corpus_hash.hexdigest(),catalog_sha256=hashlib.sha256(catalog.read_bytes()).hexdigest(),
                 catalog_metadata_oeis=data["meta"]["counts"].get("OEIS conjectures (not formalized)"),
                 distinct_oeis_rows=len(entries),ids_with_equations=len(source_ids),
                 ids_with_parsed_equations_or_inverse=len(parsed_ids),primes=primes,
                 counts=dict(counts),algebra_outcomes={str(p):{why:v for (prime,why),v in sorted(outcomes.items()) if prime==p} for p in primes})
    (out/"summary.json").write_text(json.dumps(summary,indent=2,sort_keys=True)+"\n")
    return summary

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    for key in ("catalog","seq-root","output-dir"):
        ap.add_argument("--"+key,type=Path,required=True)
    ap.add_argument("--oeis-revision",help="Provenance label for the supplied records. Actual bytes are hashed independently.")
    args=ap.parse_args()
    print(json.dumps(discover(args.catalog,args.seq_root,args.output_dir,[2,3,5],args.oeis_revision),indent=2))
