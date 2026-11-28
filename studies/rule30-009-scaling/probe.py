"""Pull back the one remaining time block after two terminal masks cancel."""
import itertools
import json

def probe(i, j, e):
    m,n,p = [4 + 2**(i-2) + 2**(b-2) for b in (j,j+e,j+2*e)]
    q=2*(n-m)
    h=4*p+2
    t=2*p+2+2*m
    u=(q & -q).bit_length()-1
    valid=((1<<(2*q+1))-1)^((1<<(u+1))-1)
    rows=[1]
    for _ in range(t+2*(p-m)+q):
        x=rows[-1]
        rows.append(x^((x<<1)|(x<<2)))
    def pull(taps,depth):
        w=0
        for s in range(max(taps),-1,-1):
            if s in taps: w^=1<<depth
            if s:
                v=(w>>(u+1))<<(u+1)
                w=v^((v&~(rows[s-1]<<2))>>1)^((v&~(rows[s-1+q]<<1))>>2)
        return w&valid
    def mask(a,b):
        H=4*b+2
        return pull(range(2*b+2+2*a,H,q),H)
    masks=[mask(m,n),mask(n,p),mask(m,p)]
    w=pull({t},h)
    assert w==masks[1]^masks[2]
    packet=rows[q]^1
    read=lambda x:(packet&x).bit_count()%2
    assert read(w)==((rows[t]^rows[t+q])>>h&1)
    # Independently propagate basis vectors at the three predicted coordinates.
    for a in (2*q-3,2*q-2,2*q):
        z=1<<a
        for s in range(t):
            z=(z ^ ((z<<1)&~(rows[s]<<2)) ^ ((z<<2)&~(rows[s+q]<<1)))
            z=(z>>(u+1))<<(u+1)
        assert (z>>h&1)==(w>>a&1)
    weights=[]
    for k in range(1,4):
        for c in itertools.combinations(masks,k):
            from functools import reduce
            from operator import xor
            weights.append(reduce(xor,c).bit_count())
    return dict(exponents=[i,j,e],q=q,west_offsets=[a for a in range(2*q+1) if w>>(2*q-a)&1],parity=read(w),combination_weights=weights)
if __name__=='__main__':
    print(json.dumps([probe(8,8,2),probe(8,9,2),probe(9,9,2),probe(8,10,2),probe(10,10,2)],indent=2))
