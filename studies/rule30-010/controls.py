"""Independent controls on pairings, temporal gates and additive rules."""
from itertools import product
from collections import Counter

def step(row, rule):
    left, center, right = row, row << 1, row << 2
    if rule == 102:
        return center ^ right
    if rule == 150:
        return left ^ center ^ right
    return left ^ (center | right)

for rule, jumps in ((102,(1,2)), (150,(0,1,2))):
    row = 1
    for t in range(1,9):
        row = step(row, rule)
        if t in (2,4,8):
            assert row == sum(1 << (t*d) for d in jumps)
    # The right-depth representation puts the center at depth t.
    # The Laurent constant term of (x^-1+1+x)^t is 1 mod 2 by
    # reflection on all nonconstant centered paths. Rule 102's center
    # comes uniquely from making only one-depth steps.
    assert (row >> 8) & 1

q,u,a,T=4,1,3,6
rows=[1]
for _ in range(T+q): rows.append(step(rows[-1],30))
def enabled(t,x,d):
    if d==0: return True
    origin,depth=(t,x-1) if d==1 else (t+q,x+1)
    return not (rows[origin] >> depth & 1)
def options(t,x,s):
    return [(d,s-d) for d in range(3) if 0<=s-d<=2 and
            enabled(t,x,d) and enabled(t+1,x+d,s-d)]
def partner(word):
    x=a
    for t in range(0,T,2):
        tile=word[t:t+2]
        opts=options(t,x,sum(tile))
        i=opts.index(tile)
        j=i-1 if i%2 else i+1
        if j<len(opts):
            return word[:t]+opts[j]+word[t+2:]
        x+=sum(tile)
    return word
counts=Counter()
survivors=Counter()
for word in product(range(3),repeat=T):
    x=a
    for t,d in enumerate(word):
        if not enabled(t,x,d):break
        x+=d
    else:
        paired=partner(word)
        assert partner(paired)==word and sum(word)==sum(paired)
        counts[x]+=1
        if paired==word:survivors[x]+=1
assert all(counts[x]%2==survivors[x]%2 for x in counts)
delta=1<<a
for t in range(T):
    delta ^= ((delta<<1)&~(rows[t]<<2)) ^ ((delta<<2)&~(rows[t+q]<<1))
assert delta==sum((n%2)<<x for x,n in counts.items())
assert not enabled(1,3,1) and enabled(0,3,1)
print('Rule 102, Rule 150, gated swap, and path-parity controls passed.')
