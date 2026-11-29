"""Width six, sites -1..6. Straight per-site updates and direct SCC checking.
No dependency on the project's rank table or packed strip simulator.
"""
from collections import deque
from math import gcd, lcm

def updates(row):
    for left in (0,1):
        for right in (0,1):
            padded=(left,)+tuple((row>>j)&1 for j in range(8))+(right,)
            yield sum((padded[j] ^ (padded[j+1] | padded[j+2])) << j for j in range(8))

# An infinite black -> white center path has western neighbor one on each black tick.
black = {row for row in range(256) if (row & 3)==3}
def word(row): return (row>>2)&3
ticks={a:{b for m in updates(a) if (m & 2)==0 for b in updates(m) if b in black} for a in black}
graph={(x,y,a):{(y,word(a),b) for b in ticks[a] if len({x,y,word(a),word(b)})<4}
       for x in range(4) for y in range(4) for a in black}
nxt={x:[] for x in graph}
for x,adj in graph.items():
    for y in adj: nxt[y].append(x)
def post(adj):
    seen=set();order=[]
    for x in adj:
        if x in seen: continue
        todo=[(x,False)]
        while todo:
            a,leave=todo.pop()
            if leave:
                order.append(a)
            elif a not in seen:
                seen.add(a);todo.append((a,True));todo.extend((b,False) for b in adj[a])
    return order
seen=set(); comps=[]
for x in reversed(post(graph)):
    if x in seen:continue
    comp={x};todo=[x];seen.add(x)
    while todo:
        a=todo.pop()
        for b in nxt[a]:
            if b not in seen:
                seen.add(b);comp.add(b);todo.append(b)
    if len(comp)==1 and x not in graph[x]:continue
    root=min(comp);dist={root:0};todo=deque(dist);g=0
    while todo:
        a=todo.popleft()
        for b in graph[a]&comp:
            if b not in dist:
                dist[b]=dist[a]+1;todo.append(b)
            g=gcd(g, abs(dist[a]+1-dist[b]))
    assert g>0
    colors=[{int(word(a[2])==0) for a in comp if dist[a]%g==j} for j in range(g)]
    assert all(len(v)==1 for v in colors)
    cycle=''.join(str(v.pop()) for v in colors)
    comps.append((len(comp),g,cycle))
print('graph',len(graph),sum(map(len,graph.values())))
print('cyclic-components',sorted(comps))
print('period-bound',lcm(*(g for size,g,cycle in comps)))
