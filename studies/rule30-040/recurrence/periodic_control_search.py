# Fixed time period ten is the shortest alternating clock that allows a
# four-word window and a different four-visit west parity on a later slide.
n=10
mask=(1<<n)-1
center=sum(1<<i for i in range(0,n,2))
def tick(c):return c>>1 | ((c&1)<<(n-1))
def step(x,y):return tick(x)^(x|y),x
def causal(x,y):return ((tick(y)^x)&y)==y
best=None
cycles={}
for east in range(1<<n):
 if not causal(center,east):continue
 init=(center,east)
 seen={}
 v=init
 while v not in seen and v not in cycles:
  seen[v]=len(seen)
  v=step(*v)
 if v not in seen:continue
 order=list(seen)
 cyc=order[seen[v]:]
 for p in cyc:cycles[p]=True
 for j,(c,y) in enumerate(cyc):
  if c!=center:continue
  z=cyc[(j-1)%len(cyc)][1]
  states=[((y>>t&1)<<1)|(z>>t&1) for t in range(0,n,2)]
  windows=[[states[(s+i)%5] for i in range(4)] for s in range(5)]
  if not any(len(set(w))==4 for w in windows):continue
  if not any(w.count(0)%2==0 for w in windows):continue
  if best is None or len(cyc)<best[0]:
   best=(len(cyc), y,z,states)
print('fixed time period',n,'shortest certified-cycle candidate',best)
