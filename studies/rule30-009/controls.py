"""Independent row, gate, and source-cone readings for two preselected archived tests."""
import json


def word_gate(bits):
    a,b,c,d=bits
    return int(a==b and (c|d)!=0)


def compare(I,J,h):
    B=J+2*h
    start=(1<<I)+18
    q,p=1<<J,1<<B
    endpoints=[start+q,start+p]
    ms=[(t-2)//4 for t in endpoints]
    rays=[[] for _ in ms]
    cut=(6*(J-5)-2)//4
    # Co-moving integer row. Bit k is the cell k places right of the west front.
    row=1
    late=0
    centers={}
    for t in range(endpoints[-1]+1):
        if t in endpoints:centers[t]=(row>>t)&1
        for m,ray in zip(ms,rays):
            elapsed=t-(2*m+2)
            if 0<=elapsed<2*m and elapsed%2==0:
                k=elapsed//2
                depth=2+4*k
                ray.append(word_gate([(row>>(depth+j))&1 for j in (1,2,3,4)]))
        if t>=endpoints[0] and t<endpoints[1]:
            bonds=row&(row>>1)
            late=((late<<2)^(late<<1)^late)^(bonds<<1)
        row=(row<<2)^((row<<1)|row)
    true_shell=(late>>endpoints[1])&1
    assert list(map(len,rays))==ms
    assert rays[0][:cut]==rays[1][:cut]
    sums=[sum(ray[cut:])%2 for ray in rays]
    assert true_shell==((I==J)^sums[0]^sums[1])
    assert sums[0]^sums[1]==centers[endpoints[0]]^centers[endpoints[1]]
    # List only the first two mismatches across the common observation lengths.
    mismatches=[k for k,(x,y) in enumerate(zip(*rays)) if x!=y][:2]
    return dict(I=I,J=J,B=B,cut=cut,strip_lengths=ms,post_cut_parities=sums,
                actual_late_shell=true_shell,first_local_mismatches=mismatches,
                gate_values=[[ray[k] for k in mismatches] for ray in rays])
if __name__=='__main__':
    print(json.dumps([compare(8,8,1),compare(10,10,1)],indent=2))
