"""Build the certificate for three consecutive stored pairs and a fourth arrival.

The near eastern bit has weight one. Each black-phase transition uses a black
then white center input, and permits all four choices of the remote inputs.
"""
from collections import deque
from functools import lru_cache
from pathlib import Path

def step(row, center, far):
    return (((row << 1) | center) ^ (row | (row >> 1) | (far << 5))) % 64

def edges(vertex):
    row, previous, oldest = vertex % 64, (vertex // 64) % 4, vertex // 256
    result = set()
    for r in range(2):
        for s in range(2):
            nxt = step(step(row,1,r),0,s)
            if len({oldest, previous, row % 4, nxt % 4}) < 4:
                result.add(nxt + 64 * (row % 4) + 256 * previous)
    return sorted(result)

def components(graph):
    reverse = [[] for _ in graph]
    for i, targets in enumerate(graph):
        for j in targets:
            reverse[j].append(i)
    done, order = set(), []
    def finish(v):
        if v not in done:
            done.add(v)
            for j in graph[v]:
                finish(j)
            order.append(v)
    for i in range(len(graph)):
        finish(i)
    done.clear()
    for v in reversed(order):
        if v not in done:
            done.add(v)
            members = [v]
            for i in members:
                for j in reverse[i]:
                    if j not in done:
                        done.add(j)
                        members.append(j)
            yield members

def generate():
    graph = [edges(v) for v in range(1024)]
    parts = list(components(graph))
    owner = {v:i for i,part in enumerate(parts) for v in part}
    target = [{owner[w] for v in part for w in graph[v] if owner[w] != i}
              for i,part in enumerate(parts)]
    @lru_cache(None)
    def rank(i):
        return 1 + max((rank(j) for j in target[i]), default=-1)
    def emit(v):
        return v % 4 == 0
    successor = [0,1,3,2,5,6,4,8,9,10,7,11,12,13,14,15]
    values = [None] * len(graph)
    cyclic = []
    for i,part in enumerate(parts):
        if len(part) == 1 and part[0] not in graph[part[0]]:
            codes = {part[0]:int(emit(part[0]))}
        else:
            from math import gcd
            start = next(v for v in part if emit(v))
            dist, todo = {start:0}, deque([start])
            period = 0
            while todo:
                v = todo.popleft()
                for w in graph[v]:
                    if owner[w] != i:
                        continue
                    if w not in dist:
                        dist[w] = dist[v] + 1
                        todo.append(w)
                    period = gcd(period, dist[v] + 1 - dist[w])
            base = {2:2,3:4,4:7}[period]
            codes = {v:base+dist[v]%period for v in part}
            cyclic.append((len(part),period))
        for v,k in codes.items():
            assert emit(v) == (k in (1,2,4,7))
            values[v] = 16*rank(i)+k
    for v, successors in enumerate(graph):
        for w in successors:
            a, b = values[v], values[w]
            assert b//16 <= a//16
            assert b//16 < a//16 or b%16 == successor[a%16]
    assert sorted(cyclic) == [(2,2),(4,3),(7,4)]
    assert max(values) < 65536
    table = [sum(values[i+j] << (16*j) for j in range(64)) for i in range(0,1024,64)]
    return ('namespace Rule30Submission.AlternatingLock\n\n'
            '/-- Ranks and cyclic output phases for every six-cell row and pair history. -/\n'
            'def ranks : List Nat := [\n  '+',\n  '.join(map(hex,table))+']\n\n'
            'end Rule30Submission.AlternatingLock\n')

if __name__ == '__main__':
    print(generate(), end='')
