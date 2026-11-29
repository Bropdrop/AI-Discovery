"""Exact Rule 30 strip controls. Python 3, standard library only.

Every vertex keeps sites -west,...,+east. Bit zero encodes the westernmost
site, the clock label lives at site zero, and edges list an actual pair of
outside inputs (at -west-1 and east+1). Source observations are c OR u(1).
"""
from collections import deque
from math import gcd
import json


def tick(row, left, right, width):
    mask = (1 << width) - 1
    return (((row << 1) | left) ^ (row | (row >> 1) | (right << (width - 1)))) & mask


class Strip:
    def __init__(self, word, west=1, east=6):
        assert word and set(word) <= {'0', '1'} and west >= 1 and east >= 1
        self.word = word
        self.west = west
        self.east = east
        self.width = west + east + 1
        self.mod = 1 << self.width
        self.graph = {}
        self.inputs = {}
        for t, c in enumerate(word):
            nt = (t + 1) % len(word)
            for a in range(self.mod):
                if (a >> west) & 1 != int(c):
                    continue
                v = t * self.mod + a
                adjacent = {}
                for l in (0, 1):
                    for r in (0, 1):
                        b = tick(a, l, r, self.width)
                        if (b >> west) & 1 == int(word[nt]):
                            adjacent.setdefault(nt * self.mod + b, (l, r))
                self.graph[v] = list(adjacent)
                self.inputs[v] = adjacent

    def label(self, v):
        return int(bool((v % self.mod) & (3 << self.west)))

    def components(self):
        graph = self.graph
        reverse = {v: [] for v in graph}
        for v, nxt in graph.items():
            for u in nxt:
                reverse[u].append(v)
        done = set()
        order = []
        for start in graph:
            if start in done:
                continue
            done.add(start)
            stack = [(start, iter(graph[start]))]
            while stack:
                v, it = stack[-1]
                u = next(it, None)
                if u is None:
                    order.append(v)
                    stack.pop()
                elif u not in done:
                    done.add(u)
                    stack.append((u, iter(graph[u])))
        done.clear()
        components = []
        for start in reversed(order):
            if start in done:
                continue
            stack = [start]
            done.add(start)
            component = []
            while stack:
                v = stack.pop()
                component.append(v)
                for u in reverse[v]:
                    if u not in done:
                        done.add(u)
                        stack.append(u)
            if len(component) > 1 or start in graph[start]:
                components.append(sorted(component))
        return sorted(components, key=lambda c: (-len(c), c[0]))

    def cyclic_classes(self, component):
        C = set(component)
        depth = {component[0]: 0}
        todo = deque(depth)
        period = 0
        while todo:
            v = todo.popleft()
            for u in self.graph[v]:
                if u not in C:
                    continue
                if u not in depth:
                    depth[u] = depth[v] + 1
                    todo.append(u)
                period = gcd(period, depth[v] + 1 - depth[u])
        assert period > 0 and set(depth) == C
        colors = [set() for _ in range(period)]
        for v in C:
            colors[depth[v] % period].add(self.label(v))
            assert all((depth[u] - depth[v] - 1) % period == 0 for u in self.graph[v] if u in C)
        return colors

    def close(self, C, v, base):
        back = {v: None}
        queue = deque([v])
        while base not in back:
            x = queue.popleft()
            for y in self.graph[x]:
                if y in C and y not in back:
                    back[y] = x
                    queue.append(y)
        path = [base]
        while path[-1] != v:
            path.append(back[path[-1]])
        return list(reversed(path))

    def competing(self, component):
        C = set(component)
        nexts = {v: [u for u in self.graph[v] if u in C] for v in C}
        starts = [(v, v, False) for v in component]
        queue = deque(starts)
        back = dict.fromkeys(starts)
        while queue:
            node = queue.popleft()
            a, b, diverged = node
            if a == b and diverged:
                break
            mark = diverged or self.label(a) != self.label(b)
            for x in nexts[a]:
                for y in nexts[b]:
                    nxt = (x, y, mark)
                    if nxt not in back:
                        back[nxt] = node
                        queue.append(nxt)
        else:
            raise AssertionError('A reported branching component has no competing paths.')
        chain = [node]
        while back[chain[-1]] is not None:
            chain.append(back[chain[-1]])
        chain.reverse()
        prefix = [[entry[i] for entry in chain] for i in (0, 1)]
        closure = self.close(C, a, prefix[0][0])
        return [p + closure[1:] for p in prefix]

    def record(self, path):
        assert path[0] == path[-1]
        states = [v % self.mod for v in path[:-1]]
        inputs = [self.inputs[v][u] for v, u in zip(path, path[1:])]
        assert all(tick(v % self.mod, *boundary, self.width) == u % self.mod
                   for v, u, boundary in zip(path, path[1:], inputs))
        return {'initial_phase': path[0] // self.mod, 'rows': states,
                'left_inputs': ''.join(str(l) for l, _ in inputs),
                'right_inputs': ''.join(str(r) for _, r in inputs),
                'mask': ''.join(str(self.label(v)) for v in path[:-1])}

    def report(self):
        result = []
        for component in self.components():
            classes = self.cyclic_classes(component)
            locked = all(len(bits) == 1 for bits in classes)
            item = {'size': len(component), 'period': len(classes), 'locked': locked}
            if locked:
                item['label_cycle_from_minimum_vertex'] = ''.join(str(next(iter(bits))) for bits in classes)
            else:
                first, second = [self.record(path) for path in self.competing(component)]
                assert (len(first['rows']) == len(second['rows']) and first['mask'] != second['mask']
                        and first['rows'][0] == second['rows'][0] and first['initial_phase'] == second['initial_phase'])
                item['competing_closed_walks'] = [first, second]
            result.append(item)
        return result


def main():
    expected = {'00000011': ([109, 26], True), '01111111': ([188], True),
                '10000000000': (None, True), '10': (None, False),
                '100': (None, False), '1100': (None, False)}
    result = {}
    for word, (sizes, locks) in expected.items():
        result[word] = Strip(word).report()
        got = result[word]
        assert (sizes is None or sizes == [c['size'] for c in got])
        assert got and all(c['locked'] for c in got) == locks
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
