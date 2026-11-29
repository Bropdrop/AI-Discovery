"""Rebuild the eight-site Lean locking certificates from the exact transition graph."""
from pathlib import Path
from functools import lru_cache
from strip_controls import Strip


def tables(word):
    strip = Strip(word)
    components = strip.components()
    recurrent = set(v for component in components for v in component)
    components += [[v] for v in strip.graph if v not in recurrent]
    owner = {v:i for i,c in enumerate(components) for v in c}
    succ = [{owner[b] for a in c for b in strip.graph[a] if owner[b]!=i}
            for i,c in enumerate(components)]

    @lru_cache(None)
    def height(i):
        return 1 + max((height(j) for j in succ[i]), default=-1)

    patterns = [0, (1<<len(word))-1]
    ranks = {}
    for i, component in enumerate(components):
        if component[0] in recurrent:
            obs = {phase: {strip.label(v) for v in component if v//256==phase}
                   for phase in range(len(word))}
            assert all(len(bits)==1 for bits in obs.values())
            pattern = sum(next(iter(bits)) << phase for phase,bits in obs.items())
        else:
            pattern = patterns[strip.label(component[0])]
        if pattern not in patterns:
            patterns.append(pattern)
        code = height(i)*4 + patterns.index(pattern)
        assert len(patterns)<=4 and code<256
        ranks.update({v:code for v in component})
    packed = [sum(ranks.get(p*256+a,0)<<(a*8) for a in range(256)) for p in range(len(word))]
    return packed,patterns


def main():
    lines = ['import ControlLock', '', 'namespace Rule30Submission.LockTables','open Rule30Submission.ControlLock', '']
    for word in ('00000011','01111111','10000000000'):
        packed,patterns = tables(word)
        w = ','.join('true' if c=='1' else 'false' for c in word)
        tab = ',\n  '.join(hex(t) for t in packed)
        lines.extend([f'private def word{word} := [{w}]',
                      f'private def table{word} : List Nat := [\n  {tab}]',
                      f'private def patterns{word} : List Nat := {patterns}',
                      'set_option maxRecDepth 8000 in',
                      'set_option maxHeartbeats 0 in',
                      f'private theorem cert{word} : Certificate word{word} table{word} patterns{word} := by decide +kernel',
                      '', f'/-- All one-west six-east strip executions of {word} have an eventually periodic mask. -/',
                      f'theorem locking_{word} : GraphLock.Lock (StripClock.edge 5 [{w}]) (StripClock.label 5 [{w}]) :=',
                      f'  sound word{word} (by decide) table{word} patterns{word} cert{word}', ''])
    lines.append('end Rule30Submission.LockTables')
    Path(__file__).with_name('ControlLockTables.lean').write_text('\n'.join(lines)+'\n')


if __name__=='__main__':
    main()
