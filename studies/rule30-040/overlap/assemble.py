"""Assemble the study's Lean sources into one audited prize-kit submission module."""
from graphlib import TopologicalSorter
from hashlib import sha256
from pathlib import Path
import re
import sys

study = Path(sys.argv[1])
work = Path(sys.argv[2])
sources = {p.stem: p for p in sorted(study.glob('*.lean'))}
if not sources:
    raise ValueError('No theorem sources in study')
archived = {p.stem for p in (study.parent.parent/'rule30-039').glob('*.lean')}
timing = {p.stem for p in study.parent.glob('*.lean')}
external, dependencies, bodies = set(), {}, {}
for name, path in sources.items():
    deps, body = [], []
    for line in path.read_text().splitlines(keepends=True):
        if not line.startswith('import '):
            body.append(line)
            continue
        imp = re.fullmatch(r'import ([\w.]+)\s*(?:--[^\n]*)?\n?', line)
        if not imp:
            raise ValueError(f'Invalid import in {name}: {line!r}')
        dep = imp.group(1)
        if dep in sources:
            deps.append(dep)
        elif dep in timing or dep=='R040':
            external.add('R040')
        elif dep in archived or dep=='R039':
            external.add('R039')
        elif dep in {'R033', 'R031Fork'} or dep.split('.')[0] in {'Lean', 'Init', 'Std', 'Mathlib', 'Ruliology','Rule30Equivalents'}:
            external.add(dep)
        else:
            raise ValueError(f'Missing study dependency {dep} of {name}')
    dependencies[name], bodies[name] = deps, ''.join(body)
order = list(TopologicalSorter(dependencies).static_order())
print('Module order:', ' '.join(order))
out = [''.join('import ' + name + '\n' for name in sorted(external))]
headlines = []
for name in order:
    body = bodies[name]
    matches = re.findall(r'^namespace (Rule30Submission\.[\w.]+)\s*$', body, re.M)
    if len(set(matches)) != 1:
        raise ValueError(f'Unexpected namespaces for {name}: {matches}')
    heads = re.findall(r'^(?:@\[[^\n]*\]\s*)?(?:theorem|lemma)\s+([^\s(:]+)', body, re.M)
    headlines.extend(matches[0] + '.' + h for h in heads)
    out.extend(['\n',body,'\n'])
    print(sha256(sources[name].read_bytes()).hexdigest(), sources[name].name)
if not headlines or len(set(headlines)) != len(headlines):
    raise ValueError('Missing or duplicate public theorem headlines')
(work/'Rule30Submission.lean').write_text(''.join(out))
(work/'imports').write_text('\n'.join(sorted(external))+'\n')
(work/'headlines').write_text('\n'.join(headlines)+'\n')
