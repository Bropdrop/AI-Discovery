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
        elif dep == 'CorrelatedWindows' or dep.split('.')[0] in {'Lean', 'Init', 'Std', 'Mathlib', 'Ruliology', 'Rule30Equivalents'}:
            external.add(dep)
        else:
            raise ValueError(f'Missing study dependency {dep} of {name}')
    dependencies[name], bodies[name] = deps, ''.join(body)
order = list(TopologicalSorter(dependencies).static_order())
print('Module order:', ' '.join(order))
out = [''.join('import ' + name + '\n' for name in sorted(external))]
headlines = []
headline_file = study/'headlines.txt'
explicit_headlines = headline_file.exists()
for name in order:
    body = bodies[name]
    if not explicit_headlines:
        matches = re.findall(r'^namespace (Rule30Submission\.[\w.]+)\s*$', body, re.M)
        if len(set(matches)) != 1:
            raise ValueError(f'Unexpected namespaces for {name}: {matches}')
        heads = re.findall(r'^(?:@\[[^\n]*\]\s*)?(?:theorem|lemma)\s+([^\s(:]+)', body, re.M)
        headlines.extend(matches[0] + '.' + h for h in heads)
    out.extend(['\n',body,'\n'])
    print(sha256(sources[name].read_bytes()).hexdigest(), sources[name].name)
if explicit_headlines:
    headlines = [line.strip() for line in headline_file.read_text().splitlines()
                 if line.strip() and not line.lstrip().startswith('#')]
    if any(not re.fullmatch(r'Rule30Submission\.[\w.]+', h) for h in headlines):
        raise ValueError('Invalid qualified headline name')
if not headlines or len(set(headlines)) != len(headlines):
    raise ValueError('Missing or duplicate public theorem headlines')
(work/'Rule30Submission.lean').write_text(''.join(out))
(work/'imports').write_text('\n'.join(sorted(external))+'\n')
(work/'headlines').write_text('\n'.join(headlines)+'\n')
