"""Regenerate the finite forward closure and a shortest route to the coding state."""
from collections import deque
from pathlib import Path

ENTRY = 311559
GOAL = 5527
MASK = 2**19 - 1

def tick(row, center, exterior):
    return (((row << 1) | center) ^ (row | (row >> 1) | (exterior << 18))) & MASK

def advance(row, command):
    return tick(tick(row, 0, command & 1), 1, command >> 1)

# Forward BFS also gives a witness path from the entry to each stored vertex.
queue = deque([ENTRY])
forward = {ENTRY: (0, ENTRY, 0)}
edges = {}
reverse = {}
while queue:
    row = queue.popleft()
    edges[row] = [advance(row, command) for command in range(4)]
    for command, child in enumerate(edges[row]):
        reverse.setdefault(child, []).append((row, command))
        if child not in forward:
            forward[child] = (forward[row][0] + 1, row, command)
            queue.append(child)

queue = deque([GOAL])
back = {GOAL: (0, 0)}
while queue:
    child = queue.popleft()
    for row, command in reverse.get(child, []):
        if row not in back:
            back[row] = (back[child][0] + 1, command)
            queue.append(row)

rows = sorted(forward)
position = {x: i for i, x in enumerate(rows)}
assert set(back) == set(rows) and len(rows) == 3336
assert max(cost for cost, _ in back.values()) == 41
records = []
for row in rows:
    depth, prev, command = forward[row]
    assert depth < 128
    rank, policy = back[row]
    record = row | rank << 19 | policy << 25
    for c, child in enumerate(edges[row]):
        record |= position[child] << (27 + 12*c)
    record |= depth << 75 | position[prev] << 82 | command << 94
    assert record.bit_length() <= 96
    records.append(record)

out = [
    'import Mathlib.Tactic',
    '',
    'namespace Rule30Submission.CofinalTable',
    '',
    '/-- 96 bits per sorted vertex: 19 cell bits, reverse distance (6), policy (2),',
    'four target indices (12 each), entry distance (7), predecessor index (12),',
    'predecessor command (2). Each numeral packs 32 consecutive records. -/',
    'def chunks : Array Nat := #[',
]
for start in range(0, len(rows), 32):
    block = sum(record << (96*i) for i, record in enumerate(records[start:start+32]))
    out.append('  ' + hex(block) + (',' if start+32 < len(rows) else ''))
out += [']', '', f'def entryIndex : Nat := {position[ENTRY]}',
        f'def goalIndex : Nat := {position[GOAL]}',
        '', 'end Rule30Submission.CofinalTable']
print('\n'.join(out))

# A separate opt-in code generator produces small independent kernel checks.
# Each 32-row check releases its local evaluation cache before the next item.
