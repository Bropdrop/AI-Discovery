"""Emit the three packed counterexamples from independently replayable JSON."""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
controls = json.loads((ROOT / 'strip_controls.json').read_text())

def bits(word):
    return '[' + ','.join('true' if c=='1' else 'false' for c in word) + ']'

def packed(word):
    return sum((c=='1')<<i for i,c in enumerate(word))

sources = ['''import StripClock
import GraphCriterion

namespace Rule30Submission.StripWitness

private def state (w : List Bool) (pos : 0<w.length) (phase : Nat) (rows : List Nat)
    (i : Nat) : StripClock.State 5 w :=
  (⟨(phase+i)%w.length,Nat.mod_lt _ pos⟩,
    fun j=>(rows.getD (i%rows.length) 0).testBit j.val)

/-- The witness retains the actual left and right exterior bits for each edge. -/
private def Tick {w : List Bool} (q : Nat→StripClock.State 5 w) (l r i : Nat) : Prop :=
  (q (i+1)).1.val=((q i).1.val+1)%w.length ∧
  (q i).2 ⟨1,by decide⟩=w[(q i).1.val] ∧
  (q (i+1)).2=Strip.next (q i).2 (l.testBit i) (r.testBit i)

private instance instTick {w : List Bool} (q : Nat→StripClock.State 5 w) (l r i : Nat) :
    Decidable (Tick q l r i) := by unfold Tick; infer_instance

private theorem cycle {w : List Bool} (n l r : Nat) (q : Nat→StripClock.State 5 w)
    (back : q n=q 0) (steps : ∀ i : Fin n,Tick q l r i.val) :
    GraphLock.Loop (StripClock.edge 5 w) (q 0) n q := by
  refine ⟨rfl,back,fun i hi=>?_⟩
  obtain ⟨phase,clock,eq⟩:=steps ⟨i,hi⟩
  exact ⟨phase,clock,l.testBit i,r.testBit i,eq⟩
''']
for word in ['10','100','1100']:
    row=next(item for item in controls[word] if not item['locked'])
    a,b=row['competing_closed_walks']
    n=len(a['rows']); diff=next(i for i,(x,y) in enumerate(zip(a['mask'],b['mask'])) if x!=y)
    names=[]
    for tag,walk in [('a',a),('b',b)]:
        name='path'+word+tag;names.append(name)
        raw=str(walk['rows'])
        left=packed(walk['left_inputs']); right=packed(walk['right_inputs'])
        sources.append(f'''private def {name} := state {bits(word)} (by decide) {walk['initial_phase']} {raw}
private theorem {name}_loop : GraphLock.Loop (StripClock.edge 5 {bits(word)}) ({name} 0) {n} {name} :=
  cycle {n} {left} {right} {name} (by decide +kernel) (by decide +kernel)
''')
    x,y=names
    sources.append(f'''/-- At one western and six eastern cells the clock {word} admits two competing returns. -/
theorem branching_{word} : ¬GraphLock.Lock (StripClock.edge 5 {bits(word)}) (StripClock.label 5 {bits(word)}) := by
  intro locks
  have other : {y} 0={x} 0 := by decide +kernel
  have equal := (GraphLock.necessary _ _ locks) _ {n} {x} {y} {x}_loop (other ▸ {y}_loop) {diff} (by decide)
  exact (by decide +kernel : StripClock.label 5 _ ({x} {diff}) ≠ StripClock.label 5 _ ({y} {diff})) equal
''')
sources.append('end Rule30Submission.StripWitness\n')
(ROOT / 'StripWitness.lean').write_text('\n'.join(sources))
