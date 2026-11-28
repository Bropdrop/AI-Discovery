"""Check the common west-word certificate without trusting the reported parities."""
import json
from pathlib import Path
data=json.loads((Path(__file__).parent/'controls.json').read_text())
a,b=(data[i] for i in (1,3))
assert a['exponents']==[8,9,2] and b['exponents']==[8,10,2]
assert a['q']==768 and b['q']==2*a['q']
assert set(a['west_offsets']) ^ set(b['west_offsets']) == {0}
assert max(a['west_offsets']+b['west_offsets']) <= 6*5
assert a['q']%32 == 0 and a['q']>=10*(32-1)
print('All shared bits lie on the same certified west clock. XOR leaves offset zero.')
