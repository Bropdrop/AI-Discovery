"""Read-only source check. Only hashes, locators and mathematical subject terms are retained."""
import concurrent.futures as cf
import datetime as dt
from hashlib import sha256
import html
import json
from pathlib import Path
import re
import subprocess
import urllib.error
import urllib.parse
import urllib.request

ROOT=Path(__file__).resolve().parent
SOURCES={
 'stanica-manuscript':('https://arxiv.org/pdf/math/0010148','pdf'),
 'gessel-manuscript':('https://arxiv.org/pdf/1609.05988','pdf'),
 'sambale-manuscript':('https://arxiv.org/pdf/2205.00879','pdf'),
 'granville-html':('https://www.cecm.sfu.ca/organics/papers/granville/paper/binomial/html/binomial.html','html'),
 'cameron-yildiz':('https://arxiv.org/pdf/1106.4443','pdf'),
 'yildiz-parity':('https://arxiv.org/pdf/1106.5187','pdf'),
 'colored-dyck':('https://arxiv.org/pdf/1602.03550','pdf'),
 'deutsch-sagan':('https://arxiv.org/pdf/math/0407326','pdf'),
 'gessel':('https://peeps.unet.brandeis.edu/~gessel/homepage/papers/Lagrange.pdf','pdf'),
 'liu-yeh':('https://jeanyeh.github.io/publication/2010Catalan%20Numbers%20Modulo%202%5Ek.pdf','pdf'),
 'rowland-yassawi':('https://ericrowland.github.io/papers/Automatic_congruences_for_diagonals_of_rational_functions.pdf','pdf'),
 'konvalinka':('https://users.fmf.uni-lj.si/konvalinka/wcatalan.pdf','pdf'),
 'postnikov-sagan':('https://arxiv.org/pdf/math/0601339','pdf'),
 'granville':('https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/granville.pdf','pdf'),
 'sury':('https://cs.uwaterloo.ca/journals/JIS/VOL12/Sury/sury31.html','html'),
 'kaplan-levy':('https://math.colgate.edu/~integers/e14/e14.pdf','pdf'),
 'stanica-publisher':('https://doi.org/10.1016/S0022-314X(02)00125-7','html'),
 'gcd-segments':('https://api.crossref.org/works/10.1016/0022-314X(85)90013-7','crossref'),
 'power-series-exposition':('https://link.springer.com/article/10.1365/s13291-022-00256-6','html'),
 'ram':('https://api.crossref.org/works/10.1016/j.crma.2016.06.001','crossref'),
 'mo-catalan-parity':('https://api.stackexchange.com/2.3/questions/324816/answers?site=mathoverflow&filter=withbody','stack'),
 'mo-catalan-other':('https://api.stackexchange.com/2.3/questions/409735/answers?site=mathoverflow&filter=withbody','stack'),
 'implicit-scheme':('https://algo.inria.fr/flajolet/Publications/book.pdf','pdf'),
 'oeis-2016':('https://oeis.org/history?seq=A186997&start=30','html'),
 'oeis-entry':('https://raw.githubusercontent.com/oeis/oeisdata/ba8580c292f2c51dd0dc3ae2f3ba052c7f17c7d3/seq/A186/A186997.seq','html'),
}
def now(): return dt.datetime.now(dt.timezone.utc).isoformat(timespec='seconds')
def collect(s):
 name,(url,kind)=s; row=dict(id=name,url=url,requested_utc=now())
 try:
  q=urllib.request.Request(url,headers={'User-Agent':'Mozilla/5.0 (compatible; mathematical literature research)'})
  with urllib.request.urlopen(q,timeout=16) as f: data=f.read()
  row['bytes']=len(data);row['sha256']=sha256(data).hexdigest()
  if kind=='pdf':
   row['pages']=int(re.search(r'^Pages:\s+(\d+)',subprocess.run(['pdfinfo','-'],input=data,capture_output=True,check=True).stdout.decode(),re.M)[1])
   text=subprocess.run(['pdftotext','-layout','-','-'],input=data,capture_output=True,check=True).stdout.decode()
   p=text.split('\f')
  elif kind=='crossref':
   m=json.loads(data)['message'];row['title']=m['title'][0];row['doi']=m['DOI'];p=[str(m.get('abstract') or '')]
  elif kind=='stack':
   p=[html.unescape(re.sub('<[^>]+>',' ',a['body'])) for a in json.loads(data)['items']]

  else: p=[html.unescape(re.sub('<[^>]+>',' ',data.decode(errors='replace')))]
  terms=['A186997','bracketed impli','false entries','weighted Catalan','valuation','prime power','Lagrange inversion','first nonzero','greatest common divisor','Fuss','congruence','power series','Theorem 2.1','Theorem 2.5','Theorem 3.4','Lemma 5.','Theorem 4.','Example 4.6']
  row['locators']={t:[i+1 for i,x in enumerate(p) if t.lower() in x.lower()][:12] for t in terms if any(t.lower() in x.lower() for x in p)}
  row['status']='ok'
 except Exception as ex: row['status']=str(ex)[:150]
 return row
if __name__=='__main__':
 with cf.ThreadPoolExecutor(max_workers=5) as pool:r=list(pool.map(collect,SOURCES.items()))
 (ROOT/'source-audit.json').write_text(json.dumps(dict(checked_utc=now(),locator_unit='PDF page, HTML record number one, or Stack Exchange answer order. At most twelve locators per term.',sources=r),indent=2,ensure_ascii=False)+'\n')
