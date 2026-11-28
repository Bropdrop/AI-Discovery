"""Look for residuals by numeric fingerprints, sequence IDs, subjects and public PR records."""
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import urllib.parse as parse
import urllib.request as request
import xml.etree.ElementTree as ET

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parents[2]/'publications'/'a186997-residuals'))
from check import catalan, order, quartic_coefficients

def url(s, **params):
    return s+'?'+parse.urlencode(params)
def now():
    return datetime.now(timezone.utc).isoformat(timespec='seconds')
def fetch(q):
    kind,label,uri=q
    row=dict(database=kind,query=label,url=uri,utc=now())
    try:
        req=request.Request(uri,headers={'User-Agent':'Mozilla/5.0 (compatible; mathematical literature research)'})
        with request.urlopen(req,timeout=15) as stream: raw=stream.read()
        row['sha256']=sha256(raw).hexdigest();row['status']='ok'
        if kind=='arXiv':
            root=ET.fromstring(raw)
            row['total']=int(root.findtext('{http://a9.com/-/spec/opensearch/1.1/}totalResults'))
            row['arxiv_ids']=[a.findtext('{http://www.w3.org/2005/Atom}id').rsplit('/',1)[-1] for a in root.findall('{http://www.w3.org/2005/Atom}entry')][:10]
        elif kind=='OEIS':
            j=json.loads(raw) or [];v=j.get('results',[]) if isinstance(j,dict) else j
            row['returned_ids']=['A%06d'%t['number'] for t in v]
        elif kind=='Crossref': row['total']=json.loads(raw)['message']['total-results']
        elif kind=='OpenAlex':
            j=json.loads(raw);row['total']=j['meta']['count']
            row['retained_titles']=[t['display_name'] for t in j['results'] if 'Dyck Paths Via Partial Bell' in t['display_name']]
        elif kind=='Stack Exchange':
            row['total']=json.loads(raw)['total']
        elif kind=='GitHub public PR':
            j=json.loads(raw);row['total']=j['total_count'];row['incomplete']=j['incomplete_results']
            row['own_review_urls']=[t['html_url'] for t in j['items'] if t['html_url'].startswith('https://github.com/Bropdrop/AI-Discovery/')]
        elif kind=='GitHub pinned source':
            j=json.loads(raw);row.update(path=j['path'],git_blob=j['sha'],public_url=j['html_url'])
    except Exception as ex: row['status']=str(ex)[:160]
    return row

a=quartic_coefficients(40)
left=[a[2*h-1]+catalan(h-1) for h in range(1,17)]
right=[a[2*h]+4*h*catalan(h-1) for h in range(1,17)]
jobs=[]
for label,x in [('odd-index signed sums',left[:7]),('even-index signed sums',right[:7]),('odd-index signed orders',list(map(order,left))),('even-index signed orders',list(map(order,right)))]:
    term=','.join(map(str,x))
    jobs.append(('OEIS',label+' '+term,url('https://oeis.org/search',q=term,fmt='json')))
for q in ['all:A186997','all:"A186997" AND all:"Catalan"','all:"signed Catalan congruences"','ti:"Catalan numbers and squarefree binomial coefficients"']:
    jobs.append(('arXiv',q,url('https://export.arxiv.org/api/query',search_query=q,max_results=10)))
for database,uri in [('Crossref',url('https://api.crossref.org/works',**{'query.bibliographic':'A186997','rows':5})),('OpenAlex',url('https://api.openalex.org/works',search='A186997',per_page=5))]:
    jobs.append((database,'A186997',uri))
for site in ['math','mathoverflow']:
    for q in ['A186997','weighted Fuss-Catalan repunits']:
        jobs.append(('Stack Exchange',site+': '+q,url('https://api.stackexchange.com/2.3/search/advanced',site=site,q=q,filter='total')))
for q in ['A186997 is:pr is:public','"A186997" "residual" is:pr is:public']:
    jobs.append(('GitHub public PR',q,url('https://api.github.com/search/issues',q=q,per_page=10)))
for path in ['publications/a186997/a186997.pdf','studies/discovery-iv/arithmetic/next-binary-order.md']:
    jobs.append(('GitHub pinned source',path,url('https://api.github.com/repos/Bropdrop/AI-Discovery/contents/'+path,ref='3044e70a63ba1ac106d5c50f94761af2780886f3')))
if __name__=='__main__':
    with ThreadPoolExecutor(max_workers=4) as p: rows=list(p.map(fetch,jobs))
    (ROOT/'index-audit.json').write_text(json.dumps(dict(utc=now(),records=rows),indent=2,ensure_ascii=False)+'\n')
    for r in rows: print(r['database'],r['query'][:70],r['status'],r.get('returned_ids',r.get('total','')))
