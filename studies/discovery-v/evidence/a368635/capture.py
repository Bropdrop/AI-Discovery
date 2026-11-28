"""Capture public records for the exact A368635 proof, using GET requests only."""
import argparse
import concurrent.futures
import datetime
import hashlib
import json
from html.parser import HTMLParser
from pathlib import Path
import re
import subprocess
import tempfile
from urllib.error import HTTPError
from urllib.request import Request, urlopen
import zipfile

REPO = 'GuillaumeBAUD-coder/open-math-agents'
API = 'https://api.github.com/repos/' + REPO
GH = 'https://github.com/' + REPO
SITE = 'https://lefttosolve.com'
ID = 'oeis-a368635'
HEAD = 'abe5555c9f19c3b852155c0c32a8862db3f0c86a'
STATEMENT_MERGE = '8b47bd08ee55e8dc8d4465721377f97e2c640736'
RUN, JOB, ARTIFACT = 46087756623, 140801248374, 15242827246
PROOF = 'proofs/'+ID+'.lean'
STMT = 'statements/'+ID+'.lean'
UA = 'Mozilla/5.0 Public-Math-Recognition-Audit'
def hashdata(b):return hashlib.sha256(b).hexdigest()
def now():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def get(url):
    req=Request(url,headers={'User-Agent':UA,'Accept':'*/*'})
    try:
        with urlopen(req,timeout=45) as s:return s.status,s.read()
    except HTTPError as e:return e.code,e.read()

def select(x,fields):return {f:x.get(f) for f in fields.split()}
def write_json(file,value):file.write_text(json.dumps(value,indent=2,ensure_ascii=False,sort_keys=True)+'\n')
class Visible(HTMLParser):
    def __init__(self):super().__init__();self.hidden=0;self.fragments=[]
    def handle_starttag(self,t,attrs):
        if t in {'script','style','noscript'}:self.hidden+=1
    def handle_endtag(self,t):
        if t in {'script','style','noscript'}:self.hidden=max(0,self.hidden-1)
    def handle_data(self,data):
        if not self.hidden and data.strip():self.fragments.append(' '.join(data.split()))
def capture(out,zipfile_path):
    out.mkdir(parents=True,exist_ok=True)
    official=out/'official';official.mkdir(exist_ok=True)
    started=now()
    requests={
      'pull':f'{API}/pulls/15924','statement_pull':f'{API}/pulls/12484','proof_files':f'{API}/pulls/15924/files','commits':f'{API}/pulls/15924/commits',
      'reviews':f'{API}/pulls/15924/reviews','comments':f'{API}/issues/15924/comments?per_page=100','statement_comments':f'{API}/issues/12484/comments?per_page=100',
      'head_checks':f'{API}/commits/{HEAD}/check-runs','run':f'{API}/actions/runs/{RUN}','job':f'{API}/actions/jobs/{JOB}',
      'artifacts':f'{API}/actions/runs/{RUN}/artifacts','main_tip':f'{API}/git/ref/heads/main',
      'catalog_detail':f'{SITE}/api/problems/{ID}','catalog_exact':f'{SITE}/api/problems?q={ID}&limit=1',
      'credit_certificate':f'{SITE}/api/certificate?problem={ID}&handle=Bropdrop','solved_list':f'{SITE}/api/solved',
      'handle_submissions':f'{SITE}/api/pending?handle=Bropdrop','page':f'{SITE}/p/{ID}'}
    with concurrent.futures.ThreadPoolExecutor(max_workers=8) as ex:
        wire=dict(zip(requests,ex.map(get,requests.values())))
    if wire['main_tip'][0]!=200:raise RuntimeError('Main ref unavailable')
    tip=json.loads(wire['main_tip'][1])['object']['sha']
    requests['main_proof']=f'{API}/contents/{PROOF}?ref={tip}'
    requests['main_statement']=f'{API}/contents/{STMT}?ref={tip}'
    requests['submission_source']=f'https://raw.githubusercontent.com/{REPO}/{HEAD}/{PROOF}'
    requests['approved_statement']=f'https://raw.githubusercontent.com/{REPO}/{STATEMENT_MERGE}/{STMT}'
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as ex:
        keys=['main_proof','main_statement','submission_source','approved_statement']
        wire.update(zip(keys,ex.map(get,(requests[k] for k in keys))))
    evidence={}
    for k,url in requests.items():
        code,b=wire[k]
        if k in ('page','submission_source','approved_statement'):continue
        x=json.loads(b)
        if code not in (200,404):raise RuntimeError(f'{k}: unexpected HTTP {code}; previous snapshot has not been superseded.')
        if k in ('pull','statement_pull'):
            obj={**select(x,'number html_url state merged merged_at created_at updated_at merge_commit_sha draft'), 'author':x['user']['login'],
               'merge_actor':x['merged_by']['login'] if x.get('merged_by') else None,'head_sha':x['head']['sha'],'base_sha':x['base']['sha'],
               'files_changed':x['changed_files']}
        elif k=='proof_files':obj=[select(r,'filename status sha additions deletions') for r in x]
        elif k=='commits':obj=[{'sha':r['sha'],'author_account':(r.get('author') or {}).get('login'),'author_name':r['commit']['author']['name'],'committed_at':r['commit']['committer']['date'],'message':r['commit']['message'].splitlines()[0]} for r in x]
        elif k=='reviews':obj=[{**select(r,'id html_url state commit_id submitted_at'),'account':r['user']['login']} for r in x]
        elif k in ('comments','statement_comments'):
            obj=[]
            for r in x:
                body=r.get('body','')
                summary=re.search(r'<summary><strong>Codex Review Summary</strong>[^<]*',body)
                verdict=re.search(r'\*\*((?:ACCEPTED|REJECTED|PROVED|VERIFIED):[^*]{0,250})\*\*',body,flags=re.I)
                obj.append(dict(account=r['user']['login'],url=r['html_url'],created_at=r['created_at'],updated_at=r['updated_at'],comment_kind='checker_verdict' if verdict else 'automated_code_review' if summary else 'other_comment',excerpt=verdict.group(1) if verdict else summary.group(0).split('</strong>')[-1].strip() if summary else 'See linked public comment.'))
        elif k=='head_checks':obj=[select(r,'name status conclusion id started_at completed_at html_url head_sha') for r in x['check_runs']]
        elif k=='run':obj=select(x,'id html_url name event head_sha status conclusion run_attempt workflow_id created_at run_started_at updated_at')
        elif k=='job':obj={**select(x,'id html_url run_id name head_sha status conclusion started_at completed_at'),'steps':[select(s,'number name status conclusion started_at completed_at') for s in x['steps']]}
        elif k=='artifacts':obj=[select(r,'id name digest size_in_bytes expired created_at expires_at url archive_download_url') for r in x['artifacts']]
        elif k=='main_tip':obj={'main_sha':tip}
        elif k in ('main_proof','main_statement'):obj=select(x,'name path sha html_url') if code==200 else select(x,'message status')
        elif k=='catalog_detail':obj=select(x,'id title statement category kind lean file decl upstreamCommit solution proofFile')
        elif k=='catalog_exact':obj=dict(total=x['total'],items=[select(i,'id title kind source solved') for i in x['items']])
        elif k=='credit_certificate':obj=x
        elif k=='solved_list':
            if not isinstance(x.get('solved'),list):raise ValueError('Solved records unavailable')
            obj={'listed_count':len(x['solved']),'reported_count':x.get('count'),'matching_rows':[r for r in x['solved'] if r.get('problem_id')==ID]}
        elif k=='handle_submissions':obj={k0:[s for s in v if s.get('id')==ID] if isinstance(v,list) else v for k0,v in x.items()}
        else:raise AssertionError(k)
        evidence[k]=dict(url=url,http=code,response_sha256=hashdata(b),record=obj)
    for k,name in [('submission_source','proof.lean'),('approved_statement','statement.lean')]:
        code,b=wire[k]
        if code!=200:raise RuntimeError(f'Source unavailable: {k}')
        (official/name).write_bytes(b)
        evidence[k]=dict(url=requests[k],http=code,sha256=hashdata(b),git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
    parser=Visible();parser.feed(wire['page'][1].decode())
    text=' '.join(parser.fragments);title_idx=text.find('A368635:')
    evidence['page']=dict(url=requests['page'],http=wire['page'][0],response_sha256=hashdata(wire['page'][1]),
        title_and_status_excerpt=text[title_idx:title_idx+470] if title_idx>=0 else None)
    meta=next(r for r in evidence['artifacts']['record'] if r['id']==ARTIFACT and r['name']=='verdict')
    if zipfile_path:
        payload=zipfile_path.read_bytes()
    else:
        with tempfile.TemporaryDirectory() as d:
            path=Path(d)/'verdict.zip'
            with path.open('wb') as dst:
                process=subprocess.run(['gh','api',f'repos/{REPO}/actions/artifacts/{ARTIFACT}/zip'],stdout=dst,stderr=subprocess.DEVNULL)
            if process.returncode:raise SystemExit('GitHub archive redirect unavailable. Supply --verdict-zip with the official GitHub workflow artifact ZIP from the same artifact ID.')
            payload=path.read_bytes()
    if hashdata(payload)!=meta['digest'].removeprefix('sha256:') or len(payload)!=meta['size_in_bytes']:raise ValueError('ZIP digest/size differ from GitHub')
    (official/'verdict.zip').write_bytes(payload)
    with zipfile.ZipFile(official/'verdict.zip') as z:
        if set(z.namelist())!={'verdict.json','pr.txt'} or z.read('pr.txt').strip()!=b'15924':raise ValueError('Unexpected artifact membership or PR')
        verdict=json.loads(z.read('verdict.json'))
        if (verdict['file'],verdict['problem'],verdict['theorem'])!=(PROOF,ID,'OMA.solution'):raise ValueError('Verdict does not correspond to expected target')
        for name in ('pr.txt','verdict.json'):(official/name).write_bytes(z.read(name))
    evidence['verdict_archive']={'url':f'{GH}/actions/runs/{RUN}/artifacts/{ARTIFACT}','sha256':hashdata(payload),'size_bytes':len(payload),'members':['pr.txt','verdict.json'],'verdict':verdict}
    write_json(out/'public-records.json',dict(capture_start_utc=started,capture_end_utc=now(),problem=ID,expected_head_sha=HEAD,records=evidence))
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('destination',type=Path);p.add_argument('--verdict-zip',type=Path);a=p.parse_args()
    capture(a.destination,a.verdict_zip)
