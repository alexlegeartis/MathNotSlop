import re, json, collections, unicodedata, urllib.parse
from pathlib import Path
import pyarrow.parquet as pq
from sklearn.feature_extraction.text import TfidfVectorizer
from sklearn.metrics.pairwise import cosine_similarity
import argparse
parser=argparse.ArgumentParser(description='Screen MathNotSlop catalogue against a pinned LTS parquet snapshot (not a mathematical equivalence test).')
parser.add_argument('catalogue',type=Path)
parser.add_argument('parquet',type=Path)
parser.add_argument('out',type=Path)
args=parser.parse_args()
BASE=args.out; BASE.mkdir(parents=True,exist_ok=True)
def normurl(u):
    u=u.strip().lower().split('#')[0].rstrip('/')
    m=re.search(r'(mathoverflow\.net|math\.stackexchange\.com)/(?:questions|q)/(\d+)',u)
    if m: return m.group(1)+':'+m.group(2)
    m=re.search(r'erdosproblems\.com/(\d+)',u)
    if m: return 'erdos:'+m.group(1)
    m=re.search(r'oeis\.org/(a\d+)',u)
    if m: return 'oeis:'+m.group(1)
    m=re.search(r'arxiv\.org/(?:abs|pdf|html)/((?:[a-z.-]+/)?\d+(?:\.\d+)?)(?:v\d+)?',u)
    if m:return 'arxiv:'+m.group(1)
    return re.sub(r'^https?://(?:www\.)?','',u)
def normtxt(s):
    s=unicodedata.normalize('NFKD',s).encode('ascii','ignore').decode().lower()
    return re.sub(r'[^a-z0-9]+',' ',s).strip()
notes=[]
for l in args.catalogue.read_text().splitlines():
    if not l.startswith('| ') or 'results/' not in l: continue
    lm=re.search(r'\]\((results/[^)]+)\)',l)
    if not lm:continue
    first=l.split(' | ',1)[0].lstrip('| ').strip()
    links=re.findall(r'\]\((https?://[^)]+)\)',first)
    title=re.sub(r'\]\([^)]*\)', ']', first).strip('* ').split('].')[0].strip('[]* ')
    notes.append({'slug':lm.group(1).rstrip('/').split('/')[-1],'title':title,'source_urls':links,'row':l})
cols=['id','title','reference_url','also_in','kind','status','proof_outcome','proved_here','statement_review','snapshot_commit','erdos_number']
rows=pq.read_table(args.parquet,columns=cols).to_pylist()
index=collections.defaultdict(list)
for i,r in enumerate(rows):
    for u in [r['reference_url']]+(r['also_in'] or []):
        if isinstance(u,str) and u.startswith('http'):index[normurl(u)].append(i)
    if r['erdos_number']: index['erdos:'+str(r['erdos_number'])].append(i)
pairs=[]
for n in notes:
    hits=set()
    for u in n['source_urls']: hits.update(index.get(normurl(u),[]))
    for i in sorted(hits):pairs.append(dict(note_slug=n['slug'],note_title=n['title'],source_urls=n['source_urls'],match_method='source',**rows[i]))
# candidate similarity, not equivalence
corpus=[normtxt(r['title']) for r in rows]
nv=[normtxt(re.sub(r'\(?\b(?:19|20)\d\d\)?','',n['title'])) for n in notes]
v=TfidfVectorizer(analyzer='char_wb',ngram_range=(3,5),min_df=2,dtype=__import__('numpy').float32)
X=v.fit_transform(corpus);Y=v.transform(nv)
for start in range(0,len(notes),20):
    C=cosine_similarity(Y[start:start+20],X)
    for k,scores in enumerate(C):
        n=notes[start+k]; indices=scores.argsort()[-3:][::-1]
        for j in indices:
            if scores[j]>=0.55:
                pairs.append(dict(note_slug=n['slug'],note_title=n['title'],source_urls=n['source_urls'],match_method='title',score=float(scores[j]),**rows[int(j)]))
uniq={}
for x in pairs:
    key=x['note_slug'],x['id']
    if key not in uniq or x['match_method']=='source':uniq[key]=x
pairs=list(uniq.values())
(BASE/'candidates.jsonl').write_text(''.join(json.dumps(x,ensure_ascii=False)+'\n' for x in pairs))
(BASE/'notes.json').write_text(json.dumps(notes,ensure_ascii=False))
print('notes parsed',len(notes),'unique slugs',len({n['slug'] for n in notes}), 'LTS rows',len(rows),'snapshot',rows[0]['snapshot_commit'])
for group in ['source','title']:
    a=[x for x in pairs if x['match_method']==group];print(group,'pairs',len(a),'notes',len({x['note_slug'] for x in a}), 'proof outcomes',collections.Counter(x['proof_outcome'] for x in a), 'statuses',collections.Counter(x['status'] for x in a))
for x in sorted(pairs,key=lambda x:(x['match_method']!='source', x['proof_outcome']!='open',-(x.get('score',1))))[:10]:
    if x['proved_here'] or x['status'] in {'solved','known_result'}:
        print(x['note_slug'],x['id'],x['status'],x['proof_outcome'],x['match_method'],round(x.get('score',1),3),x['title'][:140])
