import json,pathlib,re,unicodedata,collections,csv,hashlib,sys
import argparse
parser=argparse.ArgumentParser(description="Aggregate deduplicated citation and person-name records.")
parser.add_argument("--workdir",type=pathlib.Path,required=True)
parser.add_argument("--output",type=pathlib.Path,required=True)
args=parser.parse_args();b=args.workdir;R=json.load(open(b/'records.json'));out=args.output;out.mkdir(parents=True,exist_ok=True);manifest=json.load(open(b/'manifest.json'))
def ascii_norm(s):
 return ''.join(c for c in unicodedata.normalize('NFKD',s.translate(str.maketrans({'ł':'l','Ł':'L','ø':'o','Ø':'O','đ':'d','Đ':'D','ı':'i','ß':'ss','œ':'oe','Œ':'OE','æ':'ae','Æ':'AE','ð':'d','þ':'th'})).casefold()) if not unicodedata.combining(c))
def norm(s):return re.sub(r'[^a-z0-9]+',' ',ascii_norm(s)).strip()
def compact(s):return re.sub(r'[^a-z0-9]+','',ascii_norm(s))
class UF:
 def __init__(self,n):self.p=list(range(n))
 def find(self,i):
  while self.p[i]!=i:self.p[i]=self.p[self.p[i]];i=self.p[i]
  return i
 def join(self,a,b):
  a,b=self.find(a),self.find(b)
  if a!=b:self.p[max(a,b)]=min(a,b)
W=UF(len(R));idx={};titleidx=collections.defaultdict(list)
for i,r in enumerate(R):
 for x in [('doi',x)for x in r['doi']]+[('arxiv',x)for x in r['arxiv']]:
  if x in idx:W.join(i,idx[x])
  else:idx[x]=i
 t=norm(r['title']);a=r['authors'];
 if len(t)>=9 and a:
  # For duplicate titles, require first-surname match; if metadata has two conflicting DOI records and years are far apart, do not collapse editions.
  key=(t,a[0]['surname']);year=int(r['year']) if r['year'].isdigit() else None
  for j in titleidx[key]:
   z=R[j];y=int(z['year']) if z['year'].isdigit() else None
   other={u['surname'] for u in z['authors']};cur={u['surname'] for u in a}
   if len(other)>1 and len(cur)>1 and not (other<=cur or cur<=other):continue
   if year and y and abs(year-y)>8 and r['doi'] and z['doi'] and not set(r['doi'])&set(z['doi']):continue
   W.join(i,j)
  titleidx[key].append(i)
# Generic databases/blogs are not research works of an identifiable person; keep as distinct bibliographic items where appropriate.
# Merge no-author records only by explicit stable identifier, not title alone.
clusters=collections.defaultdict(list)
for i in range(len(R)):clusters[W.find(i)].append(i)
# Author identities: accent-insensitive exact surnames plus compatible initials/full names. Never merge competing expanded names by initials alone.
name_map={};names=[];authors_in_entry=[];unresolved_labels=collections.Counter();display_variants=collections.Counter()
for i,r in enumerate(R):
 aidx=[]
 for a in r['authors']:
  display_variants[a['display']]+=1
  if not a['g'] or not a['initials']:
   unresolved_labels[a['display']]+=1;continue
  # Discourage occasional pseudo-institution labels and non-person handles with spaces.
  if re.search(r'(?i)\b(?:chatgpt|openai|gemini|left to solve|mathoverflow|scottish book|research group|unsolvedmath|evidencepress|trureturing|ai4math|math not slop|claude)\b',a['display']):
   unresolved_labels[a['display']]+=1;continue
  k=(a['surname'],tuple(a['g']))
  if k not in name_map:name_map[k]=len(names);names.append(dict(a,occ=0,variants=collections.Counter()))
  j=name_map[k];names[j]['occ']+=1;names[j]['variants'][a['display']]+=1;aidx.append(j)
 authors_in_entry.append(list(dict.fromkeys(aidx)))
A=UF(len(names));buckets=collections.defaultdict(list)
for i,a in enumerate(names):buckets[(a['surname'],a['initials'][0])].append(i)
def compatible(a,b):
 # First-name spelling must agree if both expanded. Middle-name tokens must agree wherever both are provided, allowing initials.
 x,y=a['g'],b['g']
 for u,v in zip(x,y):
  if u[0]!=v[0]:return False
  if len(u)>1 and len(v)>1 and u!=v:return False
 return True
ambig=set()
for bucket in buckets.values():
 full=[i for i in bucket if len(names[i]['g'][0])>1]
 # Merge expanded variants only if compatible, preferring longer metadata; no transitive bridge across distinct given names.
 full.sort(key=lambda i:(-sum(len(x)>1 for x in names[i]['g']),-len(names[i]['g']),i))
 groups=[]
 for i in full:
  good=[g for g in groups if all(compatible(names[i],names[j]) for j in g)]
  if len(good)==1:g=good[0];A.join(i,g[0]);g.append(i)
  else:groups.append([i])
 initial=[i for i in bucket if i not in full]
 # Richer initials first. Resolve to a unique expanded identity if possible. Ambiguous forms are kept separate.
 initial.sort(key=lambda i:(-len(names[i]['g']),i))
 igroups=[]
 for i in initial:
  good=[g for g in groups if all(compatible(names[i],names[j]) for j in g)]
  if len(good)==1:A.join(i,good[0][0]);good[0].append(i)
  elif len(good)>1:ambig.add(i);igroups.append([i])
  else:
   ig=[g for g in igroups if all(compatible(names[i],names[j]) for j in g)]
   if len(ig)==1:A.join(i,ig[0][0]);ig[0].append(i)
   else:igroups.append([i]);
 # Do not let an initials-only group bridge two expanded clusters.
# Reviewed historical aliases, restricted to explicitly checked note-reference pairs.
manual=json.load(open(pathlib.Path(__file__).with_name('author_alias_overrides.json')))
manual_keys={(x['note_slug'],x['reference_key']) for x in manual['references']}
paul=[i for i,a in enumerate(names) if a['surname']=='erdos' and a['g'][0] in ('paul','pal')]
if paul:
 for i in paul[1:]:A.join(paul[0],i)
 for i,a in enumerate(names):
  if a['surname']=='erdos' and tuple(a['g'])==('p',):
   refs=[R[j] for j,aa in enumerate(authors_in_entry) if i in aa]
   if refs and all((z['note'],z['key']) in manual_keys for z in refs):A.join(paul[0],i);ambig.discard(i)
   else:
    for j,z in enumerate(R):
     if (z['note'],z['key']) in manual_keys:authors_in_entry[j]=[paul[0] if k==i else k for k in authors_in_entry[j]]
# Resolve an initials-only occurrence from co-citation of the identical work only
# when the work offers a single compatible expanded identity for that surname.
for wid,ii in clusters.items():
 expanded=collections.defaultdict(set)
 for i in ii:
  for j in authors_in_entry[i]:
   if len(names[j]['g'][0])>1:expanded[(names[j]['surname'],names[j]['initials'][0])].add(A.find(j))
 for i in ii:
  updated=[]
  for j in authors_in_entry[i]:
   if j in ambig:
    options=expanded.get((names[j]['surname'],names[j]['initials'][0]),set())
    good=[k for k in options if compatible(names[j],names[k])]
    if len(good)==1:j=good[0]
   updated.append(j)
  authors_in_entry[i]=updated
# Single surname-only labels can be resolved only to a unique existing identity for that surname.
surname_roots=collections.defaultdict(set)
for i,a in enumerate(names):surname_roots[a['surname']].add(A.find(i))
for i,r in enumerate(R):
 for a in r['authors']:
  if a['g']:continue
  roots=surname_roots.get(a['surname'],set())
  if len(roots)==1 and len(a['display'].split())==1 and a['display'][0].isupper():authors_in_entry[i].append(next(iter(roots)))
# Build stats by author per distinct note & per distinct work.
people=collections.defaultdict(lambda:{'notes':set(),'works':set(),'refs':0,'variants':collections.Counter(),'ambiguous':False,'expanded':False})
for i,a in enumerate(names):
 p=people[A.find(i)];p['variants'].update(a['variants']);p['expanded']|=len(a['g'][0])>1;p['ambiguous']|=i in ambig
for i,r in enumerate(R):
 for a in {A.find(x) for x in authors_in_entry[i]}:
  p=people[a];p['refs']+=1;p['notes'].add(r['note']);p['works'].add(W.find(i))
def fullname_key(x):
 return (sum(len(t)>1 for t in re.findall(r'[^\W\d_]+',x)),len(x),x)
aout=[]
for aid,p in people.items():
 if not p['refs']:continue
 # full name > initials, then most prevalent variant among comparably complete names.
 best=max(p['variants'],key=lambda x:(not bool(re.search(r'[\"\\{}]',x)),fullname_key(x)[0],p['variants'][x],len(x)))
 if names[aid]['surname']=='erdos' and any(v in p['variants'] for v in ['Paul Erdős','Paul Erdös','Pál Erdős']):best='Paul Erdős'
 aout.append({'author_id':hashlib.sha256((names[aid]['surname']+'|'+','.join(names[aid]['g'])).encode()).hexdigest()[:16],'author':best,'citing_notes':len(p['notes']),'cited_works':len(p['works']),'reference_appearances':p['refs'],'expanded_given_name':p['expanded'],'ambiguous_initials':p['ambiguous'],'name_variants':' | '.join(sorted(p['variants'])),'notes':' | '.join(sorted(p['notes']))})
aout.sort(key=lambda x:(-x['citing_notes'],-x['reference_appearances'],x['author']));
wout=[]
for wid,ii in clusters.items():
 z=max((R[i] for i in ii),key=lambda r:(r['kind']=='bibtex',bool(r['authors']),len(r['title'])));ds=sorted({x for i in ii for x in R[i]['doi']});ars=sorted({x for i in ii for x in R[i]['arxiv']});notes={R[i]['note'] for i in ii};auth='; '.join(a['display'] for a in z['authors']);
 wout.append({'_cluster':wid,'work_id':('doi:'+ds[0] if ds else 'arxiv:'+ars[0] if ars else 'title:'+hashlib.sha256((norm(z['title'])+'|'+auth+'|'+z['year']).encode()).hexdigest()[:16]),'title':z['title'],'authors':auth,'year':z['year'],'publication_type':z.get('publication_type','unknown'),'doi':' | '.join(ds),'arxiv':' | '.join(ars),'citing_notes':len(notes),'reference_appearances':len(ii),'notes':' | '.join(sorted(notes)),'identity_method':'doi/arXiv' if ds or ars else 'title+author' if z['authors'] and len(norm(z['title']))>=9 else 'unresolved'})
# An unresolved title can repeat verbatim without establishing the same work.
# Give such separate clusters separate identifiers rather than silently merging them.
idcounts=collections.Counter(w['work_id'] for w in wout)
wid2={}
for w in wout:
 wid=w.pop('_cluster')
 if idcounts[w['work_id']]>1:
  fingerprint='|'.join(sorted(R[i]['note']+':'+R[i]['key'] for i in clusters[wid]))
  w['work_id']+=':'+hashlib.sha256(fingerprint.encode()).hexdigest()[:10]
  if w['identity_method']!='doi/arXiv':w['identity_method']='unresolved'
 wid2[wid]=w['work_id']
assert len(set(wid2.values()))==len(wid2)
wout.sort(key=lambda x:(-x['citing_notes'],-x['reference_appearances'],x['title']))
for fn,data in [('authors.csv',aout),('works.csv',wout)]:
 with open(out/fn,'w',encoding='utf-8-sig',newline='') as f:w=csv.DictWriter(f,fieldnames=list(data[0]));w.writeheader();w.writerows(data)
# Per-note incidence edges allow later independent checks and re-aggregation.
with open(out/'citation_edges.csv','w',encoding='utf-8-sig',newline='') as f:
 w=csv.writer(f);w.writerow(['note_slug','work_id','reference_key','source_format'])
 for i,r in enumerate(R):w.writerow([r['note'],wid2[W.find(i)],r['key'],r['kind']])
notes_w={r['note'] for r in R};nrefs=sum(len({A.find(a) for a in aa}) for aa in authors_in_entry); summary={**manifest,'notes_with_parsed_references':len(notes_w),'reference_entries':len(R),'references_with_person_name':sum(bool(a) for a in authors_in_entry),'author_reference_appearances':nrefs,'unique_normalized_person_name_records':len(aout),'external_author_name_records':sum(compact(x['author']) not in ('alexeykravatskiy','alexeykravatsky') for x in aout),'self_author_name_records':[{k:v for k,v in x.items() if k!='notes'} for x in aout if compact(x['author']) in ('alexeykravatskiy','alexeykravatsky')],'raw_distinct_display_names':len(display_variants),'distinct_surnames':len(surname_roots),'expanded_given_name_identities':sum(x['expanded_given_name'] for x in aout),'initial_only_identities':sum(not x['expanded_given_name'] for x in aout),'ambiguous_initial_identity_records':sum(x['ambiguous_initials'] for x in aout),'unresolved_nonperson_or_surname_only_labels':sum(unresolved_labels.values()),'unique_work_records':len(wout),'unique_note_work_pairs':sum(x['citing_notes'] for x in wout),'works_in_two_or_more_notes':sum(x['citing_notes']>=2 for x in wout),'works_in_five_or_more_notes':sum(x['citing_notes']>=5 for x in wout),'works_in_ten_or_more_notes':sum(x['citing_notes']>=10 for x in wout),'authors_in_two_or_more_notes':sum(x['citing_notes']>=2 for x in aout),'authors_in_five_or_more_notes':sum(x['citing_notes']>=5 for x in aout),'authors_in_ten_or_more_notes':sum(x['citing_notes']>=10 for x in aout),'work_identity_methods':dict(collections.Counter(x['identity_method'] for x in wout)),'reference_source_formats':dict(collections.Counter(x['kind'] for x in R)),'notes_without_parseable_references':sorted(set(x[0] for x in json.load(open(b/'unparsed.json')) if x[1]!='inline author ambiguous')),'top_authors':[{k:v for k,v in x.items() if k!='notes'} for x in aout[:20]],'top_journal_articles':[{k:v for k,v in x.items() if k!='notes'} for x in wout if x['publication_type']=='article'][:20],'top_works':[{k:v for k,v in x.items() if k!='notes'} for x in wout[:20]]}
# Count reuse across citing-note catalogue sections, not readership or disciplinary impact.
if (b/'sections.json').exists():
 sections=json.load(open(b/'sections.json'));mapped={n for n in notes_w if n in sections};repeat=[w for w in wout if w['citing_notes']>=2];cross=[]
 for w in repeat:
  hits=sorted({sections[n] for n in w['notes'].split(' | ') if n in sections})
  if len(hits)>=2:cross.append((w,hits))
 cross.sort(key=lambda z:(-len(z[1]),-z[0]['citing_notes'],z[0]['title']))
 summary['cross_section_reuse']={'mapped_citing_notes':len(mapped),'unmapped_citing_notes':len(notes_w-mapped),'repeat_cited_work_records':len(repeat),'repeat_work_records_across_two_or_more_sections':len(cross),'repeat_journal_articles':sum(w['publication_type']=='article' for w in repeat),'repeat_journal_articles_across_two_or_more_sections':sum(w['publication_type']=='article' for w,_ in cross),'top_examples':[{'work_id':w['work_id'],'title':w['title'],'citing_notes':w['citing_notes'],'catalogue_sections':hits} for w,hits in cross[:10]],'interpretation':'Observed reuse across editorial categories of citing notes. Counts are lower bounds if some citing slugs are unmapped; not measures of readership, influence, or cited-work discipline.'}
(out/'summary.json').write_text(json.dumps(summary,ensure_ascii=False,indent=2)+'\n');print(json.dumps({k:v for k,v in summary.items() if not k.startswith('top_') and not k.endswith('references')},ensure_ascii=False,indent=2));print('AUTHOR TOP');print('\n'.join(f'{x["author"]}: {x["citing_notes"]} notes, {x["cited_works"]} works, {x["reference_appearances"]} refs' for x in aout[:15]));print('WORK TOP');print('\n'.join(f'{x["title"]} / {x["authors"]} : {x["citing_notes"]} notes' for x in wout[:15]))
