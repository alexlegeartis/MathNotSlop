import sys,re,json,pathlib,collections,unicodedata,csv,logging,hashlib
import bibtexparser
from bibtexparser.bparser import BibTexParser
from bibtexparser.customization import splitname
from pylatexenc.latex2text import LatexNodes2Text
logging.getLogger('bibtexparser').setLevel(logging.ERROR)
import argparse, subprocess
parser=argparse.ArgumentParser(description="Extract actual bibliography entries from the pinned SLOP source notes.")
parser.add_argument("--repo",type=pathlib.Path,required=True)
parser.add_argument("--catalogue",type=pathlib.Path,required=True)
parser.add_argument("--workdir",type=pathlib.Path,required=True)
args=parser.parse_args();base=args.workdir;root=args.repo.resolve();base.mkdir(parents=True,exist_ok=True)
ratings=json.load(open(args.catalogue))['ratings'];allnotes={p.parent.name:p for p in root.rglob('note.tex') if p.parent.name in ratings}
source_commit=subprocess.check_output(['git','-C',str(root),'rev-parse','HEAD'],text=True).strip()
manifest={'source_commit':source_commit,'catalogue_ratings':len(ratings),'notes_with_source':len(allnotes),'catalogue_sha256':hashlib.sha256(args.catalogue.read_bytes()).hexdigest()}
(base/'manifest.json').write_text(json.dumps(manifest))
# The seven top-level catalogue sections are editorial categories of citing notes,
# not fields of the cited works. Keep unmapped notes visible as coverage limits.
sections={};section=None
for line in (root/'README.md').read_text(encoding='utf-8').splitlines():
 if line.startswith('### '):section=line[4:].strip()
 if section and line.startswith('| '):
  for slug in re.findall(r'\]\((?:https://github\.com/alexlegeartis/(?:MathNotSlop|OpenSmallProblems)/(?:tree|blob)/[^/]+/)?results/[^/]+/([^/\s)]+)/?\)',line):
   if slug in ratings:sections[slug]=section
(base/'sections.json').write_text(json.dumps(sections,ensure_ascii=False))
# Avoid matching the umbrella external citation files; only actual bibliography used by note.tex.
decoder=LatexNodes2Text(math_mode='text',keep_comments=False)
def group(s,i):
 if i>=len(s) or s[i]!='{':return '',i
 depth=1;j=i+1
 while j<len(s) and depth:
  if s[j]=='{' and s[j-1]!='\\':depth+=1
  elif s[j]=='}' and s[j-1]!='\\':depth-=1
  j+=1
 return s[i+1:j-1],j

def strip_links(s):
 # Display text, not the URL, is used for author/title normalization.
 for _ in range(80):
  m=re.search(r'\\href\s*\{',s)
  if not m:break
  _,i=group(s,m.end()-1)
  while i<len(s) and s[i].isspace():i+=1
  if i>=len(s) or s[i]!='{':s=s[:m.start()]+s[i:];continue
  val,j=group(s,i);s=s[:m.start()]+val+s[j:]
 s=re.sub(r'\\(?:url|nolinkurl)\s*\{[^{}]*\}',' ',s)
 return s

def plain(s):
 s=strip_links(s or '')
 try:s=decoder.latex_to_text(s)
 except Exception:s=re.sub(r'\\[A-Za-z]+\s*','',s).replace('{','').replace('}','')
 return ' '.join(s.replace('~',' ').replace('\u00a0',' ').replace('\u200b','').split())

def ascii_norm(s):
 s=s.translate(str.maketrans({'ł':'l','Ł':'L','ø':'o','Ø':'O','đ':'d','Đ':'D','ı':'i','ß':'ss','œ':'oe','Œ':'OE','æ':'ae','Æ':'AE','ð':'d','þ':'th'}));s=''.join(c for c in unicodedata.normalize('NFKD',s).casefold() if not unicodedata.combining(c));return s

def norm(s):return re.sub(r'[^a-z0-9]+',' ',ascii_norm(s)).strip()
def compact(s):return re.sub(r'[^a-z0-9]+','',ascii_norm(s))
orgpat=re.compile(r'\b(?:foundation|institute|university|committee|anonymous|editorial|collaboration|corporation|organization|project|team|research group|department|encyclopedia|wikipedia|mathoverflow|openai|mathworld|oeis|springer|others|international|society|press|collective|staff|working group|group of|birkhauser|bourbaki)\b',re.I)
# In a human name, retain full surname incl particles. BibTeX name grammar handles surname-first, aliases and particles.
def parse_name(raw):
 raw=raw.strip().strip(';').strip();name=plain(raw)
 if not name or orgpat.search(name) or name in ('et al.','et al','Anon','Various authors','N/A','—') or re.search(r'\d|https?://',name):return None
 try:
  x=splitname(raw,strict_mode=False);last=plain(' '.join(x['von']+x['last']));given=plain(' '.join(x['first']));jr=plain(' '.join(x['jr']))
 except Exception:
  z=name.split();last=z[-1];given=' '.join(z[:-1]);jr=''
 if not last or not compact(last) or len(last)>90 or len(given)>90:return None
 # Preserve Unicode display; normalize for counting only.
 given_tokens=re.findall(r'[^\W\d_]+',given,flags=re.U);given_norm=tuple(compact(t) for t in given_tokens if compact(t));initials=''.join(t[0] for t in given_norm)
 if not given_norm and len(last.split())>3:return None
 surname=compact(last)+('~'+compact(jr) if jr else '')
 if surname in ('','al','others','anon','anonymous'):return None
 return {'display':(' '.join([given,last,jr])).strip(),'last':last,'given':given,'surname':surname,'g':given_norm,'initials':initials}
def split_authors(s):
 # "and" is BibTeX's author separator; split only outside brace groups.
 out=[];depth=0;last=0;i=0
 while i<len(s):
  if s[i]=='{':depth+=1
  elif s[i]=='}':depth=max(0,depth-1)
  if depth==0 and s[i:i+5].lower()==' and ':out.append(s[last:i]);i+=5;last=i;continue
  i+=1
 out.append(s[last:]);return out

def ids(raw,entry=None):
 entry=entry or {}; d=[]; a=[]
 if entry.get('doi'):d += re.findall(r'10\.\d{4,9}/[^\s{}<>"\\]+',entry['doi'],re.I)
 d+=re.findall(r'(?i)(?:doi\.org/|doi\s*:\s*|doi\s*=\s*\{)(10\.\d{4,9}/[^\s{}<>"\\]+)',raw)
 for match in re.finditer(r'(?i)(?:arxiv\.org/(?:abs|pdf|html)/|arxiv\s*:\s*)([a-z][a-z.\-]+/\d{7}(?:v\d+)?|\d{4}\.\d{4,5}(?:v\d+)?)',raw):a.append(match.group(1).lower())
 d=[x.lower().rstrip('.,;)]') for x in d];a=[re.sub(r'v\d+$','',x) for x in a];return (list(dict.fromkeys(d))[:1],list(dict.fromkeys(a))[:1])

records=[];unparsed=[];notes_status=collections.Counter();entries_total=collections.Counter();unmatched_cites=[];allknown=collections.defaultdict(list);structured_names=[]

def rec(slug,key,raw,authors,title,year,kind,entry=None):
 display=plain(title);yy=re.search(r'\b(?:18|19|20)\d{2}\b',str(year));year=yy.group() if yy else ''
 ds,ars=ids(raw,entry);author_struct=[a for a in authors if a];record={'note':slug,'key':key,'authors':author_struct,'title':display,'year':year,'doi':ds,'arxiv':ars,'kind':kind,'publication_type':entry.get('ENTRYTYPE','unknown') if entry else 'unknown','raw':raw[:1300]}
 if not record['title'] and not (ds or ars):record['title']=plain(raw)[:160]
 if ('kravatskiy2026slop' in key.lower() or ('ai led research on small and large open problems' in norm(display) and ('slop' in norm(display)))):return
 records.append(record);entries_total[kind]+=1

# Expand local input files if present. For sparse checkout, missing inputs are tracked.
def loadtex(p,seen=None):
 seen=seen or set()
 if p in seen:return ''
 seen.add(p)
 if not p.exists():return ''
 s=p.read_text(errors='replace')
 def expand(m):
  q=p.parent/m[1];q=q if q.suffix else q.with_suffix('.tex');return loadtex(q,seen) if q.exists() else m[0]
 return re.sub(r'\\(?:input|include)\s*\{([^}]+)\}',expand,s)
texts={slug:loadtex(p) for slug,p in allnotes.items()}
cite_rx=re.compile(r'\\(?:cite\w*|nocite|parencite|textcite|autocite)\*?\s*(?:\[[^\]]*\]\s*){0,2}\{([^}]+)\}')
pending=[]
for slug,p in sorted(allnotes.items()):
 s=texts[slug];bibfiles=re.findall(r'\\bibliography\s*\{([^}]+)\}',s)+re.findall(r'\\addbibresource\s*\{([^}]+)\}',s)
 if bibfiles:
  keys=set(x.strip() for m in cite_rx.finditer(s) for x in m[1].split(','));bibs={};
  for f in ','.join(bibfiles).split(','):
   q=p.parent/f.strip();q=q if q.suffix=='.bib' else q.with_suffix('.bib')
   if not q.exists():unparsed.append((slug,'missing BibTeX',str(f)));continue
   try:
    parser=BibTexParser(common_strings=True,ignore_nonstandard_types=False);db=bibtexparser.loads(q.read_text(errors='replace'),parser=parser)
    for e in db.entries:bibs[e['ID']]=e
   except Exception as e:unparsed.append((slug,'bib parse error',str(e)[:200]));continue
  if '*' in keys:keys=set(bibs)
  # BibTeX bibliography only prints cited items. If no keys, record separate scope caveat.
  if not keys:unparsed.append((slug,'no cite keys',''));notes_status['BibTeX no keys']+=1;continue
  missing=keys-set(bibs)
  if missing:unmatched_cites.append((slug,sorted(missing)))
  n0=len(records)
  for key in sorted(keys&set(bibs)):
   e=bibs[key];raw=' '.join(str(v) for v in e.values());auth=e.get('author') or e.get('editor') or ''
   aa=[parse_name(a) for a in split_authors(auth) if a.strip()]
   aa=[a for a in aa if a]
   rec(slug,key,raw,aa,e.get('title',''),e.get('year',''),'bibtex',e)
   structured_names.extend(aa)
  notes_status['BibTeX parsed']+=bool(len(records)>n0)
 elif re.search(r'\\begin\{thebibliography\}',s):
  matches=list(re.finditer(r'\\bibitem\s*(?:\[[^\]]*\])?\s*\{([^}]+)\}',s));inline=[]
  for i,m in enumerate(matches):
   end=matches[i+1].start() if i+1<len(matches) else s.find(r'\end{thebibliography}',m.end());end=end if end>=0 else len(s)
   inline.append((m[1],s[m.end():end].strip()))
  if inline:pending.append((slug,'inline',inline));notes_status['inline notes']+=1
  else:unparsed.append((slug,'no bibitems',''))
 else:
  # Manual references: take only explicit bibliography paragraphs or list items.
  h=list(re.finditer(r'\\(?:sub)*section\*?\s*\{(?:References|Reference|Bibliography|Literature cited|Literature|Sources|Primary sources|Primary source)\}',s,re.I));inline=[]
  if h:
   block=s[h[-1].end():];end=re.search(r'\\(?:sub)*section\*?\s*\{|\\end\{document\}',block);block=block[:end.start()] if end else block
   block=re.sub(r'^\s*\\label\{[^}]+\}','',block)
   if re.search(r'\\item\b',block):
    chunks=re.split(r'\\item\s*(?:\[[^\]]*\])?',block)[1:]
   else:chunks=re.split(r'(?m)^\s*(?:\{?\[\}?\d+\{?\]\}?|\\par\s*\\smallskip\s*\\noindent\s*\[[^]]+\]|\[\d+\])\s*',block)[1:]
   for i,z in enumerate(chunks):
    z=re.split(r'\\end\{(?:enumerate|itemize|description)\}',z)[0];z=z.strip()
    if len(z)>12:inline.append((f'manual{i+1}',z))
  if inline:pending.append((slug,'manual',inline));notes_status['manual notes']+=1
  else:unparsed.append((slug,'no explicit parseable bibliography','')); notes_status['unparsed notes']+=1
# Normalize existing structured surnames for the name-prefix parser.
known_surnames={a['surname'] for a in structured_names};known_first={compact(a['g'][0]) for a in structured_names if a['g'] and len(a['g'][0])>1}
known_titles=collections.defaultdict(list)
for z in records:
 if z['authors'] and z['title']:known_titles[z['authors'][0]['surname']].append(norm(z['title']))

badwords=set('a an the of on in for by from with to is are as at which what when where how some new certain note problem problems theorem proof solution report preprint journal proceedings introduction chapter handbook algebra mathematics mathematical analysis stochastic abstract exact general bound bounds random volume part construction conjecture results result estimates classes class finite group groups'.split());particles=set('de der den van von la le da del di al bin du dos das ten ter zu zur zum d el y'.split())

def plausible_name(text):
 text=text.strip(' ,;:.');tokens=text.split();
 if not tokens or len(tokens)>9 or len(text)>90:return None
 a=parse_name(text)
 if not a:return None
 known=a['surname'] in known_surnames
 if not a['g']:
  # Single-surname references only if surname already represented.
  return a if known and len(tokens)==1 else None
 if any(len(compact(t))>1 and compact(t) in badwords and compact(t) not in particles for t in tokens):return None
 # Reject a title phrase, including common title-case strings. Initials or recognized given names anchor the name.
 if any(not (t[0].isupper() or compact(t) in particles) for t in tokens if t):return None
 first=a['g'][0]
 if len(first)==1 or first in known_first or known:return a
 # Unseen full name: two-to-four capitalized tokens, no mathematics/title keywords.
 # Unverified full-name strings are too often title fragments; leave them unresolved.
 return None

def parse_prefix(txt):
 # Every author boundary must be valid; allow comma and 'and' delimiters.
 txt=txt.strip(' ,;:.');txt=re.sub(r'(?i)\bjoint work with\b',' and ',txt);txt=re.sub(r'(?i),?\s+et al\.?\s*$','',txt)
 parts=[x.strip() for x in re.split(r',\s*(?:and\s+)?|\s+(?:and|&)\s+',txt) if x.strip()]
 if not parts or len(parts)>25:return None
 arr=[]
 for x in parts:
  a=plausible_name(x)
  if not a:return None
  arr.append(a)
 return arr

def inline_parts(raw):
 # Whitespace/line breaks can be semantic separators; normalize LaTeX before splitting.
 txt=plain(raw);txt=txt.lstrip(' .;:')
 # Candidate boundaries: comma, semicolon, period after a non-initial or title markup.
 cand=[]
 for m in re.finditer(r',|;|\.(?=\s+[^\s])',txt):
  pos=m.start();part=txt[:pos]
  if m[0]=='.' and re.search(r'(?:^|\s)[A-ZÀ-ÖØ-Þ]\Z',part):continue
  if pos>250:break
  a=parse_prefix(part)
  if a:
   score=len(a)*4+sum(x['surname'] in known_surnames for x in a)*1.5+sum(len(x['g'])>0 for x in a)*.5
   # Prefer first valid maximum prefix, not following title words.
   cand.append((score,-pos,pos+1,a))
 # Directly before emphasis if author list is separated only by line break.
 m=re.search(r'\\(?:emph|textit|textbf|href)\s*\{',raw)
 if m:
  pre=plain(raw[:m.start()]);a=parse_prefix(pre)
  if a and txt.startswith(pre):cand.append((len(a)*4+sum(x['surname'] in known_surnames for x in a)*1.5+len(a)*.5+1000,-len(pre),len(pre),a))
 if not cand:return [],'',txt
 _,_,end,authors=max(cand,key=lambda x:(x[0],x[1]));tail=txt[end:].strip(' ,;:.')
 # Match known titles from structured material (case and punctuation insensitive), when available.
 n=norm(tail);possible=[t for t in known_titles.get(authors[0]['surname'],[]) if len(t)>=8 and (n.startswith(t+' ') or n==t)]
 if possible: title=max(possible,key=len)
 else:
  # Title usually ends at comma, sentence boundary, or marked journal.
  title=re.split(r',\s+|\.\s+|;\s+|\s+\((?:18|19|20)\d{2}\)|\s+arXiv\b',tail,maxsplit=1,flags=re.I)[0].strip()
  if len(title)<5:title=tail[:120]
 return authors,title,txt

for slug,kind,inline in pending:
 for key,raw in inline:
  a,title,txt=inline_parts(raw);year=re.findall(r'\b(?:18|19|20)\d{2}\b',txt);year=year[0] if year else ''
  rec(slug,key,raw,a,title,year,kind)
  if not a:unparsed.append((slug,'inline author ambiguous',txt[:250]))
# Serialize intermediate records for review/audit and later incremental runs.
(base/'records.json').write_text(json.dumps(records,ensure_ascii=False));(base/'unparsed.json').write_text(json.dumps(unparsed,ensure_ascii=False,indent=2));(base/'missing_cites.json').write_text(json.dumps(unmatched_cites,ensure_ascii=False,indent=2))
print('notes',len(allnotes),'status',notes_status,'records',len(records),'by format',entries_total,'references with authors',sum(bool(z['authors']) for z in records),'unparsed',len(unparsed),'missing cite notes',len(unmatched_cites))
