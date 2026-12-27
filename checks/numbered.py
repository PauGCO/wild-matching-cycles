"""Transcribe numbered proof graphs into kernel-checked Lean proofs.
Proofs are indexed from zero. Each split references only earlier nodes.
Every number on an edge, every witness and every hypothesis required by
the root are checked here independently of the search software.
"""
import sys
from pathlib import Path
from collections import Counter
import itertools as it
here=Path(__file__).resolve().parent
def save(name,code):
 f=here.parent/'src'/(name+'.lean')
 if '--write' in sys.argv:f.write_text(code)
 elif f.read_text()!=code:raise ValueError(f'File mismatch for {name}')
def e(c,a,b):return (c.lower(),min(a,b),max(a,b))
def nm(w):return 'e'+w[0]+chr(97+w[1])+chr(97+w[2])
def args(req):return ''.join(' '+nm(x) for x in sorted(req))
def sig(req):return ''.join(f' ({nm(x)} : P.{x[0]} {x[1]} {x[2]})' for x in sorted(req))
def pp(c,a,b):return nm(e(c,a,b)) if a<b else f'(P.{c}s {nm(e(c,a,b))})'
class Gen:
 def __init__(self,m,title,prop):
  self.m=m;self.n=m+4
  self.s=11 if m==10 else 12
  self.D=4 if m==10 else 5
  self.title=title;self.prop=prop
  self.ns='WildCycles.Table.'+title
  self.top='set_option autoImplicit false\nset_option maxHeartbeats 32000000\nset_option maxRecDepth 8192\nnamespace '+self.ns+f'\nvariable (P : Desk {self.n} {self.m} {self.s} {self.D})\n'
  if m==13:self.top=self.top.replace('P : Desk','P : OddDesk')
  self.bot=f'end {self.ns}\n';self.pref=title+'Proof';self.name=self.pref+'Rules'
  self.rules={};self.hist=Counter();self.table={};self.tops=[];self.count=0;self.leaves=0
 def node(self,key,req,ch=()):
  key=key,tuple(ch)
  if key not in self.table:
   i=len(self.table); self.table[key]=i;self.nodes.append((key[0],key[1],frozenset(req)))
  i=self.table[key];self.hist[i]+=1;return i
 def leaf(self,line,parent):
  self.leaves+=1
  if line[0]=='D':
   x,*vs=[ord(c)-97 for c in line[1:]]
   vs.sort()
   assert self.m<=x<self.n and len(vs)==len(set(vs))==1+self.D and 0<=min(vs)<=max(vs)<self.m
   name='deg'+str(x)+'_'+'_'.join(map(str,vs))
   req={e('b',x,t) for t in vs}
   term=('forbid6odd P ' if self.m==13 else f'forbid{self.D+1} P ')+str(x)+' '+' '.join(map(str,vs))+(self.D+3)*' (by decide)'+' '+' '.join(pp('b',x,t) for t in vs)
  elif line[0]=='X':
   b,a,v=map(int,line.split()[1:])
   assert len(set((a,b,v)))==3 and 0<=min(a,b,v)<=max(a,b,v)<self.n
   name=f'bad{a}_{b}_{v}';req={e(c,b,t) for c in 'rb' for t in (a,v)}
   term=f'P.one {b} {a} {v}'+6*' (by decide)'+' '+' '.join(pp(c,b,u) for u in (a,v) for c in 'rb')
  else:
   c=line[0].lower();w=line[1:]
   assert c in ('r','b') and len(set(w))==len(w)==(self.m+1 if c=='b' else self.s)
   w=min(y[i:]+y[:i] for y in (w,w[::-1]) for i in range(len(w)))
   vs=[ord(q)-97 for q in w]; assert min(vs)>=0 and max(vs)<self.n
   k=len(vs);code=sum((j+1)<<(4*t) for j,t in enumerate(vs))
   path=list(zip(vs,vs[1:]+vs[:1]))
   req={e(c,a,b) for a,b in path}
   name='cy'+c+w
   term=f'P.n{c} (fast{k} (n:={self.n}) (E:=P.{c}) {code} '+' '.join(map(str,vs))+' rfl'*k+' '+' '.join(pp(c,a,b) for a,b in path)+')'
  self.rules[name]=f'theorem {name}{sig(req)} : False :=\n  {term}\n'
  return self.node(name,req)
 def parse(self,line,refs):
  if line[0] in 'XRBD':return self.leaf(line,None)
  if line[0]=='M':
   a,*cs=map(int,line.split()[1:])
   assert 0<=a<self.n and (a<self.m or self.n%2==0 or self.m<a<self.n-1)
   assert len(cs)==self.n-1 and 0<=min(cs)<=max(cs)<len(refs)
   drops=[(e('r',a,b),e('b',a,b)) for b in range(self.n) if b!=a]
   kids=[refs[t] for t in cs]
   command='star'+str(a)
   if command not in self.rules:
    others=[b for b in range(self.n) if b!=a]
    body=f'theorem {command}'+''.join(f'\n    (h{b} : P.r {min(a,b)} {max(a,b)} → P.b {min(a,b)} {max(a,b)} → False)' for b in others)+' : False := by\n'
    body+=f'  obtain ⟨j,hi,ne,r,b⟩ := P.matched {a} (by decide)\n'
    body+='  have cases : '+' ∨ '.join('j='+str(b) for b in others)+' := by omega\n  rcases cases with '+'|'.join(['rfl']*len(others))+'\n'
    body+=''.join(f'  · exact h{b} '+('r b' if b>a else '(P.rs r) (P.bs b)')+'\n' for b in others)
    self.rules[command]=body
  else:
   a,b,f,g=map(int,line.split()); assert 0<=a<b<self.n
   assert 0<=min(f,g)<=max(f,g)<len(refs)
   kids=[refs[f],refs[g]]; drops=[(e(c,a,b),) for c in 'rb']
   command=f'fork{a}_{b}'
   self.rules[command]=f'theorem {command} (l : P.r {a} {b} → False) (r : P.b {a} {b} → False) : False :=\n  (P.casesAt {a} {b} (by decide) (by decide) (by decide)).elim l r\n'
  req=set().union(*(self.nodes[k][2]-set(d) for k,d in zip(kids,drops)))
  return self.node(command,req,[(k,d) for k,d in zip(kids,drops)])
 def load(self):
  self.nodes=[]
  for file in sorted((here/self.title.lower()).glob('*.tree')):
   m=self.m
   roots=list(map(int,file.stem.split('-')))
   assert len(roots)==len(set(roots))==self.D and roots[0]==0 and 0<=min(roots)<max(roots)<self.m
   refs=[];lines=file.read_text().splitlines();stat=Counter()
   for line in lines:
    refs.append(self.parse(line,refs))
    stat[line[0] if line[0].isalpha() else 'split']+=1
   root=refs[-1]
   expected={e('b',a,(a+1)%m):f'(h {a} (by decide))' for a in range(m)}
   expected[e('b',m-1,0)]=f'(P.bs (h {m-1} (by decide)))'
   expected.update({e('b',m,a):f'(P.bs e{j})' for j,a in enumerate(roots)})
   req=self.nodes[root][2];assert req<=expected.keys(),(file,req-expected.keys())
   self.tops.append((roots,root,expected))
   print(file.name,len(lines),dict(stat))
  assert len(self.tops)>=1
  print(f'm={self.m}, {self.leaves} witness nodes before merging, {len(self.nodes)} distinct nodes, {len(self.rules)} rules')
 def modules(self,items,count,base,dep):
  names=[]
  for i in range(count):
   name=f'{base}{i:02}';names.append(name)
   save(name,dep+self.top+''.join(items[len(items)*i//count:len(items)*(i+1)//count])+self.bot)
  return ''.join(f'import {name}\n' for name in names)
 def generate(self):
  self.load()
  baseimports=self.modules(list(self.rules.values()),1+len(self.rules)//370,self.name,'import Tags'+self.title+'XI\n')
  save(self.name,baseimports)
  defs=[];terms=[];cost=[]
  for i,(command,subs,req) in enumerate(self.nodes):
   if not subs:
    term=command+' P'+args(req);w=1
   else:
    w=1+sum(cost[k] for k,d in subs)
    term=command+' P'+''.join('\n    (fun '+' '.join(nm(j) if j in self.nodes[k][2] else '_' for j in d)+' => '+terms[k]+')' for k,d in subs)
   if subs and (w>=72 or (w>=4 and self.hist[i]>1) or i in {v[1] for v in self.tops}):
    name=f'piece{i}'
    defs.append((name,f'theorem {name}{sig(req)} : False :=\n  {term}\n'))
    term=name+' P'+args(req);w=1
   terms.append(term);cost.append(w)
  import re
  names={};ranks={};layers={}
  for name,defn in defs:
   children=set(re.findall(r'piece\d+',defn))-{name}
   rank=1+max([ranks[k] for k in children] or [-1])
   ranks[name]=rank;layers.setdefault(rank,[]).append((name,defn,children))
  for rank,nodes in layers.items():
   count=max(1,(sum(len(d) for _,d,_ in nodes)+175999)//176000)
   for i in range(count):
    sub=nodes[len(nodes)*i//count:len(nodes)*(i+1)//count]
    mod=f'{self.pref}L{rank:02}P{i:02}'
    deps={names[k] for _,_,children in sub for k in children} or {self.name}
    save(mod,''.join('import '+x+'\n' for x in sorted(deps))+self.top+''.join(d for _,d,_ in sub)+self.bot)
    for name,_,_ in sub:names[name]=mod
  tops=''.join('import '+mod+'\n' for mod in sorted(set(names[f'piece{r}'] for _,r,_ in self.tops)))+self.top
  for roots,r,exp in self.tops:
   label='_'.join(map(str,roots[1:]));args0=' '.join(map(str,roots[1:]))
   tops+=f'theorem contacts{label} : {self.prop} {args0} := by\n  intro P h' + ''.join(' e'+str(i) for i in range(len(roots))) + f'\n  exact piece{r} P'+''.join(' '+exp[k] for k in sorted(self.nodes[r][2]))+'\n'
  save(self.pref+'All',tops+self.bot)
  print(f'{len(defs)} intermediate lemmas, {len(set(names.values()))} proof modules.')
if not __debug__:raise RuntimeError('Run without -O')
if __name__=='__main__':
 Gen(10,'Eleven','Quad10').generate()
 Gen(12,'Twelve','Quint12').generate()
 Gen(13,'LastOdd','Quint13').generate()
