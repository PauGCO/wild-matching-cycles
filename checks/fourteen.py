"""Verify the finite proof graphs for (14,14,5) and generate a stream of
ordinary lambda terms. Lean checks the types of every term.
The stream is an intermediate build file, never a proof assumption.
"""
from numbered import Gen,e,here,save
from pathlib import Path
from array import array
from collections import Counter
import sys, gc
def code(z):
 c,a,b=z
 return 324*(c=='b')+18*a+b
def filepair(name,v):
 f=here.parent/'src'/'Derived'
 f.mkdir(parents=True,exist_ok=True)
 (f/(name+'.names')).write_text(''.join(n+'\n' for n in v[0]))
 a=array('H',v[1])
 if sys.byteorder!='little':a.byteswap()
 (f/(name+'.terms')).write_bytes(a.tobytes())
class Make(Gen):
 def __init__(self):
  super().__init__(13,'Fourteen','QuintX')
  self.n=18;self.s=14
  self.ns='WildCycles.Table.Fourteen'
  self.top=self.top.replace('OddDesk 17 13 12 5','Desk 18 13 14 5')
  self.tops=[]
 def node(self,key,req,ch=()):
  i=len(self.nodes)
  for k,_ in ch:self.hist[k]+=1
  self.nodes.append((key,ch,frozenset(req)))
  return i
 def leaf(self,line,parent):
  i=super().leaf(line,parent)
  name=self.nodes[i][0]
  if name.startswith('cy'):self.rules.pop(name,None)
  else:self.rules[name]=self.rules[name].replace('forbid6odd','forbid6')
  return i
 def translate(self,idx,file):
  self.nodes=[];self.hist=Counter()
  roots=list(map(int,file.stem.split('-')))
  assert len(set(roots))==len(roots)==5 and min(roots)==roots[0]==0 and max(roots)<13
  refs=[];stat=Counter()
  for l in file.read_text().splitlines():
   refs.append(self.parse(l,refs));stat[l[0] if l[0].isalpha() else 'split']+=1
  root=refs[-1]
  assert all(self.hist[j] for j in refs[:-1])
  expected={e('b',a,(a+1)%13):f'(h {a} (by decide))' for a in range(13)}
  expected[e('b',12,0)]='(P.bs (h 12 (by decide)))'
  expected.update({e('b',13,a):f'(P.bs e{j})' for j,a in enumerate(roots)})
  assert self.nodes[root][2]<=expected.keys()
  print(file.name,len(refs),dict(stat),flush=True)
  # Inline small branches. Reuse larger repeated proofs as proved lemmas.
  named={};cost=[];pieces=[]
  for i,(command,subs,req) in enumerate(self.nodes):
   w=1+sum(cost[k] for k,d in subs)
   if i==root or (subs and (w>=85 or (w>=3 and self.hist[i]>1))) or (not subs and command.startswith('cy') and self.hist[i]>=4):
    named[i]=f'proof{idx}_{i}'
    pieces.append(i);w=1
   cost.append(w)
  def ident(name):
   return table.setdefault(name,len(table))
  def expr(i,ctx,first=False):
   cmd,subs,req=self.nodes[i]
   if not first and i in named:
    cmd=named[i];subs=()
   if not subs:
    if cmd.startswith('cy'):
     c=cmd[2];vs=[ord(q)-97 for q in cmd[3:]]
     args=[ctx.index(e(c,x,y)) for x,y in zip(vs,vs[1:]+vs[:1])]
     stream.extend([1+(c=='b'),*vs,*args])
    else:
     stream.extend([0,ident(cmd),len(req),*(ctx.index(x) for x in sorted(req))])
   else:
    stream.extend([3,ident(cmd),len(subs)])
    for k,hyp in subs:
     stream.extend([len(hyp),*(code(x) for x in hyp)])
     expr(k,tuple(reversed(hyp))+ctx)
  last='FourteenRules'
  groups=1+len(self.nodes)//17000
  for layer in range(groups):
   mod=f'ProveGroup{idx}_{layer:02}'
   table={};stream=[]
   for i in pieces[len(pieces)*layer//groups:len(pieces)*(layer+1)//groups]:
    req=tuple(sorted(self.nodes[i][2]))
    stream.extend([ident(named[i]),len(req),*(code(x) for x in req)])
    expr(i,tuple(reversed(req)),True)
   assert len(table)<65535
   filepair(mod,(table,stream))
   src=f'import {last}\nimport TermInput\nset_option maxHeartbeats 0\nset_option maxRecDepth 8192\nproveGroup "{mod}"\n'
   save(mod,src)
   last=mod
  name=named[root];label='_'.join(map(str,roots[1:]));args=' '.join(map(str,roots[1:]))
  top=f'theorem contacts{label} : QuintX {args} := by\n  intro P h e0 e1 e2 e3 e4\n  exact {name} P'+''.join(' '+expected[k] for k in sorted(self.nodes[root][2]))+'\n'
  self.tops.append((last,top))
  print(len(pieces),'terms in',groups,'modules',flush=True)
  self.nodes=[];gc.collect()
 def all(self):
  fs=sorted((here/'fourteen').glob('*.tree'))
  assert len(fs)==7
  for i,f in enumerate(fs):self.translate(i,f)
  rules=list(self.rules.values())
  imp=self.modules(rules,1+len(rules)//240,'FourteenRules','import TagsTwelveXI\n')
  prop="""
def QuintX (i j k l : Nat) : Prop :=
  ∀P : Desk 18 13 14 5, (∀a,a<13 → P.b a (step 13 a)) →
    P.b 13 0 → P.b 13 i → P.b 13 j → P.b 13 k → P.b 13 l → False
"""
  save('FourteenRules',imp+self.top+prop+self.bot)
  save('FourteenAll',''.join('import '+m+'\n' for m,t in self.tops)+self.top+''.join(t for m,t in self.tops)+self.bot)
  print(len(rules),'named elementary rules.',self.leaves,'witness nodes.')
if __name__=='__main__':Make().all()
