import CloseXVI
import OffersXV
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace WildCycles.Finish
open Split Critical Degree
variable {n m k i j x y a b r v z : Nat} {G : Game n} {C : Tour n m G.blue}
  {p q t w l : List Nat} {A P I : Nat → Prop} {d s u : Int}

/-- Permutation-invariant cover with an arbitrary number of paths. -/
def Lay (G : Game n) (A P : Nat → Prop) (p : List Nat) (s : Int) :=
  ∃ k, Deck G A P p k s

theorem Lay.empty : Lay G A P [] 0 := ⟨_,.empty⟩
theorem Lay.move (h : Lay G A P p s) (pe : p.Perm q) : Lay G A P q s :=
  let ⟨k,d⟩ := h; ⟨k,d.perm pe⟩

theorem Lay.add (h : Lay G A P p s) (r : Piece G A P q u) :
    Lay G A P (q++p) (u+s) := by
  obtain ⟨k,d⟩ := h
  exact ⟨_,.put r d⟩

theorem Lay.single (r : Piece G A P q u) : Lay G A P q u := by
  simpa using Lay.empty.add r

theorem Lay.both (l : Lay G A P p s) (r : Lay G A P q u) : Lay G A P (p++q) (s+u) := by
  obtain ⟨_,e⟩ := l
  induction e with
  | empty => simpa
  | put h _ ih => simpa only [List.append_assoc,Int.add_assoc] using ih.add h
  | perm _ e ih => exact ih.move (e.append_right q)

theorem Piece.free (G : Game n) (A : Nat → Prop) (h : P x) : Piece G A P [x] (-1) :=
  ⟨x,x,0,0,_,.inr ⟨h,rfl⟩,.inr ⟨h,rfl⟩,.one _,.refl _,by decide⟩

theorem Piece.anchor (G : Game n) (P : Nat → Prop) (h : A x) : Piece G A P [x] 1 :=
  ⟨x,x,1,1,_,.inl ⟨h,rfl⟩,.inl ⟨h,rfl⟩,.one _,.refl _,by decide⟩

/-- A distinguished free end of a path. -/
def Loose (G : Game n) (A P : Nat → Prop) (p : List Nat) (s : Int) (x : Nat) :=
  P x ∧ ∃ y u f l d, Side A P y u ∧ Run (Link G) x f y ∧
     Lay G A P l d ∧ (f++l).Perm p ∧ s=u-1+d

theorem Loose.move (h : Loose G A P p s x) (pe : p.Perm q) : Loose G A P q s x := by
  obtain ⟨a,y,u,f,l,d,b,r,t,e,z⟩ := h
  exact ⟨a,_,_,_,_,_,b,r,t,e.trans pe,z⟩

theorem Loose.seal (h : Loose G A P p s x) : Lay G A P p s := by
  obtain ⟨a,y,u,f,l,d,b,r,t,e,z⟩ := h
  have one : Piece G A P f (u-1) := ⟨_,_,0,u,_,.inr ⟨a,rfl⟩,b,r,.refl _,by omega⟩
  rw [z]
  exact (t.add one).move e

theorem Loose.single (h : Lay G A P p s) (a : P x) : Loose G A P (x::p) (s-1) x :=
  ⟨a,x,0,[x],p,s,.inr ⟨a,rfl⟩,.one _,h,.refl _,by omega⟩

theorem Loose.collect (h : Loose G A P p s x) (b : Lay G A P q d) :
    Loose G A P (p++q) (s+d) x := by
  obtain ⟨a,y,u,f,l,s0,c,r,t,e,z⟩ := h
  refine ⟨a,_,_,_,_,_,c,r,t.both b,?_,by omega⟩
  rw [←List.append_assoc]
  exact e.append_right q

theorem Loose.extend (h : Loose G A P p s x) (hy : P y) (e : G.red x v) (b : G.red y v) :
    Loose G A P (y::v::p) s y := by
  obtain ⟨_,a,u,f,l,d,c,r,t,pe,z⟩ := h
  exact ⟨hy,a,u,y::v::f,l,d,c,.push (fun _ => b) (.push (fun _ => G.rsymm _ _ e) r),
    t,.cons _ (.cons _ pe),z⟩

theorem Loose.anchor (h : Loose G A P p s x) (ha : A a) (e : G.red x v) (b : G.red a v) :
    Lay G A P (a::v::p) (s+1) := by
  obtain ⟨_,y,u,f,l,d,c,r,t,pe,z⟩ := h
  have one : Piece G A P (a::v::f) u := ⟨a,y,1,u,_,.inl ⟨ha,rfl⟩,c,
    .push (fun _ => b) (.push (fun _ => G.rsymm _ _ e) r),.refl _,by omega⟩
  rw [show s+1=u+d by omega]
  exact (t.add one).move (.cons _ (.cons _ pe))

theorem Loose.join (h : Loose G A P p s x) (g : Loose G A P q d y)
    (e : G.red x v) (b : G.red y v) : Lay G A P (v::(p++q)) (s+d+1) := by
  obtain ⟨_,a,u,f,l,s0,c,r,t,pe,z⟩ := h
  obtain ⟨_,a',u',f',l',d0,c',r',t',pe',z'⟩ := g
  have one : Piece G A P (f ++ (v::f')) (u+u'-1) := by
    refine ⟨a,a',u,u',_,c,c',(r.turn (flipLink G)).concat (y:=a') (x:=v)
      (fun _ => e) (.push (fun _ => G.rsymm _ _ b) r'),?_,rfl⟩
    exact (List.reverse_perm _).append_right _
  rw [show s+d+1=u+u'-1+(s0+d0) by omega]
  apply ((t.both t').add one).move
  apply List.perm_iff_count.mpr
  intro i
  have h1 := List.perm_iff_count.mp pe i
  have h2 := List.perm_iff_count.mp pe' i
  simp only [List.count_cons,List.count_append] at *
  omega

/-- One member has a free end and the other is still an isolated singleton. -/
def Ready (G : Game n) (C : Tour n m G.blue) (A P : Nat → Prop)
    (p : List Nat) (s : Int) :=
  ∃x y l, C.Out x ∧ C.Out y ∧ Wild x y ∧ P y ∧ Loose G A P l (s+1) x ∧ (y::l).Perm p

theorem Ready.move (h : Ready G C A P p s) (e : p.Perm q) : Ready G C A P q s := by
  obtain ⟨_,_,_,a,b,c,d,f,g⟩ := h
  exact ⟨_,_,_,a,b,c,d,f,g.trans e⟩

theorem Ready.seal (h : Ready G C A P p s) : Lay G A P p s := by
  obtain ⟨_,_,_,_,_,_,y,f,g⟩ := h
  have h0 := (Loose.single f.seal y).seal.move g
  simpa using h0

theorem Ready.start (f : Loose G A P p s x) (e : C.Out x) (g : C.Out y) (w : Wild x y)
    (h : P y) : Ready G C A P (y::p) (s-1) :=
  ⟨_,_,_,e,g,w,h,by simpa,.refl _⟩

theorem Ready.fresh (G : Game n) (C : Tour n m G.blue) (A : Nat → Prop)
    (e : C.Out x) (g : C.Out y) (w : Wild x y) (l : P x) (h : P y) :
    Ready G C A P [x,y] (-2) := by
  have init : Loose G A P [y] (-1) y := Loose.single Lay.empty h
  exact Ready.start init g e ⟨w.1.symm,w.2.symm⟩ l

theorem Ready.keep (f : Ready G C A P p s) (b : Lay G A P q d) :
    Ready G C A P (p++q) (s+d) := by
  obtain ⟨_,_,l,a,t,w,h,y,pe⟩ := f
  refine ⟨_,_,l++q,a,t,w,h,?_,?_⟩
  · rw [show s+d+1=s+1+d by omega];exact y.collect b
  exact pe.append_right q


theorem choices (h : Loose G A P l (s+1) x) (g : P y) (pe : (y::l).Perm p) :
    Loose G A P p s x ∧ Loose G A P p s y := by
  constructor
  · have one := h.collect (Lay.single (Piece.free G A g))
    rw [show s+1+ -1=s by omega] at one
    exact one.move ((List.perm_append_comm (l₁:=l) (l₂:=[y])).trans pe)
  have := (Loose.single h.seal g).move pe
  simpa using this

theorem internal_pair (A : Nat → Prop) (h : P x) (g : P y) (a : G.red x v) (b : G.red y v) :
    Lay G A P [x,v,y] (-1) := by
  apply Lay.single
  exact ⟨x,y,0,0,_,.inr ⟨h,rfl⟩,.inr ⟨g,rfl⟩,
    .push (fun _ => a) (.push (fun _ => G.rsymm _ _ b) (.one _)),.refl _,by decide⟩

theorem swap_end (f : Loose G A P p s x)
    (oa : C.Out a) (ob : C.Out b) (w : Wild a b) (pa : P a) (pb : P b)
    (hit : G.red x (C.v i)) (one : Offer G C a b i) :
    Ready G C A P (C.v i::a::b::p) (s-1) := by
  rcases one with e|e
  · apply (Ready.start (f.extend pa hit e) oa ob w pb).move
    apply List.perm_iff_count.mpr;intro j;simp only [List.count_cons];omega
  apply (Ready.start (f.extend pb hit e) ob oa ⟨w.1.symm,w.2.symm⟩ pa).move
  apply List.perm_iff_count.mpr;intro j;simp only [List.count_cons];omega

/-- Process one additional pair. Cross-join through either exposed member,
or connect the two new members and retain the original available pair. -/
theorem Ready.step (f : Ready G C A P p s) (no : ¬ Has n (m+1) G.blue)
    (oa : C.Out a) (ob : C.Out b) (w : Wild a b) (pa : P a) (pb : P b)
    (many : Picks k I) (bd : ∀u,I u → u<m) (dense : m<3*k) :
    ∃ i,I i ∧ Ready G C A P (C.v i::a::b::p) (s-1) := by
  obtain ⟨x,y,l,ox,oy,pair,py,free,pe⟩ := f
  rcases two_offers no ox oy oa ob pair w many bd dense with ⟨i,hi,hit,pick⟩ | ⟨i,hi,lft,rgt⟩
  · have both := choices free py pe
    rcases hit with h|h
    · exact ⟨i,hi,swap_end both.1 oa ob w pa pb h pick⟩
    exact ⟨i,hi,swap_end both.2 oa ob w pa pb h pick⟩
  have old : Ready G C A P p s := ⟨x,y,l,ox,oy,pair,py,free,pe⟩
  have done := old.keep (internal_pair A pa pb lft rgt)
  refine ⟨i,hi,?_⟩
  rw [show s-1=s+ -1 by omega]
  apply done.move
  apply List.perm_iff_count.mpr;intro j;simp only [List.count_cons,List.count_append,List.count_nil];omega

#print axioms Finish.Loose.join
#print axioms Finish.Loose.anchor
#print axioms Finish.Ready.step
end WildCycles.Finish
