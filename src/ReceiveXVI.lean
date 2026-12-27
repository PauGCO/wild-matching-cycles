import StockXVI
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace WildCycles.Finish
open Split Critical Degree
variable {n m k i j x y a b r v z : Nat} {G : Game n} {C : Tour n m G.blue}
  {p q t w l : List Nat} {A P I F : Nat → Prop} {d s u : Int}

/-- A lower bound on the balance of a path decomposition. -/
def Room (G : Game n) (A P : Nat → Prop) (p : List Nat) (s : Int) :=
  ∃ d,s≤d ∧ Lay G A P p d

theorem Room.move (f : Room G A P p s) (pe : p.Perm q) : Room G A P q s :=
  let ⟨_,h,b⟩ := f; ⟨_,h,b.move pe⟩

theorem Room.close (H : Gate G A P) (f : Room G A P p s) (pos : 0≤s)
    (nod : p.Nodup) (bd : ∀u∈p,u<n) (big : 3≤p.length) : Has n p.length G.red := by
  obtain ⟨d,h,_,t⟩ := f
  exact t.close H (by omega) nod bd big

/-- An outside endpoint that can be used via v. It may be an unassigned
anchor, a free ordinary vertex or the exceptional end after a transfer.
Its far end is the only one that must be classified. -/
def Receives (G : Game n) (A P : Nat → Prop) (p : List Nat) (s : Int) (v : Nat) :=
  ∃x y u f l d, G.red x v ∧ Side A P y u ∧ Run (Link G) x f y ∧
     Lay G A P l d ∧ (f++l).Perm p ∧ s≤u-1+d

theorem Loose.receives (f : Loose G A P p s x) (h : G.red x v) :
    Receives G A P p s v := by
  obtain ⟨_,_,_,_,_,_,a,b,c,e,z⟩ := f
  exact ⟨_,_,_,_,_,_,h,a,b,c,e,by omega⟩

theorem Receives.anchor (f : Lay G A P p s) (ha : A a) (hit : G.red a v) :
    Receives G A P (a::p) s v :=
  ⟨a,a,1,[a],p,s,hit,.inl ⟨ha,rfl⟩,.one _,f,.refl _,by omega⟩

theorem Receives.move (f : Receives G A P p s v) (pe : p.Perm q) :
    Receives G A P q s v := by
  obtain ⟨_,_,_,_,_,_,h,a,b,c,e,g⟩ := f
  exact ⟨_,_,_,_,_,_,h,a,b,c,e.trans pe,g⟩

theorem Receives.attach (h : Receives G A P p s v) (g : Loose G A P q d y)
    (b : G.red y v) : Room G A P (v::(p++q)) (s+d+1) := by
  obtain ⟨x,a,u,f,l,s0,e,c,r,t,pe,z⟩ := h
  obtain ⟨_,a',u',f',l',d0,c',r',t',pe',z'⟩ := g
  have one : Piece G A P (f ++ (v::f')) (u+u'-1) := by
    refine ⟨a,a',u,u',_,c,c',(r.turn (flipLink G)).concat (y:=a') (x:=v)
      (fun _ => e) (.push (fun _ => G.rsymm _ _ b) r'),?_,rfl⟩
    exact (List.reverse_perm _).append_right _
  refine ⟨u+u'-1+(s0+d0),by omega,?_⟩
  apply ((t.both t').add one).move
  apply List.perm_iff_count.mpr
  intro i
  have h1 := List.perm_iff_count.mp pe i
  have h2 := List.perm_iff_count.mp pe' i
  simp only [List.count_cons,List.count_append] at *
  omega

/-- An external hit suffices, or both members of the available pair
can be joined without an external hit. -/
def Adequate (G : Game n) (C : Tour n m G.blue) (I F : Nat → Prop) :=
  Covered 1 (fun i => I i ∧ ¬F i) ∨
  ∃x y, C.Out x ∧ C.Out y ∧ Wild x y ∧ ∀i,I i → Offer G C x y i → F i

theorem Adequate.pick (a0 : Adequate G C I F) (no : ¬ Has n (m+1) G.blue)
    (ox : C.Out x) (oy : C.Out y) (pair : Wild x y)
    {J : Nat → Prop} (sub : ∀i,J i → I i) (many : Picks (m/3+1) J)
    (bd : ∀i,J i → i<m) :
    (∃i,J i ∧ F i ∧ Offer G C x y i) ∨
    (∃i,J i ∧ G.red x (C.v i) ∧ G.red y (C.v i)) := by
  rcases a0 with miss|⟨a,b,oa,ob,w,valid⟩
  · apply one_missing no ox oy pair many bd (by omega)
    intro i j fi fj ne
    apply Classical.byContradiction;intro fail
    obtain ⟨f,cov⟩ := miss
    obtain ⟨l,hl,e⟩ := cov i ⟨sub _ fi,fun t => fail (.inl t)⟩
    obtain ⟨r,hr,h⟩ := cov j ⟨sub _ fj,fun t => fail (.inr t)⟩
    exact ne (e.symm.trans ((congrArg f (show l=r by omega)).trans h))
  rcases two_offers no oa ob ox oy w pair many bd (by omega) with ⟨i,hi,e,h⟩|done
  · exact .inl ⟨i,hi,valid _ (sub i hi) e,h⟩
  exact .inr done

/-- A plan for a final contact on i. Conditions on the rest of the board
are checked later and can depend on the exact connector set. -/
def Last (G : Game n) (A P : Nat → Prop) (p : List Nat) (s : Int) (v : Nat) (tag : Prop) :=
    Lay G A P (v::p) (s+1) ∨ (tag ∧ ∃ x,Loose G A P p s x ∧ G.red x v)

theorem Ready.pay (f : Ready G C A P p s) (no : ¬ Has n (m+1) G.blue)
    (usable : Adequate G C I F) {J : Nat → Prop} (sub : ∀i,J i → I i)
    (many : Picks (m/3+1) J) (bd : ∀i,J i → i<m) :
    ∃i,J i ∧ Last G A P p s (C.v i) (F i) := by
  obtain ⟨x,y,l,ox,oy,pair,py,free,pe⟩ := f
  rcases usable.pick no ox oy pair sub many bd with ⟨i,hi,ok,hit⟩|⟨i,hi,hx,hy⟩
  · have both := choices free py pe
    refine ⟨_,hi,.inr ⟨ok,?_⟩⟩
    rcases hit with e|e
    · exact ⟨x,both.1,e⟩
    exact ⟨y,both.2,e⟩
  have g := (free.extend py hx hy).seal
  exact ⟨_,hi,.inl (g.move ((List.Perm.swap _ _ _).trans (.cons _ pe)))⟩

theorem Last.realize {tag : Prop} (fin : Last G A P p s v tag)
    (rest : Room G A P q d) (take : tag → Receives G A P q d v) :
    Room G A P (v::(p++q)) (s+d+1) := by
  rcases fin with h|⟨ok,x,g,e⟩
  · obtain ⟨z,hz,b⟩ := rest
    exact ⟨s+1+z,by omega,h.both b⟩
  rw [show s+d+1=d+s+1 by omega]
  exact ((take ok).attach g e).move (.cons _ List.perm_append_comm)

#print axioms Finish.Receives.attach
#print axioms Finish.Adequate.pick
#print axioms Finish.Ready.pay
#print axioms Finish.Last.realize
end WildCycles.Finish
