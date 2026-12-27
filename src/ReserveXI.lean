import FinishXI
set_option autoImplicit false
set_option maxHeartbeats 6200000
namespace WildCycles.Folds
open Split Critical Degree
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}

variable {I : Nat → Prop} {F N : Nat → Nat → Prop} {e : Nat → Nat}

theorem reserve (H : PairedRing (G:=G) c) (size : n=m+k)
    (top : ∀u,c.Out u → Covered D (Mask G c u))
    (rf : Row c.Out k f) (ac : Count r A) (sub : ∀a,A a → InTour c a)
    (hk : 2≤k) (room : r+j<k) (space : k+2*D+2*(r+j)≤m+3) :
    ∃g,Units G (InTour c) A g j ∧ Booked G f g r j := by
  obtain ⟨e,cv⟩ := ac.2
  induction j with
  | zero =>
    exact ⟨id,⟨fun _ h => h.bd,sub,⟨by intro i h;omega,by intro i l h;omega⟩,
      by intro i l h;omega⟩,by intro i h;omega⟩
  | succ j ih =>
    obtain ⟨g,B,bk⟩ := ih (by omega) (by omega)
    let v := fun i => if i<r then e i else g (i-r)
    have hx := rf.mem (r+j) (by omega)
    have hy := rf.mem (r+j+1) room
    have ne : f (r+j)≠f (r+j+1) := by
      intro eq;have := rf.inj (r+j) (r+j+1) (by omega) room eq;omega
    obtain ⟨a,ha,hm,l,rgt,free⟩ := choose_pair (i:=r+j) c H (by omega) hk hx hy ne
      (top _ hx) (top _ hy) (by omega) v
    have off : ∀u,A u → a≠u ∧ u≠mate a := by
      intro u h
      obtain ⟨i,hi,rfl⟩ := cv _ h
      have z := free i (by omega)
      unfold v at z;rw [if_pos hi] at z
      exact ⟨z.1,z.2.2⟩
    have out : ∀i,i<j → a≠g i ∧ a≠mate (g i) ∧ g i≠mate a := by
      intro i hi
      have z := free (r+i) (by omega)
      unfold v at z;rw [if_neg (by omega),show r+i-r=i by omega] at z
      exact z
    let h := fun i => if i<j then g i else a
    refine ⟨h,⟨B.bd,sub,⟨?_,?_⟩,?_⟩,?_⟩
    · intro i hi;unfold h;split
      · exact B.size.mem _ (by omega)
      exact ⟨ha,hm,fun u => (off _ u).1 rfl,fun u => (off _ u).2 rfl⟩
    · intro i l hi hl;unfold h;split <;> split
      · exact B.size.inj _ _ (by omega) (by omega)
      · exact fun eq => False.elim ((out _ (by omega)).1 eq.symm)
      · exact fun eq => False.elim ((out _ (by omega)).1 eq)
      omega
    · intro i l hi hl;unfold h;split <;> split
      · exact B.apart _ _ (by omega) (by omega)
      · exact (out _ (by omega)).2.2
      · exact (out _ (by omega)).2.1
      exact (has_mate _).2
    intro i hi;unfold h;split
    · exact bk _ (by omega)
    rw [show i=j by omega]
    exact ⟨l,G.rsymm _ _ rgt⟩

theorem internal_even (pp : Count k P) (intern : ∀v,P v → P (mate v)) : k%2=0 := by
  suffices next : ∀b k,k≤b → ∀P,Count k P → (∀v,P v → P (mate v)) → k%2=0 from
    next k k (Nat.le_refl _) P pp intern
  intro b
  induction b with
  | zero => intro k h;omega
  | succ b ih =>
    intro k h P K int
    by_cases tiny : k=0
    · omega
    obtain ⟨a,ha⟩ := first_at K.1 (by omega)
    let Q := fun u => u=a ∨ u=mate a
    have pair : Count 2 Q := (Count.single a).sum (Count.single (mate a))
      (by rintro _ rfl eq;exact (has_mate _).2 eq)
    have sub : ∀u,Q u → P u := by rintro _ (rfl|rfl);exact ha;exact int _ ha
    have two : 2≤k := by
      apply Nat.le_of_not_gt;intro lt
      obtain ⟨_,u,f⟩ := has_extra pair.1 K.2 lt
      exact f (sub _ u)
    have z := ih (k-2) (by omega) _ ((show Count (2+(k-2)) P by
      rw [show 2+(k-2)=k by omega];exact K).split pair sub) (by
        intro u hu;refine ⟨int _ hu.1,fun p => hu.2 ?_⟩
        rcases p with eq|eq
        · exact .inr (by rw [←eq,mate_back])
        exact .inl (by rw [←mate_back u,eq,mate_back]))
    omega


theorem missed (hx : c.Out x) (cap : Covered D (Mask G c x)) :
    Covered D (Avoid G (InTour c) x) := by
  apply restrict_cov (cap.map c.v)
  rintro _ ⟨⟨i,hi,rfl⟩,h⟩
  exact ⟨i,⟨hi,(G.cover _ _ hx.1 (c.bound _ hi) (hx.2 _ hi)).resolve_left h⟩,rfl⟩

theorem save_if_internal (H : PairedRing (G:=G) c)
    (top : ∀u,c.Out u → Covered D (Mask G c u))
    (no : ¬∃u,c.Out u ∧ Covered (D-1) (Avoid G (InTour c) u)) :
    ∀v,InTour c v → InTour c (mate v) := by
  rintro _ ⟨i,hi,rfl⟩
  apply Classical.byContradiction;intro off
  have x : c.Out (mate (c.v i)) := ⟨H _ hi,fun j hj e => off ⟨j,hj,e.symm⟩⟩
  have a := G.pair (c.bound _ hi) x.1 (has_mate _)
  have e : Mask G c (mate (c.v i)) i := ⟨hi,G.bsymm _ _ a.2⟩
  apply no
  refine ⟨_,x,?_⟩
  apply restrict_cov (((top _ x).erase e).map c.v)
  rintro _ ⟨⟨l,hl,rfl⟩,h⟩
  refine ⟨l,⟨⟨hl,(G.cover _ _ x.1 (c.bound _ hl) (x.2 _ hl)).resolve_left h⟩,?_⟩,rfl⟩
  intro eq;subst l;exact h (G.rsymm _ _ a.1)

theorem last_gap (size : Count m U) (out : Picks k X) (pos : 2≤k) (hd : 1≤D)
    (cap : ∀u,X u → Covered D (Avoid G U u))
    (room : L+2*D≤m+1)
    (balance : m<L+2*D → m%2=0 → m<k*D)
    (inside : (¬∃u,X u ∧ Covered (D-1) (Avoid G U u)) → ∀v,U v → U (mate v)) :
    ∃f,Row X k f ∧ Common G U L (f (k-1)) (f 0) ∧
      (Covered (D-1) (Avoid G U (f 0)) ∨ ∀v,U v → U (mate v)) := by
  have make : ∀a b,X a → X b → a≠b →
      Covered (2*D-1) (fun v => Avoid G U a v ∨ Avoid G U b v) →
      (Covered (D-1) (Avoid G U a) ∨ ∀v,U v → U (mate v)) →
      ∃f,Row X k f ∧ Common G U L (f (k-1)) (f 0) ∧
        (Covered (D-1) (Avoid G U (f 0)) ∨ ∀v,U v → U (mate v)) := by
    intro a b ha hb ne cv opt
    obtain ⟨f,rf,l,r⟩ := ends_row out pos ha hb ne
    refine ⟨f,rf,?_,by rwa [l]⟩
    rw [l,r]
    apply picks_mono (drop_set (p:=L) size.1 cv (by omega)) (Nat.le_refl _)
    rintro u ⟨hu,no⟩
    exact ⟨hu,Classical.byContradiction (fun h => no (.inr ⟨hu,h⟩)),
      Classical.byContradiction (fun h => no (.inl ⟨hu,h⟩))⟩
  by_cases some : ∃u,X u ∧ Covered (D-1) (Avoid G U u)
  · obtain ⟨a,ha,cv⟩ := some
    obtain ⟨b,hb,ne⟩ := has_extra out (one_cover a) (by omega)
    apply make a b ha hb (Ne.symm ne) _ (.inl cv)
    rw [show 2*D-1=D-1+D by omega]
    exact cv.add (cap _ hb)
  have all := inside some
  by_cases easy : L+2*D≤m
  · obtain ⟨a,b,ha,hb,ne⟩ := two_points out pos
    obtain ⟨f,rf,l,r⟩ := ends_row out pos ha hb ne
    exact ⟨f,rf,overlap size.1 (cap _ (rf.mem _ (by omega))) (cap _ (rf.mem _ (by omega)))
      (by omega),.inr all⟩
  have over := balance (by omega) (internal_even size all)
  have large : ∀u,X u → Picks D (Avoid G U u) := by
    intro u hu
    have := (pick_or_cover (D-1) (Avoid G U u)).resolve_right (fun cv => some ⟨_,hu,cv⟩)
    rwa [show D-1+1=D by omega] at this
  apply Classical.byContradiction;intro no
  have dis : ∀u v,X u → X v → u≠v → Sep (Avoid G U u) (Avoid G U v) := by
    intro u v hu hv ne w a b
    apply no
    apply make _ _ hu hv ne _ (.inr all)
    rw [show 2*D-1=D+(D-1) by omega]
    apply restrict_cov ((cap _ hu).add ((cap _ hv).erase b))
    rintro z (h|h)
    · exact .inl h
    by_cases e : z=w
    · exact .inl (e.symm ▸ a)
    exact .inr ⟨h,e⟩
  have too := distinct_supply out (Avoid G U) large dis (Q:=U) (fun _ _ _ a => a.1)
  obtain ⟨_,h,t⟩ := has_extra too size.2 over
  exact t h

#print axioms Folds.reserve
#print axioms Folds.last_gap
end WildCycles.Folds
