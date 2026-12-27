import Middle
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace WildCycles.Split.Bridge
variable {n m k l i j p q a b z w D h r x y u v : Nat} {G : Game n}
    {P Q X U V A B W Y : Nat → Prop} {f : Nat → Nat}

/-- A position outside A cannot be reused if it or its partner is already taken. -/
def Ban (A W : Nat → Prop) (t : Nat) := ¬A t ∧ (W t ∨ W (mate t))
def Outer (A W : Nat → Prop) (t : Nat) := ¬A t ∧ W t
def Paid (A W : Nat → Prop) (t : Nat) := A t ∧ W t

theorem mono (path : Arc G P l u v) (inc : ∀t,P t → Q t) : Arc G Q l u v := by
  obtain ⟨len,f,rf,rest⟩ := path
  exact ⟨len,f,rf.mapPred inc,rest⟩

theorem singles (size : Picks m U) (cv : Covered D A) (ban : Covered i (Outer A W))
    (miss : ∀x,X x → Covered D (fun t => U t ∧ ¬G.red x t))
    (hx : X x) (hy : X y) (le : 3*D+i+2≤m) (a z : Nat) (ha : A a) :
    ∃v,U v ∧ ¬A v ∧ ¬W v ∧ v≠a ∧ v≠z ∧ G.red x v ∧ G.red v y := by
  obtain ⟨v,hv,safe⟩ := has_extra size
    (((((one_cover z).add (miss _ hy)).add (miss _ hx)).add ban).add cv) (by omega)
  have na : ¬A v := fun h => safe (.inr h)
  refine ⟨v,hv,na,fun e => safe (.inl (.inr ⟨na,e⟩)),fun e => na (e.symm ▸ ha),
    fun e => safe (.inl (.inl (.inl (.inl e)))),?_,?_⟩
  · exact Classical.byContradiction (fun e => safe (.inl (.inl (.inr ⟨hv,e⟩))))
  exact G.rsymm _ _ (Classical.byContradiction (fun e => safe (.inl (.inl (.inl (.inr ⟨hv,e⟩))))))

def Suitable (G : Game n) (U A W : Nat → Prop) (x y a z v : Nat) :=
  U v ∧ U (mate v) ∧ ¬A v ∧ ¬W v ∧ ¬W (mate v) ∧
  v≠a ∧ v≠z ∧ mate v≠a ∧ mate v≠z ∧ G.red x v ∧ G.red y (mate v)

/-- Count oriented choices from their first vertices. We allow their partners
to be in A. This is what makes a failed pair useful in the next step. -/
theorem options (size : Picks m U) (cv : Covered D A) (ban : Covered (2*i+1) (Ban A W))
    (miss : ∀x,X x → Covered D (fun t => U t ∧ ¬G.red x t))
    (mates : Covered k (fun t => U t ∧ ¬U (mate t)))
    (hx : X x) (hy : X y) (le : k+3*D+2*i+6≤m) (a z : Nat) (ha : A a) :
    Picks 2 (Suitable G U A W x y a z) := by
  let C := ((one_cover z).add (one_cover (mate z))).add (one_cover (mate a))
  have choices := drop_set (p:=2) size
    (((((C.add ((miss _ hy).map mate)).add (miss _ hx)).add mates).add ban).add cv) (by omega)
  apply picks_mono choices (Nat.le_refl _)
  rintro v ⟨hv,safe⟩
  have na : ¬A v := fun h => safe (.inr h)
  have good : ¬Ban A W v := fun h => safe (.inl (.inr h))
  have hm : U (mate v) := Classical.byContradiction (fun e => safe (.inl (.inl (.inr ⟨hv,e⟩))))
  have fresh : ¬((v=z ∨ v=mate z) ∨ v=mate a) :=
    fun e => safe (.inl (.inl (.inl (.inl (.inl e)))))
  refine ⟨hv,hm,na,fun e => good ⟨na,.inl e⟩,fun e => good ⟨na,.inr e⟩,
    fun e => na (e.symm ▸ ha),fun e => fresh (.inl (.inl e)),?_,?_,?_,?_⟩
  · intro e;apply fresh;right;rw [←e,mate_back]
  · intro e;apply fresh;left;right;rw [←e,mate_back]
  · exact Classical.byContradiction (fun e => safe (.inl (.inl (.inl (.inr ⟨hv,e⟩)))))
  exact Classical.byContradiction (fun e => safe
    (.inl (.inl (.inl (.inl (.inr ⟨mate v,⟨hm,e⟩,mate_back v⟩))))))

/-- The extra count r records exactly the clique vertices moved into a gap. -/
def Piece (G : Game n) (U A W : Nat → Prop) (x y a z l : Nat) :=
  ∃Y r u v, (∀t,Y t → U t) ∧ Sep Y W ∧ ¬Y a ∧ ¬Y z ∧
    Covered 2 (Ban A Y) ∧ Covered l (Outer A Y) ∧ Picks r (Paid A Y) ∧ Covered r (Paid A Y) ∧
    Arc G Y (l+r) u v ∧ G.red x u ∧ G.red v y

theorem short (bd : ∀t,U t → t<n) (size : Picks m U) (cv : Covered D A)
    (ban : Covered i (Outer A W)) (miss : ∀x,X x → Covered D (fun t => U t ∧ ¬G.red x t))
    (hx : X x) (hy : X y) (le : 3*D+i+2≤m) (a z : Nat) (ha : A a) :
    Piece G U A W x y a z 1 := by
  obtain ⟨v,hv,na,free,va,vz,left,right⟩ := singles size cv ban miss hx hy le a z ha
  let Y := fun t => t=v
  refine ⟨Y,0,v,v,by intro t e;unfold Y at e;subst t;exact hv,by intro t e;unfold Y at e;subst t;exact free,va.symm,vz.symm,?_,restrict_cov (one_cover v) (fun _ h => h.2),
    ⟨id,by intro i hi;omega,by intro i j hi;omega⟩,?_,Arc.one (bd _ hv) rfl,left,right⟩
  · apply restrict_cov ((one_cover v).add (one_cover (mate v)))
    rintro t ⟨_,e|e⟩
    · exact .inl e
    unfold Y at e;right;rw [←e,mate_back]
  refine ⟨id,?_⟩
  rintro t ⟨h,e⟩;unfold Y at e;subst t;exact False.elim (na h)

theorem matched (bd : ∀t,U t → t<n) (s : Suitable G U A W x y a z v) (h : ¬A (mate v)) :
    Piece G U A W x y a z 2 := by
  obtain ⟨hv,hw,na,nv,nw,va,vz,wa,wz,xv,yw⟩ := s
  let Y := fun t => t=v ∨ t=mate v
  have edge := (G.pair (bd _ hv) (bd _ hw) (has_mate _)).1
  refine ⟨Y,0,v,mate v,?_,?_,?_,?_,?_,restrict_cov ((one_cover v).add (one_cover (mate v))) (fun _ t => t.2),⟨id,by intro i hi;omega,by intro i j hi;omega⟩,?_,
    Arc.two (bd _ hv) (bd _ hw) (has_mate _).2 (.inl rfl) (.inr rfl) edge,xv,G.rsymm _ _ yw⟩
  · rintro _ (rfl|rfl) <;> assumption
  · rintro _ (rfl|rfl) <;> assumption
  · exact fun g => g.elim va.symm wa.symm
  · exact fun g => g.elim vz.symm wz.symm
  · apply restrict_cov ((one_cover v).add (one_cover (mate v)))
    rintro t ⟨_,e|e|e⟩
    · exact e
    · right;rw [←e,mate_back]
    exact .inl (mate_inj e)
  refine ⟨id,?_⟩
  rintro _ ⟨p,rfl|rfl⟩ <;> contradiction
end WildCycles.Split.Bridge
