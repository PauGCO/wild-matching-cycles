import LabelsXVII

/- A small public statement using Fin n. The definitions through Sharp can
   be read on their own. The rest of the file proves the interface theorem. -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace WildCycles.FiniteBoard

abbrev Edges (n : Nat) := Fin n → Fin n → Prop

structure Colouring {n : Nat} (R B : Edges n) : Prop where
  loopless : ∀ x, ¬ R x x ∧ ¬ B x x
  redSymm : ∀ x y, R x y → R y x
  blueSymm : ∀ x y, B x y → B y x
  cover : ∀ x y, x ≠ y → R x y ∨ B x y
  matching : ∀ x y z, R x y → B x y → R x z → B x z → y = z
  maximum : ∀ x y, x ≠ y → (∃ z, R x z ∧ B x z) ∨ ∃ z, R y z ∧ B y z

def successor {m : Nat} (i : Fin m) : Fin m :=
  ⟨(i.val+1) % m, Nat.mod_lt _ (by have := i.isLt; omega)⟩

def Cycle {n : Nat} (m : Nat) (E : Edges n) : Prop :=
  3 ≤ m ∧ ∃ v : Fin m → Fin n,
    (∀ i j, v i = v j → i = j) ∧ ∀ i, E (v i) (v (successor i))

def Sharp (s t n : Nat) : Prop :=
  (∀ R B : Edges n, Colouring R B → Cycle s R ∨ Cycle t B) ∧
  ∀ l, l < n → ∃ R B : Edges l, Colouring R B ∧ ¬ Cycle s R ∧ ¬ Cycle t B

variable {n m s t : Nat} {R B : Adj} {E F : Edges n}

private def Corresponds (E : Edges n) (R : Adj) : Prop :=
  ∀ a b : Fin n, E a b ↔ a ≠ b ∧ R a.val b.val

private theorem nextStep (i : Fin m) : (successor i).val = step m i.val := by
  change (i.val+1)%m=_
  unfold step
  split
  · rename_i h
    exact Nat.mod_eq_of_lt h
  · have := i.isLt
    rw [show i.val+1=m by omega,Nat.mod_self]

private theorem cycle_iff (e : Corresponds E R) : Cycle m E ↔ Has n m R := by
  constructor
  · rintro ⟨hm,v,inj,edge⟩
    let f := fun i : Nat => if hi : i < m then (v ⟨i,hi⟩).val else 0
    have eq : ∀ i, ∀ hi : i < m, f i = (v ⟨i,hi⟩).val := by
      intro i hi
      simp [f,hi]
    refine ⟨⟨f,hm,?_,?_,?_⟩⟩
    · intro i hi
      rw [eq i hi]
      exact (v _).isLt
    · intro i j hi hj h
      rw [eq i hi,eq j hj] at h
      exact congrArg Fin.val (inj _ _ (Fin.ext h))
    · intro i hi
      rw [eq i hi,eq _ (step_lt hi)]
      have z := ((e _ _).mp (edge ⟨i,hi⟩)).2
      have q : successor (⟨i,hi⟩ : Fin m) = ⟨step m i,step_lt hi⟩ := Fin.ext (nextStep _)
      rwa [q] at z
  · rintro ⟨c⟩
    let v := fun i : Fin m => (⟨c.v i.val,c.bound _ i.isLt⟩ : Fin n)
    have inj : ∀ i j, v i = v j → i = j :=
      fun i j h => Fin.ext (c.simple _ _ i.isLt j.isLt (congrArg Fin.val h))
    refine ⟨c.long,v,inj,?_⟩
    intro i
    apply (e _ _).mpr
    have h : R (c.v i.val) (c.v (successor i).val) := by
      rw [nextStep]
      exact c.link _ i.isLt
    exact ⟨fun z => step_ne c.long i.isLt ((nextStep i).symm.trans
      (congrArg Fin.val (inj _ _ z).symm)),h⟩

private theorem joint (e : Corresponds E R) (f : Corresponds F B) (a b : Fin n) :
    E a b ∧ F a b ↔ Labels.Joint n R B a.val b.val := by
  rw [e,f]
  constructor
  · rintro ⟨⟨ne,r⟩,_,u⟩
    exact ⟨a.isLt,b.isLt,fun z => ne (Fin.ext z),r,u⟩
  · rintro ⟨_,_,ne,r,u⟩
    have d : a ≠ b := fun z => ne (congrArg Fin.val z)
    exact ⟨⟨d,r⟩,d,u⟩

private theorem colour_iff (e : Corresponds E R) (f : Corresponds F B) :
    Colouring E F ↔ Labels.Legal n R B := by
  constructor
  · intro l
    constructor
    · intro i j hi hj ne r
      let x : Fin n := ⟨i,hi⟩
      let y : Fin n := ⟨j,hj⟩
      exact ((e y x).mp (l.redSymm x y ((e x y).mpr ⟨fun h => ne (congrArg Fin.val h),r⟩))).2
    · intro i j hi hj ne b
      let x : Fin n := ⟨i,hi⟩
      let y : Fin n := ⟨j,hj⟩
      exact ((f y x).mp (l.blueSymm x y ((f x y).mpr ⟨fun h => ne (congrArg Fin.val h),b⟩))).2
    · intro i j hi hj ne
      exact (l.cover ⟨i,hi⟩ ⟨j,hj⟩ (fun h => ne (congrArg Fin.val h))).imp
        (fun r => ((e _ _).mp r).2) (fun u => ((f _ _).mp u).2)
    · intro i j k d h
      obtain ⟨r,u⟩ := (joint e f ⟨i,d.1⟩ ⟨j,d.2.1⟩).mpr d
      obtain ⟨a,b⟩ := (joint e f ⟨i,h.1⟩ ⟨k,h.2.1⟩).mpr h
      exact congrArg Fin.val (l.matching _ _ _ r u a b)
    · intro i j hi hj ne
      rcases l.maximum ⟨i,hi⟩ ⟨j,hj⟩ (fun h => ne (congrArg Fin.val h)) with ⟨z,h⟩|⟨z,h⟩
      · exact .inl ⟨z.val,z.isLt,(joint e f _ _).mp h⟩
      · exact .inr ⟨z.val,z.isLt,(joint e f _ _).mp h⟩
  · intro l
    constructor
    · intro x
      exact ⟨fun r => ((e _ _).mp r).1 rfl,fun b => ((f _ _).mp b).1 rfl⟩
    · intro x y r
      obtain ⟨ne,h⟩ := (e _ _).mp r
      exact (e _ _).mpr ⟨ne.symm,l.redSymm _ _ x.isLt y.isLt (fun z => ne (Fin.ext z)) h⟩
    · intro x y r
      obtain ⟨ne,h⟩ := (f _ _).mp r
      exact (f _ _).mpr ⟨ne.symm,l.blueSymm _ _ x.isLt y.isLt (fun z => ne (Fin.ext z)) h⟩
    · intro x y ne
      exact (l.cover _ _ x.isLt y.isLt (fun z => ne (Fin.ext z))).imp
        (fun r => (e _ _).mpr ⟨ne,r⟩) (fun b => (f _ _).mpr ⟨ne,b⟩)
    · intro x y z r u a b
      exact Fin.ext (l.matching _ _ _ ((joint e f _ _).mp ⟨r,u⟩) ((joint e f _ _).mp ⟨a,b⟩))
    · intro x y ne
      rcases l.maximum _ _ x.isLt y.isLt (fun z => ne (Fin.ext z)) with ⟨z,hz,h⟩|⟨z,hz,h⟩
      · exact .inl ⟨⟨z,hz⟩,(joint e f _ _).mpr h⟩
      · exact .inr ⟨⟨z,hz⟩,(joint e f _ _).mpr h⟩

private def spread (E : Edges n) : Adj :=
  fun i j => ∃ a b : Fin n, a.val=i ∧ b.val=j ∧ E a b

private theorem spread_ok (ir : ∀ x, ¬ E x x) : Corresponds E (spread E) := by
  intro a b
  constructor
  · intro h
    exact ⟨fun w => ir a (w ▸ h),a,b,rfl,rfl,h⟩
  · rintro ⟨_,x,y,hx,hy,h⟩
    rwa [←Fin.ext hx,←Fin.ext hy]

private def restrict (n : Nat) (R : Adj) : Edges n := fun i j => i ≠ j ∧ R i.val j.val

theorem readout (h : Labels.Least s t n) : Sharp s t n := by
  constructor
  · intro E F l
    have e := spread_ok (E:=E) (fun x => (l.loopless x).1)
    have f := spread_ok (E:=F) (fun x => (l.loopless x).2)
    exact (h.1 _ _ ((colour_iff e f).mp l)).imp (cycle_iff e).mpr (cycle_iff f).mpr
  · intro l hl
    obtain ⟨R,bad⟩ := Classical.not_forall.mp (show ¬ ∀ R B, Labels.Legal l R B →
      Has l s R ∨ Has l t B from h.2 l hl)
    obtain ⟨B,neg⟩ := Classical.not_forall.mp bad
    obtain ⟨leg,none⟩ := Classical.not_imp.mp neg
    have e : Corresponds (restrict l R) R := fun _ _ => Iff.rfl
    have f : Corresponds (restrict l B) B := fun _ _ => Iff.rfl
    exact ⟨_,_,(colour_iff e f).mpr leg,fun a => none (.inl ((cycle_iff e).mp a)),
      fun b => none (.inr ((cycle_iff f).mp b))⟩

#print axioms FiniteBoard.readout
end WildCycles.FiniteBoard
