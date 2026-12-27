import Statement
set_option autoImplicit false
/- Standalone semantic comparison. The only imported file depends on Init.
   No theorem about the threshold is assumed or proved here.
   Values of p on loops are ignored, as loops are not edges of a complete graph. -/
namespace DefinitionAudit
open WildCycles WildCycles.FiniteBoard
inductive Ink where
  | red | blue | wild
open Ink
abbrev Paint (n : Nat) := Fin n → Fin n → Ink
variable {n : Nat}
def pair (p : Paint n) (x y : Fin n) : Prop := x ≠ y ∧ p x y = wild
structure Paper (p : Paint n) : Prop where
  undirected : ∀ x y, p x y = p y x
  disjoint : ∀ x y z, pair p x y → pair p x z → y = z
  saturated : ∀ x y, (∀ z, ¬pair p x z) → (∀ z, ¬pair p y z) → x = y
def allowed (p : Paint n) (c : Ink) : Edges n :=
  fun x y => x ≠ y ∧ (p x y = c ∨ p x y = wild)
def copyOf (p : Paint n) (c : Ink) (m : Nat) : Prop :=
  3 ≤ m ∧ ∃ f : Fin m → Fin n, Function.Injective f ∧
    ∀ i j : Fin m, (j.val = i.val+1 ∨ (i.val+1=m ∧ j.val=0)) → p (f i) (f j) = c ∨ p (f i) (f j) = wild
theorem next_iff {m : Nat} (i j : Fin m) :
    (j.val = i.val+1 ∨ (i.val+1=m ∧ j.val=0)) ↔ j = successor i := by
  rw [← Fin.val_inj]
  change _ ↔ j.val = (i.val+1)%m
  by_cases h : i.val + 1 < m
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [show i.val+1=m by omega,Nat.mod_self]
    omega
theorem copy_iff (p : Paint n) (c : Ink) (m : Nat) :
    copyOf p c m ↔ Cycle m (allowed p c) := by
  constructor
  · rintro ⟨hm, f, inj, edges⟩
    refine ⟨hm, f, fun _ _ h => inj h, fun i => ⟨?_,edges i (successor i) ((next_iff _ _).mpr rfl)⟩⟩
    intro he
    have e : i.val = (i.val+1)%m := congrArg Fin.val (inj he)
    by_cases h : i.val + 1 < m
    · rw [Nat.mod_eq_of_lt h] at e
      omega
    · rw [show i.val+1=m by omega,Nat.mod_self] at e
      omega
  · rintro ⟨hm,f,inj,edges⟩
    refine ⟨hm,f,fun {_ _} e => inj _ _ e,?_⟩
    intro i j e
    have eq : j = successor i := (next_iff _ _).mp e
    rw [eq]
    exact (edges i).2
theorem both (p : Paint n) (x y : Fin n) :
    allowed p red x y ∧ allowed p blue x y ↔ pair p x y := by
  unfold allowed pair
  cases p x y <;> simp
theorem legal (p : Paint n) (l : Paper p) :
    Colouring (allowed p red) (allowed p blue) := by
  constructor
  · exact fun x => ⟨fun h => h.1 rfl,fun h => h.1 rfl⟩
  · intro x y h
    exact ⟨h.1.symm, by rw [l.undirected y x]; exact h.2⟩
  · intro x y h
    exact ⟨h.1.symm, by rw [l.undirected y x]; exact h.2⟩
  · intro x y ne
    unfold allowed
    cases p x y <;> simp [ne]
  · intro x y z a b d e
    exact l.disjoint x y z ((both p x y).mp ⟨a,b⟩) ((both p x z).mp ⟨d,e⟩)
  · intro x y ne
    apply Classical.byContradiction
    intro bad
    exact ne (l.saturated x y (fun z hz => bad (.inl ⟨z,(both p x z).mpr hz⟩))
      (fun z hz => bad (.inr ⟨z,(both p y z).mpr hz⟩)))
theorem back (R B : Edges n) (l : Colouring R B) :
    ∃ p : Paint n, Paper p ∧ allowed p red = R ∧ allowed p blue = B := by
  classical
  let p : Paint n := fun x y => if R x y then (if B x y then wild else red) else blue
  have eqs (x y : Fin n) : (allowed p red x y ↔ R x y) ∧ (allowed p blue x y ↔ B x y) := by
    by_cases e : x = y
    · subst y
      simp [allowed,(l.loopless x).1,(l.loopless x).2]
    · have h := l.cover x y e
      by_cases r : R x y
      · by_cases b : B x y <;> simp [allowed,p,r,b,e]
      · simp [allowed,p,r,h.resolve_left r,e]
  have er : allowed p red = R := funext fun x => funext fun y => propext (eqs x y).1
  have eb : allowed p blue = B := funext fun x => funext fun y => propext (eqs x y).2
  have e (x y : Fin n) : R x y ∧ B x y ↔ pair p x y := by
    have h := both p x y
    rw [er,eb] at h
    exact h
  refine ⟨p,?_,er,eb⟩
  constructor
  · intro x y
    have r : R x y ↔ R y x := ⟨l.redSymm x y,l.redSymm y x⟩
    have b : B x y ↔ B y x := ⟨l.blueSymm x y,l.blueSymm y x⟩
    simp only [p,r,b]
  · intro x y z hy hz
    obtain ⟨a,b⟩ := (e x y).mpr hy
    obtain ⟨c,d⟩ := (e x z).mpr hz
    exact l.matching x y z a b c d
  · intro x y hx hy
    apply Classical.byContradiction
    intro ne
    rcases l.maximum x y ne with ⟨z,hz⟩|⟨z,hz⟩
    · exact hx z ((e x z).mp hz)
    · exact hy z ((e y z).mp hz)

def PaperMinimum (s t N : Nat) : Prop :=
  (∀ p : Paint N, Paper p → copyOf p red s ∨ copyOf p blue t) ∧
  ∀ l, l < N → ∃ p : Paint l, Paper p ∧ ¬copyOf p red s ∧ ¬copyOf p blue t

theorem sameMinimum (s t N : Nat) : Sharp s t N ↔ PaperMinimum s t N := by
  constructor
  · intro h
    constructor
    · intro p l
      exact (h.1 _ _ (legal p l)).imp (copy_iff p red s).mpr (copy_iff p blue t).mpr
    · intro l hl
      obtain ⟨R,B,L,hr,hb⟩ := h.2 l hl
      obtain ⟨p,lp,er,eb⟩ := back R B L
      refine ⟨p,lp,?_⟩
      rw [copy_iff,copy_iff,er,eb]
      exact ⟨hr,hb⟩
  · intro h
    constructor
    · intro R B L
      obtain ⟨p,lp,er,eb⟩ := back R B L
      rw [← er,← eb,← copy_iff,← copy_iff]
      exact h.1 p lp
    · intro l hl
      obtain ⟨p,lp,hr,hb⟩ := h.2 l hl
      exact ⟨_,_,legal p lp, fun a => hr ((copy_iff p red s).mpr a),
        fun b => hb ((copy_iff p blue t).mpr b)⟩
def IndependentClaim : Prop :=
  ∀ s t : Nat, 3 ≤ s → s ≤ t →
    PaperMinimum s t (if s=3 ∧ t=3 then 5 else if s=t ∧ s%3=0 then 4*(s/3) else t+(s-1)/3)

theorem equivalence : Finish.Claim ↔ IndependentClaim := by
  unfold Finish.Claim IndependentClaim
  apply forall_congr'
  intro s
  apply forall_congr'
  intro t
  apply forall_congr'
  intro hs
  apply forall_congr'
  intro ht
  rw [sameMinimum]
  by_cases x : s=3 ∧ t=3
  · rw [if_pos x,if_pos x]
  rw [if_neg x,if_neg x]
  by_cases y : s=t ∧ s%3=0
  · rw [if_pos y,if_pos y,show (s+2)/3=s/3 by omega]
  rw [if_neg y,if_neg y,show t+(s+2)/3-1=t+(s-1)/3 by omega]
#print axioms sameMinimum
#print axioms equivalence
end DefinitionAudit

