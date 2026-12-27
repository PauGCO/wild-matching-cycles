import ThreeColours
set_option autoImplicit false
namespace DefinitionAudit
open Classical
noncomputable section
variable {n : Nat}

-- A finite sum over the actual vertices. No symmetry factors are built into it.
def total : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n+1, f => f 0 + total n (fun i => f i.succ)
theorem total_add (f g : Fin n → Nat) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    omega
theorem total_one : total n (fun _ => 1) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; omega
theorem swap (m : Nat) (f : Fin m → Fin n → Nat) :
    total m (fun i => total n (f i)) = total n (fun j => total m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [total]
    suffices h : ∀ k, total k (fun _ => 0) = 0 from (h n).symm
    intro k
    induction k with
    | zero => rfl
    | succ k h => simp [total,h]
  | succ m ih =>
    simp only [total]
    rw [total_add (f 0) (fun j => total m (fun i => f i.succ j)), ih (fun i => f i.succ)]
def bit (p : Prop) : Nat := if p then 1 else 0
def count (p : Fin n → Prop) : Nat := total n (fun i => bit (p i))
theorem none_iff (p : Fin n → Prop) : count p = 0 ↔ ∀ i, ¬p i := by
  unfold count
  induction n with
  | zero => exact ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | succ n ih =>
    rw [total, Nat.add_eq_zero_iff, ih (fun i => p i.succ)]
    constructor
    · rintro ⟨h0,h⟩
      intro i
      cases i using Fin.cases with
      | zero => intro e; simp [bit,e] at h0
      | succ j => exact h j
    · intro h
      exact ⟨by simp [bit,h 0],fun i => h i.succ⟩
theorem single_iff (p : Fin n → Prop) :
    count p ≤ 1 ↔ ∀ i j, p i → p j → i=j := by
  induction n with
  | zero => exact ⟨fun _ i => Fin.elim0 i, fun _ => Nat.zero_le _⟩
  | succ n ih =>
    let q := fun i : Fin n => p i.succ
    have split : count p = bit (p 0) + count q := rfl
    rw [split]
    by_cases h : p 0
    · have b : bit (p 0)=1 := by simp [bit,h]
      rw [b,show (1 + count q ≤ 1) = (count q=0) by apply propext; omega,none_iff]
      constructor
      · intro a i j pi pj
        have only : ∀ k, p k → k=0 := by
          intro k
          cases k using Fin.cases with
          | zero => exact fun _ => rfl
          | succ t => exact fun e => False.elim (a t e)
        exact (only i pi).trans (only j pj).symm
      · intro a i e
        exact Fin.succ_ne_zero i (a i.succ 0 e h)
    · have b : bit (p 0)=0 := by simp [bit,h]
      rw [b,Nat.zero_add,ih q]
      constructor
      · intro a i j pi pj
        cases i using Fin.cases with
        | zero => contradiction
        | succ i =>
          cases j using Fin.cases with
          | zero => contradiction
          | succ j => exact congrArg Fin.succ (a i j pi pj)
      · intro a i j pi pj
        exact Fin.succ_inj.mp (a i.succ j.succ pi pj)

-- Each wildcard edge is counted exactly once, at its smaller endpoint.
def edgeCount (p : Paint n) := total n (fun i => count (fun j => i < j ∧ pair p i j))
def free (p : Paint n) (i : Fin n) := ∀ j, ¬pair p i j

theorem size_iff (p : Paint n) (sym : ∀ x y, p x y = p y x)
    (disj : ∀ x y z, pair p x y → pair p x z → y=z) :
    Paper p ↔ edgeCount p = n/2 := by
  let f := fun i j => bit (i < j ∧ pair p i j)
  have orient : ∀ i j, bit (pair p i j) = f i j + f j i := by
    intro i j
    have r : pair p j i ↔ pair p i j := by unfold pair; rw [sym j i,ne_comm]
    unfold f
    rw [r]
    rcases Nat.lt_trichotomy i.val j.val with h|h|h
    · have l : i<j := h
      have u : ¬ j<i := by omega
      simp [l,u,bit]
    · have l := Fin.ext h
      subst j
      simp [bit,pair]
    · have l : j<i := h
      have u : ¬ i<j := by omega
      simp [l,u,bit]
  have deg : ∀ i, count (pair p i) + bit (free p i) = 1 := by
    intro i
    have a := (single_iff (pair p i)).mpr (disj i)
    have b : count (pair p i)=0 ↔ free p i := none_iff _
    by_cases h : free p i
    · simp [bit,h,b.mpr h]
    · have h0 := mt b.mp h
      simp only [bit, if_neg h]
      omega
  have two : total n (fun i => count (pair p i)) = edgeCount p + edgeCount p := by
    change total n (fun i => total n (fun j => bit (pair p i j))) = _
    simp only [orient]
    have a (i : Fin n) := total_add (f i) (fun j => f j i)
    simp only [a]
    rw [total_add (fun i => total n (f i)) (fun i => total n (fun j => f j i)), ← swap n f]
    rfl
  have all : edgeCount p + edgeCount p + count (free p) = n := by
    rw [←two]
    unfold count
    rw [←total_add]
    change total n (fun i => count (pair p i) + bit (free p i)) = _
    simp only [deg,total_one]
  constructor
  · intro l
    have h := (single_iff (free p)).mpr l.saturated
    omega
  · intro eq
    exact ⟨sym,disj,(single_iff (free p)).mp (by omega)⟩
-- A maximum matching by cardinality, without any saturation condition.
def Cardinal (p : Paint n) : Prop :=
  (∀ x y, p x y = p y x) ∧
  (∀ x y z, pair p x y → pair p x z → y=z) ∧ edgeCount p = n/2

theorem cardinal_iff (p : Paint n) : Cardinal p ↔ Paper p := by
  constructor
  · rintro ⟨sym,disj,e⟩
    exact (size_iff p sym disj).mpr e
  · intro l
    exact ⟨l.undirected,l.disjoint,(size_iff p l.undirected l.disjoint).mp l⟩

def Explicit (s t N : Nat) : Prop :=
  (∀ p : Paint N, Cardinal p → copyOf p Ink.red s ∨ copyOf p Ink.blue t) ∧
  ∀ l, l < N → ∃ p : Paint l, Cardinal p ∧ ¬copyOf p Ink.red s ∧ ¬copyOf p Ink.blue t

theorem exactMinimum (s t N : Nat) : WildCycles.FiniteBoard.Sharp s t N ↔ Explicit s t N := by
  rw [sameMinimum]
  simp only [PaperMinimum,Explicit,cardinal_iff]

def Target : Prop := ∀ s t : Nat, 3 ≤ s → s ≤ t →
  Explicit s t (if s=3 ∧ t=3 then 5 else if s=t ∧ s%3=0 then 4*(s/3) else t+(s-1)/3)

theorem final_equivalence : WildCycles.Finish.Claim ↔ Target := by
  rw [equivalence]
  simp only [IndependentClaim,Target,PaperMinimum,Explicit,cardinal_iff]

#print axioms size_iff
#print axioms exactMinimum
#print axioms final_equivalence
end
end DefinitionAudit

