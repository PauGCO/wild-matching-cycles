import FormulaXVII
set_option autoImplicit false
namespace Review
open WildCycles WildCycles.FiniteBoard

/-- A concrete legal board exists at every order, including 0 and 1.
    Take every edge red and take precisely the consecutive pairs blue. -/
theorem inhabited (n : Nat) : ∃ R B : Edges n, Colouring R B := by
  let R : Edges n := fun i j => i ≠ j
  let B : Edges n := fun i j => i ≠ j ∧ i.val / 2 = j.val / 2
  have matched : ∀ i : Fin n, i.val + 1 < n → ∃ j, R i j ∧ B i j := by
    intro i hi
    by_cases h : i.val % 2 = 0
    · refine ⟨⟨i.val + 1, hi⟩, ?_⟩
      simp only [R, B]
      refine ⟨?_,?_,?_⟩ <;> try (intro he; have eq := congrArg Fin.val he; simp only at eq; omega)
      omega
    · refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
      simp only [R, B]
      refine ⟨?_,?_,?_⟩ <;> try (intro he; have eq := congrArg Fin.val he; simp only at eq; omega)
      omega
  refine ⟨R,B,⟨?_,?_,?_,?_,?_,?_⟩⟩
  · intro x
    simp [R,B]
  · exact fun _ _ h => Ne.symm h
  · exact fun _ _ h => ⟨Ne.symm h.1,h.2.symm⟩
  · exact fun _ _ h => .inl h
  · intro x y z _ h _ g
    simp only [B] at h g
    omega
  · intro x y ne
    by_cases h : x.val + 1 < n
    · exact .inl (matched x h)
    · exact .inr (matched y (by omega))

/-- The ceiling is specified by inequalities. The conclusion expands Sharp. -/
theorem exact_threshold (s t k : Nat) (hs : 3 ≤ s) (ht : s ≤ t)
    (lo : 3*k < s+3) (hi : s ≤ 3*k) :
    let N := if s = 3 ∧ t = 3 then 5 else if s = t ∧ s = 3*k then 4*k else t+k-1
    (∀ R B : Edges N, Colouring R B → Cycle s R ∨ Cycle t B) ∧
    ∀ l, l < N → ∃ R B : Edges l, Colouring R B ∧ ¬ Cycle s R ∧ ¬ Cycle t B := by
  have e : k = (s+2)/3 := by omega
  have d : s = 3*k ↔ s%3 = 0 := by omega
  have h := Finish.finite s t hs ht
  rw [← e] at h
  dsimp only
  by_cases a : s = t ∧ s = 3*k
  · have z : s = t ∧ s%3 = 0 := ⟨a.1,d.mp a.2⟩
    rw [if_pos a]
    rw [if_pos z] at h
    exact h
  · have z : ¬(s = t ∧ s%3 = 0) := fun b => a ⟨b.1,d.mpr b.2⟩
    rw [if_neg a]
    rw [if_neg z] at h
    exact h

theorem diagonal (m : Nat) (h : 4 ≤ m) : Sharp m m (4*m/3) := by
  have f := Finish.finite m m (by omega) (by omega)
  rw [if_neg (by omega)] at f
  split at f
  · rwa [show 4*((m+2)/3) = 4*m/3 by omega] at f
  · have cases : m%3=1 ∨ m%3=2 := by omega
    have id : m + (m+2)/3 - 1 = 4*m/3 := by rcases cases with c|c <;> omega
    rwa [id] at f

#check Finish.finite
#check exact_threshold
#check diagonal
end Review

namespace Review
open WildCycles WildCycles.FiniteBoard
/-- The classical cycle Ramsey formula for 3 ≤ s ≤ t, as in Table 1 of
    arXiv:2612.40025. This definition does not prove the classical theorem. -/
def classicalValue (s t : Nat) : Nat :=
  if s = t ∧ (s = 3 ∨ s = 4) then 6
  else if s%2 = 1 then 2*t-1
  else if t%2 = 0 then t+s/2-1
  else max (t+s/2-1) (2*s-1)

/-- Compare the two numerical thresholds. Identifying classicalValue with
    the classical Ramsey number uses the cited classical theorem. -/
theorem comparison (s t : Nat) (hs : 3 ≤ s) (ht : s ≤ t) :
    Sharp s t (classicalValue s t) ↔ (s = 4 ∧ 6 ≤ t) ∨ (s = 6 ∧ t = 6) := by
  let N := if s = 3 ∧ t = 3 then 5 else if s = t ∧ s%3 = 0 then 4*((s+2)/3) else t+(s+2)/3-1
  have hn : Sharp s t N := Finish.finite s t hs ht
  have unique : ∀ a b, Sharp s t a → Sharp s t b → b ≤ a := by
    intro a b ha hb
    apply Nat.le_of_not_gt
    intro lt
    obtain ⟨R,B,c,r,u⟩ := hb.2 a lt
    exact u ((ha.1 R B c).resolve_left r)
  have he : Sharp s t (classicalValue s t) ↔ N = classicalValue s t :=
    ⟨fun h => Nat.le_antisymm (unique _ _ h hn) (unique _ _ hn h), fun e => e ▸ hn⟩
  rw [he]
  unfold N classicalValue
  repeat (first | split | omega)
  all_goals omega

end Review

#check Review.inhabited
#check Review.comparison
#print axioms Review.inhabited
#print axioms Review.exact_threshold
#print axioms Review.diagonal
#print axioms Review.comparison
