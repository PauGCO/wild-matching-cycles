import Direct
import FiniteXVII
set_option autoImplicit false
set_option maxHeartbeats 9600000

namespace WildCycles.Finish

/-- Strong induction with a single extension theorem for all s ≥ 10. -/
theorem verified : FullFormula := Direct.formula

/-- The least forcing order in the wild-matching model. -/
theorem ramsey (s t : Nat) (hs : 3 ≤ s) (ht : s ≤ t) :
    Exact s t (if s = 3 ∧ t = 3 then 5
      else if s = t ∧ s % 3 = 0 then 4 * ((s + 2) / 3)
      else t + (s + 2) / 3 - 1) := by
  have h := verified s t hs ht
  unfold answer target thirds at h
  by_cases e : s = 3 ∧ t = 3
  · obtain ⟨rfl,rfl⟩ := e
    exact h
  rw [if_neg e] at h ⊢
  split
  · rename_i d
    rw [if_pos d] at h
    rw [show 4 * ((s + 2) / 3) = t + (s + 2) / 3 - 1 + 1 + 0 by omega]
    exact h
  · rename_i d
    rw [if_neg d] at h
    exact h

/-- Double-coloured edges may occupy any maximum matching. -/
theorem arbitrary (s t : Nat) (hs : 3 ≤ s) (ht : s ≤ t) :
    Labels.Least s t (if s = 3 ∧ t = 3 then 5
      else if s = t ∧ s % 3 = 0 then 4 * ((s + 2) / 3)
      else t + (s + 2) / 3 - 1) :=
  Labels.least_iff.mpr (ramsey s t hs ht)

/-- Either order of the lengths, with no labelling convention. -/
theorem arbitraryOrder (s t : Nat) (hs : 3 ≤ s) (ht : 3 ≤ t) :
    Labels.Least s t (answer (min s t) (max s t)) := by
  apply Labels.least_iff.mpr
  by_cases le : s ≤ t
  · rw [Nat.min_eq_left le,Nat.max_eq_right le]
    exact verified s t hs le
  have lt : t ≤ s := by omega
  rw [Nat.min_eq_right lt,Nat.max_eq_left lt]
  have h := verified t s ht lt
  exact ⟨h.1.flip,fun l hl f => h.2 l hl f.flip⟩

/-- Finite vertices, injective cycles with modular successor, and explicit
existence of an avoiding colouring at every smaller order. -/
theorem finite (s t : Nat) (hs : 3 ≤ s) (ht : s ≤ t) :
    FiniteBoard.Sharp s t (if s = 3 ∧ t = 3 then 5
      else if s = t ∧ s % 3 = 0 then 4 * ((s + 2) / 3)
      else t + (s + 2) / 3 - 1) :=
  FiniteBoard.readout (arbitrary s t hs ht)

#check finite
#print axioms Finish.finite
end WildCycles.Finish
