import Endpoint
set_option autoImplicit false
namespace WildCycles

theorem next_degrees {D : Nat} : Listed14 15 D ↔ 3≤D ∧ D≤7 := by
  simp [Listed14,interval14]

theorem next_inputs (a : Tests14 14)
    (new : ∀D,3≤D → D≤7 → RingTest 14 15 D) : Tests14 15 := by
  intro t D ht dt
  by_cases h : t≤14
  · exact a t D h dt
  have eq : t=15 := by omega
  subst t
  exact new D (next_degrees.mp dt).1 (next_degrees.mp dt).2

theorem fourteen_fifteen (a : Tests10to12) (b : Tests13) (c : Tests14 14)
    (new : ∀D,3≤D → D≤7 → RingTest 14 15 D) :
    Exact 14 15 19 :=
  row14_prefix a b (next_inputs c new) (by decide) (.inl (by decide))

#check fourteen_fifteen
#print axioms next_degrees
#print axioms next_inputs
#print axioms fourteen_fifteen
end WildCycles
