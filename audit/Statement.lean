import Init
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
end WildCycles.FiniteBoard
namespace WildCycles.Finish
/-
theorem finite (s t : Nat) (hs : 3 ≤ s) (ht : s ≤ t) :
    FiniteBoard.Sharp s t (if s = 3 ∧ t = 3 then 5
      else if s = t ∧ s % 3 = 0 then 4 * ((s + 2) / 3)
      else t + (s + 2) / 3 - 1) :=
-/
def Claim : Prop :=
  ∀ (s t : Nat), 3 ≤ s → s ≤ t →
    FiniteBoard.Sharp s t (if s = 3 ∧ t = 3 then 5
      else if s = t ∧ s % 3 = 0 then 4 * ((s + 2) / 3)
      else t + (s + 2) / 3 - 1)
end WildCycles.Finish
