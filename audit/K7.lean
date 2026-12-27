import FiniteXVII
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
namespace SevenWitness
open WildCycles.FiniteBoard

/-- A={0,1,2,3,4}, B={5,6}. The pairs are 06, 15, 24. Vertex 3 is free. -/
def wild (i j : Fin 7) := i.val + j.val = 6 ∧ i ≠ j

def red (i j : Fin 7) := (i.val < 5 ∧ j.val < 5 ∧ i ≠ j) ∨ wild i j

def blue (i j : Fin 7) := ((5 ≤ i.val ∨ 5 ≤ j.val) ∧ i ≠ j) ∨ wild i j

theorem legal : Colouring red blue := by
  constructor <;> dsimp only [red, blue, wild] <;> decide +kernel

/-- All six vertices must be different and we test the closing edge as well. -/
def avoids (E : Edges 7) : Prop :=
  ∀ a b, E a b → a ≠ b →
  ∀ c, E b c → a ≠ c → b ≠ c →
  ∀ d, E c d → a ≠ d → b ≠ d → c ≠ d →
  ∀ e, E d e → a ≠ e → b ≠ e → c ≠ e → d ≠ e →
  ∀ f, E e f → a ≠ f → b ≠ f → c ≠ f → d ≠ f → e ≠ f → ¬ E f a

theorem noCycle {E : Edges 7} (h : avoids E) : ¬ Cycle 6 E := by
  rintro ⟨_,v,inj,edge⟩
  have ne {i j : Fin 6} (hij : i ≠ j) : v i ≠ v j := fun eq => hij (inj _ _ eq)
  apply h (v 0) (v 1) (edge 0) _ (v 2) (edge 1) _ _ (v 3) (edge 2) _ _ _
    (v 4) (edge 3) _ _ _ _ (v 5) (edge 4) _ _ _ _ _ (edge 5)
  all_goals exact ne (by decide)

theorem witness : Colouring red blue ∧ ¬ Cycle 6 red ∧ ¬ Cycle 6 blue := by
  refine ⟨legal, noCycle ?_, noCycle ?_⟩
  · unfold avoids red wild
    decide +kernel
  · unfold avoids blue wild
    decide +kernel

#print axioms witness
end SevenWitness
