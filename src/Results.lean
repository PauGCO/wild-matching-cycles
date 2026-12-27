import PairBases
import Seven
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace WildCycles
open Split
variable {n m k s t D x : Nat} {G : Game n}

theorem short_rows (hs : 3≤s) (ht : s≤t) (sm : s≤7) : Exact s t (answer s t) := by
  have cases : s=3 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · by_cases eq : t=3
    · subst t;exact triangles
    · rw [show answer 3 t=t by unfold answer target thirds;split <;> (try split) <;> omega]
      exact triangle_row (by omega)
  · rw [show answer 4 t=t+1 by unfold answer target thirds;split <;> (try split) <;> omega]
    exact four_row ht
  · rw [show answer 5 t=t+1 by unfold answer target thirds;split <;> (try split) <;> omega]
    exact five_row ht
  · rw [show answer 6 t=target 6 t by unfold answer;split <;> omega]
    exact six_row ht
  · rw [show answer 7 t=t+2 by unfold answer target thirds;split <;> (try split) <;> omega]
    exact seven_row ht

end WildCycles
