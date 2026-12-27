import Results
import RowEight
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace WildCycles
open Split
variable {n m k s t D q : Nat} {G : Game n}

theorem rows8 (hs : 3≤s) (ht : s≤t) (sm : s≤8) : Exact s t (answer s t) := by
  by_cases eq : s=8
  · subst s
    rw [show answer 8 t=t+2 by unfold answer target thirds;split <;> (try split) <;> omega]
    exact eight_row ht
  exact short_rows hs ht (by omega)

end WildCycles
