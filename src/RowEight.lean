import Eight
import Seed88
import Seed89

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace WildCycles
theorem eight_nine : Exact 8 9 11 :=
  exact_of_upper (by decide) (by decide) Nine.seed89

theorem eight_row {t : Nat} (ht : 8≤t) : Exact 8 t (t+2) := by
  have tar : target 8 t=t+2 := by unfold target thirds;split <;> omega
  rw [←tar]
  clear tar
  induction t using Nat.strongRecOn with
  | ind t ih =>
    apply exact_of_upper (by decide) ht
    by_cases sm : t=8 ∨ t=9
    · rcases sm with rfl|rfl
      · exact eight_eight.1
      · exact eight_nine.1
    exact lift_off (by decide) (by omega) (ih (t-1) (by omega) (by omega)).1 (eight_step (by omega))
end WildCycles
