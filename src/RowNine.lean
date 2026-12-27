import Next
import ReduceIX
set_option autoImplicit false
namespace WildCycles
variable {t : Nat}

theorem nine_row (f : 9≤t) :
    Exact 9 t (answer 9 t) := by
  rw [show answer 9 t=target 9 t by unfold answer;split <;> omega]
  apply exact_of_upper (by decide) f
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases start : t=9 ∨ t=10
    · rcases start with rfl|rfl
      · exact nine_nine.1
      exact nine_ten.1
    apply lift_off (by decide) (by omega) (ih (t-1) (by omega) (by omega))
    exact nine_step (by omega)
end WildCycles
