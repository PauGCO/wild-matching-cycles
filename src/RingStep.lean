import Rotation
import BridgeIX
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace WildCycles.Ring
open Split
variable {s t D : Nat}
theorem at_nine (ten : Checked 10) (eleven : Checked 11) (f : 11≤t) (l : t≤12)
    (degree : 3≤D) : RingTest 9 t D := by
  intro G c H no att _
  apply Classical.byContradiction
  intro nr
  obtain ⟨x,hx,p⟩ := att
  have nb : ¬ Has (target 9 t) (t-1+1) G.blue := by rwa [show t-1+1=t by omega]
  have tests : Checked (t-1) := by
    rcases (show t=11 ∨ t=12 by omega) with rfl|rfl
    · exact ten
    exact eleven
  exact three tests c H (by unfold target thirds;split <;> omega) hx nr nb (picks_mono p degree (fun _ q => q))

theorem offset (ten : Checked 10) (eleven : Checked 11) (f : 11≤t) (l : t≤12) :
    Extension 9 t := by
  apply dense_reduction (by decide) (by omega)
  intro _ G c H no dense
  have eq : allowance 9 t=2 := by unfold allowance doubles bases target thirds;split <;> omega
  rw [eq] at dense
  apply Classical.byContradiction;intro nr
  obtain ⟨x,hx,p⟩ := dense
  have nb : ¬ Has (target 9 t) (t-1+1) G.blue := by rwa [show t-1+1=t by omega]
  have tests : Checked (t-1) := by
    rcases (show t=11 ∨ t=12 by omega) with rfl|rfl
    · exact ten
    exact eleven
  exact three tests c H (by unfold target thirds;split <;> omega) hx nr nb p

theorem nine (ten : Checked 10) (eleven : Checked 11) (f : 9≤t) :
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
    by_cases short : t≤12
    · exact offset ten eleven (by omega) short
    exact nine_step (by omega)
end WildCycles.Ring
