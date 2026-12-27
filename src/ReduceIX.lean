import Seed910
import Seed99

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace WildCycles
variable {s t : Nat}

theorem nine_nine : Exact 9 9 12 :=
  exact_of_upper (by decide) (by decide) Diagonal.seed99

theorem nine_ten : Exact 9 10 12 :=
  exact_of_upper (by decide) (by decide) Offset.seed910

end WildCycles
