import FourteenRules00
import FourteenRules01
import FourteenRules02
import FourteenRules03
import FourteenRules04
import FourteenRules05
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Table.Fourteen
variable (P : Desk 18 13 14 5)

def QuintX (i j k l : Nat) : Prop :=
  ∀P : Desk 18 13 14 5, (∀a,a<13 → P.b a (step 13 a)) →
    P.b 13 0 → P.b 13 i → P.b 13 j → P.b 13 k → P.b 13 l → False
end WildCycles.Table.Fourteen
