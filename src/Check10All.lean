import Check10L02P03
import Check10L12P00
import Check10L14P00
import Check10L28P00
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Ring.G10
variable (P : Panel 10)
theorem contacts24 : Triple 10 2 4 := by
  intro P h x y z
  exact piece13283 P (h 0 (by decide)) (P.bs (h 9 (by decide))) (P.bs x) (h 1 (by decide)) (h 2 (by decide)) (P.bs y) (h 3 (by decide)) (h 4 (by decide)) (P.bs z) (h 5 (by decide)) (h 6 (by decide)) (h 7 (by decide)) (h 8 (by decide))
theorem contacts25 : Triple 10 2 5 := by
  intro P h x y z
  exact piece13556 P (h 0 (by decide)) (P.bs (h 9 (by decide))) (P.bs x) (h 1 (by decide)) (h 2 (by decide)) (P.bs y) (h 3 (by decide)) (h 4 (by decide)) (h 5 (by decide)) (P.bs z) (h 6 (by decide)) (h 7 (by decide)) (h 8 (by decide))
theorem contacts26 : Triple 10 2 6 := by
  intro P h x y z
  exact piece15401 P (h 0 (by decide)) (P.bs (h 9 (by decide))) (P.bs x) (h 1 (by decide)) (h 2 (by decide)) (P.bs y) (h 3 (by decide)) (h 4 (by decide)) (h 5 (by decide)) (h 6 (by decide)) (P.bs z) (h 7 (by decide)) (h 8 (by decide))
theorem contacts27 : Triple 10 2 7 := by
  intro P h x y z
  exact piece15464 P (h 0 (by decide)) (P.bs (h 9 (by decide))) (P.bs x) (h 1 (by decide)) (h 2 (by decide)) (P.bs y) (h 3 (by decide)) (h 4 (by decide)) (h 5 (by decide)) (h 6 (by decide)) (h 7 (by decide)) (P.bs z) (h 8 (by decide))
theorem contacts36 : Triple 10 3 6 := by
  intro P h x y z
  exact piece15833 P (h 0 (by decide)) (P.bs (h 9 (by decide))) (P.bs x) (h 1 (by decide)) (h 2 (by decide)) (h 3 (by decide)) (P.bs y) (h 4 (by decide)) (h 5 (by decide)) (h 6 (by decide)) (P.bs z) (h 7 (by decide)) (h 8 (by decide))
end WildCycles.Ring.G10
