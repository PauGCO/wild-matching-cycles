import Check11L01P00
import Check11L05P00
import Check11L16P00
import Check11L17P00
import Check11L18P00
import Check11L22P00
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Ring.G11
variable (P : Panel 11)
theorem contacts24 : Triple 11 2 4 := by
  intro P h x y z
  exact piece3254 P (h 0 (by decide)) (P.bs (h 10 (by decide))) (P.bs x) (h 1 (by decide)) (h 2 (by decide)) (P.bs y) (h 3 (by decide)) (h 4 (by decide)) (P.bs z) (h 5 (by decide)) (h 6 (by decide)) (h 7 (by decide)) (h 8 (by decide)) (h 9 (by decide))
theorem contacts25 : Triple 11 2 5 := by
  intro P h x y z
  exact piece3996 P (h 0 (by decide)) (P.bs (h 10 (by decide))) (P.bs x) (h 1 (by decide)) (h 2 (by decide)) (P.bs y) (h 3 (by decide)) (h 4 (by decide)) (h 5 (by decide)) (P.bs z) (h 6 (by decide)) (h 7 (by decide)) (h 8 (by decide)) (h 9 (by decide))
theorem contacts26 : Triple 11 2 6 := by
  intro P h x y z
  exact piece4329 P (h 0 (by decide)) (P.bs (h 10 (by decide))) (P.bs x) (h 1 (by decide)) (h 2 (by decide)) (P.bs y) (h 3 (by decide)) (h 4 (by decide)) (h 5 (by decide)) (h 6 (by decide)) (P.bs z) (h 7 (by decide)) (h 8 (by decide)) (h 9 (by decide))
theorem contacts27 : Triple 11 2 7 := by
  intro P h x y z
  exact piece4394 P (h 0 (by decide)) (P.bs (h 10 (by decide))) (P.bs x) (h 1 (by decide)) (h 2 (by decide)) (P.bs y) (h 3 (by decide)) (h 4 (by decide)) (h 5 (by decide)) (h 6 (by decide)) (h 7 (by decide)) (P.bs z) (h 8 (by decide)) (h 9 (by decide))
theorem contacts28 : Triple 11 2 8 := by
  intro P h x y z
  exact piece4465 P (h 0 (by decide)) (P.bs (h 10 (by decide))) (P.bs x) (h 1 (by decide)) (h 2 (by decide)) (P.bs y) (h 3 (by decide)) (h 4 (by decide)) (h 5 (by decide)) (h 6 (by decide)) (h 7 (by decide)) (h 8 (by decide)) (P.bs z) (h 9 (by decide))
theorem contacts36 : Triple 11 3 6 := by
  intro P h x y z
  exact piece4536 P (h 0 (by decide)) (P.bs (h 10 (by decide))) (P.bs x) (h 1 (by decide)) (h 2 (by decide)) (h 3 (by decide)) (P.bs y) (h 4 (by decide)) (h 5 (by decide)) (h 6 (by decide)) (P.bs z) (h 7 (by decide)) (h 8 (by decide)) (h 9 (by decide))
theorem contacts37 : Triple 11 3 7 := by
  intro P h x y z
  exact piece5282 P (h 0 (by decide)) (P.bs (h 10 (by decide))) (P.bs x) (h 1 (by decide)) (h 2 (by decide)) (h 3 (by decide)) (P.bs y) (h 4 (by decide)) (h 5 (by decide)) (h 6 (by decide)) (h 7 (by decide)) (P.bs z) (h 8 (by decide)) (h 9 (by decide))
end WildCycles.Ring.G11
