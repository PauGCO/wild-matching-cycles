import TenProofL06P00
import TenProofL07P00
import TenProofL08P00
import TenProofL11P00
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Table.Ten
variable (P : Desk 13 9 10 3)
theorem contacts24 : Triple9 2 4 := by
  intro P h x y z
  exact piece2473 P (h 0 (by decide)) (P.bs (h 8 (by decide))) (P.bs x) (h 1 (by decide)) (h 2 (by decide)) (P.bs y) (h 3 (by decide)) (h 4 (by decide)) (P.bs z) (h 5 (by decide)) (h 6 (by decide)) (h 7 (by decide))
theorem contacts25 : Triple9 2 5 := by
  intro P h x y z
  exact piece3815 P (h 0 (by decide)) (P.bs (h 8 (by decide))) (P.bs x) (h 1 (by decide)) (h 2 (by decide)) (P.bs y) (h 3 (by decide)) (h 4 (by decide)) (h 5 (by decide)) (P.bs z) (h 6 (by decide)) (h 7 (by decide))
theorem contacts26 : Triple9 2 6 := by
  intro P h x y z
  exact piece5102 P (h 0 (by decide)) (P.bs (h 8 (by decide))) (P.bs x) (h 1 (by decide)) (h 2 (by decide)) (P.bs y) (h 3 (by decide)) (h 4 (by decide)) (h 5 (by decide)) (h 6 (by decide)) (P.bs z) (h 7 (by decide))
theorem contacts36 : Triple9 3 6 := by
  intro P h x y z
  exact piece6303 P (h 0 (by decide)) (P.bs (h 8 (by decide))) (P.bs x) (h 1 (by decide)) (h 2 (by decide)) (h 3 (by decide)) (P.bs y) (h 4 (by decide)) (h 5 (by decide)) (h 6 (by decide)) (P.bs z) (h 7 (by decide))
end WildCycles.Table.Ten
