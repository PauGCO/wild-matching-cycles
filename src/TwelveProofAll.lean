import TwelveProofL06P00
import TwelveProofL07P00
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Table.Twelve
variable (P : Desk 16 12 12 5)
theorem contacts2_4_6_8 : Quint12 2 4 6 8 := by
  intro P h e0 e1 e2 e3 e4
  exact piece35127 P (h 0 (by decide)) (P.bs (h 11 (by decide))) (P.bs e0) (h 1 (by decide)) (h 2 (by decide)) (P.bs e1) (h 3 (by decide)) (h 4 (by decide)) (P.bs e2) (h 5 (by decide)) (h 6 (by decide)) (P.bs e3) (h 7 (by decide)) (h 8 (by decide)) (P.bs e4) (h 9 (by decide)) (h 10 (by decide))
theorem contacts2_4_6_9 : Quint12 2 4 6 9 := by
  intro P h e0 e1 e2 e3 e4
  exact piece51046 P (h 0 (by decide)) (P.bs (h 11 (by decide))) (P.bs e0) (h 1 (by decide)) (h 2 (by decide)) (P.bs e1) (h 3 (by decide)) (h 4 (by decide)) (P.bs e2) (h 5 (by decide)) (h 6 (by decide)) (P.bs e3) (h 7 (by decide)) (h 8 (by decide)) (h 9 (by decide)) (P.bs e4) (h 10 (by decide))
theorem contacts2_4_7_9 : Quint12 2 4 7 9 := by
  intro P h e0 e1 e2 e3 e4
  exact piece65775 P (h 0 (by decide)) (P.bs (h 11 (by decide))) (P.bs e0) (h 1 (by decide)) (h 2 (by decide)) (P.bs e1) (h 3 (by decide)) (h 4 (by decide)) (P.bs e2) (h 5 (by decide)) (h 6 (by decide)) (h 7 (by decide)) (P.bs e3) (h 8 (by decide)) (h 9 (by decide)) (P.bs e4) (h 10 (by decide))
end WildCycles.Table.Twelve
