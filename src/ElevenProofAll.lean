import ElevenProofL04P00
import ElevenProofL05P00
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Table.Eleven
variable (P : Desk 14 10 11 4)
theorem contacts2_4_6 : Quad10 2 4 6 := by
  intro P h e0 e1 e2 e3
  exact piece15320 P (h 0 (by decide)) (P.bs (h 9 (by decide))) (P.bs e0) (h 1 (by decide)) (h 2 (by decide)) (P.bs e1) (h 3 (by decide)) (h 4 (by decide)) (P.bs e2) (h 5 (by decide)) (h 6 (by decide)) (P.bs e3) (h 7 (by decide)) (h 8 (by decide))
theorem contacts2_4_7 : Quad10 2 4 7 := by
  intro P h e0 e1 e2 e3
  exact piece21572 P (h 0 (by decide)) (P.bs (h 9 (by decide))) (P.bs e0) (h 1 (by decide)) (h 2 (by decide)) (P.bs e1) (h 3 (by decide)) (h 4 (by decide)) (P.bs e2) (h 5 (by decide)) (h 6 (by decide)) (h 7 (by decide)) (P.bs e3) (h 8 (by decide))
theorem contacts2_5_7 : Quad10 2 5 7 := by
  intro P h e0 e1 e2 e3
  exact piece27343 P (h 0 (by decide)) (P.bs (h 9 (by decide))) (P.bs e0) (h 1 (by decide)) (h 2 (by decide)) (P.bs e1) (h 3 (by decide)) (h 4 (by decide)) (h 5 (by decide)) (P.bs e2) (h 6 (by decide)) (h 7 (by decide)) (P.bs e3) (h 8 (by decide))
end WildCycles.Table.Eleven
