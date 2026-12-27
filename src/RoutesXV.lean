import DeficitXV
set_option autoImplicit false
set_option maxHeartbeats 4400000
namespace WildCycles.Finish
variable {L a c v C M h T F v₀ f q u g i j p r w D α : Nat}

theorem case_I (pv : 1≤v) (shape : L=u+v) (cost : 2*c≤a)
    (failure : (L+a-c)*v + 2*c*(L+c) ≤ v+0+a) :
    u=0 ∧ v=1 ∧ c=0 := by
  have H := deficit (by omega) pv cost failure
  have := Nat.mul_le_mul_left (L-1) pv
  omega

theorem case_II_early (pg : 1≤g) (base : v₀+g=q+u) (pv : 1≤v₀)
    (early : v₀<v) (pairs : M≤q) (shape : L+v₀=g+α+v) (cost : 2*c≤a)
    (failure : (L+a-c)*v + 2*c*(L+c) ≤ v+(M+α)+a) :
    g=1 ∧ α=0 ∧ u=0 ∧ M=q ∧ v=v₀+1 ∧ v=q ∧ a=0 ∧ c=0 ∧ L=2 := by
  have H := deficit (by omega) (by omega) cost failure
  have low : (g+α)*v₀+(g+α)≤(L-1)*v := Nat.mul_le_mul (by omega : g+α≤L-1) early
  have lin : v₀+(g+α-1)≤(g+α)*v₀ := by
    have := Nat.mul_le_mul_left (g+α-1) pv
    rw [show g+α=g+α-1+1 by omega,Nat.succ_mul]
    omega
  have eql : g=1 ∧ α=0 ∧ u=0 ∧ M=q := by omega
  have aux := Nat.mul_le_mul_right v (show 1≤L-1 by omega)
  have := Nat.mul_le_mul_left (a-c) (show 1≤v-1 by omega)
  omega

theorem case_II_direct (pg : 1≤g) (pv : 1≤v) (eq : v+g=q+u) (pairs : M≤q)
    (width : 2≤h) : M+α < (g+α)*v+h := by
  have := Nat.mul_le_mul_left (g+α-1) pv
  rw [show g+α=g+α-1+1 by omega,Nat.succ_mul]
  omega

theorem case_II_indirect (pg : 1≤g) (pv : 1≤v) (eq : v+g=q+u)
    (shape : L=g+2) (cost : 2*c≤a)
    (failure : (L+a-c)*v + 2*c*(L+c) ≤ v+2+a) :
    v=1 ∧ g=1 ∧ q+u=2 ∧ L=3 ∧ c=0 := by
  have := deficit (by omega) pv cost failure
  have := Nat.mul_le_mul_left (L-1) pv
  have := Nat.mul_le_mul_right v (show 2≤L-1 by omega)
  omega

theorem case_III (pv : 1≤v) (pos : 1≤F) (cap : M≤F)
    (shape : L=F+α+v) (cost : 2*c≤a)
    (failure : (L+a-c)*v + 2*c*(L+c) ≤ v+(M+α)+a) :
    M=F ∧ v=1 ∧ c=0 ∧ (L-1)*v=M+α := by
  have := deficit (by omega) pv cost failure
  have := Nat.mul_le_mul_left (L-1) pv
  omega

theorem case_IV_early (pv : 2≤v) (pos : 1≤F) (cap : M≤F)
    (kind : α=2 ∨ (α=1 ∧ F=1 ∧ M=1)) (shape : L+2=F+α+v) (cost : 2*c≤a)
    (failure : (L+a-c)*v + 2*c*(L+c) ≤ v+(M+α)+a) :
    α=1 ∧ F=1 ∧ M=1 ∧ v=2 ∧ c=0 ∧ a=0 ∧ L=2 := by
  have := deficit (by omega) (by omega) cost failure
  have := Nat.mul_le_mul_left (L-1) pv
  have := Nat.mul_le_mul_left (a-c) (show 1≤v-1 by omega)
  omega

theorem case_IV_next (pos : 1≤F) (cap : M≤F)
    (kind : 1≤α) (shape : L+1=F+α) (cost : 2*c≤a)
    (failure : (L+a-c)*1 + 2*c*(L+c) ≤ 1+(M+α)+a) :
    c=0 ∧ 1+(M+α)+a≤L+a+2 ∧ (α=2 → 1+(M+α)+a<3*(L+a)) := by
  have := deficit (by omega) (by omega) cost failure
  omega

/-- After an ordinary success with a direct edge still present, the lower
bound on the seen positions leaves at most two gaps. -/
theorem surviving_direct (cost : 2*c≤a)
    (seen : a-c+c*(2*c-1)≤T) : 2+a≤T+2 := by
  by_cases z : c=0
  · omega
  have := Nat.mul_le_mul_left c (show 1≤2*c-1 by omega)
  omega

#print axioms Finish.case_I
#print axioms Finish.case_II_early
#print axioms Finish.case_II_direct
#print axioms Finish.case_II_indirect
#print axioms Finish.case_III
#print axioms Finish.case_IV_early
#print axioms Finish.case_IV_next
#print axioms Finish.surviving_direct
end WildCycles.Finish
