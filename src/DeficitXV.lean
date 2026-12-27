import Init
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace WildCycles.Finish
variable {L a c v C M h T F b z f q u g i j p r w D α : Nat}

/-- L is the number of active ordinary outsiders minus the number of
operations. The ordinary paths have a attachments and c doubles. -/
theorem deficit (pos : 1≤L) (pv : 1≤v) (cost : 2*c≤a)
    (failure : (L+a-c)*v + 2*c*(L+c) ≤ v+C+a) :
    (L-1)*v+3*c+(a-c)*(v-1)≤C := by
  have E : (L+a-c)*v = v + (L-1)*v + (a-c)*v := by
    conv => lhs;rw [show L+a-c=1+(L-1)+(a-c) by omega,Nat.add_mul,Nat.add_mul,Nat.one_mul]
  have A : (a-c)*v=(a-c)*(v-1)+(a-c) := by
    rw [←Nat.mul_succ, Nat.succ_eq_add_one,Nat.sub_add_cancel pv]
  have B : 4*c≤2*c*(L+c) := by
    by_cases zero : c=0
    · simp [zero]
    have := Nat.mul_le_mul_left (2*c) (show 2≤L+c by omega)
    omega
  omega

theorem rigid (pos : 1≤L) (pv : 1≤v) (cost : 2*c≤a)
    (cap : (L-1)*v≤C) (tie : C≤(L-1)*v)
    (lower : (L+a-c)*v + 2*c*(L+c) ≤ T) (pool : T≤v+C+a) :
    c=0 ∧ (2≤v → a=0) ∧ T=(L+a)*v ∧ T=v+C+a := by
  have h := deficit pos pv cost (Nat.le_trans lower pool)
  have z : c=0 := by omega
  subst c
  simp only [Nat.sub_zero,Nat.mul_zero,Nat.zero_mul,Nat.add_zero] at lower h
  have av : (L+a)*v = v+(L-1)*v+a*v := by
    conv => lhs;rw [show L+a=1+(L-1)+a by omega,Nat.add_mul,Nat.add_mul,Nat.one_mul]
  have lo : a≤a*v := by simpa using Nat.mul_le_mul_left a pv
  have up : 2≤v → a=0 := by
    intro high
    have := Nat.mul_le_mul_left a (show 1≤v-1 by omega)
    omega
  omega

theorem at_zero (pos : 1≤L) (cost : 2*c≤a)
    (lower : L+a-c+2*c*(L+c) ≤ T+z) (pool : T+z≤L+a) :
    c=0 ∧ T+z=L+a := by
  have := Nat.mul_le_mul_left (2*c) (show 1≤L+c by omega)
  omega

theorem at_minus_one (pos : 1≤L) (cost : 2*c≤a)
    (lower : L+a-c+(L+c)*(2*c-1) ≤ T+z) : L+a≤T+z := by
  by_cases zero : c=0
  · omega
  have := Nat.mul_le_mul_right (2*c-1) (show 1≤L+c by omega)
  omega

theorem no_transfer (pos : 1≤F) (cap : M≤F) (cost : 2*c≤a)
    (kind : f=1 ∨ (f=2 ∧ 1≤c))
    (seen : f*(F-1+a-c)+(F-1+c)*(2*c-f)≤T) :
    M+a≤T+1 := by
  by_cases z : c=0
  · have eq : f=1 := by omega
    subst f;subst c;simp at seen;omega
  have l := Nat.mul_le_mul_right (2*c-f) (show 1≤F-1+c by omega)
  rcases kind with h|⟨h,_⟩ <;> subst f <;> omega

/-- Here c counts only doubles outside the exceptional path. The estimate
even allows two lost representatives, one on the receiving path and one
on the exceptional path. -/
theorem transfer (width : 2≤h) (small : M≤F) (notless : c≤z)
    (seen : h + (F+a-(3+c)) + z*(2*c-1) ≤ T + (F-M)) :
    M+a≤T+1 := by
  have aux : c≤z*(2*c-1) := by
    by_cases zero : c=0
    · omega
    have := Nat.mul_le_mul_right (2*c-1) (show 1≤z by omega)
    omega
  omega

#print axioms Finish.deficit
#print axioms Finish.rigid
#print axioms Finish.at_zero
#print axioms Finish.at_minus_one
#print axioms Finish.no_transfer
#print axioms Finish.transfer
end WildCycles.Finish
