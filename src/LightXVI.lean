import CaseIXVI
set_option autoImplicit false
set_option maxHeartbeats 5600000
namespace WildCycles.Finish
open Split
variable {n b c a j k i l u v x y z f g e r w B m D : Nat} {G : Game n}
  {p q s h t : List Nat} {P V J Y A : Nat → Prop} {R : Adj}
theorem Stage.claim (st : Stage G P V J p t B b a c) (sep : Sep P V)
    (incl : ∀z,J z → V z) (mn : Least G P V J (t++p) b a c)
    (stop : ¬ Attain G P V J p B (t.length+1))
    (low : ∀x∈p,DegreeV G V x w) (le : t.length+v≤w) :
    Picks ((b-c)*v+(b+c-a)*(if c=0 then 0 else 2))
      (Seen G P V J (OpenR G V J t) (t++p) b a c) := by
  refine quota st.crew st.simple sharedOpen (st.block sep stop) ?_
  intro x j l
  have deg := low _ (st.ord sep l)
  apply st.visible sep stop l
  by_cases h : c=0
  · simp [h];exact deg.left le
  by_cases e : j=0
  · subst j
    exact deg.extra (st.two sep incl mn l (by omega)) (by simp [h];omega)
  simp [show 1-j=0 by omega]
  exact deg.left le

section
variable {L C M h₀ T F v₀ q₀ α : Nat}
theorem light (pos : 1≤L) (pv : 1≤v) (cost : 2*c≤a)
    (failure : (L+a-c)*v + (L+c)*(if c=0 then 0 else 2) ≤ v+C+a) :
    (L-1)*v+(if c=0 then 0 else 3)+(a-c)*(v-1)≤C := by
  have E : (L+a-c)*v = v + (L-1)*v + (a-c)*v := by
    conv => lhs;rw [show L+a-c=1+(L-1)+(a-c) by omega,Nat.add_mul,Nat.add_mul,Nat.one_mul]
  have A : (a-c)*v=(a-c)*(v-1)+(a-c) := by
    rw [←Nat.mul_succ, Nat.succ_eq_add_one,Nat.sub_add_cancel pv]
  split at failure <;> split <;> omega
theorem earlyCost (pg : 1≤g) (base : v₀+g=q₀+u) (pv : 1≤v₀)
    (early : v₀<v) (pairs : M≤q₀) (shape : L+v₀=g+α+v) (cost : 2*c≤a)
    (failure : (L+a-c)*v + (L+c)*(if c=0 then 0 else 2) ≤ v+(M+α)+a) :
    g=1 ∧ α=0 ∧ u=0 ∧ M=q₀ ∧ v=v₀+1 ∧ v=q₀ ∧ a=0 ∧ c=0 ∧ L=2 := by
  have H := light (by omega) (by omega) cost failure
  have low : (g+α)*v₀+(g+α)≤(L-1)*v := Nat.mul_le_mul (by omega : g+α≤L-1) early
  have lin : v₀+(g+α-1)≤(g+α)*v₀ := by
    have := Nat.mul_le_mul_left (g+α-1) pv
    rw [show g+α=g+α-1+1 by omega,Nat.succ_mul]
    omega
  have eql : g=1 ∧ α=0 ∧ u=0 ∧ M=q₀ := by omega
  have aux := Nat.mul_le_mul_right v (show 1≤L-1 by omega)
  have := Nat.mul_le_mul_left (a-c) (show 1≤v-1 by omega)
  omega

theorem directCost (pg : 1≤g) (pv : 1≤v) (eq : v+g=q₀+u) (pairs : M≤q₀)
    (width : 2≤h₀) : M+α < (g+α)*v+h₀ := by
  have := Nat.mul_le_mul_left (g+α-1) pv
  rw [show g+α=g+α-1+1 by omega,Nat.succ_mul]
  omega

theorem indirectCost (pg : 1≤g) (pv : 1≤v) (eq : v+g=q₀+u)
    (shape : L=g+2) (cost : 2*c≤a)
    (failure : (L+a-c)*v + (L+c)*(if c=0 then 0 else 2) ≤ v+2+a) :
    v=1 ∧ g=1 ∧ q₀+u=2 ∧ L=3 ∧ c=0 := by
  have H := light (by omega) pv cost failure
  have := Nat.mul_le_mul_left (L-1) pv
  have := Nat.mul_le_mul_right v (show 2≤L-1 by omega)
  split at H <;> omega

theorem thirdCost (pv : 1≤v) (pos : 1≤F) (cap : M≤F)
    (shape : L=F+α+v) (cost : 2*c≤a)
    (failure : (L+a-c)*v + (L+c)*(if c=0 then 0 else 2) ≤ v+(M+α)+a) :
    M=F ∧ v=1 ∧ c=0 ∧ (L-1)*v=M+α := by
  have H := light (by omega) pv cost failure
  have := Nat.mul_le_mul_left (L-1) pv
  split at H <;> omega

end
#print axioms Finish.light
#print axioms Finish.earlyCost
#print axioms Finish.indirectCost
#print axioms Finish.thirdCost
end WildCycles.Finish
