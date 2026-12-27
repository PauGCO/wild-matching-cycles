import Init
/- Tests of the numerical implications used after a failed path operation.
   The hypotheses explicitly include the counting inequality. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace WildCycles.Counts
variable {R v C a c e g u q t b j E L d r M i : Nat}

def Fits (R v C a c e : Nat) : Prop :=
  (R+a-c)*v+2*c*(R+c)+e ≤ v+C+a

/-- At a failed operation, R+a paths with c doubles, a assignments,
and e further disjoint fresh contacts. -/
theorem margin (hr : 1≤R) (hv : 1≤v) (ha : 2*c≤a)
    (h : Fits R v C a c e) :
    (R-1)*v+e≤C ∧ ((R-1)*v+e=C → c=0 ∧ (a=0 ∨ v=1)) := by
  have split : (R+a-c)*v=(R-1)*v+v+(a-c)*v := by
    rw [show R+a-c=R-1+1+(a-c) by omega,Nat.add_mul,Nat.add_mul,Nat.one_mul]
  have first : a-c≤(a-c)*v := Nat.le_mul_of_pos_right _ hv
  have second : 2*c≤2*c*(R+c) := Nat.le_mul_of_pos_right _ (by omega)
  unfold Fits at h
  constructor
  · omega
  intro tie
  have eq : c=0 := by omega
  refine ⟨eq,?_⟩
  by_cases two : 2≤v
  · have g := Nat.mul_le_mul_left (a-c) two
    rw [Nat.mul_two] at g
    omega
  omega

theorem small_stop (he : 1≤E) (hb : 1≤b) (bound : L≤d+4*E) (four : 4≤r)
    (h : r*(E+b-1)+d+j≤L+b-1) :
    r=4 ∧ b=1 ∧ 4*E+d=L ∧ j=0 := by
  have use := Nat.mul_le_mul_right (E+b-1) four
  have eq : b=1 := by omega
  have strict : r≤4 := by
    apply Nat.le_of_not_gt;intro gt
    have := Nat.mul_le_mul_right (E+b-1) (show 5≤r by omega)
    omega
  omega

/-- The L6 direct-end inequality uses a common set of positions. -/
theorem direct_large (hg : 2≤g) (hv : 1≤v) (rel : q+u=g+v)
    (param : t≤u+1) (extra : 1≤e) (common : 3*g≤e+t+u) :
    max 2 q<g*v+e := by
  have lo : g≤g*v := Nat.le_mul_of_pos_right _ hv
  have cross := Nat.mul_le_mul_left (v-1) hg
  rw [Nat.mul_comm (v-1) g,Nat.mul_sub,Nat.mul_one] at cross
  omega

theorem final_two (hq : 1≤q) (hm : M≤q) (ha : 2*c≤a)
    (h : Fits 2 (q+u) (M+2) a c (q+u+1)) :
    q=1 ∧ M=1 ∧ u=0 ∧ c=0 := by
  obtain ⟨le,tie⟩ := margin (by decide : 1≤2) (by omega) ha h
  simp only [Nat.reduceSub,Nat.one_mul] at le tie
  have z := tie (by omega)
  omega

theorem final_one (hq : 1≤q) (hm : M≤q) (ha : 2*c≤a)
    (h : Fits 1 (q+u) (M+1+(if M=0 then 1 else 0)) a c (q+u+1)) :
    u=0 ∧ c=0 ∧ (q=1 ∨ (q=M ∧ a=0)) := by
  obtain ⟨le,tie⟩ := margin (by decide : 1≤1) (by omega) ha h
  simp only [Nat.reduceSub,Nat.zero_mul] at le tie
  split at le <;> (try split at tie) <;> have z := tie (by omega) <;> omega

theorem earlier_one (hq : 1≤q) (hm : M≤q) (hi : 1≤i) (ha : 2*c≤a)
    (h : Fits (1+i) (q+u+i) (M+1+(if M=0 then 1 else 0)) a c 0) :
    i=1 ∧ u=0 ∧ c=0 ∧ a=0 ∧ (q=1 ∨ M=q) := by
  obtain ⟨le,tie⟩ := margin (by omega) (by omega) ha h
  have low := Nat.le_mul_of_pos_left (q+u+i) (show 0<1+i-1 by omega)
  split at le <;> (try split at tie) <;> have z := tie (by omega) <;> omega

theorem earlier_two (hq : 1≤q) (hm : M≤q) (hi : 1≤i) (ha : 2*c≤a)
    (h : Fits (2+i) (q+u+i) (M+2) a c 0) : False := by
  have le := (margin (by omega) (by omega) ha h).1
  have := Nat.mul_le_mul_right (q+u+i) (show 2≤2+i-1 by omega)
  omega

#print axioms Counts.margin
#print axioms Counts.small_stop
#print axioms Counts.direct_large
#print axioms Counts.final_two
#print axioms Counts.final_one
#print axioms Counts.earlier_one
#print axioms Counts.earlier_two
end WildCycles.Counts
