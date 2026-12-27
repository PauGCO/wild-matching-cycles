import TenTestXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}


theorem ten_local (h : listed 10 t D) : RingTest 10 t D := by
  by_cases ok : ready (10,t,D)=true
  · exact ledger_ok (by decide) ok
  have hz : (10,t,D) ∈ remaining := List.mem_filter.mpr
    ⟨ledger_complete _ _ _ (by decide) h,by simp [ok]⟩
  have small : remaining.all (fun z => decide (z.1=10 →
      (z.2.1=10 ∧ z.2.2=3) ∨ (z.2.1=10 ∧ z.2.2=4) ∨
      (z.2.1=11 ∧ z.2.2=3) ∨ (z.2.1=11 ∧ z.2.2=4) ∨ (z.2.1=11 ∧ z.2.2=5) ∨
      (z.2.1=12 ∧ z.2.2=4) ∨ (z.2.1=12 ∧ z.2.2=5) ∨
      (z.2.1=13 ∧ z.2.2=4))) := by decide
  have turn := of_decide_eq_true (List.all_eq_true.mp small (10,t,D) hz) rfl
  dsimp only at turn
  rcases turn with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Table.ten_test
  · exact edge_test (by decide) (by decide) (by decide)
  · exact new_test (by decide) (by decide) (by decide)
  · exact edge_test (by decide) (by decide) (by decide)
  · exact edge_three (by decide) (by decide) (by unfold EdgeThree; decide)
  · exact edge_three (by decide) (by decide) (by unfold EdgeThree; decide)
  · exact edge_three (by decide) (by decide) (by unfold EdgeThree; decide)
  exact late_small (by decide) (by decide) (by decide) (by decide)

theorem one_row_extension (hs : 10≤s) (maxs : s≤12) (ht : s≤t)
    (test : ∀j,listed s t j → RingTest s t j) : Extension s t := by
  by_cases wide : cutoff s≤t
  · exact step_every (by omega) ht wide
  have work : AtRing s t := by
    intro J c H no _ D lo lim half hard att uni
    exact test D (table_covers (by omega) maxs ht (by omega) (by omega) lo lim half hard) J c H no att uni
  have seven : 7≤s := by omega
  apply dense_reduction seven ht
  intro _ J c H no _
  apply Classical.byContradiction
  intro nr
  have nb : ¬ Has (target s t) (t-1+1) J.blue := by rwa [show t-1+1=t by omega]
  have stop : Stuck J c := fun ⟨d,_⟩ => nb ⟨d⟩
  have space : t-1+thirds s≤target s t := by unfold target;split <;> omega
  have cap := improved_mask seven nr c space stop (.inl nb)
  obtain ⟨D,le,bnd,eq⟩ := largest c cap
  have large : allowance s t < D := by
    apply Nat.lt_of_not_ge
    intro little
    exact nr (sparse_at seven ht little J c H bnd)
  obtain ⟨x,hx,p⟩ := eq.resolve_left (by omega)
  have hard := necessaryIX (by omega) ht J c H no nr large le ⟨x,hx,p⟩ bnd
  exact nr (work J c H no (profile_necessary seven ht J c H nr)
    D large le (half_ring c hx stop p) hard ⟨x,hx,p⟩ bnd)


theorem ten_forces (ht : 10≤t) : Forces (target 10 t) 10 t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    have ex := one_row_extension (by decide) (by decide) ht (fun _ h => ten_local h)
    by_cases diag : t=10
    · subst t
      exact lift_diag_at (nine_nine.1.mono (by decide)) ex
    exact lift_off (by decide) (by omega) (ih (t-1) (by omega) (by omega)) ex

theorem ten_row (ht : 10≤t) : Exact 10 t (t+3) := by
  have q := exact_of_upper (by decide) ht (ten_forces ht)
  rwa [show target 10 t=t+3 by unfold target thirds;split <;> omega] at q

theorem all_small (hs : 3≤s) (ht : s≤t) (le : s≤10) : Exact s t (answer s t) := by
  by_cases small : s≤9
  · exact verified_final hs ht (.inl small)
  have := show s=10 by omega
  subst s
  rw [show answer 10 t=t+3 by unfold answer target thirds;split <;> (try split) <;> omega]
  exact ten_row ht

def last6 := last7.filter (fun z => !(z.1==10))
def SixLeft : Prop := ∀z ∈ last6,RingTest z.1 z.2.1 z.2.2
theorem table6 : last6 = [(11,11,4),(11,12,4),
    (12,12,4),(12,13,4),(12,13,5),(12,14,5)] := by decide

theorem finite6 : SixLeft ↔ SevenLeft := by
  constructor
  · intro test z hz
    by_cases h : z.1=10
    · obtain ⟨s,t,D⟩ := z
      change s=10 at h;subst s
      rw [table7] at hz
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hz
      obtain ⟨rfl,rfl⟩ : t=10 ∧ D=3 := by omega
      exact Table.ten_test
    exact test z (List.mem_filter.mpr ⟨hz,by simp [h]⟩)
  intro test z hz
  exact test z (List.mem_filter.mp hz).1

theorem six_strip : FullFormula ↔ SixLeft ∧ ThreeStrip := by rw [finite6,seven_strip]
theorem six_peaks : FullFormula ↔ SixLeft ∧ Unresolved := by rw [finite6,seven_peaks]
theorem six_five (d : DiracStatement) (w : WeakStatement) :
    FullFormula ↔ SixLeft ∧ Tests13 ∧ RestrictedFive := by rw [finite6,seven_five d w]

#check ten_row
#check all_small
#check six_strip
#check six_peaks
#check six_five
#print axioms Track.ten_local
#print axioms Track.one_row_extension
#print axioms Track.ten_forces
#print axioms Track.ten_row
#print axioms Track.all_small
#print axioms Track.table6
#print axioms Track.finite6
#print axioms Track.six_strip
#print axioms Track.six_peaks
#print axioms Track.six_five
end WildCycles.Track
