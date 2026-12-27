import ElevenTestXI
import ThreeTestsXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem eleven_local (h : listed 11 t D) : RingTest 11 t D := by
  by_cases ok : ready (11,t,D)=true
  · exact ledger_ok (by decide) ok
  have hz : (11,t,D) ∈ remaining := List.mem_filter.mpr
    ⟨ledger_complete _ _ _ (by decide) h,by simp [ok]⟩
  have small : remaining.all (fun z => decide (z.1=11 →
      (z.2.1=11 ∧ z.2.2=2) ∨ (z.2.1=11 ∧ z.2.2=3) ∨ (z.2.1=11 ∧ z.2.2=4) ∨ (z.2.1=11 ∧ z.2.2=5) ∨
      (z.2.1=12 ∧ z.2.2=3) ∨ (z.2.1=12 ∧ z.2.2=4) ∨ (z.2.1=12 ∧ z.2.2=5) ∨
      (z.2.1=13 ∧ z.2.2=4) ∨ (z.2.1=13 ∧ z.2.2=5) ∨ (z.2.1=13 ∧ z.2.2=6) ∨
      (z.2.1=14 ∧ z.2.2=4) ∨ (z.2.1=14 ∧ z.2.2=5) ∨ (z.2.1=14 ∧ z.2.2=6) ∨
      (z.2.1=15 ∧ z.2.2=5))) := by decide
  have turn := of_decide_eq_true (List.all_eq_true.mp small (11,t,D) hz) rfl
  dsimp only at turn
  rcases turn with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact new_test (by decide) (by decide) (by decide)
  · exact tied11 Table.test10
  · exact Table.test10
  · exact edge_test (by decide) (by decide) (by decide)
  · exact new_test (by decide) (by decide) (by decide)
  · exact offset11
  · exact edge_test (by decide) (by decide) (by decide)
  · exact new_test (by decide) (by decide) (by decide)
  · exact edge_test (by decide) (by decide) (by decide)
  · exact edge_three (by decide) (by decide) (by unfold EdgeThree; decide)
  · exact high_first (by decide) (by decide) (by decide) (by decide)
  · exact edge_three (by decide) (by decide) (by unfold EdgeThree; decide)
  · exact edge_three (by decide) (by decide) (by unfold EdgeThree; decide)
  exact late_small (by decide) (by decide) (by decide) (by decide)

theorem eleven_forces (ht : 11≤t) : Forces (target 11 t) 11 t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    have ex := one_row_extension (by decide) (by decide) ht (fun _ h => eleven_local h)
    by_cases diag : t=11
    · subst t
      exact lift_diag_at ((ten_forces (t:=10) (by decide)).mono (by decide)) ex
    exact lift_off (by decide) (by omega) (ih (t-1) (by omega) (by omega)) ex

theorem eleven_row (ht : 11≤t) : Exact 11 t (t+3) := by
  have q := exact_of_upper (by decide) ht (eleven_forces ht)
  rwa [show target 11 t=t+3 by unfold target thirds;split <;> omega] at q

theorem twelve_self : Exact 12 12 16 := by
  have ex : Extension 12 12 := by
    apply one_row_extension (by decide) (by decide) (by decide)
    intro j h
    have hz := ledger_complete _ _ _ (by decide) h
    have small : ledger.all (fun z => decide (z.1=12 → z.2.1=12 → z.2.2=4 ∨ z.2.2=5)) := by decide
    have turn := of_decide_eq_true (List.all_eq_true.mp small (12,12,j) hz) rfl rfl
    change j=4 ∨ j=5 at turn
    rcases turn with rfl|rfl
    · exact diagonal12
    exact edge_test (by decide) (by decide) (by decide)
  change Exact 12 12 (target 12 12)
  exact exact_of_upper (by decide) (by decide)
    (lift_diag_at ((eleven_forces (t:=11) (by decide)).mono (by decide)) ex)

def TwoLeft : Prop := RingTest 12 13 5 ∧ RingTest 12 14 5

theorem finite_two : TwoLeft ↔ ThreeLeft := by
  constructor
  · intro test z hz
    rw [table3] at hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    · exact Table.test10
    · exact test.1
    exact test.2
  exact fun test => ⟨test (12,13,5) (by decide),test (12,14,5) (by decide)⟩

theorem two_strip : FullFormula ↔ TwoLeft ∧ ThreeStrip := by rw [finite_two,three_strip]
#check eleven_row
#check twelve_self
#check two_strip
#print axioms Track.eleven_row
#print axioms Track.twelve_self
#print axioms Track.two_strip
end WildCycles.Track
