import Check10All
import Check11All
import RingStep

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace WildCycles
namespace Ring
theorem ten : Checked 10 := by
  intro u v ok
  unfold Normal at ok
  have cases : u=2 ∧ v=4 ∨ u=2 ∧ v=5 ∨ u=2 ∧ v=6 ∨ u=2 ∧ v=7 ∨ u=3 ∧ v=6 := by omega
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact G10.contacts24
  · exact G10.contacts25
  · exact G10.contacts26
  · exact G10.contacts27
  exact G10.contacts36

theorem eleven : Checked 11 := by
  intro u v ok
  unfold Normal at ok
  have cases : u=2 ∧ v=4 ∨ u=2 ∧ v=5 ∨ u=2 ∧ v=6 ∨ u=2 ∧ v=7 ∨ u=2 ∧ v=8 ∨
      u=3 ∧ v=6 ∨ u=3 ∧ v=7 := by omega
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact G11.contacts24
  · exact G11.contacts25
  · exact G11.contacts26
  · exact G11.contacts27
  · exact G11.contacts28
  · exact G11.contacts36
  exact G11.contacts37
end Ring

variable {s t : Nat}
theorem nine_row (ht : 9≤t) : Exact 9 t (answer 9 t) := Ring.nine Ring.ten Ring.eleven ht
theorem nine_off (ht : 10≤t) : Exact 9 t (t+2) := by
  have q := nine_row (t:=t) (by omega)
  rwa [show answer 9 t=t+2 by unfold answer target thirds;split <;> (try split) <;> omega] at q

theorem verified_final (hs : 3≤s) (ht : s≤t) (zone : s≤9 ∨ boundIX s≤t) :
    Exact s t (answer s t) := by
  by_cases eq : s=9
  · subst s;exact nine_row ht
  exact exactIX hs ht (by omega)

/-- This is the infinite residual proposition with no external computational premise. -/
def Residual : Prop := ∀s t, 10≤s → s≤t → t<stepIX s → AtRing s t

theorem residual_iff : Residual ↔ FullFormula := by
  rw [← final_equivalence]
  constructor
  · intro test s t hs ht start hi
    by_cases small : s=9
    · subst s
      intro G _ _ no _ _ _ _ _ _ _ _
      have h := (nine_off (t:=t) (by omega)).1
      rw [show t+2=target 9 t by unfold target thirds;split <;> omega] at h
      exact (h G).resolve_right no
    exact test s t (by omega) ht (by unfold cutoff at hi;split at hi <;> omega)
  intro val s t hs ht hi
  exact val s t (by omega) ht (by omega) (by unfold cutoff;split <;> omega)

/-- Only the 28 rows of cases.tsv with first column at least ten are now required. -/
def Tests10to12 : Prop := ∀s t D, 10≤s → listed s t D → RingTest s t D

theorem tables (tests : Tests10to12) : FiniteChecks := by
  intro s t D list
  by_cases big : 10≤s
  · exact tests s t D big list
  have cases : s=9 ∧ (t=11 ∨ t=12) ∧ 3≤D := by
    by_cases small : s=9 ∧ (t=11 ∨ t=12)
    · rcases small with ⟨rfl,rfl|rfl⟩ <;> simp [listed,intervalIX] at list <;> omega
    have empty : intervalIX s t=(1,0) := by
      unfold intervalIX
      repeat rw [if_neg (by omega)]
    unfold listed at list
    rw [empty] at list
    simp at list
    omega
  obtain ⟨rfl,h,d⟩ := cases
  exact Ring.at_nine Ring.ten Ring.eleven (by omega) (by omega) d

theorem through_twelve (checks : Tests10to12) (hs : 3≤s) (ht : s≤t) (maxs : s≤12) :
    Exact s t (answer s t) := first_twelve (tables checks) hs ht maxs

theorem final_split : FullFormula ↔ Tests10to12 ∧ RangeRest := by
  rw [split_both]
  exact ⟨fun ⟨all,rest⟩ => ⟨fun s t D _ => all s t D,rest⟩,
    fun ⟨tests,rest⟩ => ⟨tables tests,rest⟩⟩
end WildCycles
