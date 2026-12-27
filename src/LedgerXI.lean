import OddXI
set_option autoImplicit false
set_option maxHeartbeats 12800000
set_option maxRecDepth 8192
namespace WildCycles.Track

def ledger : List (Nat × Nat × Nat) := [
  (10,10,2), (10,10,3), (10,10,4), (10,11,3), (10,11,4), (10,11,5), (10,12,4),
  (10,12,5), (10,13,4), (10,13,5), (10,13,6), (10,14,5), (10,14,6), (10,15,5),
  (10,15,6), (10,16,6), (10,17,6), (11,11,2), (11,11,3), (11,11,4), (11,11,5),
  (11,12,3), (11,12,4), (11,12,5), (11,13,3), (11,13,4), (11,13,5), (11,13,6),
  (11,14,4), (11,14,5), (11,14,6), (11,15,5), (11,15,6), (11,15,7), (11,16,5),
  (11,16,6), (11,16,7), (11,17,6), (11,17,7), (11,18,6), (11,18,7), (11,19,7),
  (11,20,7), (12,12,4), (12,12,5), (12,13,2), (12,13,3), (12,13,4), (12,13,5),
  (12,13,6), (12,14,3), (12,14,4), (12,14,5), (12,14,6), (12,15,3), (12,15,4),
  (12,15,5), (12,15,6), (12,15,7), (12,16,4), (12,16,5), (12,16,6), (12,16,7),
  (12,17,4), (12,17,5), (12,17,6), (12,17,7), (12,18,6), (12,18,7), (12,19,6),
  (12,19,7), (12,20,7), (12,21,7)]

def ready (z : Nat × Nat × Nat) : Bool := by
  let s := z.1
  let t := z.2.1
  let d := z.2.2
  have : Decidable (s≤t ∧ Numeric (t-1) (bases s t) (doubles s t) d) := by
    unfold Numeric;infer_instance
  exact decide (s≤t ∧ Numeric (t-1) (bases s t) (doubles s t) d)

theorem ledger_count : ledger.length=73 ∧ (ledger.filter ready).length=33 ∧
    (ledger.filter (fun z => !ready z)).length=40 := by decide

theorem ledger_ok {s t D : Nat} (hs : 10≤s) (z : ready (s,t,D)=true) :
    RingTest s t D := by
  letI : Decidable (s≤t ∧ Numeric (t-1) (bases s t) (doubles s t) D) := by
    unfold Numeric;infer_instance
  change decide (s≤t ∧ Numeric (t-1) (bases s t) (doubles s t) D)=true at z
  have test := of_decide_eq_true z
  exact numeric_ok hs test.1 test.2

#print axioms Track.ledger_count
#print axioms Track.ledger_ok

def remaining := ledger.filter (fun z => !ready z)

theorem ledger_sound : ∀z ∈ ledger, 10≤z.1 ∧ listed z.1 z.2.1 z.2.2 := by
  have check : ledger.all (fun z => decide (10≤z.1 ∧ (intervalIX z.1 z.2.1).1 ≤ z.2.2 ∧ z.2.2 ≤ (intervalIX z.1 z.2.1).2)) := by decide
  intro z hz
  unfold listed
  exact of_decide_eq_true (List.all_eq_true.mp check _ hz)

theorem ledger_unique : ledger.Nodup := by decide

set_option maxHeartbeats 60000000 in
theorem ledger_complete (s t D : Nat) (hs : 10≤s) (h : listed s t D) :
    (s,t,D) ∈ ledger := by
  unfold listed at h
  generalize eq : intervalIX s t = e at h
  unfold intervalIX at eq
  by_cases hst : s=9 ∧ t=11
  · omega
  rw [if_neg hst] at eq
  clear hst
  by_cases hst : s=9 ∧ t=12
  · omega
  rw [if_neg hst] at eq
  clear hst
  by_cases hst : s=10 ∧ t=10
  · rw [if_pos hst] at eq
    obtain ⟨rfl,rfl⟩ := hst
    subst e
    dsimp only at h
    rcases (show D=2 ∨ D=3 ∨ D=4 by omega) with rfl|rfl|rfl <;> decide
  rw [if_neg hst] at eq
  clear hst
  by_cases hst : s=10 ∧ t=11
  · rw [if_pos hst] at eq
    obtain ⟨rfl,rfl⟩ := hst
    subst e
    dsimp only at h
    rcases (show D=3 ∨ D=4 ∨ D=5 by omega) with rfl|rfl|rfl <;> decide
  rw [if_neg hst] at eq
  clear hst
  by_cases hst : s=10 ∧ t=12
  · rw [if_pos hst] at eq
    obtain ⟨rfl,rfl⟩ := hst
    subst e
    dsimp only at h
    rcases (show D=4 ∨ D=5 by omega) with rfl|rfl <;> decide
  rw [if_neg hst] at eq
  clear hst
  by_cases hst : s=10 ∧ t=13
  · rw [if_pos hst] at eq
    obtain ⟨rfl,rfl⟩ := hst
    subst e
    dsimp only at h
    rcases (show D=4 ∨ D=5 ∨ D=6 by omega) with rfl|rfl|rfl <;> decide
  rw [if_neg hst] at eq
  clear hst
  by_cases hst : s=10 ∧ t=14
  · rw [if_pos hst] at eq
    obtain ⟨rfl,rfl⟩ := hst
    subst e
    dsimp only at h
    rcases (show D=5 ∨ D=6 by omega) with rfl|rfl <;> decide
  rw [if_neg hst] at eq
  clear hst
  by_cases hst : s=10 ∧ t=15
  · rw [if_pos hst] at eq
    obtain ⟨rfl,rfl⟩ := hst
    subst e
    dsimp only at h
    rcases (show D=5 ∨ D=6 by omega) with rfl|rfl <;> decide
  rw [if_neg hst] at eq
  clear hst
  by_cases hst : s=10 ∧ t=16
  · rw [if_pos hst] at eq
    obtain ⟨rfl,rfl⟩ := hst
    subst e
    dsimp only at h
    rcases (show D=6 by omega) with rfl <;> decide
  rw [if_neg hst] at eq
  clear hst
  by_cases hst : s=10 ∧ t=17
  · rw [if_pos hst] at eq
    obtain ⟨rfl,rfl⟩ := hst
    subst e
    dsimp only at h
    rcases (show D=6 by omega) with rfl <;> decide
  rw [if_neg hst] at eq
  clear hst
  by_cases hst : s=11 ∧ t=11
  · rw [if_pos hst] at eq
    obtain ⟨rfl,rfl⟩ := hst
    subst e
    dsimp only at h
    rcases (show D=2 ∨ D=3 ∨ D=4 ∨ D=5 by omega) with rfl|rfl|rfl|rfl <;> decide
  rw [if_neg hst] at eq
  clear hst
  by_cases hst : s=11 ∧ t=12
  · rw [if_pos hst] at eq
    obtain ⟨rfl,rfl⟩ := hst
    subst e
    dsimp only at h
    rcases (show D=3 ∨ D=4 ∨ D=5 by omega) with rfl|rfl|rfl <;> decide
  rw [if_neg hst] at eq
  clear hst
  by_cases hst : s=11 ∧ t=13
  · rw [if_pos hst] at eq
    obtain ⟨rfl,rfl⟩ := hst
    subst e
    dsimp only at h
    rcases (show D=3 ∨ D=4 ∨ D=5 ∨ D=6 by omega) with rfl|rfl|rfl|rfl <;> decide
  rw [if_neg hst] at eq
  clear hst
  by_cases hst : s=11 ∧ t=14
  · rw [if_pos hst] at eq
    obtain ⟨rfl,rfl⟩ := hst
    subst e
    dsimp only at h
    rcases (show D=4 ∨ D=5 ∨ D=6 by omega) with rfl|rfl|rfl <;> decide
  rw [if_neg hst] at eq
  clear hst
  by_cases hst : s=11 ∧ t=15
  · rw [if_pos hst] at eq
    obtain ⟨rfl,rfl⟩ := hst
    subst e
    dsimp only at h
    rcases (show D=5 ∨ D=6 ∨ D=7 by omega) with rfl|rfl|rfl <;> decide
  rw [if_neg hst] at eq
  clear hst
  by_cases hst : s=11 ∧ t=16
  · rw [if_pos hst] at eq
    obtain ⟨rfl,rfl⟩ := hst
    subst e
    dsimp only at h
    rcases (show D=5 ∨ D=6 ∨ D=7 by omega) with rfl|rfl|rfl <;> decide
  rw [if_neg hst] at eq
  clear hst
  by_cases hst : s=11 ∧ t=17
  · rw [if_pos hst] at eq
    obtain ⟨rfl,rfl⟩ := hst
    subst e
    dsimp only at h
    rcases (show D=6 ∨ D=7 by omega) with rfl|rfl <;> decide
  rw [if_neg hst] at eq
  clear hst
  by_cases hst : s=11 ∧ t=18
  · rw [if_pos hst] at eq
    obtain ⟨rfl,rfl⟩ := hst
    subst e
    dsimp only at h
    rcases (show D=6 ∨ D=7 by omega) with rfl|rfl <;> decide
  rw [if_neg hst] at eq
  clear hst
  by_cases hst : s=11 ∧ t=19
  · rw [if_pos hst] at eq
    obtain ⟨rfl,rfl⟩ := hst
    subst e
    dsimp only at h
    rcases (show D=7 by omega) with rfl <;> decide
  rw [if_neg hst] at eq
  clear hst
  by_cases hst : s=11 ∧ t=20
  · rw [if_pos hst] at eq
    obtain ⟨rfl,rfl⟩ := hst
    subst e
    dsimp only at h
    rcases (show D=7 by omega) with rfl <;> decide
  rw [if_neg hst] at eq
  clear hst
  by_cases hst : s=12 ∧ t=12
  · rw [if_pos hst] at eq
    obtain ⟨rfl,rfl⟩ := hst
    subst e
    dsimp only at h
    rcases (show D=4 ∨ D=5 by omega) with rfl|rfl <;> decide
  rw [if_neg hst] at eq
  clear hst
  by_cases hst : s=12 ∧ t=13
  · rw [if_pos hst] at eq
    obtain ⟨rfl,rfl⟩ := hst
    subst e
    dsimp only at h
    rcases (show D=2 ∨ D=3 ∨ D=4 ∨ D=5 ∨ D=6 by omega) with rfl|rfl|rfl|rfl|rfl <;> decide
  rw [if_neg hst] at eq
  clear hst
  by_cases hst : s=12 ∧ t=14
  · rw [if_pos hst] at eq
    obtain ⟨rfl,rfl⟩ := hst
    subst e
    dsimp only at h
    rcases (show D=3 ∨ D=4 ∨ D=5 ∨ D=6 by omega) with rfl|rfl|rfl|rfl <;> decide
  rw [if_neg hst] at eq
  clear hst
  by_cases hst : s=12 ∧ t=15
  · rw [if_pos hst] at eq
    obtain ⟨rfl,rfl⟩ := hst
    subst e
    dsimp only at h
    rcases (show D=3 ∨ D=4 ∨ D=5 ∨ D=6 ∨ D=7 by omega) with rfl|rfl|rfl|rfl|rfl <;> decide
  rw [if_neg hst] at eq
  clear hst
  by_cases hst : s=12 ∧ t=16
  · rw [if_pos hst] at eq
    obtain ⟨rfl,rfl⟩ := hst
    subst e
    dsimp only at h
    rcases (show D=4 ∨ D=5 ∨ D=6 ∨ D=7 by omega) with rfl|rfl|rfl|rfl <;> decide
  rw [if_neg hst] at eq
  clear hst
  by_cases hst : s=12 ∧ t=17
  · rw [if_pos hst] at eq
    obtain ⟨rfl,rfl⟩ := hst
    subst e
    dsimp only at h
    rcases (show D=4 ∨ D=5 ∨ D=6 ∨ D=7 by omega) with rfl|rfl|rfl|rfl <;> decide
  rw [if_neg hst] at eq
  clear hst
  by_cases hst : s=12 ∧ t=18
  · rw [if_pos hst] at eq
    obtain ⟨rfl,rfl⟩ := hst
    subst e
    dsimp only at h
    rcases (show D=6 ∨ D=7 by omega) with rfl|rfl <;> decide
  rw [if_neg hst] at eq
  clear hst
  by_cases hst : s=12 ∧ t=19
  · rw [if_pos hst] at eq
    obtain ⟨rfl,rfl⟩ := hst
    subst e
    dsimp only at h
    rcases (show D=6 ∨ D=7 by omega) with rfl|rfl <;> decide
  rw [if_neg hst] at eq
  clear hst
  by_cases hst : s=12 ∧ t=20
  · rw [if_pos hst] at eq
    obtain ⟨rfl,rfl⟩ := hst
    subst e
    dsimp only at h
    rcases (show D=7 by omega) with rfl <;> decide
  rw [if_neg hst] at eq
  clear hst
  by_cases hst : s=12 ∧ t=21
  · rw [if_pos hst] at eq
    obtain ⟨rfl,rfl⟩ := hst
    subst e
    dsimp only at h
    rcases (show D=7 by omega) with rfl <;> decide
  rw [if_neg hst] at eq
  clear hst
  subst e
  dsimp only at h
  omega

def Forty : Prop := ∀z ∈ remaining,RingTest z.1 z.2.1 z.2.2

theorem finite_exact : Forty ↔ Tests10to12 := by
  constructor
  · intro test s t D hs h
    by_cases ok : ready (s,t,D)
    · exact ledger_ok hs ok
    apply test (s,t,D)
    exact List.mem_filter.mpr ⟨ledger_complete _ _ _ hs h, by simp [ok]⟩
  intro tests z mem
  have good := ledger_sound z (List.mem_filter.mp mem).1
  exact tests _ _ _ good.1 good.2

theorem main_reduction : FullFormula ↔ Forty ∧ FirstStrip := by
  rw [strip_iff,finite_exact,finite_equiv]

#check main_reduction
#print axioms Track.ledger_unique
#print axioms Track.ledger_complete
#print axioms Track.ledger_sound
#print axioms Track.finite_exact
#print axioms Track.main_reduction
end WildCycles.Track
