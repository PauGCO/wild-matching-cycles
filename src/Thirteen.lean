import ClassicalCycles
set_option autoImplicit false
set_option maxHeartbeats 8500000
namespace WildCycles
open Critical
variable {s t D : Nat}

def interval13 (t : Nat) : Nat × Nat :=
  if t=13 then (3,6) else
  if t=14 then (3,6) else
  if t=15 then (5,7) else
  if t=16 then (5,7) else
  if t=17 then (6,8) else
  if t=18 then (6,8) else
  if t=19 then (7,8) else
  if t=20 then (7,8) else
  if t=21 then (8,8) else
  if t=22 then (8,8) else
  (1,0)

def Listed13 (t D : Nat) : Prop :=
  13≤t ∧ t≤22 ∧ (interval13 t).1≤D ∧ D≤(interval13 t).2

def Tests13 : Prop := ∀t D, Listed13 t D → RingTest 13 t D

theorem cover13 (ht : 13≤t) (hi : t<stepIX 13) (sparse : allowance 13 t<D)
    (lim : D≤highCap 13) (half : 2*D≤t-1) (hard : Difficult 13 t D) :
    Listed13 t D := by
  have middle := hard.2.1
  have range : t<23 := hi
  have cases : t=13 ∨ t=14 ∨ t=15 ∨ t=16 ∨ t=17 ∨ t=18 ∨ t=19 ∨ t=20 ∨ t=21 ∨ t=22 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Listed13,interval13,allowance,doubles,bases,target,thirds,highCap] at sparse lim middle ⊢ <;> omega

theorem extension13 (tests : Tests13) (ht : 13≤t) : Extension 13 t := by
  by_cases wide : stepIX 13≤t
  · exact extendIX (by decide) ht wide
  apply dense_reduction (by decide) ht
  intro _ G c H no _
  apply Classical.byContradiction;intro nr
  obtain ⟨_,D,low,lim,half,hard,att,bnd⟩ := all_rings (by decide) ht nr no c H
  exact nr (tests t D (cover13 ht (by omega) low lim half hard) G c H no att bnd)

theorem through_thirteen (tests : Tests10to12) (extra : Tests13) (hs : 3≤s) (ht : s≤t)
    (row : s≤13) : Exact s t (answer s t) := by
  by_cases small : s≤12
  · exact through_twelve tests hs ht small
  have eq : s=13 := by omega
  subst s
  rw [show answer 13 t=target 13 t by unfold answer;split <;> omega]
  apply exact_of_upper (by decide) ht
  clear hs row small
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases start : t=13
    · subst t
      have seed : Forces (target 12 12) 12 12 :=
        (through_twelve tests (s:=12) (t:=12) (by decide) (by decide) (by decide)).1
      exact lift_diag_at (seed.mono (previous_diag (s:=13) (by decide))) (extension13 extra ht)
    exact lift_off (by decide) (by omega) (ih (t-1) (by omega) (by omega)) (extension13 extra ht)

theorem through13_split : FullFormula ↔ Tests10to12 ∧ Tests13 ∧ Gap 14 := by
  constructor
  · intro full
    refine ⟨(final_split.mp full).1,?_,to_gap (by decide) full⟩
    intro t D list G _ _ nb _ _
    have val := (full 13 t (by decide) list.1).1
    rw [show answer 13 t=target 13 t by unfold answer;split <;> omega] at val
    exact (val G).resolve_right nb
  rintro ⟨checks,extra,rest⟩
  exact from_gap (by decide) (fun _ _ h t l => through_thirteen checks extra h t (by omega)) rest

theorem sharper_split (dirac : DiracStatement) (weak : WeakStatement) :
    FullFormula ↔ Tests10to12 ∧ Tests13 ∧ Boundary 14 := by
  constructor
  · intro full
    obtain ⟨checks,extra,work⟩ := through13_split.mp full
    exact ⟨checks,extra,fun s t hs ht near _ => work s t hs ht near⟩
  rintro ⟨checks,extra,rest⟩
  exact through13_split.mpr ⟨checks,extra,narrow (by decide) (dense_of_classics dirac weak) rest⟩
end WildCycles
