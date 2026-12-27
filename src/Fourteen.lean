import FormulaIX
set_option autoImplicit false
set_option maxHeartbeats 12800000
namespace WildCycles
open Critical
variable {s t D u : Nat}

def interval14 (t : Nat) : Nat × Nat :=
  if t=14 then (2,6) else
  if t=15 then (3,7) else
  if t=16 then (3,7) else
  if t=17 then (4,8) else
  if t=18 then (4,8) else
  if t=19 then (6,8) else
  if t=20 then (7,8) else
  if t=21 then (7,8) else
  if t=22 then (8,8) else
  if t=23 then (8,8) else
  (1,0)

def Listed14 (t D : Nat) : Prop :=
  14≤t ∧ t≤23 ∧ (interval14 t).1≤D ∧ D≤(interval14 t).2 ∧ ¬(t=18 ∧ D=5)

def Tests14 (u : Nat) : Prop := ∀t D, t≤u → Listed14 t D → RingTest 14 t D

theorem cover14 (ht : 14≤t) (hi : t<stepIX 14) (sparse : allowance 14 t<D)
    (lim : D≤highCap 14) (half : 2*D≤t-1) (hard : Difficult 14 t D) :
    Listed14 t D := by
  have middle := hard.2.1
  have range : t<25 := hi
  have cases : t=14 ∨ t=15 ∨ t=16 ∨ t=17 ∨ t=18 ∨ t=19 ∨ t=20 ∨ t=21 ∨ t=22 ∨ t=23 ∨ t=24 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Listed14,interval14,allowance,doubles,bases,target,thirds,highCap] at sparse lim middle ⊢ <;> omega

theorem extension14 (tests : Tests14 u) (ht : 14≤t) (hu : t≤u ∨ 23≤u) : Extension 14 t := by
  by_cases wide : stepIX 14≤t
  · exact extendIX (by decide) ht wide
  apply dense_reduction (by decide) ht
  intro _ G c H no _
  apply Classical.byContradiction;intro nr
  obtain ⟨_,D,low,lim,half,hard,att,bnd⟩ := all_rings (by decide) ht nr no c H
  have list := cover14 ht (by omega) low lim half hard
  have := list.2.1
  exact nr (tests t D (by omega) list G c H no att bnd)

theorem row14_prefix (a : Tests10to12) (b : Tests13) (c : Tests14 u)
    (ht : 14≤t) (hu : t≤u ∨ 23≤u) : Exact 14 t (answer 14 t) := by
  rw [show answer 14 t=target 14 t by unfold answer;split <;> omega]
  apply exact_of_upper (by decide) ht
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases start : t=14
    · subst t
      have seed : Forces (target 13 13) 13 13 :=
        (through_thirteen a b (s:=13) (t:=13) (by decide) (by decide) (by decide)).1
      exact lift_diag_at (seed.mono (previous_diag (s:=14) (by decide))) (extension14 c ht hu)
    exact lift_off (by decide) (by omega) (ih (t-1) (by omega) (by omega) (by omega)) (extension14 c ht hu)

theorem through_fourteen (a : Tests10to12) (b : Tests13) (c : Tests14 23)
    (hs : 3≤s) (ht : s≤t) (row : s≤14) : Exact s t (answer s t) := by
  by_cases h : s≤13
  · exact through_thirteen a b hs ht h
  have e : s=14 := by omega
  subst s; exact row14_prefix a b c ht (.inr (by decide))

theorem through14_split : FullFormula ↔ Tests10to12 ∧ Tests13 ∧ Tests14 23 ∧ Gap 15 := by
  constructor
  · intro full
    obtain ⟨a,b,_⟩ := through13_split.mp full
    refine ⟨a,b,?_,to_gap (by decide) full⟩
    intro t D _ list G _ _ nb _ _
    have val := (full 14 t (by decide) list.1).1
    rw [show answer 14 t=target 14 t by unfold answer;split <;> omega] at val
    exact (val G).resolve_right nb
  rintro ⟨a,b,c,rest⟩
  exact from_gap (by decide) (fun _ _ h t l => through_fourteen a b c h t (by omega)) rest

#check row14_prefix
#check through_fourteen
#check through14_split
#print axioms cover14
#print axioms extension14
#print axioms row14_prefix
#print axioms through_fourteen
#print axioms through14_split
end WildCycles
