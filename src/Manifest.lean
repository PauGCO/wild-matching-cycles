import ReduceIX
set_option autoImplicit false
set_option maxHeartbeats 12800000
set_option maxRecDepth 8192
namespace WildCycles
def intervalIX (s t : Nat) : Nat × Nat :=
  if s=9 ∧ t=11 then (3,5) else
  if s=9 ∧ t=12 then (3,5) else
  if s=10 ∧ t=10 then (2,4) else
  if s=10 ∧ t=11 then (3,5) else
  if s=10 ∧ t=12 then (4,5) else
  if s=10 ∧ t=13 then (4,6) else
  if s=10 ∧ t=14 then (5,6) else
  if s=10 ∧ t=15 then (5,6) else
  if s=10 ∧ t=16 then (6,6) else
  if s=10 ∧ t=17 then (6,6) else
  if s=11 ∧ t=11 then (2,5) else
  if s=11 ∧ t=12 then (3,5) else
  if s=11 ∧ t=13 then (3,6) else
  if s=11 ∧ t=14 then (4,6) else
  if s=11 ∧ t=15 then (5,7) else
  if s=11 ∧ t=16 then (5,7) else
  if s=11 ∧ t=17 then (6,7) else
  if s=11 ∧ t=18 then (6,7) else
  if s=11 ∧ t=19 then (7,7) else
  if s=11 ∧ t=20 then (7,7) else
  if s=12 ∧ t=12 then (4,5) else
  if s=12 ∧ t=13 then (2,6) else
  if s=12 ∧ t=14 then (3,6) else
  if s=12 ∧ t=15 then (3,7) else
  if s=12 ∧ t=16 then (4,7) else
  if s=12 ∧ t=17 then (4,7) else
  if s=12 ∧ t=18 then (6,7) else
  if s=12 ∧ t=19 then (6,7) else
  if s=12 ∧ t=20 then (7,7) else
  if s=12 ∧ t=21 then (7,7) else
  (1,0)

def listed (s t D : Nat) : Prop := (intervalIX s t).1 ≤ D ∧ D ≤ (intervalIX s t).2

private theorem rowTable9 {t D : Nat} (lo : 11≤t) (hi : t<cutoff 9)
    (sparse : allowance 9 t<D) (_lim : D≤highCap 9) (half : 2*D≤t-1)
    (hard : Difficult 9 t D) : listed 9 t D := by
  have middle := hard.2.1
  have ts : t=11 ∨ t=12 := by
    have hi' : t < 13 := hi
    omega
  rcases ts with rfl|rfl <;>
    simp [listed,intervalIX,allowance,doubles,bases,target,thirds,highCap] at sparse _lim middle ⊢ <;> omega

private theorem rowTable10 {t D : Nat} (lo : 10≤t) (hi : t<cutoff 10)
    (sparse : allowance 10 t<D) (lim : D≤highCap 10) (half : 2*D≤t-1)
    (hard : Difficult 10 t D) : listed 10 t D := by
  have middle := hard.2.1
  have ts : t=10 ∨ t=11 ∨ t=12 ∨ t=13 ∨ t=14 ∨ t=15 ∨ t=16 ∨ t=17 ∨ t=18 := by
    have hi' : t < 19 := hi
    omega
  rcases ts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [listed,intervalIX,allowance,doubles,bases,target,thirds,highCap] at sparse lim middle ⊢ <;> omega

private theorem rowTable11 {t D : Nat} (lo : 11≤t) (hi : t<cutoff 11)
    (sparse : allowance 11 t<D) (lim : D≤highCap 11) (half : 2*D≤t-1)
    (hard : Difficult 11 t D) : listed 11 t D := by
  have middle := hard.2.1
  have ts : t=11 ∨ t=12 ∨ t=13 ∨ t=14 ∨ t=15 ∨ t=16 ∨ t=17 ∨ t=18 ∨ t=19 ∨ t=20 := by
    have hi' : t < 21 := hi
    omega
  rcases ts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [listed,intervalIX,allowance,doubles,bases,target,thirds,highCap] at sparse lim middle ⊢ <;> omega

private theorem rowTable12 {t D : Nat} (lo : 12≤t) (hi : t<cutoff 12)
    (sparse : allowance 12 t<D) (lim : D≤highCap 12) (half : 2*D≤t-1)
    (hard : Difficult 12 t D) : listed 12 t D := by
  have middle := hard.2.1
  have ts : t=12 ∨ t=13 ∨ t=14 ∨ t=15 ∨ t=16 ∨ t=17 ∨ t=18 ∨ t=19 ∨ t=20 ∨ t=21 ∨ t=22 := by
    have hi' : t < 23 := hi
    omega
  rcases ts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [listed,intervalIX,allowance,doubles,bases,target,thirds,highCap] at sparse lim middle ⊢ <;> omega

theorem table_covers {s t D : Nat} (hs : 9≤s) (maxs : s≤12) (ht : s≤t) (start : s=9 → 11≤t)
    (hi : t<cutoff s) (sparse : allowance s t<D) (lim : D≤highCap s) (half : 2*D≤t-1)
    (hard : Difficult s t D) : listed s t D := by
  have rows : s=9 ∨ s=10 ∨ s=11 ∨ s=12 := by omega
  rcases rows with rfl|rfl|rfl|rfl
  · exact rowTable9 (start rfl) hi sparse lim half hard
  · exact rowTable10 ht hi sparse lim half hard
  · exact rowTable11 ht hi sparse lim half hard
  exact rowTable12 ht hi sparse lim half hard

end WildCycles
