import Advance
import RowEight
import FirstCycle
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace WildCycles
open Split
variable {n m k s t D q : Nat} {G : Game n}

/-- An even order of 2s+6 suffices to start the entire tail of row s. -/
def boundIX (s : Nat) := 2*s+7-thirds s

theorem growIX (hs : 9≤s) (sz : n=2*s+6) (no : ¬ Has n s G.red)
    (seed : Has n m G.blue) (lo : startLen s ≤ m) (mt : m≤t)
    (space : t-1+thirds s ≤ n) : Has n t G.blue := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases hit : m=t
    · subst t;exact seed
    obtain ⟨c⟩ := ih (t-1) (by omega) (by omega) (by omega)
    have d := growthIX hs sz no c (by omega) space
    rwa [show t-1+1=t by omega] at d

theorem startIX (hs : 9≤s) : Forces (target s (boundIX s)) s (boundIX s) := by
  have st : s<boundIX s := by unfold boundIX thirds;omega
  have eq : target s (boundIX s)=2*s+6 := by
    unfold target
    rw [if_neg (by omega : ¬(s=boundIX s ∧ s%3=0))]
    unfold boundIX thirds;omega
  rw [eq]
  intro G
  by_cases nr : Has (2*s+6) s G.red
  · exact .inl nr
  obtain ⟨m,lo,hi,seed⟩ := DFS.initial hs rfl nr
  exact .inr (growIX hs rfl nr seed lo
    (by unfold boundIX thirds;omega) (by unfold boundIX thirds;omega))

theorem rowIX (hs : 9≤s) (ht : boundIX s ≤ t) :
    Exact s t (t+thirds s-1) := by
  have st : s<boundIX s := by unfold boundIX thirds;omega
  have step : cutIX s≤boundIX s := by unfold cutIX boundIX halfCap thirds;omega
  have tar : target s t=t+thirds s-1 := by unfold target;split <;> omega
  rw [←tar]
  clear tar
  apply exact_of_upper (by omega) (by omega)
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases eq : t=boundIX s
    · subst t;exact startIX hs
    exact lift_off (by omega) (by omega) (ih (t-1) (by omega) (by omega))
      (final_growth hs (by omega) (by omega))

theorem rows8 (hs : 3≤s) (ht : s≤t) (sm : s≤8) : Exact s t (answer s t) := by
  by_cases eq : s=8
  · subst s
    rw [show answer 8 t=t+2 by unfold answer target thirds;split <;> (try split) <;> omega]
    exact eight_row ht
  exact short_rows hs ht (by omega)

theorem exactIX (hs : 3≤s) (ht : s≤t) (zone : s≤8 ∨ boundIX s≤t) : Exact s t (answer s t) := by
  by_cases sm : s≤8
  · exact rows8 hs ht sm
  have hi := zone.resolve_left sm
  have gt : s<t := by unfold boundIX thirds at hi;omega
  rw [show answer s t=t+thirds s-1 by unfold answer target;split <;> (try split) <;> omega]
  exact rowIX (by omega) hi

theorem twenty40 : Exact 20 40 46 := rowIX (by decide) (by decide)
theorem hundred173 : Exact 100 173 206 := rowIX (by decide) (by decide)
end WildCycles
