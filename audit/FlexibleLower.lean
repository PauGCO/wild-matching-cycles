import WMCore
set_option autoImplicit false
set_option maxHeartbeats 2400000
open WildCycles
namespace FlexibleLower

/-- A directed cyclic list which meets both sides has an exit from either side. -/
private theorem exitSide {m : Nat} (P : Nat → Prop)
    (someIn : ∃ i, i < m ∧ P i) (someOut : ∃ i, i < m ∧ ¬ P i) :
    ∃ i, i < m ∧ P i ∧ ¬ P (step m i) := by
  apply Classical.byContradiction
  intro hn
  have next (i) (hi : i < m) (p : P i) : P (step m i) :=
    Classical.byContradiction fun q => hn ⟨i,hi,p,q⟩
  obtain ⟨a,ha,pa⟩ := someIn
  obtain ⟨b,hb,pb⟩ := someOut
  have walk (i j : Nat) (ij : i ≤ j) (hj : j < m) (pi : P i) : P j := by
    induction j with
    | zero => rwa [show i = 0 by omega] at pi
    | succ j ih =>
      by_cases e : i = j + 1
      · rwa [e] at pi
      simpa [step,hj] using next j (by omega) (ih (by omega) (by omega))
  have p0 := next (m-1) (by omega) (walk a (m-1) (by omega) (by omega) pa)
  rw [show step m (m-1) = 0 by unfold step; split <;> omega] at p0
  exact pb (walk 0 b (by omega) hb p0)

/-- The only conditions on ordinary edges are blue inside X and red across
    the cut. In particular edges within Y can have arbitrary colours. -/
theorem avoids {s t : Nat} (hs : 3 ≤ s) (ht : s ≤ t)
    (G : Game (t + thirds s - 2))
    (inside : ∀ a b, a < t-1 → b < t-1 → a ≠ b → G.blue a b)
    (across : ∀ a b, a < t-1 → t-1 ≤ b → b < t + thirds s - 2 → G.red a b) :
    ¬ Has (t + thirds s - 2) s G.red ∧ ¬ Has (t + thirds s - 2) t G.blue := by
  constructor
  · rintro ⟨c⟩
    let P := fun i => t-1 ≤ i
    have r : Tour (t + thirds s - 2) s (splitGame (t + thirds s - 2) P).red := by
      refine ⟨c.v, c.long, c.bound, c.simple, ?_⟩
      intro i hi
      have hj := step_lt hi
      have ne : c.v i ≠ c.v (step s i) :=
        fun e => step_ne c.long hi (c.simple _ _ hi hj e).symm
      by_cases a : t-1 ≤ c.v i
      · exact .inl a
      by_cases b : t-1 ≤ c.v (step s i)
      · exact .inr (.inl b)
      exact .inr (.inr ((G.both _ _ (c.bound _ hi) (c.bound _ hj) ne).mp
        ⟨c.link i hi, inside _ _ (by omega) (by omega) ne⟩))
    have h := (red_count (k := thirds s - 1) r (fun a => a - (t-1))
      (by intro a ha p; unfold P at p; change a - (t-1) < thirds s-1; unfold thirds at *; omega)
      (by intro a b _ _ p q eq; unfold P at p q; change a - (t-1) = b - (t-1) at eq; omega)).1
    unfold thirds at h
    omega
  · rintro ⟨c⟩
    have small : ∃ i, i < t ∧ t-1 ≤ c.v i := by
      apply Classical.byContradiction
      intro h
      have := labelled (k := t-1) c id
        (fun i hi => Nat.lt_of_not_ge fun p => h ⟨i,hi,p⟩) (by intros; assumption)
      omega
    have large : ∃ i, i < t ∧ c.v i < t-1 := by
      apply Classical.byContradiction
      intro h
      have ge (i) (hi : i < t) : t-1 ≤ c.v i :=
        Nat.le_of_not_gt fun p => h ⟨i,hi,p⟩
      have := labelled (k := thirds s-1) c (fun a => a - (t-1))
        (by intro i hi; change c.v i - (t-1) < thirds s-1; have gei := ge i hi; have bi := c.bound i hi; unfold thirds at *; omega)
        (by intro i j hi hj e; change c.v i - (t-1) = c.v j - (t-1) at e; have gei := ge i hi; have gej := ge j hj; omega)
      unfold thirds at *
      omega
    obtain ⟨i,hi,a,b⟩ := exitSide (m:=t) (fun u => c.v u < t-1) large
      (by obtain ⟨u,h,p⟩ := small; exact ⟨u,h,by omega⟩)
    obtain ⟨j,hj,d,e⟩ := exitSide (m:=t) (fun u => t-1 ≤ c.v u) small
      (by obtain ⟨u,h,p⟩ := large; exact ⟨u,h,by omega⟩)
    have wi := (G.both _ _ (c.bound _ hi) (c.bound _ (step_lt hi)) (by omega)).mp
      ⟨across _ _ a (by omega) (c.bound _ (step_lt hi)),c.link _ hi⟩
    have wj := (G.both _ _ (c.bound _ (step_lt hj)) (c.bound _ hj) (by omega)).mp
      ⟨across _ _ (by omega) d (c.bound _ hj),G.bsymm _ _ (c.link _ hj)⟩
    unfold Wild at wi wj
    have eq : step t i = j := c.simple _ _ (step_lt hi) hj (by omega)
    rw [←eq] at e wj
    exact c.twoApart hi (by omega)

#print axioms avoids
end FlexibleLower

namespace FlexibleLower

/-- R selects ordinary red edges. Wild edges always retain both colours. -/
private def paint (n : Nat) (R : Adj) (sym : ∀ a b, R a b → R b a) : Game n where
  red a b := R a b ∨ Wild a b
  blue a b := ¬ R a b ∨ Wild a b
  rsymm a b := Or.imp (sym a b) Wild.symm
  bsymm a b := Or.imp (fun h r => h (sym b a r)) Wild.symm
  cover a b _ _ _ := (Classical.em (R a b)).imp Or.inl Or.inl
  both a b _ _ _ := by
    constructor
    · rintro ⟨r|w,h|w'⟩
      · exact False.elim (h r)
      · exact w'
      · exact w
      · exact w
    · exact fun w => ⟨Or.inr w,Or.inr w⟩

/-- The v2.0.0 guide colours ordinary edges inside both parts blue. -/
def guide (n x : Nat) : Game n :=
  paint n (fun a b => (a < x ∧ x ≤ b) ∨ (b < x ∧ x ≤ a))
    (fun _ _ h => h.symm)

/-- Neither choice in the small part permits a target cycle. -/
theorem bothConstructions {s t : Nat} (hs : 3 ≤ s) (ht : s ≤ t) :
    let n := t + thirds s - 2
    let safe := fun G : Game n => ¬ Has n s G.red ∧ ¬ Has n t G.blue
    safe (splitGame n (fun a => t-1 ≤ a)) ∧ safe (guide n (t-1)) := by
  constructor
  · apply avoids hs ht
    · exact fun _ _ ha hb _ => Or.inl ⟨by omega,by omega⟩
    · exact fun _ _ _ hb _ => Or.inr (Or.inl hb)
  · apply avoids hs ht
    · intro a b ha hb _
      apply Or.inl
      rintro (⟨_,h⟩|⟨_,h⟩) <;> omega
    · exact fun _ _ ha hb _ => Or.inl (Or.inl ⟨ha,hb⟩)

theorem edgeDifference :
    let A := splitGame 13 (fun i => 10 ≤ i)
    let B := guide 13 10
    ¬ Wild 10 12 ∧ A.red 10 12 ∧ ¬ A.blue 10 12 ∧ B.blue 10 12 ∧ ¬ B.red 10 12 := by
  dsimp only [splitGame,guide,paint,Wild]
  decide +kernel

#print axioms bothConstructions
#print axioms edgeDifference
end FlexibleLower
