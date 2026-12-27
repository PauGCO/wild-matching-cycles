import Results
import Seed88

set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace WildCycles

/-- All the currently proved rows, the next diagonal, and the long range. -/
theorem exactVIII {s t : Nat} (hs : 3≤s) (ht : s≤t)
    (zone : s≤7 ∨ (s=8 ∧ t=8) ∨ boundVIII s ≤ t) : Exact s t (answer s t) := by
  rcases zone with low|⟨rfl,rfl⟩|high
  · exact short_rows hs ht low
  · exact eight_eight
  · exact verified_region hs ht (.inr high)

/-- This proposition is the outstanding mathematical task. -/
def Remainder : Prop :=
  ∀ s t, 8≤s → s≤t → 9≤t → t<nextCut s →
    ∀ (J : Game (target s t)) (c : Tour (target s t) (t-1) J.blue),
      PairedRing (G:=J) c → ¬Has (target s t) t J.blue →
      Crowded J c (doubles s t) (allowance s t) →
      ∀D,allowance s t < D → D ≤ highCap s → 2*D ≤ t-1 →
      (∃x,c.Out x ∧ Picks D (Mask J c x)) →
      (∀y,c.Out y → Covered D (Mask J c y)) → Has (target s t) s J.red

theorem from_remainder (h : Remainder) : FullFormula := by
  apply conditionalVIII
  intro s t hs ht lt J c H no p D lo hi cap att uni
  by_cases ok : 9≤t
  · exact h s t hs ht ok lt J c H no p D lo hi cap att uni
  have e : s=8 := by omega
  have f : t=8 := by omega
  subst s;subst t
  exact (eight_eight.1 J).resolve_right no

theorem precise_reduction : Remainder ↔ FullFormula := by
  refine ⟨from_remainder,?_⟩
  intro full s t hs ht _ lt
  exact remaining_iff.mpr full s t hs ht lt
end WildCycles
