import Fourteen
/-!
Final entry for Note IX. Start here to distinguish kernel theorems
from results that still require numerical or graph-theoretic inputs.
No instance of a finite check or classical input is added as an axiom.
-/
set_option autoImplicit false
namespace WildCycles
open Critical

/-- All five maximum degrees on the 13-cycle, for the case (14,14). -/
theorem first14 {D : Nat} : Listed14 14 D ↔ 2≤D ∧ D≤6 := by
  simp [Listed14,interval14]

theorem fourteen_fourteen (a : Tests10to12) (b : Tests13) (c : Tests14 14) :
    Exact 14 14 18 :=
  row14_prefix a b c (by decide) (.inl (by decide))

def FiveAfter14 : Prop := ∀s t, 14≤s → s≤t → Five s t → 14<t →
  ∃side : Bool, ∀G : Game (target s t), Obstruction s t G →
    Maximal (s:=s) (t:=t) side G → ∀x y, TwoLow s t G x y → False

/-- The outstanding part of the old proposition, with all dependencies visible. -/
theorem endpoint_iff (d : DiracStatement) (w : WeakStatement) :
    Remainder ↔ Tests10to12 ∧ Tests13 ∧ Tests14 14 ∧ FiveAfter14 ∧ RestrictedOdd := by
  rw [precise_reduction]
  constructor
  · intro full
    obtain ⟨a,b,f,o⟩ := (profiles_iff d w).mp full
    have checks := (through14_split.mp full).2.2.1
    exact ⟨a,b,fun t D ht => checks t D (by omega),fun s t hs ht hf _ => f s t hs ht hf,o⟩
  rintro ⟨a,b,c,f,o⟩
  refine (profiles_iff d w).mpr ⟨a,b,?_,o⟩
  intro s t hs ht hf
  by_cases lt : 14<t
  · exact f s t hs ht hf lt
  have es : s=14 := by omega
  have et : t=14 := by omega
  subst s;subst t
  refine ⟨true,?_⟩
  intro G bad _ _ _ _
  exact bad.nr (((fourteen_fourteen a b c).1 G).resolve_right bad.nb)

/-- This remains conditional on all seven displayed arguments. -/
theorem formula_from_endpoint (d : DiracStatement) (w : WeakStatement)
    (a : Tests10to12) (b : Tests13) (c : Tests14 14)
    (f : FiveAfter14) (o : RestrictedOdd) : FullFormula :=
  from_remainder ((endpoint_iff d w).mpr ⟨a,b,c,f,o⟩)

#check proved_range
#check through_thirteen
#check fourteen_fourteen
#print FiveAfter14
#check endpoint_iff
#check formula_from_endpoint
#print axioms first14
#print axioms fourteen_fourteen
#print axioms endpoint_iff
#print axioms formula_from_endpoint
end WildCycles
