import MainIX
import ProfilesIX
/-!
Main entry for Note IX. Check the displayed types, especially all inputs.
The finite tests and classical theorems below are explicit premises.
The two restricted statements still require mathematical proof.
-/
set_option autoImplicit false
namespace WildCycles
open Critical

/-- The outstanding proposition from Note VIII with the two current
structural subproblems and the finite computations separated. -/
theorem remainder_profiles_iff (d : DiracStatement) (w : WeakStatement) :
    Remainder ↔ Tests10to12 ∧ Tests13 ∧ RestrictedFive ∧ RestrictedOdd :=
  precise_reduction.trans (profiles_iff d w)

/-- Conditional implication. No proof of the premises is postulated. -/
theorem formula_of_profiles (d : DiracStatement) (w : WeakStatement)
    (a : Tests10to12) (b : Tests13) (f : RestrictedFive) (o : RestrictedOdd) :
    FullFormula := (profiles_iff d w).mpr ⟨a,b,f,o⟩

#print Critical.Five
#print Critical.Marked
#print Critical.TwoLow
#print Critical.RestrictedFive
#print Critical.RestrictedOdd
#check proved_range
#check through_thirteen
#check Critical.wild_sum
#check Critical.price_two
#check Critical.cut_third
#check Critical.two_low
#check Critical.profiles_iff
#check remainder_profiles_iff
#check formula_of_profiles
#print axioms Critical.skip_place
#print axioms Critical.pair_omission
#print axioms Critical.insert_pair
#print axioms Critical.sum_on_ring
#print axioms Critical.wild_sum
#print axioms Critical.arithmetic_five
#print axioms Critical.price_two
#print axioms Critical.compulsory
#print axioms Critical.high_mate
#print axioms Critical.mark_low
#print axioms Critical.five_iff
#print axioms Critical.example16
#print axioms Critical.short_side
#print axioms Critical.cut_third
#print axioms Critical.low_sharp
#print axioms Critical.compulsory_matched
#print axioms Critical.distinct_low
#print axioms Critical.two_low
#print axioms Critical.profiles_iff
#print axioms remainder_profiles_iff
#print axioms formula_of_profiles
end WildCycles
