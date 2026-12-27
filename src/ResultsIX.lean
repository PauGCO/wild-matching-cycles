import Critical
import Audit
/-!
Main entry for Note IX. Run verify.sh from the project directory.
The dependency chain is pure Lean 4.28.0 plus Init. The C++ search is
deliberately outside this chain. Its obligation is Tests10to12.
-/
set_option autoImplicit false
namespace WildCycles
open Critical

/-- This covers arbitrary t in the first seven rows and an infinite tail in every other row. -/
theorem proved_range {s t : Nat} (hs : 3≤s) (ht : s≤t)
    (zone : s≤9 ∨ 2*s+7-(s+2)/3≤t) : Exact s t (answer s t) :=
  verified_final hs ht zone

/-- The outstanding proposition from Note VIII, reduced to the new gap. -/
theorem old_problem_iff : Remainder ↔ Critical.Gap 10 :=
  precise_reduction.trans critical_iff.symm

theorem general_of_gap (h : Critical.Gap 10) : FullFormula := critical_iff.mp h

/-- A second route separates the exact 28-pair computation from the unbounded part. -/
theorem general_of_parts (finite : Tests10to12) (rest : Critical.Gap 13) : FullFormula :=
  critical_split.mpr ⟨finite,rest⟩

theorem nine_eleven : Exact 9 11 13 := nine_off (by decide)
theorem nine_twelve : Exact 9 12 14 := nine_off (by decide)

#print answer
#print target
#print FullFormula
#check proved_range
#check eight_row
#check nine_nine
#check nine_off
#check nine_eleven
#check nine_twelve
#check twenty40
#check hundred173
#check continue_row
#check extendIX
#print Difficult
#print Critical.Below
#print Critical.Saturated
#print Critical.Profile
#print Critical.Obstruction
#print Critical.Exclude
#print Critical.Gap
#print RingTest
#print Tests10to12
#check old_problem_iff
#check general_of_gap
#check through_twelve
#check general_of_parts
#check Critical.critical_split
#print axioms eight_nine
#print axioms eight_row
#print axioms nine_nine
#print axioms nine_ten
#print axioms nine_step
#print axioms Ring.ten
#print axioms Ring.eleven
#print axioms Ring.three
#print axioms Ring.offset
#print axioms nine_row
#print axioms nine_off
#print axioms nine_eleven
#print axioms nine_twelve
#print axioms Split.DFS.initial
#print axioms growthIX
#print axioms rowIX
#print axioms twenty40
#print axioms hundred173
#print axioms Split.Bridge.splice_cycle
#print axioms Split.packed_ring
#print axioms Split.middle_cycle
#print axioms all_degrees
#print axioms extendIX
#print axioms continue_row
#print axioms proved_range
#print axioms necessaryIX
#print axioms final_equivalence
#print axioms table_covers
#print axioms residual_iff
#print axioms through_twelve
#print axioms final_split
#print axioms Critical.maximize
#print axioms Critical.inherited
#print axioms Critical.obstruction
#print axioms Critical.critical_iff
#print axioms Critical.critical_split
#print axioms old_problem_iff
#print axioms general_of_gap
#print axioms general_of_parts
end WildCycles
