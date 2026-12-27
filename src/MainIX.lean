import ResultsIX
import Thirteen
/-!
Entry point for Note IX. No hypotheses about the C++ computations or
classical graph theory enter 'proved_range'. The last theorem displays
all remaining inputs of this route to the proposed general answer.
-/
set_option autoImplicit false
namespace WildCycles
open Critical

theorem complete_with_boundary (d : DiracStatement) (w : WeakStatement)
    (first : Tests10to12) (extra : Tests13) (rest : Boundary 14) : FullFormula :=
  (sharper_split d w).mpr ⟨first,extra,rest⟩

#print Tests13
#print Critical.Tie
#print Critical.Boundary
#print Critical.DiracStatement
#print Critical.WeakStatement
#check Critical.local_floor
#check Critical.price_test
#check Critical.pair30
#check through_thirteen
#check through13_split
#check sharper_split
#check complete_with_boundary
#print axioms Critical.omitting
#print axioms Critical.red_omitting
#print axioms Critical.forced_degree
#print axioms Critical.degree_from_omission
#print axioms Critical.minimum_red
#print axioms Critical.local_floor
#print axioms Critical.price_test
#print axioms Critical.pair30
#print axioms Critical.cut_blue
#print axioms Critical.dense_of_classics
#print axioms Critical.boundary_iff
#print axioms cover13
#print axioms through_thirteen
#print axioms through13_split
#print axioms sharper_split
#print axioms complete_with_boundary
end WildCycles
