import TwoTestsXI
import TwelveTestXI
import LastOddTestXI
import EvenManyXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem three_verified : ThreeLeft := finite_two.mp ⟨Table.test12,Table.test13⟩

theorem tests_verified : Tests10to12 := by
  rw [←finite_exact,←new_finite,←final_finite,←finite25,←finite18,←finite9,←finite8,
      ←finite7,←finite6,←finite5,←finite4,←finite3]
  exact three_verified

theorem all_twelve (hs : 3≤s) (ht : s≤t) (sm : s≤12) :
    Exact s t (answer s t) := through_twelve tests_verified hs ht sm

theorem range_all (hs : 3≤s) (ht : s≤t) (ok : s≤12 ∨ line s≤t) :
    Exact s t (answer s t) := by
  by_cases sm : s≤12
  · exact all_twelve hs ht sm
  have large := ok.resolve_left sm
  have st : s<t := by unfold line thirds at large;omega
  rw [show answer s t=t+thirds s-1 by unfold answer target;split <;> split <;> omega]
  exact linear_row (by omega) large

theorem strip_only : FullFormula ↔ ThreeStrip := by
  rw [three_strip];exact ⟨And.right,fun x => ⟨three_verified,x⟩⟩

theorem peaks_only : FullFormula ↔ NarrowLeft := by
  rw [three_peaks];exact ⟨And.right,fun x => ⟨three_verified,x⟩⟩

theorem conditional_five (d : DiracStatement) (w : WeakStatement) :
    FullFormula ↔ Tests13 ∧ RestrictedFive := by
  rw [three_alternative d w];exact ⟨And.right,fun x => ⟨three_verified,x⟩⟩

#check tests_verified
#check all_twelve
#check range_all
#check strip_only
#check peaks_only
#check conditional_five
#print axioms Track.three_verified
#print axioms Track.tests_verified
#print axioms Track.all_twelve
#print axioms Track.range_all
#print axioms Track.strip_only
#print axioms Track.peaks_only
#print axioms Track.conditional_five
end WildCycles.Track
