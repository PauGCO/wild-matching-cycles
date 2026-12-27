import Finish13XI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem tests13_done : Tests13 := only13.mpr rare13

theorem all_thirteen (hs : 3≤s) (ht : s≤t) (sm : s≤13) :
    Exact s t (answer s t) := through_thirteen tests_verified tests13_done hs ht sm

theorem total_range (hs : 3≤s) (ht : s≤t) (ok : s≤13 ∨ line s≤t) :
    Exact s t (answer s t) :=
  ok.elim (all_thirteen hs ht) (fun h => range_all hs ht (.inr h))

theorem diagonal_done : Exact 13 13 17 := thirteen_self_iff.mpr tests13_done

def FiveRemaining := ∀s t,14≤s → s≤t → Five s t → Forces (target s t) s t

theorem final_target : FullFormula ↔ FiveRemaining := by
  rw [five_only]
  constructor
  · exact fun h s t hs ht f => h s t (by omega) ht f
  intro h s t hs ht f
  by_cases large : 14≤s
  · exact h s t large ht f
  have e := (all_thirteen (by omega : 3≤s) ht (by omega)).1
  rwa [show answer s t=target s t by unfold answer;split <;> omega] at e

#check tests13_done
#check all_thirteen
#check total_range
#check diagonal_done
#check final_target
#print axioms Track.tests13_done
#print axioms Track.all_thirteen
#print axioms Track.total_range
#print axioms Track.diagonal_done
#print axioms Track.final_target
end WildCycles.Track
