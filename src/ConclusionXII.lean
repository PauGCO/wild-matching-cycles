import CertifiedXII
import TwoSlackXII
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem all_fourteen (hs : 3≤s) (ht : s≤t) (sm : s≤14) :
    Exact s t (answer s t) :=
  through_fourteen tests_verified tests13_done (table14 Table.cert14) hs ht sm

theorem diag14 : Exact 14 14 18 := all_fourteen (by decide) (by decide) (by decide)

theorem diag15 : Exact 15 15 20 :=
  jump_three (s:=15) (by decide) (by decide) diag14.1

def RangeXII (s t : Nat) := s≤14 ∨ (s=15 ∧ t=15) ∨ line s≤t

theorem exact_range (hs : 3≤s) (ht : s≤t) (ok : RangeXII s t) :
    Exact s t (answer s t) := by
  rcases ok with h|⟨rfl,rfl⟩|h
  · exact all_fourteen hs ht h
  · exact diag15
  exact total_range hs ht (.inr h)

def OpenStarts := ∀s t,15≤s → s≤t → Five s t → Forces (target s t) s t

theorem remaining_iff : FullFormula ↔ OpenStarts := by
  rw [final_target]
  constructor
  · exact fun h s t hs ht f => h s t (by omega) ht f
  intro h s t hs ht f
  by_cases large : 15≤s
  · exact h s t large ht f
  have e := (all_fourteen (by omega : 3≤s) ht (by omega)).1
  rwa [show answer s t=target s t by unfold answer;split <;> omega] at e

theorem verified_XII :
    (∀s t,3≤s → s≤t → RangeXII s t → Exact s t (answer s t)) ∧
    Exact 14 14 18 ∧ Exact 15 15 20 ∧ (FullFormula ↔ OpenStarts) :=
  ⟨fun _ _ h t => exact_range h t,diag14,diag15,remaining_iff⟩

#check all_fourteen
#check diag14
#check diag15
#check exact_range
#check remaining_iff
#check verified_XII
#print axioms Track.verified_XII
end WildCycles.Track
