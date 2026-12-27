import ConclusionXII
import ExceptFiveXII
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem everywhere (hs : 3≤s) (ht : s≤t) (range : s≤14 ∨ ¬ Five s t) :
    Exact s t (answer s t) := by
  rcases range with sm|large
  · exact all_fourteen hs ht sm
  exact except_five hs ht large

theorem sharp_dichotomy (hs : 3≤s) (ht : s≤t) :
    Exact s t (answer s t) ∨ (15≤s ∧ Five s t ∧ Exact s t (answer s t+1)) := by
  by_cases range : s≤14 ∨ ¬Five s t
  · exact .inl (everywhere hs ht range)
  rcases one_of_two hs ht with l|r
  · exact .inl l
  exact .inr ⟨by omega,Classical.byContradiction (fun h => range (.inr h)),r⟩

theorem universal_conclusion :
    (∀s t, 3≤s → s≤t →
      Exact s t (answer s t) ∨ (15≤s ∧ Five s t ∧ Exact s t (answer s t+1))) ∧
    (∀h, 2≤h → Exact (3*h) (3*h) (4*h)) ∧ (FullFormula ↔ OpenStarts) :=
  ⟨fun _ _ => sharp_dichotomy,fun _ => diagonal_multiples,remaining_iff⟩

#check everywhere
#check sharp_dichotomy
#check universal_conclusion
#print axioms Track.universal_conclusion
end WildCycles.Track
