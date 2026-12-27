import PlusGlobalXII
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem except_five (hs : 3≤s) (ht : s≤t) (not5 : ¬Five s t) :
    Exact s t (answer s t) := by
  by_cases sm : s≤13
  · exact all_thirteen hs ht sm
  by_cases ex : s=t ∧ s%3=0
  · have up := one_more (by omega : 4≤s) ht
    have e : answer s t=t+thirds s := by
      unfold answer target;rw [if_pos ex];split <;> omega
    exact ⟨e.symm ▸ up, all_lowers hs ht⟩
  let b := startTwo s
  have facts : s<b ∧ b≤t ∧ target s b%2=0 := by
    unfold Five Tie at not5;unfold b startTwo target thirds;split <;> omega
  have pre := one_more (s:=s) (t:=b-1) (by omega) (by omega)
  have le : b-1+thirds s≤evenPart (target s b) := by
    unfold evenPart;rw [facts.2.2];unfold target;split <;> omega
  have step : Forces (target s b) s b := by
    intro G
    have small : evenPart (target s b)≤target s b := Nat.sub_le _ _
    rcases pre.mono le (G.cut small) with r|u
    · exact .inl (r.enlarge small)
    by_cases blue : Has (target s b) b G.blue
    · exact .inr blue
    exact .inl (step_two (by omega : 13≤s) (t:=b) (.inl (Nat.le_refl _)) G u blue)
  exact later_two (by omega) (by unfold b;omega) step facts.2.1

theorem one_of_two (hs : 3≤s) (ht : s≤t) :
    Exact s t (answer s t) ∨ Exact s t (answer s t+1) := by
  by_cases sm : s≤13
  · exact Or.inl (all_thirteen hs ht sm)
  by_cases force : Forces (answer s t) s t
  · exact Or.inl ⟨force,all_lowers hs ht⟩
  refine Or.inr ⟨(one_more (by omega : 4≤s) ht).mono ?_, ?_⟩
  · unfold answer target;split <;> split <;> omega
  intro l hl
  by_cases eq : l=answer s t
  · exact eq.symm ▸ force
  exact all_lowers hs ht l (by omega)

theorem diagonal_multiples (hh : 2≤h) : Exact (3*h) (3*h) (4*h) := by
  have e := except_five (s:=3*h) (t:=3*h) (by omega) (by omega)
    (by unfold Five Tie;omega)
  rwa [show answer (3*h) (3*h)=4*h by
    unfold answer target thirds;split <;> split <;> omega] at e

#check except_five
#check one_of_two
#check diagonal_multiples
#print axioms Track.except_five
#print axioms Track.one_of_two
#print axioms Track.diagonal_multiples
end WildCycles.Track
