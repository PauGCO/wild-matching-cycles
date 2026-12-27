import ListRingXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem list_circle14 {L : List Nat} (good : L.Nodup) (len : L.length=14)
    (bounds : ∀u,u ∈ L → u<n)
    (edges : ∀i,i<14 → G.red (at0 L i) (at0 L (step 14 i))) :
    Has n 14 G.red := by
  refine ⟨⟨at0 L,by decide,?_,?_,edges⟩⟩
  · intro i hi
    have h : i<L.length := by omega
    unfold at0;rw [List.getElem?_eq_getElem h];exact bounds _ (List.getElem_mem h)
  intro i j hi hj eq
  have ti : i<L.length := by omega
  have tj : j<L.length := by omega
  apply no_repeat good ti tj
  unfold at0 at eq
  rw [List.getElem?_eq_getElem ti,List.getElem?_eq_getElem tj] at eq ⊢
  exact congrArg some eq

theorem indices14 (hi : i<14) :
    i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 := by omega

#print axioms Track.list_circle14
end WildCycles.Track
