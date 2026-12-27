import CornerRingXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem no_repeat {L : List Nat} (good : L.Nodup) (hi : i<L.length) (hj : j<L.length)
   (eq : L[i]?=L[j]?) : i=j := by
  induction L generalizing i j with
  | nil => simp at hi
  | cons a t ih =>
    obtain ⟨nm,nd⟩ := List.nodup_cons.mp good
    cases i <;> cases j
    · rfl
    · rename_i j
      have h : j<t.length := by simpa using hj
      change some a=t[j]? at eq
      rw [List.getElem?_eq_getElem h] at eq
      exact False.elim (nm ((Option.some.inj eq).symm ▸ List.getElem_mem h))
    · rename_i i
      have h : i<t.length := by simpa using hi
      change t[i]?=some a at eq
      rw [List.getElem?_eq_getElem h] at eq
      exact False.elim (nm (Option.some.inj eq ▸ List.getElem_mem h))
    exact congrArg Nat.succ (ih nd (by simpa using hi) (by simpa using hj) eq)

def at0 (L : List Nat) (i : Nat) : Nat := L[i]?.getD 0

theorem list_circle {L : List Nat} (good : L.Nodup) (len : L.length=13)
    (bounds : ∀u,u ∈ L → u<n)
    (edges : ∀i,i<13 → G.red (at0 L i) (at0 L (step 13 i))) :
    Has n 13 G.red := by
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

theorem indices13 (hi : i<13) :
    i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 := by omega

#print axioms Track.list_circle
end WildCycles.Track
