import DualArmsXIII
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

def CanBuild (k r D w u q : Nat) : Prop :=
  ∃p t y : Nat,
     t≤q ∧ p+y+q≤k ∧ p+2*(t+y)<D ∧ p+3*(t+y)=2*k-r ∧
     2*(t+y)+w+q≤D ∧
     (y=0 ∨ (y+q+u≤r ∧ (D+w)/2+w+q+2*y≤D+w))

def Tall (w r : Nat) := (w=0 ∧ 4≤r) ∨ (2*w+2≤r ∧ w+5≤r)

theorem build_budget (rate : k+u=w+2*r)
    (slope : k+r≤D+u+1 ∧ k+r≤D+2) (unit : u≤1) (tall : Tall w r)
    (hq : q+u≤r+1) (le : q+r≤k) : CanBuild k r D w u q := by
  let c := k-r
  unfold Tall at tall
  by_cases many : c≤2*q
  · let t := (c+q+2)/3
    refine ⟨2*k-r-3*t,t,0,?_⟩
    unfold t c at *
    refine ⟨by omega,by omega,by omega,by omega,by omega,.inl rfl⟩
  let t := (c+1)/2
  refine ⟨2*k-r-3*t,q,t-q,?_⟩
  unfold t c at *
  refine ⟨by omega,by omega,by omega,by omega,by omega,.inr ⟨by omega,by omega⟩⟩

#print axioms Track.build_budget
end WildCycles.Track
