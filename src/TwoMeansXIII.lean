import PairReturnXIII
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

def Paths (k r D w u q : Nat) :=
  CanBuild k r D w u q ∨ CanProtect k r D w u (max q 1) q

def ForcedSize (k D w u : Nat) :=
  k+2*w<D+u ∨ (4≤w ∧ k+2*w≤D+u) ∨ (5≤w ∧ k+2*w≤D+u+1)

theorem enough_paths (sz : k+u=w+2*r)
    (slope : k+r≤D+u+1 ∧ k+r≤D+2) (unit : u≤1) (rr : 3≤r) (low : D≤k+r)
    (height : ForcedSize k D w u) (hq : q+u≤r+1) (le : q+r≤k) :
    Paths k r D w u q := by
  by_cases ok : CanProtect k r D w u (max q 1) q
  · exact Or.inr ok
  apply Or.inl
  unfold CanProtect at ok
  unfold ForcedSize at height
  let c := k-r
  by_cases many : c≤2*q
  · let t := (c+q+2)/3
    refine ⟨2*k-r-3*t,t,0,?_⟩
    unfold t c at *
    refine ⟨by omega,by omega,by omega,by omega,by omega,.inl rfl⟩
  let t := (c+1)/2
  refine ⟨2*k-r-3*t,q,t-q,?_⟩
  unfold t c at *
  refine ⟨by omega,by omega,by omega,by omega,by omega,.inr ⟨by omega,by omega⟩⟩

#print axioms Track.enough_paths
end WildCycles.Track
