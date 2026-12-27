import RemainderXIV
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

def classHit (G : Game n) (S X : Nat → Prop) (i v : Nat) :=
  S v ∧ ∃ x,X x ∧ x/2=i ∧ G.red x v

theorem distinct_spots (sc : Covered D S) (xc : Picks k X)
    (only : ∀u y,X u → X y → ∀v,S v → G.red u v → G.red y v → u=y)
    (single : ∀u,X u → ¬X (mate u) → ∃v,S v ∧ G.red u v)
    (double : ∀u y,X u → X y → Wild u y → Picks 2 (classHit G S X (u/2))) :
    Picks k (fun v => S v ∧ ∃u,X u ∧ G.red u v) := by
  classical
  let T := classHit G S X
  have h : ∀i,∃l,l≤D ∧ Count l (T i) :=
    fun i => measure (restrict_cov sc (fun _ z => z.1))
  let sz := fun i => Classical.choose (h i)
  have hc : ∀i,Count (sz i) (T i) := fun i => (Classical.choose_spec (h i)).2
  let a := fun i => Classical.choose (hc i).1
  have r : ∀i,Row (T i) (sz i) (a i) := by
    intro i;exact ⟨(Classical.choose_spec (hc i).1).1,(Classical.choose_spec (hc i).1).2⟩
  let ix := fun x => if X (mate x) then x%2 else 0
  have fits : ∀x,X x → ix x<sz (x/2) := by
    intro x hx;unfold ix;split
    · rename_i mt;have := count_le (double _ _ hx mt (has_mate x)) (hc (x/2)).2;omega
    rename_i mt
    obtain ⟨v,hv,edge⟩ := single x hx mt
    obtain ⟨_,u⟩ := (hc (x/2)).2
    obtain ⟨_,l,_⟩ := u v ⟨hv,x,hx,rfl,edge⟩
    omega
  let f := fun x => a (x/2) (ix x)
  have m : ∀x,X x → T (x/2) (f x) := fun x hx => (r _).mem _ (fits _ hx)
  obtain ⟨t,mt,it⟩ := xc
  refine ⟨fun i => f (t i),?_,?_⟩
  · intro i hi
    obtain ⟨s,u,h,_,l⟩ := m _ (mt i hi)
    exact ⟨s,u,h,l⟩
  intro i j hi hj eq
  change f (t i)=f (t j) at eq
  have pi := mt i hi
  have pj := mt j hj
  obtain ⟨s,u,h,eu,ru⟩ := m _ pi
  obtain ⟨_,y,l,ey,ry⟩ := m _ pj
  have uy := only _ _ h l _ s ru (by rw [eq];exact ry)
  have same : t i/2=t j/2 := by omega
  have ii : ix (t i)=ix (t j) :=
    (r (t j/2)).inj _ _ (by rw [←same];exact fits _ pi) (fits _ pj)
      (by unfold f at eq;rw [same] at eq;exact eq)
  apply it _ _ hi hj
  by_cases e : t i=t j
  · exact e
  have h1 : X (mate (t i)) := by rwa [mate_unique (has_mate _) (show Wild (t i) (t j) from ⟨same,e⟩)]
  have h2 : X (mate (t j)) := by rwa [mate_unique (has_mate _) (show Wild (t j) (t i) from ⟨same.symm,Ne.symm e⟩)]
  unfold ix at ii;rw [if_pos h1,if_pos h2] at ii;omega

#print axioms Track.distinct_spots
end WildCycles.Track
