import GapLinksXIV
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

structure Rays (G : Game n) (A V X : Nat → Prop) (r : Nat) (p v q : Nat → Nat) : Prop where
  pool : Row V r v
  ends : ∀i,i<r → Ray G A X (p i) (v i) (q i)
  sep : ∀i h z,i<r → h<r → (z=p i ∨ z=q i) → (z=p h ∨ z=q h) → i=h

theorem packed_rays (H : GapRow G c x r f) (R : Regions G A V c.Out D)
    (sv : ∀v,InTour c v ∧ G.blue x v → V v)
    (splitV : ∀v,V v → ¬V (mate v) → A (mate v) ∨ c.Out (mate v))
    (no : ¬ Has n (m+1) G.blue) (xc : Picks k c.Out)
    (iso : ∀a,A a → V (mate a)) (lim : (n+1)/2+r≤D+k) :
    ∃p v q,Rays G A (fun v => InTour c v ∧ G.blue x v) c.Out r p v q := by
  obtain ⟨j,_,jc⟩ := measure (restrict_cov (range r).2 (Q:=blockedSide c f r V) (fun u h => h.1))
  obtain ⟨g,mg,ig⟩ := grow_stock H R sv R.size xc iso lim jc.1
  obtain ⟨t,code,ei⟩ := code_bad jc.2
  have row : Row (Later c.Out) (r+j) g := ⟨mg,ig⟩
  let T := fun i b v u => spot c f i v ∧ Ray G A c.Out b v u ∧
      Owner c f g t r j i b ∧ Owner c f g t r j i u
  have each : ∀i,∃b v u,i<r → T i b v u := by
    intro i;by_cases hi : i<r
    · obtain ⟨b,v,u,s⟩ := local_link H R sv splitV no row code hi
      exact ⟨b,v,u,fun _ => s⟩
    exact ⟨0,0,0,by intro h;contradiction⟩
  let p := fun i => Classical.choose (each i)
  let v := fun i => Classical.choose (Classical.choose_spec (each i))
  let q := fun i => Classical.choose (Classical.choose_spec (Classical.choose_spec (each i)))
  have ok : ∀i,i<r → T i (p i) (v i) (q i) :=
    fun i => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (each i)))
  have own : ∀i z,i<r → (z=p i ∨ z=q i) → Owner c f g t r j i z := by
    rintro i z hi (rfl|rfl)
    · exact (ok _ hi).2.2.1
    exact (ok _ hi).2.2.2
  refine ⟨p,v,q,⟨fun i hi => side_mem H hi (ok _ hi).1,?_⟩,fun i hi => (ok _ hi).2.1,?_⟩
  · intro i h hi hh e
    exact side_equal H hi hh (ok _ hi).1 (by rw [e];exact (ok _ hh).1)
  exact fun i h z hi hh l u => owner_unique H R sv row ei hi hh (own _ z hi l) (own _ z hh u)

#print axioms Track.packed_rays
end WildCycles.Track
