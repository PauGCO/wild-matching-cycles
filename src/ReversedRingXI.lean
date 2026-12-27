import ForkMateXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem reverse_block (hx : c.Out x) (no : ¬ Has n (m+1) G.blue) (hi : i<m) (hj : j<m)
    (bi : G.blue x (c.v (step m i))) (bj : G.blue x (c.v (step m j))) (ne : c.v i≠c.v j) :
    ¬G.blue (c.v i) (c.v j) := by
  let v := fun l => c.v (m-1-l)
  have bd : ∀l,l<m → m-1-l<m := by intro l hl;omega
  have inv : ∀l,l<m → step m (m-1-step m l)=m-1-l := by
    intro l hl;unfold step;split <;> split <;> omega
  have link : ∀l,l<m → G.blue (v l) (v (step m l)) := by
    intro l hl
    have e := c.link _ (bd _ (step_lt hl))
    rw [inv _ hl] at e;exact G.bsymm _ _ e
  let R : Tour n m G.blue := ⟨v,c.long,fun l h => c.bound _ (bd _ h),by
    intro a b ha hb e;have := c.simple _ _ (bd _ ha) (bd _ hb) e;omega,link⟩
  have rx : R.Out x := ⟨hx.1,fun l h => hx.2 _ (bd _ h)⟩
  have stop : Stuck G R := fun ⟨t,_⟩ => no ⟨t⟩
  have seen : ∀l,l<m → G.blue x (c.v (step m l)) → After G R x (c.v l) := by
    intro l hl edge
    have h := step_lt hl
    refine ⟨m-1-step m l,⟨by omega,?_⟩,?_⟩
    · change G.blue x (c.v (m-1-(m-1-step m l)))
      rwa [show m-1-(m-1-step m l)=step m l by omega]
    change c.v (m-1-step m (m-1-step m l))=c.v l
    rw [inv _ hl,show m-1-(m-1-l)=l by omega]
  have zero : Picks 0 (Mask G R x) := ⟨id,by intro t h;omega,by intro t u h;omega⟩
  exact (regions_of R stop rx zero).2 _ _ (seen i hi bi) (seen j hj bj) ne

theorem on_positions (sub : ∀v,P v → InTour c v) (p : Picks k P) :
    Picks k (fun i => i<m ∧ P (c.v i)) := by
  obtain ⟨f,hf,inj⟩ := p
  have rep : ∀l,l<k → ∃i,i<m ∧ c.v i=f l := fun _ h => sub _ (hf _ h)
  let g := fun l => if h : l<k then Classical.choose (rep l h) else 0
  have good : ∀l,l<k → g l<m ∧ c.v (g l)=f l := by
    intro l h;unfold g;rw [dif_pos h];exact Classical.choose_spec (rep l h)
  refine ⟨g,fun i hi => ⟨(good _ hi).1,by rw [(good _ hi).2];exact hf _ hi⟩,?_⟩
  intro i j hi hj e
  exact inj i j hi hj (by rw [←(good _ hi).2,←(good _ hj).2,e])

theorem crowded (hx : c.Out x) (sub : ∀v,U v → InTour c v)
    (top : Covered D (Mask G c x)) (tight : Picks D (Avoid G U x)) :
    ∀v, Spoke G c x v → U v ∧ ¬G.red x v := by
  intro w hw;refine all_if_full tight ?_ (spokes_cov c top) hw
  intro v t
  have h := sub _ t.1
  exact ⟨h,(G.cover _ _ hx.1 h.bd (hx.ne h)).resolve_left t.2⟩

theorem avoid_mate (hx : c.Out x) (sub : ∀v,U v → InTour c v)
    (top : Covered D (Mask G c x)) (tight : Picks D (Avoid G U x)) :
    ¬InTour c (mate x) := by
  intro h;have pair := G.pair hx.1 h.bd (has_mate x)
  exact (crowded hx sub top tight _ ⟨h,pair.2⟩).2 pair.1

#print axioms Track.reverse_block
end WildCycles.Track
