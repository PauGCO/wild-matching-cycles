import NearPairsXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem near_common (hx : c.Out x) (no : ¬ Has n (m+1) G.blue) (length : m=3*D-1)
    (top : Covered D (Mask G c x)) (large : 4≤D)
    (hw : After G c x w) (hy : c.Out y) :
    ∃v,Rest c (fun u => After G c x u ∧ u≠w) v ∧ G.red x v ∧ G.red y v := by
  let A := After G c x
  let V := Rest c A
  let W := Rest c (fun u => A u ∧ u≠w)
  have stop : Stuck G c := fun ⟨z,_⟩ => no ⟨z⟩
  have inside : ∀u,V u → W u := fun u h => ⟨h.1,fun t => h.2 t.1⟩
  have ww : W w := ⟨in_after hw,fun t => t.2 rfl⟩
  obtain ⟨l,hl,e⟩ := hw
  have xw : G.red x w := by
    rw [←e];exact G.otherwise hx.1 (c.bound _ (step_lt hl.1)) (hx.2 _ (step_lt hl.1)) (no_next c stop hx hl)
  by_cases yw : G.red y w
  · exact ⟨_,ww,xw,yw⟩
  have Q : ExceptionalBase G c x y := by
    refine ⟨hy,l,hl,?_⟩
    rw [e];exact (G.cover _ _ hy.1 ww.1.bd (hy.ne ww.1)).resolve_left yw
  have all : Picks m (InTour c) := ⟨c.v,fun i h => ⟨_,h,rfl⟩,c.simple⟩
  have ac : Covered D A := top.map (fun i => c.v (step m i))
  obtain ⟨_,⟨j,hj,rfl⟩,off⟩ := has_extra all (ac.add (spokes_cov c top)) (by omega)
  have vz : V (c.v j) := ⟨⟨_,hj,rfl⟩,fun h => off (.inl h)⟩
  have rx : G.red x (c.v j) := G.otherwise hx.1 vz.1.bd (hx.ne vz.1) (fun u => off (.inr ⟨vz.1,u⟩))
  by_cases hit : G.red y (c.v j)
  · exact ⟨_,inside _ vz,rx,hit⟩
  have bz := (G.cover _ _ hy.1 vz.1.bd (hy.ne vz.1)).resolve_left hit
  obtain ⟨i,hi,eq⟩ := step_onto hj
  have v : V (c.v i) := by
    refine ⟨⟨i,hi,rfl⟩,?_⟩
    rintro ⟨r,hr,u⟩
    have d := c.simple _ _ (step_lt hr.1) hi u
    have q := (common_H hx no Q hr).2
    unfold Hpos at q;rw [d,eq] at q;exact hit q
  exact ⟨_,inside _ v,G.otherwise hx.1 (c.bound _ hi) (hx.2 _ hi)
    (fun h => vz.2 ⟨i,⟨hi,h⟩,by rw [eq]⟩),G.otherwise hy.1 (c.bound _ hi) (hy.2 _ hi)
    (fun h => no_next c stop hy (show Mask G c y i from ⟨hi,h⟩) (by rwa [eq]))⟩
#print axioms Track.near_common
end WildCycles.Track
