import SingleRingXI
set_option autoImplicit false
set_option maxHeartbeats 6200000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}

variable {F : Nat → Prop} {e : Nat → Nat}


theorem even_high
    (H : PairedRing (G:=G) c) (hx : c.Out x) (no : ¬ Has n (m+1) G.blue)
    (many : Picks D (Mask G c x)) (top : ∀u,c.Out u → Covered D (Mask G c u))
    (lim : k≤D) (large : 5≤D)
    (scale : k+2=m-2*D+2*r)
    (size : n=m+k) (half : 2*D≤m) (slope : k+r≤D+3) (rr : 2≤r) (gk : r<k) (hk : 4≤k)
    (tall : m+3≤3*D) :
    Has n (D+(2*k-r)) G.red := by
  let A := After G c x
  let V := Rest c A
  let Q := ExceptionalBase G c x
  let w := m-2*D
  have stop : Stuck G c := fun ⟨d,_⟩ => no ⟨d⟩
  obtain ⟨R,only⟩ := regions_of c stop hx many
  have ac : Count D A := ⟨R.size,(top _ hx).map (fun i => c.v (step m i))⟩
  have vc : Count (D+w) V := by
    have ring : Count (D+(D+w)) (InTour c) := by
      rw [show D+(D+w)=m by unfold w;omega]
      exact ⟨⟨c.v,fun i h => ⟨i,h,rfl⟩,c.simple⟩,c.v,fun _ e => e⟩
    exact ring.split ac (fun _ h => in_after h)
  have xc := c.outsiders (k:=k) (by omega) (by omega)
  have off : ∀a,A a → ¬V (mate a) → Q (mate a) ∧ G.red (mate a) a := by
    intro a ha gone
    have z : mate a<n := by obtain ⟨i,h,rfl⟩ := in_after ha;exact H i h
    have edge := G.pair (R.ba _ ha) z (has_mate _)
    have old : ¬A (mate a) := fun h => only _ _ ha h (has_mate _).2 edge.2
    have out : c.Out (mate a) := ⟨z,fun i hi e => gone ⟨⟨i,hi,e.symm⟩,old⟩⟩
    obtain ⟨i,hi,eq⟩ := ha
    exact ⟨⟨out,i,hi,by rw [eq];exact G.bsymm _ _ edge.2⟩,G.rsymm _ _ edge.1⟩
  obtain ⟨q,_,qc⟩ := measure (restrict_cov (c.outside_cover (k:=k) (by omega)) (Q:=Q) (fun _ z => z.1))
  by_cases two : 2≤q
  · exact even_many H hx no many top lim large scale size half slope rr gk hk qc two
  by_cases some : ∃u,Q u
  · obtain ⟨y,hy⟩ := some
    have solo : ∀u,Q u → u=y := by
      intro u hu
      obtain ⟨f,t⟩ := qc.2
      obtain ⟨i,hi,ei⟩ := t u hu
      obtain ⟨l,hl,el⟩ := t y hy
      rw [←ei,←el,show i=l by omega]
    have cost : Covered q (fun a => A a ∧ ¬V (mate a)) := by
      apply restrict_cov (qc.2.map mate)
      exact fun a h => ⟨_,(off a h.1 h.2).1,mate_back _⟩
    obtain ⟨E,_,eh,ec⟩ := free_count ac vc cost
    have sup := tap hx no hy many ec.2 (by unfold w at eh;omega)
    exact single_ring H hx no many top lim large scale size half slope rr gk hk hy.1 solo sup
  have isolated : ∀a,A a → V (mate a) := by
    intro a ha
    exact Classical.byContradiction (fun u => some ⟨_,(off _ ha u).1⟩)
  have clean : ∀y,c.Out y → Sep (Mask G c y) (Shifted m (Mask G c x)) := by
    rintro y oy _ b ⟨i,hi,rfl⟩
    exact some ⟨y,oy,i,hi,b.2⟩
  obtain ⟨y,hy,sy⟩ := empty_side R no hx many xc (by omega) (by omega) (fun _ z => z.1) isolated clean
  exact single_ring H hx no many top lim large scale size half slope rr gk hk hy
    (fun u t => False.elim (some ⟨u,t⟩)) sy

#check even_high
#print axioms Track.even_high
end WildCycles.Track
