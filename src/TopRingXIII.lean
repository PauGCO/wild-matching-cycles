import DoubleChainXIII
set_option autoImplicit false
set_option maxHeartbeats 6200000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}

variable {F : Nat → Prop} {e : Nat → Nat}

theorem top_ring
    (H : PairedRing (G:=G) c) (hx : c.Out x) (no : ¬ Has n (m+1) G.blue)
    (many : Picks D (Mask G c x)) (top : ∀u,c.Out u → Covered D (Mask G c u))
    (lim : k≤D) (large : 5≤D)
    (scale : k+u=m-2*D+2*r)
    (size : n=m+k) (half : 2*D≤m) (unit : u≤1)
    (rr : 3≤r) (test : ∀q,q+u≤r+1 → q+r≤k → CanBuild k r D (m-2*D) u q) (gk : r<k) :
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
  have rich : ∀y,c.Out y → ¬Q y → ∀a,A a → G.red y a := by
    rintro y hy ok _ ⟨i,hi,rfl⟩
    exact G.otherwise hy.1 (c.bound _ (step_lt hi.1)) (hy.2 _ (step_lt hi.1))
      (fun b => ok ⟨hy,i,hi,b⟩)
  have mv : m=2*D+w := by unfold w;omega
  let P := fun u => c.Out u ∧ ¬Q u
  have full : Count k c.Out := ⟨xc,c.outside_cover (by omega)⟩
  have qx : ∀v,Q v → c.Out v := fun _ h => h.1
  obtain ⟨q,_,qc⟩ := measure (restrict_cov full.2 qx)
  have short : q<k := by
    have left : Covered (k-1) Q := by
      apply restrict_cov (full.2.erase hx)
      rintro y ⟨oy,i,hi,b⟩
      exact ⟨oy,fun e => no_next c stop hx hi (e ▸ b)⟩
    have := count_le qc.1 left;omega
  by_cases early : q+u≥r+2 ∨ k<q+r
  · exact near_ring (U:=u) H hx no many top (by omega) (by omega) large (by omega)
       (by omega) gk scale (by omega) qc (by omega) (by omega) (by omega) size half
  have pc := (show Count (q+(k-q)) c.Out by rw [show q+(k-q)=k by omega];exact full).split qc qx
  have px : ∀u,P u → c.Out u := fun _ h => h.1
  have iso : ∀a,A a → ¬(A (mate a) ∨ P (mate a)) := by
    intro a ha
    rintro (v|v)
    · exact only _ _ ha v (has_mate _).2 (G.pair (R.ba _ ha) (R.ba _ v) (has_mate _)).2
    exact v.2 (off a ha (fun h => R.vx _ h v.1)).1
  have clean : ∀y,P y → Sep (Mask G c y) (Shifted m (Mask G c x)) := by
    rintro y oy _ b ⟨i,hi,rfl⟩
    exact oy.2 ⟨oy.1,i,hi,b.2⟩
  have cost : Covered q (fun a => A a ∧ ¬V (mate a)) := by
    apply restrict_cov (qc.2.map mate)
    exact fun a h => ⟨_,(off _ h.1 h.2).1,mate_back _⟩
  obtain ⟨E,_,eh,ec⟩ := free_count ac vc cost
  refine double_chain hx no many top R ac vc (fun _ z => z.1) pc px clean iso
    (ec.2.weaken eh) size mv (by unfold w;omega) unit (fun y h => rich _ h.1 h.2) qc.1
    qx (fun _ h v => h.2 v) ?_ (by omega) (test q (by omega) (by omega))
  obtain ⟨f,mem,inj⟩ := many
  refine ⟨fun i => Hpos (J:=G) c (f i),?_,?_⟩
  · intro i hi
    exact ⟨twin c stop hx (mem _ hi),fun y h => (common_H hx no h (mem _ hi)).2⟩
  intro i j hi hj e
  exact inj _ _ hi hj (H_injective (G:=G) (c:=c) (mem _ hi).1 (mem _ hj).1 e)

#print axioms Track.top_ring
end WildCycles.Track
