import TwoMeansXIII
set_option autoImplicit false
set_option maxHeartbeats 6200000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}

variable {F : Nat → Prop} {e : Nat → Nat}

theorem five_paths
    (H : PairedRing (G:=G) c) (hx : c.Out x) (no : ¬ Has n (m+1) G.blue)
    (many : Picks D (Mask G c x)) (top : ∀u,c.Out u → Covered D (Mask G c u))
    (lim : k≤D) (large : 5≤D)
    (scale : k+u=m-2*D+2*r)
    (size : n=m+k) (half : 2*D≤m) (unit : u≤1)
    (hk : 4≤k) (rr : 2≤r) (paths : ∀q, q+r≤k → (q+u≤r+1 ∨ (r+u≤2 ∧ q+u=r+2)) → Paths k r D (m-2*D) u q) (gk : r<k) :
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
  by_cases early : (q+u≥r+2 ∧ (q+u≠r+2 ∨ 3≤r+u)) ∨ k<q+r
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
  rcases paths q (by omega) (by omega) with ch|st
  · refine double_chain hx no many top R ac vc (fun _ z => z.1) pc px clean iso
      (ec.2.weaken eh) size mv (by unfold w;omega) unit (fun y h => rich _ h.1 h.2) qc.1
      qx (fun _ h v => h.2 v) ?_ (by omega) ch
    obtain ⟨f,mem,inj⟩ := many
    refine ⟨fun i => Hpos (J:=G) c (f i),?_,?_⟩
    · intro i hi
      exact ⟨twin c stop hx (mem _ hi),fun y h => (common_H hx no h (mem _ hi)).2⟩
    intro i j hi hj e
    exact inj _ _ hi hj (H_injective (G:=G) (c:=c) (mem _ hi).1 (mem _ hj).1 e)
  by_cases pos : 1≤q
  · rw [show max q 1=q by omega] at st
    refine pair_return hx no many top R ac vc (fun _ z => z.1) pc px clean iso (Nat.le_refl _) cost size mv
      (by unfold w;omega) unit (fun y h => rich _ h.1 h.2) qc.1 qx (fun _ h v => h.2 v)
      ?_ ?_ lim large pos rr st
    · intro y z hy hz _
      obtain ⟨f,mem,inj⟩ := many
      refine ⟨fun i => Hpos (J:=G) c (f i),?_,?_⟩
      · intro i hi
        have l := common_H hx no hy (mem i hi)
        exact ⟨l.1,l.2,(common_H hx no hz (mem i hi)).2⟩
      exact fun i j hi hj e => inj _ _ hi hj (H_injective (G:=G) (c:=c) (mem _ hi).1 (mem _ hj).1 e)
    exact fun y h => tap hx no h many ec.2 (by have := st.2.1;unfold w at *;omega)
  have none : ∀u,¬Q u := by
    intro v h
    obtain ⟨_,g⟩ := qc.2
    obtain ⟨i,hi,_⟩ := g v h
    omega
  have isolated : ∀a,A a → V (mate a) := by
    intro a ha;exact Classical.byContradiction (fun h => none _ (off _ ha h).1)
  have all := fun v h => clean v (show P v from ⟨h,none v⟩)
  obtain ⟨y,hy,sy⟩ := empty_side R no hx many xc (by omega) (by omega) (fun _ z => z.1)
     isolated all
  let W := fun v => c.Out v ∧ ¬v=y
  have cc := (show Count (1+(k-1)) c.Out by rw [show 1+(k-1)=k by omega];exact full).split
    (Count.single y) (by rintro _ rfl;exact hy)
  have zero : Covered q (fun a => A a ∧ ¬V (mate a)) := by
    exact ⟨id,fun _ h => False.elim (h.2 (isolated _ h.1))⟩
  have deny : ∀a,A a → ¬(A (mate a) ∨ W (mate a)) := by
    intro a h;exact fun e => iso _ h (e.imp_right (fun v => ⟨v.1,none _⟩))
  rw [show max q 1=1 by omega] at st
  refine pair_return (Q:=fun v => v=y) hx no many top R ac vc (fun _ z => z.1)
    cc (fun _ h => h.1) (fun _ h => all _ h.1) deny (by omega) zero size mv (by unfold w;omega)
    unit (fun _ h => rich _ h.1 (none _)) (Count.single y).1 (by rintro _ rfl;exact hy)
    (fun _ h z => h.2 z) ?_ ?_ lim large (by decide) rr st
  · rintro _ _ rfl rfl ne;exact False.elim (ne rfl)
  rintro _ rfl;exact sy

#print axioms Track.five_paths

theorem five_height
    (H : PairedRing (G:=G) c) (hx : c.Out x) (no : ¬ Has n (m+1) G.blue)
    (many : Picks D (Mask G c x)) (top : ∀u,c.Out u → Covered D (Mask G c u))
    (lim : k≤D) (large : 5≤D)
    (scale : k+u=m-2*D+2*r)
    (size : n=m+k) (half : 2*D≤m) (unit : u≤1)
    (rr : 3≤r) (slope : k+r≤D+u+1 ∧ k+r≤D+2)
    (low : D≤k+r) (height : ForcedSize k D (m-2*D) u) (gk : r<k) :
    Has n (D+(2*k-r)) G.red := by
  refine five_paths H hx no many top lim large scale size half unit (by omega) (by omega) ?_ gk
  intro q le hq
  exact enough_paths scale slope unit rr low height (by omega) le

#check five_height
#print axioms Track.five_height
end WildCycles.Track
