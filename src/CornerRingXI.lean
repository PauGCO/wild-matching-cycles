import OneTapXI
set_option autoImplicit false
set_option maxHeartbeats 6200000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}

variable {F : Nat → Prop} {e : Nat → Nat}


theorem corner_ring
    (H : PairedRing (G:=G) c) (hx : c.Out x) (no : ¬ Has n (m+1) G.blue)
    (many : Picks D (Mask G c x)) (top : ∀u,c.Out u → Covered D (Mask G c u))
    (large : 5≤D) (length : m=3*D-2) (size : n=m+D) :
    Has n (3*D-2) G.red := by
  let k := D
  have lim : k≤D := by unfold k;omega
  have eq : k=D := rfl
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
  have miss : ∀u,c.Out u → Covered D (Missing G A V u) := by
    intro u hu;apply restrict_cov (missed hu (top _ hu))
    exact fun _ t => ⟨t.1.elim in_after (fun l => l.1),t.2⟩
  have rich : ∀y,c.Out y → ¬Q y → ∀a,A a → G.red y a := by
    rintro y hy ok _ ⟨i,hi,rfl⟩
    exact G.otherwise hy.1 (c.bound _ (step_lt hi.1)) (hy.2 _ (step_lt hi.1))
      (fun b => ok ⟨hy,i,hi,b⟩)
  have rate : w+2=D := by unfold w;omega
  have full : Count D c.Out := ⟨xc,c.outside_cover (by omega)⟩
  have supply : ∀y,c.Out y → (∀u,Q u → u=y) → Supply G A V y → Has n (3*D-2) G.red := by
    intro y hy one sup
    rw [show 3*D-2=D+(2*k-2) by omega]
    exact single_ring (r:=2) H hx no many top lim large (by omega) size (by omega)
      (by omega) (by omega) (by omega) (by omega) hy one sup
  obtain ⟨q,_,qc⟩ := measure (restrict_cov (c.outside_cover (k:=k) (by omega)) (Q:=Q) (fun _ z => z.1))
  by_cases two : 2≤q
  · rw [show 3*D-2=D+(2*k-2) by omega]
    exact even_many (r:=2) H hx no many top lim large (by omega) size (by omega)
      (by omega) (by omega) (by omega) (by omega) qc two
  by_cases some : ∃u,Q u
  · obtain ⟨y,hy⟩ := some
    have solo : ∀u,Q u → u=y := by
      intro u hu
      obtain ⟨f,t⟩ := qc.2
      obtain ⟨i,hi,ei⟩ := t u hu
      obtain ⟨l,hl,el⟩ := t y hy
      rw [←ei,←el,show i=l by omega]
    by_cases sup : Supply G A V y
    · exact supply _ hy.1 solo sup
    have cost : Covered 1 (fun a => A a ∧ ¬V (mate a)) := by
      apply restrict_cov ((one_cover y).map mate)
      exact fun a h => ⟨_,solo _ (off a h.1 h.2).1,mate_back _⟩
    obtain ⟨E,_,eh,ec⟩ := free_count ac vc cost
    have common : Picks D (fun v => V v ∧ G.red y v) := by
      obtain ⟨f,mr,inj⟩ := many
      exact ⟨fun i => Hpos (J:=G) c (f i),fun _ h => common_H hx no hy (mr _ h),
        fun i j hi hj e => inj _ _ hi hj (H_injective (G:=G) (c:=c) (mr _ hi).1 (mr _ hj).1 e)⟩
    obtain ⟨v,hv,free⟩ := has_extra common ec.2 (by omega)
    exact one_tap R ac vc full cost (by omega) hy.1 (fun u h ne => rich _ h (fun t => ne (solo _ t)))
      miss large rate (picks_mono common (by omega) (fun _ t => t)) sup
      ⟨v,hv.1,Classical.byContradiction (fun h => free ⟨hv.1,h⟩),hv.2⟩
  have isolated : ∀a,A a → V (mate a) := by
    intro a ha
    exact Classical.byContradiction (fun u => some ⟨_,(off _ ha u).1⟩)
  have bd : ∀v,A v ∨ c.Out v → v<2*((n+1)/2) := by
    intro v h
    have : v<n := h.elim (R.ba _) (fun t => t.1)
    omega
  have iso : ∀a,A a → ¬(A (mate a) ∨ c.Out (mate a)) := by
    intro a ha u
    exact u.elim (fun t => R.av _ t (isolated _ ha)) (R.vx _ (isolated _ ha))
  have prof : Picks D (fun v => V v ∧ A (mate v)) := by
    obtain ⟨f,md,inj⟩ := ac.1
    exact ⟨fun i => mate (f i),fun i hi => ⟨isolated _ (md i hi),by rw [mate_back];exact md i hi⟩,
      fun i j hi hj e => inj _ _ hi hj (mate_inj e)⟩
  obtain ⟨W,sz,mw,wp⟩ := reserve_pairs (pair_stock (j:=1) R.size xc R.ax bd iso (by omega))
  obtain ⟨y,v,wy,hv,hit⟩ := touch no mw wp (first_at sz.1 (by omega)) (fun _ h => h.1.1) prof (by omega)
  have hy := wp y wy
  by_cases sup : Supply G A V y
  · exact supply _ hy (fun u h => False.elim (some ⟨u,h⟩)) sup
  have cost : Covered 0 (fun a => A a ∧ ¬V (mate a)) :=
    ⟨id,fun _ h => False.elim (h.2 (isolated _ h.1))⟩
  have stock : Picks (w+0) (fun v => V v ∧ G.red y v) := by
    apply picks_mono (drop_set (p:=w) vc.1 (miss _ hy) (by omega)) (Nat.le_refl _)
    exact fun _ t => ⟨t.1,Classical.byContradiction (fun u => t.2 ⟨.inr t.1,u⟩)⟩
  exact one_tap R ac vc full cost (by omega) hy (fun u h _ => rich _ h (fun t => some ⟨u,t⟩))
    miss large rate stock sup ⟨v,hv.1,hv.2,hit⟩

#check corner_ring
#print axioms Track.corner_ring
end WildCycles.Track
