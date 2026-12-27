import PackCycle
import Flex
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace WildCycles.Split
variable {n m k l i j p q a b z w D h r x : Nat} {G : Game n} {P Q X U V A : Nat → Prop}
    {f u v : Nat → Nat}

theorem packed_select (R : Regions G A V X D) (big : r+4≤D)
    (lo : r+3≤2*k) (hi : k<r) (count : D<(2*k-r-1)*h) (room : D+(r-k)+h+1≤m)
    (pool : Picks m V) (miss : ∀u,X u → Covered D (Missing G A V u))
    (stock : Picks k X) (rich : ∀x,X x → P x → ∀a,A a → G.red x a)
    (poor : ∀x y,X x → X y → ¬P x → ¬P y → x≠y → Common G V D x y)
    (access : ∀x y,X x → X y → Anchors G A V x y) : Has n (D+r) G.red := by
  let Good := fun y => X y ∧ P y
  let Bad := fun y => X y ∧ ¬P y
  obtain ⟨q,lim,cnt,top⟩ := upto Bad (r/2+1)
  have spill : q=r/2+1 ∨ Picks (k-q) Good := by
    rcases top with eq|low
    · exact .inl eq
    right
    apply picks_mono (drop_set (p:=k-q) stock low (by omega)) (Nat.le_refl _)
    rintro u ⟨h,e⟩
    exact ⟨h,Classical.byContradiction (fun f => e ⟨h,f⟩)⟩
  by_cases enough : r+1 ≤ k+q
  · have supply : Picks (r+1-2*q) Good := by
      rcases spill with eq|more
      · rw [show r+1-2*q=0 by omega]
        exact ⟨id,by intro i hi;omega,by intro i j hi;omega⟩
      exact picks_mono more (by omega) (fun _ h => h)
    obtain ⟨g,hg,inj⟩ := cnt
    exact assemble (P:=Good) (Q:=Bad) R (by omega) (by omega) (by omega) (by omega) lim
      (fun _ h => h.1) (fun _ h => h.1) (fun _ h b => b.2 h.2) supply
      g ⟨hg,inj⟩ (fun u v hu hv => picks_mono R.size (by omega)
        (fun a t => ⟨t,rich u hu.1 hu.2 _ t,rich v hv.1 hv.2 _ t⟩))
      (fun u v hu hv ne => picks_mono (poor _ _ hu.1 hv.1 hu.2 hv.2 ne) (by omega) (fun _ h => h))
      (access _ _ (hg 0 (by omega)).1 (hg _ (by omega)).1)
  have all := spill.resolve_left (by omega)
  by_cases zero : q=0
  · subst q
    obtain ⟨y,hy⟩ := first_at all (by omega)
    let W := fun z => Good z ∧ z≠y
    have left : Picks (k-1) W := drop_set all (one_cover y) (by omega)
    have tmp : Row (fun z => z=y) 1 (fun _ => y) :=
      ⟨fun _ _ => rfl,by intro i j hi hj;omega⟩
    exact packed_cycle (q:=1) (P:=W) (Q:=fun z => z=y) R big lo hi (by omega) (by omega)
      count room pool miss (fun _ t => t.1.1) (by rintro _ rfl;exact hy.1) (fun _ t => t.2)
      left _ tmp (fun _ t => rich _ t.1.1 t.1.2) (by rintro _ _ rfl rfl ne;exact False.elim (ne rfl))
      (access _ _ hy.1 hy.1)
  obtain ⟨g,hg,inj⟩ := cnt
  exact packed_cycle (P:=Good) (Q:=Bad) R big lo hi (by omega) (by omega)
    count room pool miss (fun _ t => t.1) (fun _ t => t.1) (fun _ t u => u.2 t.2)
    all g ⟨hg,inj⟩ (fun _ t => rich _ t.1 t.2)
    (fun _ _ t u => poor _ _ t.1 u.1 t.2 u.2)
    (access _ _ (hg 0 (by omega)).1 (hg _ (by omega)).1)

theorem packed_ring (c : Tour n m G.blue) (nb : ¬ Has n (m+1) G.blue) (hx : c.Out x)
    (many : Picks D (Mask G c x)) (bound : ∀u,c.Out u → Covered D (Mask G c u))
    (big : r+4≤D) (size : n=m+k) (lo : r+3≤2*k) (hi : k<r)
    (count : D<(2*k-r-1)*h) (room : 2*D+(r-k)+h+1≤m) :
    Has n (D+r) G.red := by
  have stop : Stuck G c := fun ⟨d,_⟩ => nb ⟨d⟩
  let A := After G c x
  let V := Rest c A
  obtain ⟨R,only⟩ := regions_of c stop hx many
  have miss : ∀u,c.Out u → Covered D (Missing G A V u) := by
    intro u hu
    apply restrict_cov ((bound u hu).map c.v)
    intro v h
    have hv : InTour c v := h.1.elim in_after (fun l => l.1)
    obtain ⟨i,hi,e⟩ := hv
    subst v
    exact ⟨i,⟨hi,(G.cover _ _ hu.1 (c.bound i hi) (hu.2 i hi)).resolve_left h.2⟩,rfl⟩
  let P := fun y => ∀a,A a → G.red y a
  have inside : Picks m (InTour c) := ⟨c.v,fun i hi => ⟨i,hi,rfl⟩,c.simple⟩
  have cv : Covered D A := (bound _ hx).map (fun i => c.v (step m i))
  have pool : Picks (m-D) V := drop_set inside cv (by omega)
  apply packed_select (P:=P) R big lo hi count (by omega) pool miss
    (c.outsiders (by omega) (by omega)) (fun _ _ h => h)
  · intro y z hy hz a b _
    have other : ∀ y, c.Out y → ¬P y → ∀ i, Mask G c x i → G.red y (c.v (step m (step m i))) := by
      intro t ht loss
      apply (outsider_partition c nb hx ht).resolve_left
      intro h;apply loss;rintro _ ⟨i,hi,rfl⟩;exact h i hi
    obtain ⟨f,hf,inj⟩ := many
    refine ⟨fun i => c.v (step m (step m (f i))),?_,?_⟩
    · intro i hi
      have h := hf i hi
      exact ⟨twin c stop hx h,other _ hy a _ h,other _ hz b _ h⟩
    intro i j hi hj e
    have l := (hf _ hi).1
    have u := (hf _ hj).1
    exact inj i j hi hj (step_inj l u (step_inj (step_lt l) (step_lt u)
      (c.simple _ _ (step_lt (step_lt l)) (step_lt (step_lt u)) e)))
  have trip : Picks 3 (fun a => A a ∧ V (mate a)) := by
    have bar := ((c.outside_cover (k:=k) (by omega)).map mate).add (one_cover (n-1))
    apply picks_mono (drop_set (p:=3) R.size bar (by omega)) (Nat.le_refl _)
    rintro a ⟨ha,safe⟩
    have bd := R.ba _ ha
    have ne : a≠n-1 := fun e => safe (.inr e)
    have small : mate a<n := by unfold mate;split <;> omega
    refine ⟨ha,?_,fun h => only _ _ ha h (has_mate _).2 (G.pair bd small (has_mate _)).2⟩
    apply Classical.byContradiction
    intro h
    exact safe (.inl ⟨mate a,⟨small,fun i j e => h ⟨i,j,e.symm⟩⟩,mate_back _⟩)
  intro u v hu hv
  obtain ⟨a,z,i,_,ha,hz⟩ := arm_except R (by omega) trip (miss u hu) n
  obtain ⟨b,w,j,ne,hb,hw⟩ := arm_except R (by omega) trip (miss v hv) a
  refine ⟨a,b,z,w,i,j,ne.symm,?_,ha,hb⟩
  intro e
  rcases hz with h|h <;> rcases hw with g|g
  · exact ne (g.symm.trans (e.symm.trans h))
  · exact only _ _ hb.1 ha.1 ne ((g.symm.trans (e.symm.trans h)) ▸
      (G.pair (R.ba _ hb.1) (by rw [←g,←e,h];exact R.ba _ ha.1) (has_mate b)).2)
  · exact only _ _ ha.1 hb.1 ne.symm ((h.symm.trans (e.trans g)) ▸
      (G.pair (R.ba _ ha.1) (by rw [←h,e,g];exact R.ba _ hb.1) (has_mate a)).2)
  · exact ne (mate_inj (g.symm.trans (e.symm.trans h)))
end WildCycles.Split
