import High
import Turn

set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace WildCycles
namespace Split
variable {n m k p q x y a b r D s : Nat} {G : Game n} {P Q W A V X : Nat → Prop}

/-- With fewer than r outsiders, increase the number running through V.
At the minimum permitted length even a mixed group has enough connectors. -/
theorem deficit_select (R : Regions G A V X D) (hr : 2 ≤ r) (big : r+4 ≤ D)
    (lo : r+1 ≤ 2*k) (hi : k<r) (stock : Picks k X)
    (rich : ∀ x y, X x → X y → P x → P y → Common G A (r+2) x y)
    (poor : ∀ x y, X x → X y → ¬P x → ¬P y → x ≠ y → Common G V (r/2+2) x y)
    (mixed : ∀ x y, X x → X y → Common G V (r+2-k) x y)
    (access : ∀ x y, X x → X y → Anchors G A V x y) : Has n (D+r) G.red := by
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
    exact assemble (P:=Good) (Q:=Bad) R hr (by omega) (by omega) (by omega) lim
      (fun _ h => h.1) (fun _ h => h.1) (fun _ h b => b.2 h.2) supply
      g ⟨hg,inj⟩ (fun u v hu hv => rich _ _ hu.1 hv.1 hu.2 hv.2)
      (fun u v hu hv ne => picks_mono (poor _ _ hu.1 hv.1 hu.2 hv.2 ne) (by omega) (fun _ h => h))
      (access _ _ (hg 0 (by omega)).1 (hg _ (by omega)).1)
  let b := r+1-k
  have Pset := picks_mono (m:=k-b) (Q:=Good) (spill.resolve_left (by omega)) (by unfold b;omega) (fun _ h => h)
  obtain ⟨f,hf,inj⟩ := Pset
  let Z := Used f (k-b)
  have yes : ∀z, Z z → Good z := by rintro z ⟨i,hi,rfl⟩;exact hf i hi
  have many : Picks (r+1-2*b) Z := by
    rw [show r+1-2*b=k-b by unfold b;omega]
    exact ⟨f,fun i hi => ⟨i,hi,rfl⟩,inj⟩
  obtain ⟨g,hg,gi⟩ := drop_set (p:=b) stock (used_cov f (k-b)) (by unfold b;omega)
  have eq : r+2-k=b+1 := by unfold b;omega
  rw [eq] at mixed
  exact assemble (P:=Z) (Q:=fun y => X y ∧ ¬Z y) R hr (by omega) (by omega)
    (by unfold b;omega) (by unfold b;omega) (fun _ h => (yes _ h).1)
    (fun _ h => h.1) (fun _ h t => t.2 h) many g ⟨hg,gi⟩
    (fun u v hu hv => rich _ _ (yes _ hu).1 (yes _ hv).1 (yes _ hu).2 (yes _ hv).2)
    (fun u v hu hv _ => mixed _ _ hu.1 hv.1)
    (access _ _ (hg 0 (by unfold b;omega)).1 (hg _ (by unfold b;omega)).1)

theorem deficit_cycle (c : Tour n m G.blue) (nb : ¬ Has n (m+1) G.blue) (hx : c.Out x)
    (many : Picks D (Mask G c x)) (bound : ∀u,c.Out u → Covered D (Mask G c u))
    (hr : 2≤r) (big : r+4 ≤ D) (size : n=m+k)
    (lo : r+1≤2*k) (hi : k<r) (total : 3*D+r+2≤n) :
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
  obtain ⟨P,rich,poor⟩ := direct_split c nb hx many (r:=r) (by omega) R
  apply deficit_select R hr big lo hi (c.outsiders (by omega) (by omega)) rich poor
  · intro y z hy hz
    have inside : Picks m (InTour c) := ⟨c.v,fun i hi => ⟨i,hi,rfl⟩,c.simple⟩
    have cv : Covered D A := (bound _ hx).map (fun i => c.v (step m i))
    have pool : Picks (m-D) V := drop_set inside cv (by omega)
    apply picks_mono (drop_set (p:=r+2-k) pool ((miss _ hy).add (miss _ hz)) (by omega)) (Nat.le_refl _)
    rintro u ⟨v,e⟩
    exact ⟨v, Classical.byContradiction (fun h => e (.inl ⟨.inr v,h⟩)),
      Classical.byContradiction (fun h => e (.inr ⟨.inr v,h⟩))⟩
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
end Split

open Split
variable {n m k s : Nat} {G : Game n}

/-- Once the order is at least 3s - 2⌈s/3⌉, the cap is independent
of both the ring length and the number of outsiders. -/
theorem uniform_mask (hs : 7≤s) (no : ¬Has n s G.red) (c : Tour n m G.blue)
    (room : m+thirds s≤n) (total : 3*s ≤ n+2*thirds s)
    (nb : ¬ Has n (m+1) G.blue) :
    ∀u,c.Out u → Covered (halfCap s) (Mask G c u) := by
  have stuck : Stuck G c := fun ⟨d,_⟩ => nb ⟨d⟩
  obtain ⟨D,sml,bnd,w⟩ := largest c (fun _ hz => mask_bound (by omega) no c stuck hz)
  have le : D≤halfCap s := by
    unfold halfCap
    apply Nat.le_of_not_gt
    intro l
    obtain ⟨x,hx,p⟩ := w.resolve_left (by omega)
    have red : Has n (D+(s-D)) G.red := by
      by_cases yes : m+(s-D) ≤ n
      · exact high_cycle c stuck hx p bnd (by omega) (by omega) yes (.inl nb)
      unfold thirds at room total
      exact deficit_cycle c nb hx p bnd (by omega) (by omega) (k:=n-m) (by omega)
        (by omega) (by omega) (by omega)
    rw [show D+(s-D)=s by omega] at red
    exact no red
  exact fun y hy => (bnd _ hy).weaken le
end WildCycles
