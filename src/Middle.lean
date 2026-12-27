import Main

/- One long gap through the first successors. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace WildCycles.Split
variable {n m k d D x y a b v : Nat} {G : Game n} {U X : Nat → Prop}

theorem close_gap (c : Tour n m G.blue) (hx : c.Out x) (hy : c.Out y) (xy : x≠y)
    (out : m+k≤n) (hk : 2≤k)
    (bnd : ∀u,c.Out u → Covered D (Mask G c u))
    (wide : 2*D+d+3≤m) (long : D+k+d≤m)
    (path : Arc G (InTour c) (d+1) a b) (ya : G.red y a) (bx : G.red b x) :
    Has n (2*k+d) G.red := by
  obtain ⟨len,v,rv,bv,va,vb,links⟩ := path
  let W := Used v (d+1)
  have short : Arc G W (d+1) a b :=
    ⟨len,v,⟨fun i hi => ⟨_,hi,rfl⟩,rv.inj⟩,bv,va,vb,links⟩
  let U := fun t => InTour c t ∧ ¬W t
  have inside : Picks m (InTour c) := ⟨c.v,fun i hi => ⟨i,hi,rfl⟩,c.simple⟩
  have size : Picks (m-(d+1)) U := drop_set inside (used_cov v (d+1)) (by omega)
  have cap : ∀u,c.Out u → Covered D (Avoid G U u) := by
    intro u hu
    apply restrict_cov ((bnd _ hu).map c.v)
    rintro z ⟨⟨⟨i,hi,rfl⟩,_⟩,h⟩
    exact ⟨i,⟨hi,(G.cover _ _ hu.1 (c.bound _ hi) (hu.2 _ hi)).resolve_left h⟩,rfl⟩
  obtain ⟨f,g,rf,rg,fx,fy,eq⟩ :=
    alternating_path (k:=k-1) size cap (by omega) (by omega)
      (c.outsiders (by omega) (by omega)) (by omega) hx hy xy
  have path' := weave f g (by omega) rf rg (fun _ h => h.1) (fun _ h => h.1.bd)
    (fun _ h q => h.ne q.1 rfl) eq (by intro i hi hj;omega)
  rw [fx,show k-1+1-1=k-1 by omega,fy] at path'
  have sep : Sep (fun t => c.Out t ∨ U t) W := by
    rintro t (h|h) g
    · obtain ⟨i,hi,rfl⟩ := g;exact h.ne (rv.mem i hi) rfl
    exact h.2 g
  have res := (path'.join short sep ya).close (by omega) bx
  rwa [show k-1+1+(k-1)+(d+1)=2*k+d by omega] at res

/-- A direct endpoint in A, or one extra step along a matching edge. -/
theorem enter_gap (c : Tour n m G.blue) (H : PairedRing (G:=G) c)
    (stop : Stuck G c) (hx : c.Out x) (out : m+2≤n) (big : 2≤D)
    (many : Picks D (Mask G c x)) (bnd : ∀u,c.Out u → Covered D (Mask G c u)) :
    ∃y v a,c.Out y ∧ x≠y ∧ InTour c v ∧ After G c x a ∧ v≠a ∧ G.red y v ∧ G.red v a := by
  let A := After G c x
  let V := Rest c A
  obtain ⟨R,only⟩ := regions_of c stop hx many
  by_cases direct : ∃y v,c.Out y ∧ x≠y ∧ A v ∧ G.red y v
  · obtain ⟨y,v,hy,xy,hv,yv⟩ := direct
    obtain ⟨a,ha,ne⟩ := has_extra R.size (one_cover v) (by omega)
    exact ⟨y,v,a,hy,xy,in_after hv,ha,Ne.symm ne,yv,R.red _ _ hv ha (Ne.symm ne)⟩
  obtain ⟨y,hy,yx⟩ := has_extra (c.outsiders (k:=2) (by decide) out) (one_cover x) (by decide)
  obtain ⟨a,ha⟩ := first_at R.size (by omega)
  have small : mate a<n := by
    obtain ⟨i,hi,e⟩ := in_after ha
    rw [←e];exact H i hi
  have edge := G.pair (R.ba _ ha) small (has_mate _)
  have inV : V (mate a) := by
    refine ⟨Classical.byContradiction ?_,fun h => only _ _ ha h (has_mate _).2 edge.2⟩
    intro e
    have ne : x≠mate a := by
      intro q
      obtain ⟨i,h,rfl⟩ := ha
      exact no_next c stop hx h (by rw [q];exact G.bsymm _ _ edge.2)
    exact direct ⟨_,a,⟨small,fun i hi q => e ⟨i,hi,q.symm⟩⟩,ne,ha,G.rsymm _ _ edge.1⟩
  have cost : Covered D (Missing G A V y) := by
    apply restrict_cov ((bnd _ hy).map c.v)
    intro z h
    obtain ⟨i,hi,e⟩ := (show InTour c z from h.1.elim in_after (fun l => l.1))
    subst z
    exact ⟨i,⟨hi,(G.cover _ _ hy.1 (c.bound _ hi) (hy.2 _ hi)).resolve_left h.2⟩,rfl⟩
  have p : Picks D (fun u => A u ∧ Missing G A V y u) :=
    picks_mono R.size (Nat.le_refl _) (fun u t => ⟨t,.inl t,fun h => direct ⟨y,u,hy,Ne.symm yx,t,h⟩⟩)
  refine ⟨y,mate a,a,hy,Ne.symm yx,inV.1,ha,Ne.symm (has_mate _).2,?_,G.rsymm _ _ edge.1⟩
  apply Classical.byContradiction;intro no
  obtain ⟨_,cov⟩ := budget cost p R.av
  obtain ⟨i,hi,_⟩ := cov _ ⟨inV,.inr inV,no⟩
  omega

theorem middle_cycle (c : Tour n m G.blue) (H : PairedRing (G:=G) c)
    (stop : Stuck G c) (hx : c.Out x) (out : m+k≤n)
    (hk : 2≤k) (hd : 1≤d) (big : d<D)
    (many : Picks D (Mask G c x)) (bnd : ∀u,c.Out u → Covered D (Mask G c u))
    (wide : 2*D+d+3≤m) (long : D+k+d≤m) : Has n (2*k+d) G.red := by
  obtain ⟨y,v,a,hy,xy,hv,ha,va,yv,ea⟩ := enter_gap c H stop hx (by omega) (by omega) many bnd
  obtain ⟨R,_⟩ := regions_of c stop hx many
  let P := fun u => After G c x u ∧ u≠v
  obtain ⟨f,mf,inj⟩ := drop_set (p:=d-1) R.size ((one_cover a).add (one_cover v)) (by omega)
  have row : Row P (d-1) f :=
    ⟨fun i hi => ⟨(mf _ hi).1,fun e => (mf _ hi).2 (.inr e)⟩,inj⟩
  let g := insertV f 0 a
  have rg : Row P d g := by
    have r := row.insertV (i:=0) (by omega) (a:=a) ⟨ha,va.symm⟩
      (by rintro ⟨i,hi,e⟩;exact (mf _ hi).2 (.inl e))
    rwa [show d-1+1=d by omega] at r
  have body : Arc G P d a (g (d-1)) := by
    refine ⟨hd,g,rg,fun i hi => R.ba _ (rg.mem _ hi).1,by simp [g,insertV],rfl,?_⟩
    intro i hi
    exact R.red _ _ (rg.mem _ (by omega)).1 (rg.mem _ hi).1 (fun e => by
      have := rg.inj i (i+1) (by omega) hi e;omega)
  have beginPath := Arc.one (G:=G) (P:=fun u => u=v) hv.bd rfl
  have arc := beginPath.join body (by rintro _ rfl h;exact h.2 rfl) ea
  rw [Nat.add_comm] at arc
  have last : G.red (g (d-1)) x := by
    obtain ⟨i,h,e⟩ := (rg.mem (d-1) (by omega)).1
    rw [←e]
    exact G.rsymm _ _ (G.otherwise hx.1 (c.bound _ (step_lt h.1)) (hx.2 _ (step_lt h.1))
      (no_next c stop hx h))
  apply close_gap c hx hy xy out hk bnd wide long _ yv last
  obtain ⟨l,u,r,rest⟩ := arc
  exact ⟨l,u,r.mapPred (by rintro _ (rfl|h);exact hv;exact in_after h.1),rest⟩
end WildCycles.Split
