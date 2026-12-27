import High

/- One long gap through the first successors. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace WildCycles.Split
variable {n m k d D x y a b v : Nat} {G : Game n} {U X : Nat → Prop}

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

end WildCycles.Split
