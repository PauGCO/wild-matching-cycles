import PackArc
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace WildCycles.Split
variable {n m k l i j p q a b z w D h r : Nat} {G : Game n} {P Q X U V A : Nat → Prop}
    {f u v : Nat → Nat}

theorem packed_cycle (R : Regions G A V X D) (big : r+4≤D)
    (lo : r+3≤2*k) (hi : k<r) (hq : 1≤q) (lim : k+q≤r)
    (count : D<(2*k-r-1)*h) (room : D+(r-k)+h+1≤m)
    (pool : Picks m V) (miss : ∀u,X u → Covered D (Missing G A V u))
    (px : ∀u,P u → X u) (qx : ∀u,Q u → X u) (apart : Sep P Q)
    (pc : Picks (k-q) P) (g : Nat → Nat) (hg : Row Q q g)
    (rich : ∀u,P u → ∀a,A a → G.red u a)
    (poor : ∀x y,Q x → Q y → x≠y → Common G V D x y)
    (ends : Anchors G A V (g 0) (g (q-1))) : Has n (D+r) G.red := by
  obtain ⟨a,b,z,w,i,j,ab,zw,arm1,arm2⟩ := ends
  have ha := arm1.1
  have hb := arm2.1
  have ii : i=1 ∨ i=2 := arm1.2.2.imp And.left And.left
  have jj : j=1 ∨ j=2 := arm2.2.2.imp And.left And.left
  let e := i+(q+(q-1))+j
  let l := r+2-e-(k-q)
  let p := r+2-e-l
  have num : p≤k-q ∧ l≤r-k ∧ l≤p ∧ 2*k-r-1≤p-l ∧
      p<D-2+l ∧ e+(D-2+l+p)=D+r := by unfold p l e;omega
  let W := fun t => V t ∧ ¬(t=z ∨ t=w)
  have size : Picks (m-2) W := drop_set pool ((one_cover z).add (one_cover w)) (by omega)
  have cap : ∀x,P x → Covered D (fun t => W t ∧ ¬G.red x t) := by
    intro x hx
    exact restrict_cov (miss _ (px _ hx)) (fun _ t => ⟨.inr t.1.1,t.2⟩)
  have stock := picks_mono (Q:=P) pc num.1 (fun _ h => h)
  obtain ⟨f,u,v,S⟩ := pack_paths (j:=l) (k:=h) stock size cap (by omega) (by omega)
    (Nat.lt_of_lt_of_le count (Nat.mul_le_mul_right h (by omega)))
  have T : Pack G P V p l f u v := ⟨S.row,S.gaps,S.ways.mapPred (fun _ t => t.1),S.edge⟩
  obtain ⟨s,t,arc,bs,ta⟩ := packed_arc R T ha hb px (by omega) rich
  let Y := fun t => V t ∧ ¬Used v l t
  have R' : Regions G A Y X D :=
    ⟨R.size,R.ba,fun _ t => R.bv _ t.1,R.bx,fun _ a t => R.av _ a t.1,R.ax,
      fun _ t => R.vx _ t.1,R.red⟩
  have spare : ∀x y,Q x → Q y → x≠y → Common G Y (q+1) x y := by
    intro x y hx hy ne
    apply picks_mono (drop_set (p:=q+1) (poor _ _ hx hy ne) (used_cov v l) (by omega)) (Nat.le_refl _)
    exact fun _ t => ⟨⟨t.1.1,t.2⟩,t.1.2⟩
  have beginPath := left_side R arm1
  have endPath := right_side R arm2
  have center := outside_arc R' z w g hg qx hq spare
  let Mid := fun t => Q t ∨ (Y t ∧ t≠z ∧ t≠w)
  have first : Sep (Side A V a z) Mid := by
    rintro r' (rfl|⟨rfl,hz⟩) (ht|⟨hv,ne,_⟩)
    · exact R.ax _ ha (qx _ ht)
    · exact R'.av _ ha hv
    · exact R.vx _ hz (qx _ ht)
    · exact ne rfl
  have second : Sep (fun t => Side A V a z t ∨ Mid t) (Side A V b w) := by
    rintro t (H|H)
    · rcases H with rfl|⟨rfl,hz⟩ <;> rintro (eq|⟨eq,hw⟩)
      · exact ab eq
      · exact R.av _ ha hw
      · exact R.av _ (eq.symm ▸ hb) hz
      · exact zw eq
    · rcases H with H|⟨hv,_,ne⟩ <;> rintro (eq|⟨eq,hw⟩)
      · exact R.ax _ (eq.symm ▸ hb) (qx _ H)
      · exact R.vx _ hw (qx _ H)
      · exact R'.av _ (eq.symm ▸ hb) hv
      · exact ne eq
  have midV : ∀t,Used v l t → W t := by rintro _ ⟨i,hi,rfl⟩;exact S.ways.mem i hi
  have third : Sep (fun t => (Side A V a z t ∨ Mid t) ∨ Side A V b w t)
      (fun t => ((A t ∧ t≠a ∧ t≠b) ∨ Used v l t) ∨ P t) := by
    rintro t ((h|h)|h)
    · rcases h with e|⟨e,hv⟩ <;> rintro ((⟨ht,ne,_⟩|hu)|hp)
      · exact ne e
      · exact R.av _ (e.symm ▸ ha) (midV _ hu).1
      · exact R.ax _ (e.symm ▸ ha) (px _ hp)
      · exact R.av _ ht hv
      · exact (midV _ hu).2 (.inl e)
      · exact R.vx _ hv (px _ hp)
    · rcases h with hq'|⟨hv,_⟩ <;> rintro ((⟨ht,_⟩|hu)|hp)
      · exact R.ax _ ht (qx _ hq')
      · exact R.vx _ (midV _ hu).1 (qx _ hq')
      · exact apart _ hp hq'
      · exact R'.av _ ht hv
      · exact hv.2 hu
      · exact R'.vx _ hv (px _ hp)
    · rcases h with e|⟨e,hv⟩ <;> rintro ((⟨ht,_,ne⟩|hu)|hp)
      · exact ne e
      · exact R.av _ (e.symm ▸ hb) (midV _ hu).1
      · exact R.ax _ (e.symm ▸ hb) (px _ hp)
      · exact R.av _ ht hv
      · exact (midV _ hu).2 (.inr e)
      · exact R.vx _ hv (px _ hp)
  have one := beginPath.join center first (G.rsymm _ _ arm1.2.1)
  have two := one.join endPath second arm2.2.1
  have full := two.join arc third bs
  have result : Has n (e+(D-2+l+p)) G.red := full.close (by unfold e at *;omega) ta
  rwa [num.2.2.2.2.2] at result
end WildCycles.Split
