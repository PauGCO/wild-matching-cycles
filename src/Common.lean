import High

/- A single two-outsider argument for the rows s = 4 and s = 5.
   In particular no exceptional search is needed for 4 vs 6 or for
   5 vs 6, 7, 8, 9. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace WildCycles
open Split
variable {n m k a b c d e i j x y z u v : Nat} {G : Game n}
variable {P : Nat → Prop} {C : Tour n m G.blue}

private theorem fiveOK (ha : a<n) (hb : b<n) (hc : c<n) (hd : d<n) (he : e<n)
    (ab : a≠b) (ac : a≠c) (ad : a≠d) (ae : a≠e)
    (bc : b≠c) (bd : b≠d) (be : b≠e) (cd : c≠d) (ce : c≠e) (de : d≠e) :
    legal n 5 (v5 a b c d e) = true := by
  simp [legal,List.range_succ,v5,ha,hb,hc,hd,he,ab,ac,ad,ae,bc,bd,be,cd,ce,de,
    Ne.symm ab,Ne.symm ac,Ne.symm ad,Ne.symm ae,Ne.symm bc,Ne.symm bd,Ne.symm be,
    Ne.symm cd,Ne.symm ce,Ne.symm de]

namespace Fan
variable (F : Fan G C x y P 5)
include F

/-- If y sees one successor in red, each of the other two successors
and both their mates would have to be blue neighbors of y. -/
private theorem costly (ha : P a) (hb : P b) (hc : P c)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) (ya : G.red y a) :
    Spoke G C y b ∧ Spoke G C y (mate b) := by
  have ra := F.inC _ ha
  have rb := F.inC _ hb
  have rc := F.inC _ hc
  have miss : ¬ G.red y b := by
    intro yb
    apply F.no
    exact cyc5 y a x c b (fiveOK F.hy.1 ra.bd F.hx.1 rc.bd rb.bd
      (F.hy.ne ra) F.diff.symm (F.hy.ne rc) (F.hy.ne rb) (F.hx.ne ra).symm
      ac ab (F.hx.ne rc) (F.hx.ne rb) bc.symm)
      ya (G.rsymm _ _ (F.root ha)) (F.root hc) (F.chord hc hb bc.symm) (G.rsymm _ _ yb)
  obtain ⟨sb,mb⟩ := F.lost hb miss
  refine ⟨sb,mb,(G.cover _ _ F.hy.1 mb.bd (F.hy.ne mb)).resolve_left ?_⟩
  intro r
  apply F.no
  exact cyc5 y a x b (mate b) (fiveOK F.hy.1 ra.bd F.hx.1 rb.bd mb.bd
    (F.hy.ne ra) F.diff.symm (F.hy.ne rb) (F.hy.ne mb) (F.hx.ne ra).symm
    ab (F.away hb ha).symm (F.hx.ne rb) (F.hx.ne mb) (has_mate b).2)
    ya (G.rsymm _ _ (F.root ha)) (F.root hb) (F.wild hb).2.1 (G.rsymm _ _ r)

private theorem all_blue (cap : Covered 3 (Spoke G C y)) (ha : P a) (hb : P b) (hc : P c)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) : ¬G.red y a := by
  intro ya
  obtain ⟨sb,mb⟩ := F.costly ha hb hc ab ac bc ya
  obtain ⟨sc,mc⟩ := F.costly ha hc hb ac ab bc.symm ya
  have alt := cap.exhaust3 sb sc mb bc (F.away hb hc).symm (has_mate b).2 mc
  exact bc (mate_inj ((alt.resolve_left (F.away hc hb)).resolve_left (F.away hc hc)).symm)

/-- In the remaining case, y must use its entire budget on the three
successors themselves. Two of their mates then close a red five-cycle. -/
private theorem impossible (cap : Covered 3 (Spoke G C y)) (many : Picks 3 P) : False := by
  obtain ⟨a,ha⟩ := first_at many (by decide)
  obtain ⟨b,c,⟨hb,ba⟩,⟨hc,ca⟩,bc⟩ :=
    two_points (drop_set (p:=2) many (one_cover a) (by decide)) (by decide)
  obtain ⟨sa,ma⟩ := F.lost ha (F.all_blue cap ha hb hc (Ne.symm ba) (Ne.symm ca) bc)
  obtain ⟨sb,mb⟩ := F.lost hb (F.all_blue cap hb ha hc ba bc (Ne.symm ca))
  obtain ⟨sc,_⟩ := F.lost hc (F.all_blue cap hc ha hb ca bc.symm (Ne.symm ba))
  have link : ∀u,P u → InTour C (mate u) → G.red y (mate u) := by
    intro u hu mu
    apply G.otherwise F.hy.1 mu.bd (F.hy.ne mu)
    intro blue
    have alt := cap.exhaust3 sa sb sc (Ne.symm ba) bc (Ne.symm ca) (d:=mate u) ⟨mu,blue⟩
    exact F.away hu hc ((alt.resolve_left (F.away hu ha)).resolve_left (F.away hu hb))
  have ra := F.inC _ ha
  have rb := F.inC _ hb
  apply F.no
  exact cyc5 y (mate a) a b (mate b) (fiveOK F.hy.1 ma.bd ra.bd rb.bd mb.bd
    (F.hy.ne ma) (F.hy.ne ra) (F.hy.ne rb) (F.hy.ne mb) (F.away ha ha)
    (F.away ha hb) (fun h => ba (mate_inj h.symm)) (Ne.symm ba) (F.away hb ha).symm (has_mate b).2)
    (link _ ha ma) (G.rsymm _ _ (F.wild ha).2.1) (F.chord ha hb (Ne.symm ba))
    (F.wild hb).2.1 (G.rsymm _ _ (link _ hb mb))

end Fan

namespace Short

private theorem two_limit (size : n=m+2) (H : PairedRing (G:=G) C)
    (stop : Stuck G C) (nr : ¬ Has n 5 G.red) (hx : C.Out x) :
    Covered 2 (Mask G C x) := by
  rcases pick_or_cover 2 (Mask G C x) with many|few
  · obtain ⟨y,A,F,sel⟩ := make_fan size H stop nr hx many
    exact False.elim (F.impossible (spokes_cov C (mask_bound (by decide) nr C stop F.hy)) sel)
  exact few

/-- A wild spoke is also red. At length five this extra red neighbor
is essential, while at greater lengths the raw degree bounds suffice. -/
private theorem common_two (len : 5≤m) (hx : C.Out x) (hy : C.Out y)
    (special : m=5 → InTour C (mate x))
    (l : Covered 2 (Mask G C x)) (r : Covered 2 (Mask G C y)) :
    Common G (InTour C) 2 x y := by
  let L := fun a => InTour C a ∧ ¬G.red x a
  have cap : Covered (m-4) L := by
    have sub : ∀u,L u → Spoke G C x u := fun u h =>
      ⟨h.1,(G.cover _ _ hx.1 h.1.bd (hx.ne h.1)).resolve_left h.2⟩
    by_cases small : m=5
    · have h := special small
      have p := G.pair hx.1 h.bd (has_mate x)
      have wild : Spoke G C x (mate x) := ⟨h,p.2⟩
      exact (restrict_cov ((spokes_cov C l).erase wild)
        (Q:=L) (fun u t => ⟨sub u t,fun e => t.2 (e.symm ▸ p.1)⟩)).weaken (by omega)
    exact (restrict_cov (spokes_cov C l) sub).weaken (by omega)
  have size : Picks m (InTour C) := ⟨C.v,fun i h => ⟨i,h,rfl⟩,C.simple⟩
  apply picks_mono (drop_set (p:=2) size (cap.add (spokes_cov C r)) (by omega)) (by decide)
  rintro a ⟨h,e⟩
  exact ⟨h,Classical.byContradiction (fun q => e (.inl ⟨h,q⟩)),
      G.otherwise hy.1 h.bd (hy.ne h) (fun q => e (.inr ⟨h,q⟩))⟩

private theorem close_four (hx : C.Out x) (hy : C.Out y) (xy : x≠y)
    (common : Common G (InTour C) 2 x y) : Has n 4 G.red := by
  obtain ⟨a,b,⟨ha,xa,ya⟩,⟨hb,xb,yb⟩,ab⟩ := two_points common (by decide)
  exact cyc4 x a y b (by
    simp [legal,List.range_succ,v4,hx.1,hy.1,ha.bd,hb.bd,ab,ab.symm,xy,xy.symm,
      hx.ne ha,hx.ne hb,hy.ne ha,hy.ne hb,(hx.ne ha).symm,(hx.ne hb).symm,
      (hy.ne ha).symm,(hy.ne hb).symm]) xa (G.rsymm _ _ ya) yb (G.rsymm _ _ xb)

/-- Unless we can close a five-cycle, every common neighbor must be
one of the two ends of *every* usable red edge a--b. -/
private theorem forced (nr : ¬ Has n 5 G.red) (hx : C.Out x) (hy : C.Out y) (xy : x≠y)
    (ha : InTour C a) (hb : InTour C b) (ab : a≠b)
    (xa : G.red x a) (edge : G.red a b) (yb : G.red y b)
    (hu : InTour C u) (xu : G.red x u) (yu : G.red y u) : u=a ∨ u=b := by
  by_cases ua : u=a
  · exact .inl ua
  right
  apply Classical.byContradiction
  intro ub
  apply nr
  exact cyc5 x a b y u (fiveOK hx.1 ha.bd hb.bd hy.1 hu.bd
    (hx.ne ha) (hx.ne hb) xy (hx.ne hu) ab (hy.ne ha).symm (Ne.symm ua) (hy.ne hb).symm
    (Ne.symm ub) (hy.ne hu)) xa edge (G.rsymm _ _ yb) yu (G.rsymm _ _ xu)

/-- If x has two contacts then every successor of a contact of x is
a contact of y. Indeed the successor chord is red only. Using it to
link x to y would force it to be the very same edge as a wild link. -/
private theorem follow (nr : ¬ Has n 5 G.red) (stop : Stuck G C)
    (hx : C.Out x) (hy : C.Out y) (xy : x≠y)
    (common : Common G (InTour C) 2 x y)
    (pair : ∃a b, InTour C a ∧ InTour C b ∧ a≠b ∧ G.red x a ∧
      G.red a b ∧ G.blue a b ∧ G.red y b)
    (many : Picks 2 (Mask G C x)) (h : Mask G C x i) :
    Mask G C y (step m i) := by
  obtain ⟨j,hj,ji⟩ := has_extra many (one_cover i) (by decide)
  obtain ⟨a,b,ha,hb,ab,xa,edge,blue,yb⟩ := pair
  have si : InTour C (C.v (step m i)) := ⟨_,step_lt h.1,rfl⟩
  have sj : InTour C (C.v (step m j)) := ⟨_,step_lt hj.1,rfl⟩
  have ne : C.v (step m j)≠C.v (step m i) :=
    fun e => ji (step_inj hj.1 h.1 (C.simple _ _ (step_lt hj.1) (step_lt h.1) e))
  have pure := no_bridge C stop hx hj h ji
  have red := G.otherwise sj.bd si.bd ne pure
  have xj := G.otherwise hx.1 sj.bd (hx.ne sj) (no_next C stop hx hj)
  refine ⟨step_lt h.1,(G.cover _ _ hy.1 si.bd (hy.ne si)).resolve_left ?_⟩
  intro yi
  obtain ⟨u,v,⟨hu,xu,yu⟩,⟨hv,xv,yv⟩,uv⟩ := two_points common (by decide)
  have bu : G.blue u v := by
    have U := forced nr hx hy xy ha hb ab xa edge yb hu xu yu
    have V := forced nr hx hy xy ha hb ab xa edge yb hv xv yv
    rcases U with rfl|rfl <;> rcases V with rfl|rfl
    all_goals first | exact False.elim (uv rfl) | exact blue | exact G.bsymm _ _ blue
  have U := forced nr hx hy xy sj si ne xj red yi hu xu yu
  have V := forced nr hx hy xy sj si ne xj red yi hv xv yv
  rcases U with rfl|rfl <;> rcases V with rfl|rfl
  all_goals first | exact False.elim (uv rfl) | exact False.elim (pure bu) | exact False.elim (pure (G.bsymm _ _ bu))

private theorem few (size : n=m+2) (len : 5≤m) (H : PairedRing (G:=G) C)
    (nr : ¬ Has n 5 G.red) (stop : Stuck G C)
    (hx : C.Out x) (hy : C.Out y) (xy : x≠y)
    (common : Common G (InTour C) 2 x y)
    (l : Covered 2 (Mask G C x)) (r : Covered 2 (Mask G C y)) :
    Covered 1 (Mask G C x) := by
  rcases pick_or_cover 1 (Mask G C x) with many|few
  case inr => exact few
  obtain ⟨a,ha,hb,xa,byy,_⟩ := choose_pair C H (k:=2) (i:=0)
    (by omega) (by decide) hx hy xy l r (by omega) id
  have w := G.pair ha.bd hb.bd (has_mate a)
  have left := fun i h => follow nr stop hx hy xy common
    ⟨a,mate a,ha,hb,(has_mate a).2,xa,w.1,w.2,G.rsymm _ _ byy⟩ many (i:=i) h
  have other : Picks 2 (Mask G C y) := by
    obtain ⟨f,hf,inj⟩ := many
    exact ⟨fun i => step m (f i),fun i hi => left _ (hf i hi),
      fun i j hi hj e => inj i j hi hj (step_inj (hf i hi).1 (hf j hj).1 e)⟩
  have sym : Common G (InTour C) 2 y x :=
    picks_mono common (by decide) (fun _ q => ⟨q.1,q.2.2,q.2.1⟩)
  have right := fun i h => follow nr stop hy hx xy.symm sym
    ⟨mate a,a,hb,ha,(has_mate a).2.symm,G.rsymm _ _ byy,G.rsymm _ _ w.1,G.bsymm _ _ w.2,xa⟩
    other (i:=i) h
  -- With two contacts on each side, their union would be successor-closed.
  let U := fun i => Mask G C x i ∨ Mask G C y i
  obtain ⟨j,hj⟩ := first_at many (by decide)
  have jm := hj.1
  have all : ∀u,u<m → U (rotateAt m j u) := by
    intro u hu
    induction u with
    | zero => rw [show rotateAt m j 0=j by simp [rotateAt,jm]]; exact .inl hj
    | succ u ih =>
      rw [← show step m u = u+1 from if_pos hu,rot_step jm (by omega)]
      exact (ih (by omega)).elim (fun h => .inr (left _ h)) (fun h => .inl (right _ h))
  obtain ⟨k,hk,out⟩ := (l.add r).miss (n:=m) (by omega)
  let t := if j≤k then k-j else m+k-j
  have hit := all t (by unfold t;split <;> omega)
  rw [show rotateAt m j t=k by unfold rotateAt t;split <;> split <;> omega] at hit
  exact False.elim (out hit)

/-- The extension is uniform starting at t = 6 for either row. -/
theorem extend {s t : Nat} (small : s=4 ∨ s=5) (lt : 6≤t) : Extension s t := by
  intro J h no
  obtain ⟨C⟩ := h
  have count : target s t=t-1+2 := by unfold target thirds;split <;> omega
  have le : evenPart (target s t) ≤ target s t := Nat.sub_le _ _
  let T : Tour (target s t) (t-1) J.blue :=
    ⟨C.v,C.long,fun i hi => Nat.lt_of_lt_of_le (C.bound i hi) le,C.simple,C.link⟩
  have H : PairedRing (G:=J) T := by
    intro i hi
    obtain ⟨v,hv,pair⟩ := prefix_matched _ (C.bound i hi)
    change mate (C.v i) < _
    rw [mate_unique (has_mate _) pair]
    omega
  have stop : Stuck J T := by
    rintro ⟨d,_⟩
    have old : Has (target s t) (t-1+1) J.blue := ⟨d⟩
    rw [show t-1+1=t by omega] at old
    exact no old
  obtain ⟨x,out⟩ := first_at (C.outsiders (k:=1) (by decide)
    (by unfold evenPart;omega)) (by decide)
  have hx : T.Out x := ⟨by have := out.1;omega,out.2⟩
  obtain ⟨y,hy,yx⟩ := has_extra (T.outsiders (k:=2) (by decide) (by omega))
    (one_cover x) (by decide)
  have special : t-1=5 → InTour T (mate x) := by
    intro h5
    obtain ⟨u,hu,w⟩ := prefix_matched _ out.1
    rw [mate_unique (has_mate _) w]
    apply Classical.byContradiction
    intro away
    have hout : C.Out u := ⟨hu,fun i hi e => away ⟨i,hi,e.symm⟩⟩
    obtain ⟨_,f⟩ := (C.outside_cover (k:=1) (by unfold evenPart;omega)).erase out
    obtain ⟨i,hi,_⟩ := f u ⟨hout,w.2.symm⟩
    omega
  apply Classical.byContradiction
  intro nr
  have cap : ∀u,T.Out u → Covered 2 (Mask J T u) := by
    intro u hu
    rcases small with rfl|rfl
    · exact mask_bound (by decide) nr T stop hu
    · exact two_limit count H stop nr hu
  have l := cap x hx
  have r := cap y hy
  have both := common_two (by omega) hx hy special l r
  rcases small with rfl|rfl
  · exact nr (close_four hx hy (Ne.symm yx) both)
  have left := few count (by omega) H nr stop hx hy (Ne.symm yx) both l r
  have sym : Common J (InTour T) 2 y x :=
    picks_mono both (by decide) (fun _ q => ⟨q.1,q.2.2,q.2.1⟩)
  have right := few count (by omega) H nr stop hy hx yx sym r l
  have all : ∀u,T.Out u → Covered 1 (Mask J T u) := by
    intro u outU
    by_cases ux : u=x
    · exact ux.symm ▸ left
    by_cases uy : u=y
    · exact uy.symm ▸ right
    obtain ⟨_,f⟩ := ((T.outside_cover (k:=2) (by omega)).erase hx).erase (x:=y) ⟨hy,yx⟩
    obtain ⟨i,hi,_⟩ := f u ⟨⟨outU,ux⟩,uy⟩
    omega
  exact nr (sparse_ring T H count (by decide) (d:=1) (by decide) all (by omega) (by omega))

theorem row {s t : Nat} (small : s=4 ∨ s=5)
    (base : ∀b,s≤b → b≤5 → Forces (b+1) s b) (ht : s≤t) :
    Exact s t (t+1) := by
  have size : ∀b,target s b=b+1 := by intro b;unfold target thirds;split <;> omega
  rw [←size t]
  apply exact_of_upper (by omega) ht
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases short : t≤5
    · rw [size]; exact base _ ht short
    exact lift_off (by omega) (by omega) (ih (t-1) (by omega) (by omega))
      (extend small (by omega))

end Short
end WildCycles
