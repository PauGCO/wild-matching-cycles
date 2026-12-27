import PairSpacing
import CriticalChoices
import NextPair
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace WildCycles.Degree
open Split
variable {n m k i j x y z u v s t a b d r p q w : Nat} {G : Game n} {P Q X A V : Nat → Prop}
variable {D : Nat} {c : Tour n m G.blue}

/-- Use exactly two indirect arms and five, three or one vertices
of the exterior path. The rest of the cycle passes through the clique.
The attachment checks below follow Split.assemble. -/
theorem alternating_assembly (R : Regions G A V X D) (big : 7≤D) (hq : 1≤q) (lim : q≤3)
    (px : ∀u,P u → X u) (qx : ∀u,Q u → X u) (apart : Sep P Q)
    (pc : Picks (6-2*q) P) (g : Nat → Nat) (hg : Row Q q g)
    (rich : ∀x y,P x → P y → Common G A 7 x y)
    (poor : ∀x y,Q x → Q y → x≠y → Common G V (q+1) x y)
    (ab : a≠b) (zw : z≠w) (arm1 : Arm G A V (g 0) a z 2)
    (arm2 : Arm G A V (g (q-1)) b w 2) : Has n (D+7) G.red := by
  have ha := arm1.1
  have hb := arm2.1
  obtain ⟨u,v,arc,bu,va⟩ := clique_arc (L:=D-2) (r:=5) R ha hb px pc (by omega)
     (by omega) (by omega) rich
  have beginPath := left_side R arm1
  have endPath := right_side R arm2
  have center := outside_arc R z w g hg qx hq poor
  let Mid := fun t => Q t ∨ (V t ∧ t≠z ∧ t≠w)
  have first : Sep (Side A V a z) Mid := by
    rintro t (rfl|⟨rfl,hz⟩) (ht|⟨hv,ne,_⟩)
    · exact R.ax _ ha (qx _ ht)
    · exact R.av _ ha hv
    · exact R.vx _ hz (qx _ ht)
    · exact ne rfl
  have second : Sep (fun t => Side A V a z t ∨ Mid t) (Side A V b w) := by
    rintro t (H|H)
    · rcases H with rfl|⟨rfl,hz⟩ <;> rintro (eq|⟨eq,hw⟩)
      · exact ab eq
      · exact R.av _ ha hw
      · exact R.av _ (eq.symm ▸ hb) hz
      · exact zw eq
    · rcases H with h|⟨hv,_,ne⟩ <;> rintro (eq|⟨eq,hw⟩)
      · exact R.ax _ (eq.symm ▸ hb) (qx _ h)
      · exact R.vx _ hw (qx _ h)
      · exact R.av _ (eq.symm ▸ hb) hv
      · exact ne eq
  have third : Sep (fun t => (Side A V a z t ∨ Mid t) ∨ Side A V b w t)
      (fun t => (A t ∧ t≠a ∧ t≠b) ∨ P t) := by
    rintro t ((h|h)|h)
    · rcases h with e|⟨_,hv⟩ <;> rintro (⟨ht,ne,_⟩|hp)
      · exact ne e
      · exact R.ax _ (e.symm ▸ ha) (px _ hp)
      · exact R.av _ ht hv
      · exact R.vx _ hv (px _ hp)
    · rcases h with hq'|⟨hv,_⟩ <;> rintro (⟨ht,_⟩|hp)
      · exact R.ax _ ht (qx _ hq')
      · exact apart _ hp hq'
      · exact R.av _ ht hv
      · exact R.vx _ hv (px _ hp)
    · rcases h with e|⟨_,hv⟩ <;> rintro (⟨ht,_,ne⟩|hp)
      · exact ne e
      · exact R.ax _ (e.symm ▸ hb) (px _ hp)
      · exact R.av _ ht hv
      · exact R.vx _ hv (px _ hp)
  have one := beginPath.join center first (G.rsymm _ _ arm1.2.1)
  have two := one.join endPath second arm2.2.1
  have full := two.join arc third bu
  have len : 2+(q+(q-1))+2+(D-2+(6-2*q))=D+7 := by omega
  rw [← len]
  exact full.close (by omega) va

theorem cover_rest (c : Tour n m G.blue) (size : Picks D A)
    (incl : ∀a,A a → InTour c a) (eq : m=2*D) :
    Covered D (Rest c A) := by
  refine (pick_or_cover D _).resolve_left ?_
  intro over
  have pool : Covered m (InTour c) := ⟨c.v,fun _ h => h⟩
  have join : Picks (D+(D+1)) (InTour c) :=
    picks_join size over (fun _ x y => y.2 x) incl (fun _ h => h.1)
  obtain ⟨v,h,t⟩ := has_extra join pool (by omega)
  exact t h

theorem all_if_full (stock : Picks D P) (sub : ∀u,P u → V u)
    (bound : Covered D V) (hv : V v) : P v := by
  apply Classical.byContradiction
  intro no
  have pos : 1≤D := by
    obtain ⟨_,cover⟩ := bound
    obtain ⟨i,hi,_⟩ := cover _ hv
    omega
  obtain ⟨u,hu,off⟩ := has_extra stock (bound.erase hv) (by omega)
  exact off ⟨sub _ hu,fun e => no (e ▸ hu)⟩

theorem exceptional_full (hx : c.Out x) (no : ¬ Has n (m+1) G.blue) (many : Picks D (Mask G c x))
    (cap : Covered D (Rest c (After G c x))) (hy : ExceptionalBase G c x y) :
    Picks D (Rest c (After G c x)) ∧ ∀v,Rest c (After G c x) v → G.red y v := by
  have cnt : Picks D (Contact G c x y) := by
    obtain ⟨f,mem,inj⟩ := many
    refine ⟨fun i => Hpos (J:=G) c (f i),fun i hi => common_H hx no hy (mem i hi),?_⟩
    intro i j hi hj e
    have l := (mem i hi).1
    have u := (mem j hj).1
    exact inj _ _ hi hj (step_inj l u (step_inj (step_lt l) (step_lt u)
       (c.simple _ _ (step_lt (step_lt l)) (step_lt (step_lt u)) e)))
  exact ⟨picks_mono cnt (Nat.le_refl _) (fun _ h => h.1),
     fun _ h => (all_if_full cnt (fun _ t => t.1) cap h).2⟩

/-- If every anchor has its mate in V, then every member of V is
the mate of an anchor. An outside pair has a member red to two mates. -/
theorem alternating_zero (no : ¬ Has n (m+1) G.blue) (big : 7≤D) (eq : m=2*D)
    (sz : n=m+5) (R : Regions G A (Rest c A) c.Out D)
    (incl : ∀a,A a → InTour c a) (mv : ∀a,A a → Rest c A (mate a)) :
    ∃y,c.Out y ∧ Picks 2 (fun a => A a ∧ G.red y (mate a)) := by
  have cap := cover_rest c R.size incl eq
  have mates : Picks D (fun v => A (mate v)) := by
    obtain ⟨f,hf,inj⟩ := R.size
    exact ⟨fun i => mate (f i),fun i hi => by simpa only [mate_back] using hf i hi,
      fun i j hi hj e => inj i j hi hj (mate_inj e)⟩
  have sub : ∀v,A (mate v) → Rest c A v := by
    intro v h
    simpa only [mate_back] using mv _ h
  obtain ⟨x,hx,off⟩ := has_extra (c.outsiders (k:=5) (by decide) (by omega))
     (one_cover (n-1)) (by decide)
  have hy : c.Out (mate x) := by
    have := hx.1
    refine ⟨by unfold mate;split <;> omega,?_⟩
    intro i hi e
    have h : InTour c (mate x) := ⟨i,hi,e.symm⟩
    by_cases hA : A (mate x)
    · exact hx.ne (sub _ hA).1 rfl
    have b : A (mate (mate x)) := all_if_full (P:=fun v => A (mate v)) (v:=mate x) mates sub cap ⟨h,hA⟩
    rw [mate_back] at b
    exact R.ax x b hx
  rcases pick_or_cover 1 (fun a => A a ∧ G.red x (mate a)) with h|f
  · exact ⟨x,hx,h⟩
  rcases pick_or_cover 1 (fun a => A a ∧ G.red (mate x) (mate a)) with h|g
  · exact ⟨mate x,hy,h⟩
  have common := (common_cap no hx hy (has_mate x)).map (fun i => mate (c.v i))
  obtain ⟨a,ha,miss⟩ := has_extra R.size ((f.add g).add common) (by omega)
  have av := mv a ha
  have bx : G.blue x (mate a) := Classical.byContradiction (fun h => miss
    (.inl (.inl ⟨ha,G.otherwise hx.1 av.1.bd (hx.ne av.1) h⟩)))
  have by' : G.blue (mate x) (mate a) := Classical.byContradiction (fun h => miss
    (.inl (.inr ⟨ha,G.otherwise hy.1 av.1.bd (hy.ne av.1) h⟩)))
  obtain ⟨i,hi,e⟩ := av.1
  exact False.elim (miss (.inr ⟨i,⟨⟨hi,e.symm ▸ bx⟩,⟨hi,e.symm ▸ by'⟩⟩,by rw [e,mate_back]⟩))


theorem finish_alternating (R : Regions G A V X D) (big : 7≤D) (hq : 1≤q) (lim : q≤3)
    (px : ∀u,P u → X u) (qx : ∀u,Q u → X u) (apart : Sep P Q)
    (pc : Picks (6-2*q) P) (qc : Picks q Q)
    (rich : ∀x,P x → ∀a,A a → G.red x a)
    (poor : ∀x y,Q x → Q y → x≠y → Common G V (q+1) x y)
    (both : Picks 2 (fun a => A a ∧ V (mate a) ∧ ∀y,Q y → G.red y (mate a))) :
    Has n (D+7) G.red := by
  obtain ⟨f,mem,inj⟩ := qc
  obtain ⟨h,hh,ih⟩ := both
  have left := hh 0 (by decide)
  have right := hh 1 (by decide)
  have ne : h 0 ≠ h 1 := fun e => by have := ih 0 1 (by decide) (by decide) e;omega
  apply alternating_assembly R big hq lim px qx apart pc f ⟨mem,inj⟩ _ poor ne
    (show mate (h 0)≠mate (h 1) from fun e => ne (mate_inj e))
  · exact ⟨left.1,left.2.2 _ (mem _ (by omega)),.inr ⟨rfl,left.2.1,
      (G.pair (R.ba _ left.1) (R.bv _ left.2.1) (has_mate _)).1⟩⟩
  · exact ⟨right.1,right.2.2 _ (mem _ (by omega)),.inr ⟨rfl,right.2.1,
      (G.pair (R.ba _ right.1) (R.bv _ right.2.1) (has_mate _)).1⟩⟩
  · intro l r hl hr
    exact picks_mono R.size big (fun a ha => ⟨ha,rich l hl a ha,rich r hr a ha⟩)

/-- Five outsiders and an alternating mask always force the red cycle. -/
theorem saturated_five (U : Tour n m G.blue) (H : PairedRing (G:=G) U)
    (no : ¬ Has n (m+1) G.blue) (hx : U.Out x) (many : Picks D (Mask G U x))
    (big : 7≤D) (eq : m=2*D) (sz : n=m+5) : Has n (D+7) G.red := by
  let A := After G U x
  let V := Rest U A
  let Q := ExceptionalBase G U x
  let P := fun u => U.Out u ∧ ¬ Q u
  have stop : Stuck G U := fun ⟨T,_⟩ => no ⟨T⟩
  obtain ⟨R,only⟩ := regions_of U stop hx many
  have inc : ∀a,A a → InTour U a := fun _ h => in_after h
  have cap := cover_rest U R.size inc eq
  have out := U.outsiders (k:=5) (by decide) (by omega)
  have spare : ∀a,A a → V (mate a) ∨ Q (mate a) := by
    intro a ha
    have bd : mate a<n := by
      obtain ⟨i,hi,e⟩ := inc a ha
      rw [←e];exact H _ hi
    have edge := (G.pair (R.ba _ ha) bd (has_mate a)).2
    by_cases h : InTour U (mate a)
    · exact .inl ⟨h,fun v => only _ _ ha v (has_mate a).2 edge⟩
    right
    refine ⟨⟨bd,fun i hi e => h ⟨i,hi,e.symm⟩⟩,?_⟩
    obtain ⟨i,hi,rfl⟩ := ha
    exact ⟨i,hi,G.bsymm _ _ edge⟩
  have rich : ∀u,P u → ∀a,A a → G.red u a := by
    rintro u hu a ⟨i,hi,rfl⟩
    have v := inc _ ⟨i,hi,rfl⟩
    exact G.otherwise hu.1.1 v.bd (hu.1.ne v) (fun b => hu.2 ⟨hu.1,i,hi,b⟩)
  by_cases some : ∃y,Q y
  · have full : ∀y,Q y → Picks D V ∧ ∀v,V v → G.red y v :=
      fun _ hy => exceptional_full hx no many cap hy
    have arms : Picks 2 (fun a => A a ∧ V (mate a) ∧ ∀y,Q y → G.red y (mate a)) := by
      have ex := (U.outside_cover (k:=5) (by omega)).map mate
      apply picks_mono (drop_set (p:=2) R.size ex (by omega)) (Nat.le_refl _)
      intro a h
      have v := (spare a h.1).resolve_right (fun k => h.2 ⟨mate a,k.1,mate_back _⟩)
      exact ⟨h.1,v,fun y hy => (full y hy).2 _ v⟩
    have work : ∀q,1≤q → q≤3 → Picks q Q → Picks (6-2*q) P → Has n (D+7) G.red := by
      intro q l r qc pc
      apply finish_alternating R big l r (fun _ h => h.1) (fun _ h => h.1)
        (fun _ h t => h.2 t) pc qc rich _ arms
      intro y z hy hz _
      exact picks_mono (full y hy).1 (by omega)
        (fun v h => ⟨h,(full y hy).2 v h,(full z hz).2 v h⟩)
    rcases pick_or_cover 2 Q with h|f
    · exact work 3 (by decide) (by decide) h (by
        exact ⟨id,by intro i hi;omega,by intro i j hi;omega⟩)
    rcases pick_or_cover 1 Q with h|g
    · exact work 2 (by decide) (by decide) h (drop_set out f (by decide))
    obtain ⟨y,hy⟩ := some
    exact work 1 (by decide) (by decide) ⟨fun _ => y,fun _ _ => hy,by intro i j hi hj;omega⟩
      (drop_set out g (by decide))
  have vm : ∀a,A a → V (mate a) :=
    fun a ha => (spare a ha).resolve_right (fun t => some ⟨_,t⟩)
  obtain ⟨y,hy,two⟩ := alternating_zero no big eq sz R inc vm
  let P' := fun u => U.Out u ∧ u≠y
  let Q' := fun u => u=y
  have pc : Picks 4 P' := drop_set out (one_cover y) (by decide)
  have qc : Picks 1 Q' := ⟨fun _ => y,fun _ _ => rfl,by intro i j hi hj;omega⟩
  apply finish_alternating R big (by decide : 1≤1) (by decide)
    (fun _ h => h.1) (fun u h => (show u=y from h).symm ▸ hy)
    (fun _ h t => h.2 t) pc qc
  · exact fun u h => rich u ⟨h.1,fun v => some ⟨_,v⟩⟩
  · intro u v h t ne
    exact False.elim (ne (Eq.trans (show u=y from h) (Eq.symm t)))
  · apply picks_mono two (Nat.le_refl _)
    intro a h
    exact ⟨h.1,vm a h.1,fun u t => (show u=y from t).symm ▸ h.2⟩

theorem top_14_15 : RingTest 14 15 7 := by
  intro G U H no att _
  obtain ⟨x,hx,p⟩ := att
  exact saturated_five U H no hx p (by decide) (by decide) (by decide)

theorem reduce_14_15 (a : Tests10to12) (b : Tests13) (c : Tests14 14)
    (test : ∀D,3≤D → D≤6 → RingTest 14 15 D) : Exact 14 15 19 := by
  apply fourteen_fifteen a b c
  intro D l r
  by_cases h : D=7
  · subst D;exact top_14_15
  · exact test D l (by omega)

#check saturated_five
#check top_14_15
#check reduce_14_15
#print axioms Degree.saturated_five
#print axioms Degree.top_14_15
#print axioms Degree.reduce_14_15
end WildCycles.Degree
