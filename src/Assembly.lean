import Arcs

/- A cycle assembly lemma for a red clique and two classes of outsiders. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace WildCycles.Split
variable {n m k s t L p q a b x y z w i j D r : Nat} {G : Game n}
  {P Q W A V X : Nat → Prop} {f g : Nat → Nat}

theorem picks_mono (h : Picks k P) (le : m ≤ k) (pq : ∀ u, P u → Q u) : Picks m Q := by
  obtain ⟨f,mf,inj⟩ := h
  exact ⟨f,fun i hi => pq _ (mf i (by omega)), fun i j hi hj => inj i j (by omega) (by omega)⟩

theorem has_extra (hp : Picks k P) (cov : Covered m Q) (lt : m < k) :
    ∃ x, P x ∧ ¬ Q x := by
  obtain ⟨f,hf,inj⟩ := hp
  obtain ⟨i,hi,e⟩ := cov.escape lt f inj
  exact ⟨f i,hf i hi,e⟩

theorem drop_set (h : Picks k P) (c : Covered m Q) (le : m+p ≤ k) :
    Picks p (fun u => P u ∧ ¬ Q u) := by
  by_cases e : p=0
  · subst p; exact ⟨id,by intro i hi; omega,by intro i j hi; omega⟩
  have alt := pick_or_cover (p-1) (fun u => P u ∧ ¬ Q u)
  rw [show p-1+1=p by omega] at alt
  refine alt.resolve_right ?_
  intro no
  obtain ⟨x,hx,miss⟩ := has_extra h (c.add no) (by omega)
  exact miss (Or.inr ⟨hx,fun a => miss (Or.inl a)⟩)

theorem one_cover (a : Nat) : Covered 1 (fun v => v=a) :=
  ⟨fun _ => a,fun _ e => ⟨0,by decide,e.symm⟩⟩

/-- At position i use one of i+3 candidates, avoiding the two anchors and all prior choices. -/
theorem fill (a b L : Nat) (R : Nat → Nat → Prop)
    (room : ∀ i, i < L → Picks (i+3) (R i)) :
    ∃ v : Nat → Nat, Row (fun u => u ≠ a ∧ u ≠ b) L v ∧ ∀ i, i < L → R i (v i) := by
  let T := fun i v => (v ≠ a ∧ v ≠ b) ∧ R i v
  have h : ∀ i, i < L → ∀ g : Nat → Nat, ∃ v, T i v ∧ ∀ j, j < i → v ≠ g j := by
    intro i hi g
    have old : Covered i (fun v => ∃ j, j < i ∧ g j = v) := ⟨g,fun _ e => e⟩
    obtain ⟨v,hv,miss⟩ := has_extra (room _ hi) (((one_cover a).add (one_cover b)).add old) (by omega)
    exact ⟨v,⟨⟨fun e => miss (.inl (.inl e)),fun e => miss (.inl (.inr e))⟩,hv⟩,
      fun j hj e => miss (.inr ⟨j,hj,e.symm⟩)⟩
  obtain ⟨v,hv,inj⟩ := greedy L T h
  exact ⟨v,⟨fun i hi => (hv i hi).1,inj⟩,fun i hi => (hv i hi).2⟩

def Common (G : Game n) (U : Nat → Prop) (j x y : Nat) : Prop :=
  Picks j (fun v => U v ∧ G.red x v ∧ G.red y v)

/-- The three regions are pairwise disjoint. A is the clique, V the rest of the
ring, X all the outsiders under consideration. -/
structure Regions (G : Game n) (A V X : Nat → Prop) (D : Nat) : Prop where
  size : Picks D A
  ba : ∀ a, A a → a < n
  bv : ∀ v, V v → v < n
  bx : ∀ x, X x → x < n
  av : Sep A V
  ax : Sep A X
  vx : Sep V X
  red : ∀ a b, A a → A b → a ≠ b → G.red a b

def Arm (G : Game n) (A V : Nat → Prop) (x a z l : Nat) : Prop :=
  A a ∧ G.red x z ∧ ((l=1 ∧ z=a) ∨ (l=2 ∧ V z ∧ G.red a z))

def Anchors (G : Game n) (A V : Nat → Prop) (x y : Nat) : Prop :=
  ∃ a b z w l h, a ≠ b ∧ z ≠ w ∧ Arm G A V x a z l ∧ Arm G A V y b w h

variable (R : Regions G A V X D)
include R

/-- Construct the clique part of the cycle, with any unused clique vertices
placed at the end. The endpoints avoid both reserved clique anchors. -/
theorem clique_arc (ha : A a) (hb : A b) (px : ∀ u, P u → X u)
    (cnt : Picks p P) (le : L+2 ≤ D) (lt : p < L) (lim : p < r)
    (common : ∀ x y, P x → P y → Common G A (r+2) x y) :
    ∃ i j, Arc G (fun u => (A u ∧ u≠a ∧ u≠b) ∨ P u) (L+p) i j ∧ G.red b i ∧ G.red j a := by
  obtain ⟨y,hy,iy⟩ := cnt
  let T := fun i v => A v ∧ (i < p → G.red v (y i)) ∧ (0 < i → i ≤ p → G.red (y (i-1)) v)
  have room : ∀ i, i < L → Picks (i+3) (T i) := by
    intro i hi
    by_cases h : i ≤ p ∧ 0 < p
    · have l := hy (i-1) (by omega)
      have u := hy (min i (p-1)) (by omega)
      apply picks_mono (common _ _ l u) (by omega)
      rintro v ⟨hv,vl,vu⟩
      refine ⟨hv,?_,fun _ _ => vl⟩
      intro hp
      rw [show min i (p-1) = i by omega] at vu
      exact G.rsymm _ _ vu
    · apply picks_mono R.size (by omega)
      exact fun _ hA => ⟨hA,by intro; omega,by intro; intro; omega⟩
  obtain ⟨v,fresh,u⟩ := fill a b L T room
  have rv : Row (fun u => A u ∧ u≠a ∧ u≠b) L v :=
    ⟨fun i hi => ⟨(u i hi).1,fresh.mem i hi⟩,fresh.inj⟩
  refine ⟨v 0,v (L-1),weave v y lt rv ⟨hy,iy⟩ (fun _ m => R.ba _ m.1)
    (fun _ m => R.bx _ (px _ m)) (fun _ m e => R.ax _ m.1 (px _ e)) ?_ ?_,?_,?_⟩
  · intro i hi
    refine ⟨(u i (by omega)).2.1 hi,?_⟩
    exact (u (i+1) (by omega)).2.2 (by omega) hi
  · intro i _ hi
    exact R.red _ _ (u _ (by omega)).1 (u _ hi).1 (fun e => by
      have := rv.inj i (i+1) (by omega) hi e; omega)
  · exact R.red _ _ hb (u 0 (by omega)).1 (Ne.symm (fresh.mem _ (by omega)).2)
  · exact R.red _ _ (u _ (by omega)).1 ha (fresh.mem _ (by omega)).1

theorem outside_arc (z w : Nat) (g : Nat → Nat) (hg : Row Q q g)
    (qx : ∀ u, Q u → X u) (hq : 1 ≤ q)
    (common : ∀ x y, Q x → Q y → x ≠ y → Common G V (q+1) x y) :
    Arc G (fun u => Q u ∨ (V u ∧ u≠z ∧ u≠w)) (q+(q-1)) (g 0) (g (q-1)) := by
  let T := fun i v => V v ∧ G.red (g i) v ∧ G.red (g (i+1)) v
  have room : ∀ i, i < q-1 → Picks (i+3) (T i) := by
    intro i hi
    have ne : g i ≠ g (i+1) := by
      intro e
      have := hg.inj i (i+1) (by omega) (by omega) e
      omega
    exact picks_mono (common _ _ (hg.mem i (by omega)) (hg.mem _ (by omega)) ne)
      (by omega) (fun _ h => h)
  obtain ⟨v,fresh,uv⟩ := fill z w (q-1) T room
  have rv : Row (fun u => V u ∧ u≠z ∧ u≠w) (q-1) v :=
    ⟨fun i hi => ⟨(uv i hi).1,fresh.mem i hi⟩,fresh.inj⟩
  exact weave g v (by omega) hg rv (fun _ h => R.bx _ (qx _ h)) (fun _ h => R.bv _ h.1)
    (fun _ e h => R.vx _ h.1 (qx _ e)) (fun i hi => ⟨(uv i hi).2.1,G.rsymm _ _ (uv i hi).2.2⟩)
    (by intro i hi hj; omega)

def Side (_A V : Nat → Prop) (a z u : Nat) : Prop := u=a ∨ (u=z ∧ V u)

theorem left_side (arm : Arm G A V x a z i) : Arc G (Side A V a z) i a z := by
  obtain ⟨ha,_,⟨rfl,rfl⟩|⟨rfl,hz,e⟩⟩ := arm
  · exact Arc.one (R.ba _ ha) (.inl rfl)
  · exact Arc.two (R.ba _ ha) (R.bv _ hz) (R.av.ne ha hz) (.inl rfl) (.inr ⟨rfl,hz⟩) e

theorem right_side (arm : Arm G A V y b w j) : Arc G (Side A V b w) j w b := by
  obtain ⟨hb,_,⟨rfl,rfl⟩|⟨rfl,hw,e⟩⟩ := arm
  · exact Arc.one (R.ba _ hb) (.inl rfl)
  · exact Arc.two (R.bv _ hw) (R.ba _ hb) (R.av.flip.ne hw hb) (.inr ⟨rfl,hw⟩) (.inl rfl)
      (G.rsymm _ _ e)

theorem assemble (hr : 2 ≤ r) (large : 6 ≤ D) (big : r+2 ≤ D) (hq : 1 ≤ q) (lim : q ≤ r/2+1)
    (px : ∀ u, P u → X u) (qx : ∀ u, Q u → X u) (apart : Sep P Q)
    (pc : Picks (r+1-2*q) P) (g : Nat → Nat) (hg : Row Q q g)
    (rich : ∀ x y, P x → P y → Common G A (r+2) x y)
    (poor : ∀ x y, Q x → Q y → x ≠ y → Common G V (q+1) x y)
    (ends : Anchors G A V (g 0) (g (q-1))) : Has n (D+r) G.red := by
  obtain ⟨a,b,z,w,i,j,ab,zw,arm1,arm2⟩ := ends
  have ha := arm1.1
  have hb := arm2.1
  have ii : i=1 ∨ i=2 := arm1.2.2.imp And.left And.left
  have jj : j=1 ∨ j=2 := arm2.2.2.imp And.left And.left
  let body := q+(q-1)
  let e := i+body+j
  let m := r+2-e
  let l := D+r-e-m
  have p := picks_mono (Q:=P) (m:=m) pc (by unfold m e body; omega) (fun _ h => h)
  have size : l+2 ≤ D ∧ m < l ∧ m < r ∧ e+(l+m)=D+r := by
    unfold l m e body; omega
  obtain ⟨u,v,arc,bu,va⟩ := clique_arc (L:=l) R ha hb px p size.1 size.2.1 size.2.2.1 rich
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
  have result := full.close (by unfold l m e body; omega) va
  exact size.2.2.2 ▸ (show Has n (e+(l+m)) G.red from result)
end WildCycles.Split
