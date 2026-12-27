import Decagon
import TightLocalXI
import Splice
import NextCases
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace WildCycles
namespace Split.Next
open Eight
variable {n m t D x y z : Nat} {G : Game n} {P Q X A V : Nat → Prop}

theorem one_case (R : Regions G A V X D) (big : 4≤D)
    (hx : X x) (hy : X y) (hz : X z) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (rx : ∀v,A v → G.red v x)
    (miss : ∀v,X v → Covered D (Missing G A V v))
    (pool : ∀a,A a → V (mate a) ∨ mate a=y ∨ mate a=z)
    (room : D≤5 → Picks 6 V)
    (sp : D=4 → Spare G V x y z)
    (meetY : D=4 → ¬(∀a,A a → ¬G.blue y a) →
      ∀v,X v → y≠v → ∃u,V u ∧ G.red u v ∧ G.red u y)
    (rz : ∀v,A v → ¬G.blue z v) : Has n 9 G.red := by
  have edges : ∀v,A v → G.red v z := fun v h => G.rsymm _ _
    (G.otherwise (R.bx _ hz) (R.ba _ h) (R.ax.flip.ne hz h) (rz _ h))
  have spill : ∀a,A a → V (mate a) ∨ mate a=y := by
    intro a h
    rcases pool _ h with good|e|e
    · exact .inl good
    · exact .inr e
    · have w := has_mate a
      rw [e] at w
      exact False.elim (rz _ h (G.bsymm _ _ (G.pair (R.ba _ h) (R.bx _ hz) w).2))
  by_cases small : D=4
  · have size := room (by omega)
    by_cases h : ∀a,A a → ¬G.blue y a
    · have py : ∀v,A v → G.red v y := fun v t => G.rsymm _ _
        (G.otherwise (R.bx _ hy) (R.ba _ t) (R.ax.flip.ne hy t) (h _ t))
      apply full3 R hx hy hz xy xz yz rx edges small size (sp small) miss _ py
      intro a t
      apply (spill a t).resolve_right
      intro e
      have w := has_mate a
      rw [e] at w
      exact h _ t (G.bsymm _ _ (G.pair (R.ba _ t) (R.bx _ hy) w).2)
    exact hit3 R hx hy hz xy xz yz rx edges small size (sp small) miss
      (meetY small h _ hx xy.symm) (meetY small h _ hz yz)
  by_cases touch : Contact G A V y
  · exact one_indirect R big hx hy hz xy xz yz rx edges touch miss spill (by omega)
  by_cases four : D=5
  · exact case4 R hx hy hz xy xz yz rx edges four (room (by omega)) miss spill touch
  exact long_direct R big hx hy hz xy xz yz rx edges (by omega) touch miss spill

theorem large_three (c : Tour n m G.blue) (H : PairedRing (G:=G) c)
    (nb : ¬ Has n (m+1) G.blue) (eq : n=m+3) (len : 10≤m) (nr : ¬ Has n 9 G.red)
    (hx : c.Out x) (big : 4≤D) (many : Picks D (Mask G c x))
    (bnd : ∀u,c.Out u → Covered D (Mask G c u)) : Has n 9 G.red := by
  have stop : Stuck G c := fun ⟨d,_⟩ => nb ⟨d⟩
  let A := After G c x
  let V := Rest c A
  obtain ⟨R,only⟩ := regions_of c stop hx many
  have rx : ∀a,A a → ¬G.blue x a := by
    rintro a ⟨i,h,rfl⟩;exact no_next c stop hx h
  have xa : ∀a,A a → G.red a x := fun a h =>
    G.rsymm _ _ (G.otherwise hx.1 (R.ba _ h) (hx.ne (in_after h)) (rx _ h))
  obtain ⟨y,z,⟨hy,yx⟩,⟨hz,zx⟩,yz⟩ := two_points
    (drop_set (p:=2) (c.outsiders (k:=3) (by decide) (by omega)) (one_cover x) (by decide)) (by decide)
  have all := (((c.outside_cover (k:=3) (by omega)).erase hx).erase (x:=y) ⟨hy,yx⟩).erase
    (x:=z) ⟨⟨hz,zx⟩,yz.symm⟩
  have pool : ∀a,A a → V (mate a) ∨ mate a=y ∨ mate a=z := by
    intro a ha
    have bd : mate a<n := by
      obtain ⟨i,hi,e⟩ := in_after ha
      rw [←e];exact H i hi
    have blue := (G.pair (R.ba _ ha) bd (has_mate _)).2
    have na : ¬A (mate a) := fun h => only _ _ ha h (has_mate _).2 blue
    by_cases inU : InTour c (mate a)
    · exact .inl ⟨inU,na⟩
    have out : c.Out (mate a) := ⟨bd,fun i hi e => inU ⟨i,hi,e.symm⟩⟩
    have ne : mate a≠x := fun e => rx a ha (G.bsymm _ _ (e ▸ blue))
    by_cases ya : mate a=y
    · exact .inr (.inl ya)
    right;right;apply Classical.byContradiction
    intro za
    obtain ⟨f,h⟩ := all
    obtain ⟨i,hi,_⟩ := h _ ⟨⟨⟨out,ne⟩,ya⟩,za⟩
    omega
  have miss : ∀u,c.Out u → Covered D (Missing G A V u) := by
    intro u hu
    apply restrict_cov ((bnd _ hu).map c.v)
    intro v h
    have hv : InTour c v := h.1.elim in_after (fun l => l.1)
    obtain ⟨i,hi,e⟩ := hv
    subst v
    exact ⟨i,⟨hi,(G.cover _ _ hu.1 (c.bound i hi) (hu.2 i hi)).resolve_left h.2⟩,rfl⟩
  have room : D≤5 → Picks 6 V := by
    intro le
    by_cases edge : m=10 ∧ D=5
    · exact False.elim (fiveImpossible c H nr nb eq edge.1 hx (by rwa [edge.2] at many))
    have cv : Covered D A := (bnd _ hx).map (fun i => c.v (step m i))
    have inside : Picks m (InTour c) := ⟨c.v,fun i hi => ⟨i,hi,rfl⟩,c.simple⟩
    exact drop_set inside cv (by omega)
  have shared : D=4 → Spare G V x y z := by
    intro eq4
    subst D
    exact spare c H nr nb eq len hx hy hz (Ne.symm yx) (Ne.symm zx) yz many bnd
  by_cases pz : ∀a,A a → ¬G.blue z a
  · exact one_case R big hx hy hz (Ne.symm yx) (Ne.symm zx) yz xa miss pool room
      shared (fun d hit _ h => meet hx nb many bnd (by omega) hy hit h) pz
  by_cases py : ∀a,A a → ¬G.blue y a
  · exact one_case R big hx hz hy (Ne.symm zx) (Ne.symm yx) yz.symm xa miss
      (fun a h => (pool _ h).imp_right Or.symm) room
      (fun d => (shared d).swap) (fun d hit _ h => meet hx nb many bnd (by omega) hz hit h) py
  have other : ∀u,c.Out u → ¬ (∀a,A a → ¬G.blue u a) →
      ∀i,Mask G c x i → G.red u (c.v (step m (step m i))) := by
    intro u hu notall
    have hit : ∃a,A a ∧ G.blue u a := by
      apply Classical.byContradiction;intro no;exact notall (fun a h e => no ⟨a,h,e⟩)
    obtain ⟨_,⟨i,hi,rfl⟩,edge⟩ := hit
    have ne : x≠u := by intro e;subst u;exact no_next c stop hx hi edge
    intro j hj
    have loc := step_lt (step_lt hj.1)
    exact G.otherwise hu.1 (c.bound _ loc) (hu.2 _ loc) (no_cross c nb hx hu ne hi hj edge)
  have ends := Seven.three_access R (by omega) hy hz miss pool
  apply two_poor R big hx hy hz (Ne.symm yx) (Ne.symm zx) yz xa ends
  rotate_left
  · intro d _ _ _
    exact meet hx nb many bnd (by omega) hy py hx yx
  obtain ⟨f,hf,inj⟩ := many
  refine ⟨fun i => c.v (step m (step m (f i))),?_,?_⟩
  · intro i hi
    have h := hf i (by omega)
    exact ⟨twin c stop hx h,other _ hy py _ h,other _ hz pz _ h⟩
  · intro i j hi hj e
    have l := (hf i (by omega)).1
    have u := (hf j (by omega)).1
    exact inj i j (by omega) (by omega) (step_inj l u (step_inj (step_lt l) (step_lt u)
      (c.simple _ _ (step_lt (step_lt l)) (step_lt (step_lt u)) e)))
end Split.Next

open Split
variable {t : Nat}
theorem nine_step (ht : 11≤t) : Extension 9 t := by
  apply dense_reduction (by decide) (by omega)
  intro _ G c H no _
  apply Classical.byContradiction
  intro nr
  have nb : ¬ Has (target 9 t) (t-1+1) G.blue := by rwa [show t-1+1=t by omega]
  have stop : Stuck G c := fun ⟨d,_⟩ => nb ⟨d⟩
  obtain ⟨D,_,bnd,w⟩ := largest c (fun _ hz => mask_bound (by decide) nr c stop hz)
  by_cases sm : D≤3
  · by_cases later : 13≤t ∨ D≤2
    · have le : D≤allowance 9 t := by unfold allowance doubles bases target thirds;split <;> omega
      exact nr (sparse_at (by decide) (by omega) le G c H bnd)
    obtain ⟨x,hx,p⟩ := w.resolve_left (by omega)
    have d : D=3 := by omega
    subst D
    have sz : target 9 t=t-1+3 := by unfold target thirds;split <;> omega
    exact Track.tight_connect (d:=3) hx nb p bnd (by omega) (by decide)
      (by decide) (by decide) (by omega) (fun hu hv uv path first last =>
        nr (Track.close_three sz (by omega) H bnd hu hv uv path first last))
  obtain ⟨x,hx,p⟩ := w.resolve_left (by omega)
  exact nr (Next.large_three c H nb (by unfold target thirds;split <;> omega)
    (by omega) nr hx (by omega) p bnd)
end WildCycles
