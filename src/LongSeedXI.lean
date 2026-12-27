import LongEndXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem line_seed
    (R : Regions G A V X D) (large : 3≤D)
    (xs : Picks k X) (vs : Picks (2*D+1) V) (size : 2≤k) (bound : k≤D+1)
    (top : ∀u,X u → Covered D (Avoid G V u))
    (hx : X x) (hy : X y) (xy : x≠y)
    (others : ∀u,X u → u≠x → u≠y → Covered (D-1) (Avoid G V u))
    (ha : A a) (hb : A b) (ab : a≠b)
    (xb : G.red x b)
    (hv : V v) (hw : V w) (ne : v≠w) (xv : G.red x v) (yv : G.red y v)
    (yw : G.red y w) (aw : G.red a w) :
    Has n (2*k+D) G.red := by
  let T := fun u => X u ∧ ¬(u=x ∨ u=y)
  have pick : Picks (k-2) T := drop_set xs ((one_cover x).add (one_cover y)) (by omega)
  have rest : ∀u,T u → X u ∧ u≠x ∧ u≠y ∧ Covered (D-1) (Avoid G V u) := by
    intro u t
    have ux : u≠x := fun h => t.2 (.inl h)
    have uy : u≠y := fun h => t.2 (.inr h)
    exact ⟨t.1,ux,uy,others _ t.1 ux uy⟩
  have res := seeded T vs pick hx hy xy (R.ax _ ha) top rest hv hw ne xv yv yw aw (by omega)
  rw [show k-2+2=k by omega] at res
  exact long_end R large ha hb ab xb (.inl res)

theorem one_peak
    (hx : c.Out x) (no : ¬ Has n (m+1) G.blue) (width : m=3*D+1)
    (many : Picks D (Mask G c x)) (top : ∀u,c.Out u → Covered D (Mask G c u))
    (large : 3≤D) (size : n=m+k) (small : 2≤k) (bound : k≤D+1)
    (low : ∀u,c.Out u → u≠x → Covered (D-1) (Mask G c u)) :
    Has n (2*k+D) G.red := by
  let A := After G c x
  let V := Rest c A
  have stop : Stuck G c := fun ⟨z,_⟩ => no ⟨z⟩
  have R := (regions_of c stop hx many).1
  have xs : Picks k c.Out := c.outsiders (by omega) (by omega)
  have all : Picks m (InTour c) := ⟨c.v,fun i h => ⟨_,h,rfl⟩,c.simple⟩
  have ac : Covered D A := (top _ hx).map (fun i => c.v (step m i))
  have vs : Picks (2*D+1) V := drop_set all ac (by omega)
  have cap : ∀u,c.Out u → Covered D (Avoid G V u) :=
    fun _ h => restrict_cov (missed h (top _ h)) (fun _ t => ⟨t.1.1,t.2⟩)
  have rem : ∀u,c.Out u → u≠x → Covered (D-1) (Avoid G V u) :=
    fun _ h ne => restrict_cov (missed h (low _ h ne)) (fun _ t => ⟨t.1.1,t.2⟩)
  obtain ⟨y,hy,yx⟩ := has_extra xs (one_cover x) (by omega)
  obtain ⟨i,hi⟩ := first_at many (by omega)
  obtain ⟨j,hj,ne⟩ := has_extra many (one_cover i) (by omega)
  obtain ⟨a,w,ha,hw,aw,xw⟩ := (coupon hx no (by omega) (top _ hx) hi hj ne).2
  obtain ⟨v,hv,avoid⟩ := has_extra vs (((cap _ hx).add (rem _ hy yx)).add (one_cover w)) (by omega)
  have xv : G.red x v := Classical.byContradiction (fun h => avoid (.inl (.inl ⟨hv,h⟩)))
  have yv : G.red y v := Classical.byContradiction (fun h => avoid (.inl (.inr ⟨hv,h⟩)))
  have vw : v≠w := fun h => avoid (.inr h)
  by_cases hit : ∃b,A b ∧ b≠a ∧ G.red y b
  · obtain ⟨b,hb,ba,yb⟩ := hit
    exact line_seed R large xs vs small bound cap hy hx yx (fun _ h _ ne => rem _ h ne)
      ha hb ba.symm yb hv hw vw yv xv xw aw
  have yw : G.red y w := by
    apply Classical.byContradiction;intro lost
    have big := picks_join (W:=Avoid G (InTour c) y)
      (drop_set (p:=D-1) R.size (one_cover a) (by omega)) (Count.single w).1
      (by rintro _ h rfl;exact hw.2 h.1)
      (fun _ t => ⟨in_after t.1,fun e => hit ⟨_,t.1,t.2,e⟩⟩)
      (by rintro _ rfl;exact ⟨hw.1,lost⟩)
    have := count_le big (missed hy (low _ hy yx));omega
  obtain ⟨b,hb,ba⟩ := has_extra R.size (one_cover a) (by omega)
  have xb : G.red x b := by
    obtain ⟨i,h,rfl⟩ := hb
    exact G.otherwise hx.1 (c.bound _ (step_lt h.1)) (hx.2 _ (step_lt h.1)) (no_next c stop hx h)
  exact line_seed R large xs vs small bound cap hx hy (Ne.symm yx) (fun _ h ne _ => rem _ h ne)
    ha hb (Ne.symm ba) xb hv hw vw xv yv yw aw

#print axioms Track.one_peak
end WildCycles.Track
