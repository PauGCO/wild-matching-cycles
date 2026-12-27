import Access
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace WildCycles
namespace Split
variable {n m k p q x y a b r D s : Nat} {G : Game n} {P Q W A V X : Nat → Prop}

/-- Take the largest attained mask size up to a known uniform bound. -/
theorem largest (c : Tour n m G.blue) (h : ∀ y, c.Out y → Covered k (Mask G c y)) :
    ∃ D, D ≤ k ∧ (∀ y, c.Out y → Covered D (Mask G c y)) ∧
       (D=0 ∨ ∃ x, c.Out x ∧ Picks D (Mask G c x)) := by
  induction k with
  | zero => exact ⟨0,Nat.le_refl _,h,.inl rfl⟩
  | succ k ih =>
    by_cases att : ∃x,c.Out x ∧ Picks (k+1) (Mask G c x)
    · exact ⟨k+1,Nat.le_refl _,h,.inr att⟩
    obtain ⟨d,l,H,w⟩ := ih (fun y hy => (pick_or_cover k _).resolve_left (fun u => att ⟨y,hy,u⟩))
    exact ⟨d,by omega,H,w⟩

def After (G : Game n) (c : Tour n m G.blue) (x v : Nat) :=
  ∃ i, Mask G c x i ∧ c.v (step m i) = v

def Rest (c : Tour n m G.blue) (A : Nat → Prop) (v : Nat) := InTour c v ∧ ¬ A v

theorem in_after {c : Tour n m G.blue} (h : After G c x a) : InTour c a := by
  obtain ⟨i,hi,e⟩ := h
  exact ⟨_,step_lt hi.1,e⟩

theorem regions_of (c : Tour n m G.blue) (stop : Stuck G c) (hx : c.Out x)
    (many : Picks D (Mask G c x)) :
    Regions G (After G c x) (Rest c (After G c x)) c.Out D ∧
      (∀ a b, After G c x a → After G c x b → a≠b → ¬G.blue a b) := by
  have only : ∀ a b, After G c x a → After G c x b → a≠b → ¬G.blue a b := by
    rintro a b ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩ ne
    exact no_bridge c stop hx hi hj (fun e => ne (by rw [e]))
  refine ⟨⟨?_,fun _ h => (in_after h).bd,fun _ h => h.1.bd,fun _ h => h.1,
     fun _ a v => v.2 a,fun _ a u => u.ne (in_after a) rfl,fun _ v u => u.ne v.1 rfl,
     fun _ _ h g t => G.otherwise (in_after h).bd (in_after g).bd t (only _ _ h g t)⟩,only⟩
  obtain ⟨f,hf,inj⟩ := many
  refine ⟨fun i => c.v (step m (f i)),fun i hi => ⟨f i,hf i hi,rfl⟩,?_⟩
  intro i j hi hj e
  have l := (hf _ hi).1
  have u := (hf _ hj).1
  exact inj i j hi hj (step_inj l u (c.simple _ _ (step_lt l) (step_lt u) e))

/-- The second successors lie strictly outside the first-successor set. -/
theorem twin (c : Tour n m G.blue) (stop : Stuck G c) (hx : c.Out x)
    {i : Nat} (hi : Mask G c x i) : Rest c (After G c x) (c.v (step m (step m i))) := by
  refine ⟨⟨_,step_lt (step_lt hi.1),rfl⟩,?_⟩
  rintro ⟨j,hj,e⟩
  have eq := step_inj hj.1 (step_lt hi.1)
    (c.simple _ _ (step_lt hj.1) (step_lt (step_lt hi.1)) e)
  exact no_next c stop hx hi (eq ▸ hj.2)

theorem direct_split (c : Tour n m G.blue) (no : ¬ Has n (m+1) G.blue) (hx : c.Out x)
    (many : Picks D (Mask G c x)) (big : r+2 ≤ D)
    (R : Regions G (After G c x) (Rest c (After G c x)) c.Out D) :
    ∃ P : Nat → Prop,
      (∀ y z, c.Out y → c.Out z → P y → P z → Common G (After G c x) (r+2) y z) ∧
      (∀ y z, c.Out y → c.Out z → ¬P y → ¬P z → y≠z →
        Common G (Rest c (After G c x)) (r/2+2) y z) := by
  let P := fun y => ∀ a, After G c x a → G.red y a
  have other : ∀ y, c.Out y → ¬P y → ∀ i, Mask G c x i → G.red y (c.v (step m (step m i))) := by
    intro y hy miss
    apply (outsider_partition c no hx hy).resolve_left
    intro h
    apply miss
    rintro _ ⟨i,hi,rfl⟩
    exact h i hi
  refine ⟨P,fun y z _ _ a b => picks_mono R.size big (fun v h => ⟨h,a v h,b v h⟩),?_⟩
  intro y z hy hz a b _
  obtain ⟨f,hf,inj⟩ := many
  have stop : Stuck G c := fun ⟨d,_⟩ => no ⟨d⟩
  refine ⟨fun i => c.v (step m (step m (f i))),?_,?_⟩
  · intro i hi
    have h := hf i (by omega)
    exact ⟨twin c stop hx h,other y hy a _ h,other z hz b _ h⟩
  intro i j hi hj e
  have l := (hf i (by omega)).1
  have u := (hf j (by omega)).1
  exact inj i j (by omega) (by omega) (step_inj l u (step_inj (step_lt l) (step_lt u)
    (c.simple _ _ (step_lt (step_lt l)) (step_lt (step_lt u)) e)))

/-- When the ring is long, partition using the number of red contacts in A.
No hypothesis about other blue rings is used here. -/
theorem long_split (R : Regions G A V X D) (size : Picks (2*(D+r)+2-D) V)
    (hr : 2 ≤ r) (big : r+2 ≤ D) (miss : ∀ y, X y → Covered D (Missing G A V y)) :
    ∃ P : Nat → Prop,
      (∀ y z, X y → X z → P y → P z → Common G A (r+2) y z) ∧
      (∀ y z, X y → X z → ¬P y → ¬P z → y≠z → Common G V (r/2+2) y z) := by
  let b := (D-r-2)/2
  let P := fun y => Covered b (fun v => A v ∧ Missing G A V y v)
  have cost : ∀ y, X y → ¬P y → Covered (D-(b+1)) (fun v => V v ∧ Missing G A V y v) := by
    intro y hy h
    exact budget (miss y hy) ((pick_or_cover b _).resolve_right h) R.av
  refine ⟨P,?_,?_⟩
  · intro y z _ _ a e
    apply picks_mono (drop_set (p:=r+2) R.size (Covered.add a e) (by unfold b;omega)) (Nat.le_refl _)
    rintro v ⟨u,h⟩
    exact ⟨u,Classical.byContradiction (fun g => h (.inl ⟨u,.inl u,g⟩)),
      Classical.byContradiction (fun g => h (.inr ⟨u,.inl u,g⟩))⟩
  intro y z hy hz a e _
  apply picks_mono (drop_set (p:=r/2+2) size ((cost y hy a).add (cost z hz e))
    (by unfold b;omega)) (Nat.le_refl _)
  rintro v ⟨u,h⟩
  exact ⟨u,Classical.byContradiction (fun g => h (.inl ⟨u,.inr u,g⟩)),
    Classical.byContradiction (fun g => h (.inr ⟨u,.inr u,g⟩))⟩

theorem high_cycle (c : Tour n m G.blue) (stop : Stuck G c) (hx : c.Out x)
    (many : Picks D (Mask G c x)) (bound : ∀ y, c.Out y → Covered D (Mask G c y))
    (hr : 2 ≤ r) (big : r+4 ≤ D) (room : m+r ≤ n)
    (caseH : ¬ Has n (m+1) G.blue ∨ 2*(D+r)+2 ≤ m) : Has n (D+r) G.red := by
  obtain ⟨R,only⟩ := regions_of c stop hx many
  let A := After G c x
  let V := Rest c A
  have miss : ∀ y, c.Out y → Covered D (Missing G A V y) := by
    intro y hy
    apply restrict_cov ((bound y hy).map c.v)
    intro v h
    have hv : InTour c v := h.1.elim in_after (fun l => l.1)
    obtain ⟨i,hi,e⟩ := hv
    subst v
    exact ⟨i,⟨hi,(G.cover _ _ hy.1 (c.bound i hi) (hy.2 i hi)).resolve_left h.2⟩,rfl⟩
  have split : ∃ P : Nat → Prop,
      (∀ y z, c.Out y → c.Out z → P y → P z → Common G A (r+2) y z) ∧
      (∀ y z, c.Out y → c.Out z → ¬P y → ¬P z → y≠z → Common G V (r/2+2) y z) := by
    rcases caseH with h|h
    · exact direct_split c h hx many (by omega) R
    have inside : Picks m (InTour c) := ⟨c.v,fun i hi => ⟨i,hi,rfl⟩,c.simple⟩
    have size : Covered D A := (bound _ hx).map (fun i => c.v (step m i))
    exact long_split R (drop_set inside size (by omega)) hr (by omega) miss
  obtain ⟨P,rich,poor⟩ := split
  apply access_select R hr (by omega) big (c.outsiders (by omega) room) only _ miss rich poor
  intro v hv na nv
  exact ⟨hv,fun i hi e => nv ⟨⟨i,hi,e.symm⟩,na⟩⟩
end Split

open Split
variable {n m s : Nat} {G : Game n}

def highCap (s : Nat) := max (s-thirds s-1) (max 5 ((s+3)/2))

theorem improved_mask (hs : 7 ≤ s) (no : ¬ Has n s G.red)
    (c : Tour n m G.blue) (room : m+thirds s ≤ n) (stuck : Stuck G c)
    (caseH : ¬ Has n (m+1) G.blue ∨ 2*s+2 ≤ m) :
    ∀ y, c.Out y → Covered (highCap s) (Mask G c y) := by
  obtain ⟨D,sml,bnd,w⟩ := largest c (fun _ hz => mask_bound (by omega) no c stuck hz)
  have le : D ≤ highCap s := by
    unfold highCap
    apply Nat.le_of_not_gt
    intro l
    obtain ⟨x,hx,p⟩ := w.resolve_left (by omega)
    have h : ¬ Has n (m+1) G.blue ∨ 2*(D+(s-D))+2 ≤ m := by
      rwa [show D+(s-D)=s by omega]
    have red := high_cycle c stuck hx p bnd (r:=s-D) (by omega) (by omega) (by omega) h
    rw [show D+(s-D)=s by omega] at red
    exact no red
  exact fun y hy => (bnd y hy).weaken le

end WildCycles
