import Selection
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace WildCycles.Split
variable {n m k p q x y a b r D : Nat} {G : Game n} {P Q W A V X : Nat → Prop}

theorem restrict_cov (h : Covered k P) (incl : ∀u,Q u → P u) : Covered k Q := by
  obtain ⟨f,h⟩ := h
  exact ⟨f,fun u t => h u (incl u t)⟩

theorem picks_join (h : Picks k P) (g : Picks m Q) (dis : Sep P Q)
    (p : ∀u, P u → W u) (q : ∀u, Q u → W u) : Picks (k+m) W := by
  obtain ⟨f,hf,injf⟩ := h
  obtain ⟨t,ht,injt⟩ := g
  refine ⟨fun i => if i < k then f i else t (i-k),?_,?_⟩
  · intro i hi
    dsimp only
    split
    · exact p _ (hf i (by omega))
    · exact q _ (ht _ (by omega))
  intro i j hi hj e
  dsimp only at e
  split at e <;> split at e
  · exact injf _ _ (by omega) (by omega) e
  · exact False.elim (dis _ (hf i (by omega)) (e.symm ▸ ht (j-k) (by omega)))
  · exact False.elim (dis _ (hf j (by omega)) (e ▸ ht (i-k) (by omega)))
  · have := injt _ _ (by omega) (by omega) e
    omega

/-- Missing k clique vertices consumes k of the D possible non-red incidences. -/
theorem budget (h : Covered D P) (hits : Picks k (fun v => A v ∧ P v)) (sep : Sep A V) :
    Covered (D-k) (fun v => V v ∧ P v) := by
  rcases pick_or_cover (D-k) (fun v => V v ∧ P v) with many|few
  · have all := picks_join (W:=P) hits many (fun u a b => sep u a.1 b.1)
      (fun _ a => a.2) (fun _ a => a.2)
    obtain ⟨u,t,nt⟩ := has_extra all h (by omega)
    exact False.elim (nt t)
  exact few

def Missing (G : Game n) (A V : Nat → Prop) (y v : Nat) :=
  (A v ∨ V v) ∧ ¬ G.red y v

theorem mate_inj (h : mate a = mate b) : a=b := by
  simpa only [mate_back] using congrArg mate h

variable (R : Regions G A V X D)
include R

/-- If three clique vertices have mates in the rest of the ring, any
outsider can enter the clique while avoiding one specified anchor. -/
theorem arm_except (large : 6 ≤ D) (trip : Picks 3 (fun a => A a ∧ V (mate a)))
    (miss : Covered D (Missing G A V x)) (b : Nat) :
    ∃ a z i, a≠b ∧ Arm G A V x a z i ∧ (z=a ∨ z=mate a) := by
  by_cases yes : ∃ a, A a ∧ a≠b ∧ G.red x a
  · obtain ⟨a,ha,ne,h⟩ := yes
    exact ⟨a,a,1,ne,⟨ha,h,.inl ⟨rfl,rfl⟩⟩,.inl rfl⟩
  have loss : Picks (D-1) (fun a => A a ∧ Missing G A V x a) := by
    apply picks_mono (drop_set (p:=D-1) R.size (one_cover b) (by omega)) (Nat.le_refl _)
    rintro a ⟨u,v⟩
    exact ⟨u,.inl u,fun e => yes ⟨a,u,v,e⟩⟩
  have cost := budget miss loss R.av
  obtain ⟨a,⟨ha,ma⟩,free⟩ := has_extra trip ((one_cover b).add (cost.map mate)) (by omega)
  have link : G.red x (mate a) := by
    apply Classical.byContradiction
    intro bad
    exact free (.inr ⟨mate a,⟨ma,.inr ma,bad⟩,mate_back a⟩)
  exact ⟨a,mate a,2,fun e => free (.inl e),⟨ha,link,.inr
    ⟨rfl,ma,(G.pair (R.ba _ ha) (R.bv _ ma) (has_mate a)).1⟩⟩,.inr rfl⟩

theorem access_select (hr : 2 ≤ r) (large : 6 ≤ D) (big : r+4 ≤ D)
    (outs : Picks r X) (only : ∀a b, A a → A b → a≠b → ¬G.blue a b)
    (outside : ∀ a, a<n → ¬A a → ¬V a → X a)
    (miss : ∀y, X y → Covered D (Missing G A V y))
    (rich : ∀ x y, X x → X y → P x → P y → Common G A (r+2) x y)
    (poor : ∀ x y, X x → X y → ¬P x → ¬P y → x ≠ y → Common G V (r/2+2) x y) :
    Has n (D+r) G.red := by
  rcases pick_or_cover 2 (fun a => A a ∧ V (mate a)) with trip|few
  · apply select (W:=X) (k:=0) R hr large (by omega) (fun _ h => h) outs rich poor
    intro x y hx hy _
    obtain ⟨a,z,i,_,ha,hz⟩ := arm_except R large trip (miss x hx) n
    obtain ⟨b,w,j,ne,hb,hw⟩ := arm_except R large trip (miss y hy) a
    refine ⟨a,b,z,w,i,j,ne.symm,?_,ha,hb⟩
    intro e
    rcases hz with h|h <;> rcases hw with g|g
    · exact ne (g.symm.trans (e.symm.trans h))
    · exact only _ _ hb.1 ha.1 ne ((g.symm.trans (e.symm.trans h)) ▸
        (G.pair (R.ba _ hb.1) (by rw [←g,←e,h];exact R.ba _ ha.1) (has_mate b)).2)
    · exact only _ _ ha.1 hb.1 ne.symm ((h.symm.trans (e.trans g)) ▸
        (G.pair (R.ba _ ha.1) (by rw [←h,e,g];exact R.ba _ hb.1) (has_mate a)).2)
    · exact ne (mate_inj (g.symm.trans (e.symm.trans h)))
  let W := fun y => X y ∧ A (mate y)
  have many : Picks (r+1) W := by
    obtain ⟨f,hf,inj⟩ := drop_set (p:=r+1) R.size (few.add (one_cover (n-1))) (by omega)
    refine ⟨fun i => mate (f i),?_,fun i j hi hj e => inj i j hi hj (mate_inj e)⟩
    intro i hi
    obtain ⟨ha,rest⟩ := hf i hi
    have bd := R.ba _ ha
    have ne : f i ≠ n-1 := fun e => rest (.inr e)
    have sm : mate (f i) < n := by unfold mate;split <;> omega
    refine ⟨outside _ sm (fun h => only _ _ ha h (has_mate _).2
      (G.pair bd sm (has_mate _)).2) (fun h => rest (.inl ⟨ha,h⟩)),?_⟩
    rw [mate_back];exact ha
  apply select (W:=W) (k:=1) R hr large (by omega) (fun _ h => h.1) many rich poor
  intro x y hx hy neq
  have ne : mate x ≠ mate y := fun e => (neq.resolve_left (by decide)) (mate_inj e)
  exact ⟨mate x,mate y,mate x,mate y,1,1,ne,ne,
    ⟨hx.2,(G.pair (R.bx _ hx.1) (R.ba _ hx.2) (has_mate _)).1,.inl ⟨rfl,rfl⟩⟩,
    ⟨hy.2,(G.pair (R.bx _ hy.1) (R.ba _ hy.2) (has_mate _)).1,.inl ⟨rfl,rfl⟩⟩⟩

end WildCycles.Split
