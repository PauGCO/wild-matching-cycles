import Outside
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace WildCycles.Split
variable {n m q x y i j d k : Nat} {G : Game n}

theorem circular_detour (c : Tour n m G.blue) (hx : c.Out x) (hy : c.Out y) (xy : x≠y)
    (hi : i<m) (lo : 2≤d) (len : d<m) (room : m+d ≤ n)
    (a : G.blue x (c.v i)) (b : G.blue y (c.v (rotateAt m i d)))
    (clique : ∀u v, c.Out u → c.Out v → u≠v → G.blue u v) : Has n (m+1) G.blue := by
  let C := c.shift hi
  have lift : ∀u,c.Out u → C.Out u := fun u h => ⟨h.1,fun v hv => h.2 _ (rot_lt hi hv)⟩
  have back : ∀u,C.Out u → c.Out u := by
    intro u h
    refine ⟨h.1,?_⟩
    intro r hr
    let j := if i≤r then r-i else m+r-i
    have e : rotateAt m i j=r := by unfold rotateAt j;split <;> split <;> omega
    have f := h.2 j (by unfold j;split <;> omega)
    change u ≠ c.v (rotateAt m i j) at f
    rwa [e] at f
  apply detour C (lift _ hx) (lift _ hy) xy (i:=0) (j:=d) lo len _ b (by omega)
    (fun u v g h => clique u v (back u g) (back v h))
  change G.blue (c.v (rotateAt m i 0)) x
  rw [show rotateAt m i 0=i by unfold rotateAt;split <;> omega]
  exact G.bsymm _ _ a

/-- Two offsets from different starting positions coincide. -/
theorem offset_collision (hi : i<m) (hj : j<m) (hk : k≤8) (_hd : d≤8)
    (less : d+2≤k) (long : 9≤m) (e : rotateAt m i k=rotateAt m j d) :
    rotateAt m i (k-d)=j := by
  unfold rotateAt at *
  split at e <;> split at e <;> split <;> omega

/-- In an even game every outsider has a mate. If all their edges are blue
only, mark consecutive even offsets beginning at 0 from the position of each mate. -/
theorem circular_edge (c : Tour n m G.blue) (no : ¬ Has n (m+1) G.blue)
    (even : n%2=0) (space : m+q ≤ n) {w : Nat} (hw : 2≤w) (small : w≤5) (lim : 2*w≤q+2) (count : m < w*q)
    (long : 9 ≤ m) : ∃ x y, c.Out x ∧ c.Out y ∧ x≠y ∧ G.red x y := by
  apply Classical.byContradiction
  intro none
  have clique : ∀ x y, c.Out x → c.Out y → x≠y → G.blue x y := by
    intro x y hx hy xy
    exact (G.cover _ _ hx.1 hy.1 xy).resolve_left (fun e => none ⟨x,y,hx,hy,xy,e⟩)
  obtain ⟨f,hf,inj⟩ := c.outsiders (by omega) space
  have spouses : ∀ i, i<q → InTour c (mate (f i)) := by
    intro i hi
    have a := hf _ hi
    have bd := a.1
    have safe : mate (f i) < n := by unfold mate;split <;> omega
    apply Classical.byContradiction
    intro nin
    have out : c.Out (mate (f i)) := ⟨safe,fun u hu e => nin ⟨u,hu,e.symm⟩⟩
    exact none ⟨f i,_,a,out,(has_mate _).2,(G.pair bd safe (has_mate _)).1⟩
  let p := fun i => if h : i<q then Classical.choose (spouses i h) else 0
  have pp : ∀i,i<q → p i<m ∧ c.v (p i)=mate (f i) := by
    intro i hi
    unfold p;rw [dif_pos hi]
    exact Classical.choose_spec (spouses i hi)
  have spoke : ∀ i,i<q → G.blue (f i) (c.v (p i)) := by
    intro i hi
    rw [(pp _ hi).2]
    exact (G.pair (hf _ hi).1 (spouses i hi).bd (has_mate _)).2
  have diff : ∀i j k d,i<q → j<q → k+2≤2*w → d+2≤2*w → d+2≤k →
      rotateAt m (p i) k=rotateAt m (p j) d → False := by
    intro i j k d hi hj hk hd lt e
    have eq := offset_collision (pp _ hi).1 (pp _ hj).1 (by omega) (by omega) lt long e
    have ne : f i ≠ f j := by
      intro g
      have z := inj i j hi hj g
      subst j
      unfold rotateAt at eq;split at eq <;> omega
    apply no
    apply circular_detour c (hf _ hi) (hf _ hj) ne (pp _ hi).1 (d:=k-d)
      (by omega) (by omega) (by omega) (spoke _ hi) _ clique
    rw [eq];exact spoke _ hj
  have ix : ∀i,i<w*q → i/w<q := by
    intro i hi
    apply (Nat.div_lt_iff_lt_mul (by omega : w>0)).mpr
    rwa [Nat.mul_comm]
  have rem : ∀i,i%w<w := fun i => Nat.mod_lt _ (by omega)
  let code := fun i => rotateAt m (p (i/w)) (2*(i%w))
  have distinct : ∀i j,i<w*q → j<w*q → code i=code j → i=j := by
    intro i j hi hj e
    unfold code at e
    have xi := ix i hi
    have xj := ix j hj
    have ri := rem i
    have rj := rem j
    have same : i%w=j%w := by
      by_cases h : i%w=j%w
      · exact h
      by_cases lt : i%w<j%w
      · exact False.elim (diff (j/w) (i/w) (2*(j%w)) (2*(i%w))
          xj xi (by omega) (by omega) (by omega) e.symm)
      · exact False.elim (diff (i/w) (j/w) (2*(i%w)) (2*(j%w))
          xi xj (by omega) (by omega) (by omega) e)
    have aa := pp (i/w) xi
    have bb := pp (j/w) xj
    have pos : p (i/w)=p (j/w) := by
      unfold rotateAt at e
      split at e <;> split at e <;> omega
    have eq := inj _ _ xi xj (mate_inj (aa.2.symm.trans ((congrArg c.v pos).trans bb.2)))
    exact (Nat.mod_add_div i w).symm.trans (by rw [same,eq,Nat.mod_add_div])
  have cv : Covered m (fun v => v < m) := ⟨id,fun v h => ⟨v,h,rfl⟩⟩
  obtain ⟨i,hi,miss⟩ := cv.escape count code distinct
  exact miss (rot_lt (pp (i/w) (ix i hi)).1 (by have := rem i;omega : 2*(i%w)<m))

end WildCycles.Split
