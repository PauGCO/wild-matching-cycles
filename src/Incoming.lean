import SaturatedX
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace WildCycles.Degree
open Split Critical
variable {n m k i j x y z u v s t a b d r p q w L D h : Nat} {G : Game n}
variable {P Q X A V : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}

/-- Begin at the first contact and alternate for p successive arrivals,
then walk along a clique. A later contact is distinct from the first. -/
theorem arrivals (R : Regions G A V X D) (rf : Row A D f) (rg : Row V p g)
    (pos : 1≤p) (le : p≤D)
    (hits : ∀i,i<p → G.red (f i) (g i) ∧ (0<i → G.red (f (i-1)) (g i))) :
    Arc G (fun u => A u ∨ V u) (D+p) (g 0) (f (D-1)) := by
  let W := fun u => V u ∧ u≠g 0
  let b := fun i => g (i+1)
  have rb : Row W (p-1) b := by
    refine ⟨fun i hi => ⟨rg.mem _ (by omega),?_⟩,?_⟩
    · intro e;have := rg.inj (i+1) 0 (by omega) pos e;omega
    intro i j hi hj e
    have := rg.inj (i+1) (j+1) (by omega) (by omega) e
    omega
  have edges : ∀i,i<p-1 → G.red (f i) (b i) ∧ G.red (b i) (f (i+1)) := by
    intro i hi
    have h := hits (i+1) (by omega)
    exact ⟨h.2 (by omega),G.rsymm _ _ h.1⟩
  have rest : ∀i,p-1≤i → i+1<D → G.red (f i) (f (i+1)) := by
    intro i _ hi
    exact R.red _ _ (rf.mem _ (by omega)) (rf.mem _ hi)
      (by intro e;have := rf.inj i (i+1) (by omega) hi e;omega)
  have arc := weave f b (by omega) rf rb R.ba (fun _ h => R.bv _ h.1)
    (fun _ a v => R.av _ a v.1) edges rest
  have first := Arc.one (G:=G) (P:=fun u => u=g 0) (R.bv _ (rg.mem _ pos)) rfl
  have path := first.join arc (by
    rintro _ rfl (a|v)
    · exact R.av _ a (rg.mem _ pos)
    exact v.2 rfl) (G.rsymm _ _ (hits _ pos).1)
  rw [show 1+(D+(p-1))=D+p by omega] at path
  obtain ⟨len,seq,row,h⟩ := path
  exact ⟨len,seq,row.mapPred (by
    rintro _ (rfl|a|v)
    · exact .inr (rg.mem _ pos)
    · exact .inl a
    exact .inr v.1),h⟩

/-- A position i that cannot be displaced has a second successor
red to every other anchor. -/
def Fixed (G : Game n) (c : Tour n m G.blue) (x i : Nat) :=
  ∀j,Mask G c x j → i≠j → ¬G.blue (Hpos (J:=G) c i) (c.v (step m j))

theorem open_cost (hx : c.Out x) (stop : Stuck G c) (cap : Cap G m r)
    (hi : Mask G c x i) (off : ¬Fixed G c x i) :
    Covered r (Avoid G (Rest c (After G c x)) (c.v (step m i))) := by
  have witness : ∃j, Mask G c x j ∧ i≠j ∧ G.blue (Hpos (J:=G) c i) (c.v (step m j)) := by
    apply Classical.byContradiction;intro no
    exact off (fun j hj ne b => no ⟨_,hj,ne,b⟩)
  obtain ⟨j,hj,ne,e⟩ := witness
  exact restrict_cov (displaced_bound hx stop cap hi hj ne e)
    (fun _ h => ⟨h.1,off_blue hi h.1 h.2⟩)

theorem H_injective (hi : i<m) (hj : j<m) (e : Hpos (J:=G) c i = Hpos (J:=G) c j) : i=j :=
  step_inj hi hj (step_inj (step_lt hi) (step_lt hj)
    (c.simple _ _ (step_lt (step_lt hi)) (step_lt (step_lt hj)) e))

theorem fixed_red (hx : c.Out x) (stop : Stuck G c)
    (hi : Mask G c x i) (hf : Fixed G c x i) (hj : Mask G c x j) (ne : i≠j) :
    G.red (c.v (step m j)) (Hpos (J:=G) c i) :=
  Classical.byContradiction (fun h => hf j hj ne (G.bsymm _ _ (off_blue hj (twin c stop hx hi) h)))

theorem fixed_x (hx : c.Out x) (hi : Mask G c x i) (hf : Fixed G c x i) :
    G.red x (Hpos (J:=G) c i) := by
  have hi' := step_lt (step_lt hi.1)
  apply G.otherwise hx.1 (c.bound _ hi') (hx.2 _ hi')
  intro b
  have ne : i≠step m (step m i) := by
    have := hi.1
    have := c.long
    unfold step;split <;> split <;> omega
  exact hf _ ⟨hi',b⟩ ne (c.link _ hi')

/-- Choose the two bases in an order that permits the first contact
to be a second successor. -/
theorem ends_for (no : ¬ Has n (m+1) G.blue) (hx : c.Out x) (hy : c.Out y) (xy : x≠y) :
    ∃l r,c.Out l ∧ c.Out r ∧ l≠r ∧
      (∀i,Mask G c x i → Fixed G c x i → G.red l (Hpos (J:=G) c i)) ∧
      (∀a,After G c x a → G.red a r) := by
  by_cases q : ExceptionalBase G c x y
  · have stop : Stuck G c := fun ⟨z,_⟩ => no ⟨z⟩
    refine ⟨y,x,hy,hx,xy.symm,fun _ hi _ => (common_H hx no q hi).2,?_⟩
    rintro _ ⟨i,hi,rfl⟩
    exact G.rsymm _ _ (G.otherwise hx.1 (c.bound _ (step_lt hi.1)) (hx.2 _ (step_lt hi.1))
      (no_next c stop hx hi))
  refine ⟨x,y,hx,hy,xy,fun _ hi hf => fixed_x hx hi hf,?_⟩
  rintro _ ⟨i,hi,rfl⟩
  exact G.rsymm _ _ (G.otherwise hy.1 (c.bound _ (step_lt hi.1)) (hy.2 _ (step_lt hi.1))
    (fun b => q ⟨hy,i,hi,b⟩))


/-- The order puts all positions that can be displaced first.
For a fixed position, the second successor belonging to the next
fixed position is a valid connector. -/
def LocalCap (G : Game n) (c : Tour n m G.blue) (x r : Nat) :=
  ∀ C : Tour n m G.blue, ∀a, Replaces (J:=G) c C a x → InTour c a → G.red x a → Covered r (Mask G C a)

theorem local_cost (hx : c.Out x) (stop : Stuck G c) (cap : LocalCap G c x r)
    (hi : Mask G c x i) (off : ¬Fixed G c x i) :
    Covered r (Avoid G (Rest c (After G c x)) (c.v (step m i))) := by
  have witness : ∃j, Mask G c x j ∧ i≠j ∧ G.blue (Hpos (J:=G) c i) (c.v (step m j)) := by
    apply Classical.byContradiction;intro no
    exact off (fun j hj ne b => no ⟨_,hj,ne,b⟩)
  obtain ⟨j,hj,ne,e⟩ := witness
  obtain ⟨U,swap⟩ := displace c hx stop hi hj ne e
  apply restrict_cov (spokes_cov U (cap U _ swap ⟨_,step_lt hi.1,rfl⟩
    (G.otherwise hx.1 (c.bound _ (step_lt hi.1)) (hx.2 _ (step_lt hi.1)) (no_next c stop hx hi))))
  rintro v ⟨⟨hv,off⟩,no⟩
  exact ⟨swap.2.2.1 v hv (fun t => off ⟨i,hi,t.symm⟩),off_blue hi ⟨hv,off⟩ no⟩

theorem linked_arc (hx : c.Out x) (no : ¬ Has n (m+1) G.blue) (many : Picks D (Mask G c x))
    (top : ∀u,c.Out u → Covered D (Mask G c u))
    (cap : LocalCap G c x r) (le : D≤r) (wide : D+2*r+p≤m)
    (lo : 1≤p) (hi : p<D) (hy : c.Out y)
    (start : ∀i,Mask G c x i → Fixed G c x i → G.red y (Hpos (J:=G) c i)) :
    ∃a b,Arc G (InTour c) (D+p) a b ∧ G.red y a ∧ After G c x b := by
  classical
  let A := After G c x
  let V := Rest c A
  have stop : Stuck G c := fun ⟨z,_⟩ => no ⟨z⟩
  obtain ⟨R,_⟩ := regions_of c stop hx many
  have stock : Picks m (InTour c) := ⟨c.v,fun i h => ⟨i,h,rfl⟩,c.simple⟩
  have cv : Covered D A := (top _ hx).map (fun i => c.v (step m i))
  have rest : Picks (m-D) V := drop_set stock cv (by omega)
  obtain ⟨e,row,order⟩ := ordered_row (fun i => if Fixed G c x i then 1 else 0) many
  have up : ∀i j,i<j → j<D → Fixed G c x (e i) → Fixed G c x (e j) := by
    intro i j lt t a
    have := order i j lt t
    by_cases b : Fixed G c x (e j)
    · exact b
    rw [if_pos a,if_neg b] at this
    omega
  let F := fun i => Fixed G c x (e i)
  let f := fun i => c.v (step m (e i))
  have rf : Row A D f := by
    refine ⟨fun i h => ⟨_,row.mem _ h,rfl⟩,?_⟩
    intro i j h t eq
    have u := (row.mem _ h).1
    have v := (row.mem _ t).1
    exact row.inj _ _ h t (step_inj u v (c.simple _ _ (step_lt u) (step_lt v) eq))
  let before := fun i => if i=0 then y else f (i-1)
  let T := fun i v => V v ∧ G.red (f i) v ∧ G.red (before i) v
  let candidate := fun i => Hpos (J:=G) c (e (i+1))
  have fixed_ok : ∀i,i<p → F i → T i (candidate i) := by
    intro i h fi
    have t : i+1<D := by omega
    have g := up i (i+1) (by omega) t fi
    have pos := row.mem _ t
    refine ⟨twin c stop hx pos,fixed_red hx stop pos g (row.mem i (by omega))
        (fun eq => by have := row.inj _ _ t (show i<D by omega) eq;omega),?_⟩
    unfold before
    split
    · exact start _ pos g
    apply fixed_red hx stop pos g (row.mem (i-1) (by omega))
    intro eq
    have := row.inj (i+1) (i-1) t (by omega) eq
    omega
  have fixed_distinct : ∀i j,i<p → j<p → F i → F j → candidate i=candidate j → i=j := by
    intro i j h t _ _ eq
    have u : i+1<D := by omega
    have v : j+1<D := by omega
    have := row.inj _ _ u v (H_injective (G:=G) (c:=c)
      (row.mem _ u).1 (row.mem _ v).1 eq)
    omega
  have need : ∀i,i<p → ¬ F i → Picks p (T i) := by
    intro i h nf
    have left := local_cost hx stop cap (row.mem i (by omega)) nf
    have right : Covered r (Avoid G V (before i)) := by
      unfold before
      split
      · apply restrict_cov (spokes_cov c (show Covered r (Mask G c y) from by
          obtain ⟨a,b⟩ := top y hy
          exact ⟨a,by intro v h;obtain ⟨l,hl,e⟩ := b _ h;exact ⟨l,by omega,e⟩⟩))
        rintro v ⟨a,b⟩
        exact ⟨a.1,(G.cover _ _ hy.1 a.1.bd (hy.ne a.1)).resolve_left b⟩
      exact local_cost hx stop cap (row.mem (i-1) (by omega))
        (fun g => nf (up (i-1) i (by omega) (by omega) g))
    exact overlap rest left right (by omega)
  obtain ⟨g,rg,edges⟩ := finish_gaps T F candidate fixed_ok fixed_distinct need
  have gv : Row V p g := ⟨fun i h => (edges _ h).1,rg.inj⟩
  have path := arrivals R rf gv lo (by omega) (by
    intro i h
    refine ⟨(edges _ h).2.1,fun t => ?_⟩
    have l := (edges _ h).2.2
    rwa [show before i=f (i-1) from if_neg (by omega)] at l)
  have first := (edges _ lo).2.2
  obtain ⟨len,seq,members,links⟩ := path
  exact ⟨g 0,f (D-1),⟨len,seq,members.mapPred
    (by rintro _ (a|v);exact in_after a;exact v.1),links⟩,first,rf.mem _ (by omega)⟩

theorem middle_local (hx : c.Out x) (no : ¬ Has n (m+1) G.blue)
    (many : Picks D (Mask G c x)) (top : ∀u,c.Out u → Covered D (Mask G c u))
    (cap : LocalCap G c x r) (le : D≤r) (out : m+k≤n) (hk : 2≤k)
    (lo : D≤d) (hi : d+2≤2*D)
    (wide : 2*D+d+3≤m) (long : D+k+d≤m) (room : 2*r+d+1≤m) :
    Has n (2*k+d) G.red := by
  obtain ⟨y,hy,ne⟩ := has_extra (c.outsiders (k:=2) (by decide) (by omega)) (one_cover x) (by decide)
  obtain ⟨u,v,hu,hv,uv,first,last⟩ := ends_for no hx hy (Ne.symm ne)
  obtain ⟨a,b,path,ua,hb⟩ := linked_arc (p:=d+1-D) hx no many top cap le (by omega)
    (by omega) (by omega) hu first
  rw [show D+(d+1-D)=d+1 by omega] at path
  exact close_gap c hv hu uv.symm out hk top wide long path ua (last _ hb)
theorem middle_with_cap (hx : c.Out x) (no : ¬ Has n (m+1) G.blue)
    (many : Picks D (Mask G c x)) (top : ∀u,c.Out u → Covered D (Mask G c u))
    (cap : Cap G m r) (le : D≤r) (out : m+k≤n) (hk : 2≤k)
    (lo : D≤d) (hi : d+2≤2*D)
    (wide : 2*D+d+3≤m) (long : D+k+d≤m) (room : 2*r+d+1≤m) :
    Has n (2*k+d) G.red := by
  exact middle_local hx no many top (fun U a sw _ _ => cap U a sw.1) le out hk lo hi wide long room

#print axioms Degree.middle_local
#print axioms Degree.arrivals
#print axioms Degree.linked_arc
#print axioms Degree.middle_with_cap
end WildCycles.Degree
