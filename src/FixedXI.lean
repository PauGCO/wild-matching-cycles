import ChainXI
import CliqueSum
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace WildCycles.Degree
open Split Critical
variable {n m k i j x y z u v s t a b d r p q w L D h : Nat} {G : Game n}
variable {P Q X A V : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}

variable {l : Nat}
section
variable {f u v : Nat → Nat}
-- A version of Split.stretch_pack retaining the first base.
theorem stretch_from (S : Pack G P V p j f u v) (ab : a<b) (bp : b<p)
    (openA : ¬Used u j a) (openB : ¬Used u j b)
    (hz : V z) (free : ¬Used v j z) (az : G.red (f a) z) (bz : G.red (f b) z) :
    ∃F u v,Pack G P V p (j+1) F u v ∧ F 0=f 0 := by
  let F := reverseV f (a+1) (b+1)
  let U := fun i => shiftGap a b (u i)
  have old : ∀i,i<j → u i≠a ∧ u i≠b ∧ u i+1<p :=
    fun i hi => ⟨fun e => openA ⟨_,hi,e⟩,fun e => openB ⟨_,hi,e⟩,S.gaps.mem _ hi⟩
  have move : Row (fun t => t+1<p) j U := by
    constructor
    · intro i hi;have := old i hi
      unfold U shiftGap;split <;> omega
    intro i l hi hl e
    have one := old i hi;have two := old l hl
    apply S.gaps.inj _ _ hi hl
    unfold U shiftGap at e
    split at e <;> split at e <;> omega
  have avail : ¬Used U j a := by
    rintro ⟨i,hi,e⟩
    have := old i hi;unfold U shiftGap at e;split at e <;> omega
  refine ⟨F,insertV U j a,insertV v j z,⟨S.row.reversal (by omega),
    move.insertV (by omega) (by omega) avail,S.ways.insertV (by omega) hz free,?_⟩,by unfold F reverseV;rw [if_neg (by omega)]⟩
  intro i hi
  by_cases lt : i<j
  · rw [show insertV U j a i=U i by unfold insertV;rw [if_pos lt],
      show insertV v j z i=v i by unfold insertV;rw [if_pos lt]]
    have oldi := old _ lt
    have edges := S.edge i lt
    by_cases inner : a<u i ∧ u i<b
    · have h1 : F (U i)=f (u i+1) := by
        unfold F U shiftGap reverseV
        rw [if_pos inner,if_pos (by omega),show a+1+(b+1)-1-(a+b-u i)=u i+1 by omega]
      have h2 : F (U i+1)=f (u i) := by
        unfold F U shiftGap reverseV
        rw [if_pos inner,if_pos (by omega),show a+1+(b+1)-1-(a+b-u i+1)=u i by omega]
      rw [h1,h2];exact edges.symm
    have h1 : F (U i)=f (u i) := by
      unfold F U shiftGap reverseV
      rw [if_neg inner,if_neg (by omega)]
    have h2 : F (U i+1)=f (u i+1) := by
      unfold F U shiftGap reverseV
      rw [if_neg inner,if_neg (by omega)]
    rw [h1,h2];exact edges
  rw [show i=j by omega,show insertV U j a j=a by simp [insertV],
    show insertV v j z j=z by simp [insertV]]
  unfold F reverseV
  rw [if_neg (by omega : ¬(a+1≤a ∧ a<b+1)),if_pos (by omega),
    show a+1+(b+1)-1-(a+1)=b by omega]
  exact ⟨az,bz⟩

end

/-- A forbidden adjacency for a single base is allowed. All other bases
have at least h contacts. The initial base may be prescribed. -/
theorem anchored_pack (stock : Picks D A) (ha : A a) (pos : 2≤D)
    (bound : Covered L V)
    (supply : ∀u,A u → u≠z → Picks h (fun t => V t ∧ G.red u t))
    (space : p≤D-1)
    (large : ∀j,j<p → L<j+(D-j-1)*(h-j)) :
    ∃f e g,Pack G A V D p f e g ∧ f 0=a := by
  induction p with
  | zero =>
    obtain ⟨b,hb,ab⟩ := has_extra stock (one_cover a) (by omega)
    obtain ⟨f,row,first,_⟩ := Bridge.ordering stock pos ha hb (Ne.symm ab)
    refine ⟨f,id,id,⟨row,?_,?_,?_⟩,first⟩
    all_goals first | exact ⟨by intro i hi;omega,by intro i j hi;omega⟩ | intro i hi;omega
  | succ p ih =>
    obtain ⟨f,e,g,S,first⟩ := ih (by omega) (fun i hi => large i (by omega))
    let P := fun i => i<D ∧ f i=z
    have low : Covered 1 P := by
      by_cases existsBad : ∃i,P i
      · obtain ⟨i,h⟩ := existsBad
        exact restrict_cov (one_cover i) (fun j t => S.row.inj j i t.1 h.1 (t.2.trans h.2.symm))
      exact ⟨id,fun i h => False.elim (existsBad ⟨i,h⟩)⟩
    let W := fun i => i<D ∧ ¬(Used e p i ∨ P i)
    let T := fun i t => V t ∧ G.red (f i) t ∧ ¬Used g p t
    have alive : Picks (D-p-1) W :=
      drop_set (show Picks D (fun i => i<D) from ⟨id,fun _ h => h,fun _ _ _ _ h => h⟩)
          ((used_cov e p).add low) (by omega)
    have enough : ∀i,W i → Picks (h-p) (T i) := by
      intro i hi
      have rich := supply _ (S.row.mem _ hi.1) (fun eq => hi.2 (.inr ⟨hi.1,eq⟩))
      by_cases big : p≤h
      · exact picks_mono (drop_set (p:=h-p) rich (used_cov g p) (by omega)) (Nat.le_refl _)
          (fun _ q => ⟨q.1.1,q.1.2,q.2⟩)
      exact ⟨id,by intro t ht;omega,by intro t b ht;omega⟩
    apply Classical.byContradiction
    intro no
    have cannot : ∀i j,W i → W j → i<j → Sep (T i) (T j) := by
      rintro i j hi hj lt t ⟨hv,iv,fr⟩ ⟨_,jv,_⟩
      obtain ⟨F,u,v,K,eq⟩ := stretch_from S lt hj.1 (fun h => hi.2 (.inl h))
        (fun h => hj.2 (.inl h)) hv fr iv jv
      exact no ⟨F,u,v,K,eq.trans first⟩
    have apart : ∀i j,W i → W j → i≠j → Sep (T i) (T j) := by
      intro i j hi hj ne
      rcases Nat.lt_or_gt_of_ne ne with l|l
      · exact cannot _ _ hi hj l
      exact (cannot _ _ hj hi l).flip
    have free : Picks ((D-p-1)*(h-p)) (fun v => V v ∧ ¬Used g p v) :=
      distinct_supply alive T enough apart (fun _ _ _ q => ⟨q.1,q.2.2⟩)
    have all := picks_join (W:=V) (P:=Used g p)
      ⟨g,fun _ h => ⟨_,h,rfl⟩,S.ways.inj⟩ free (fun _ a b => b.2 a)
      (by rintro _ ⟨i,hi,rfl⟩;exact S.ways.mem i hi) (fun _ h => h.1)
    obtain ⟨v,hv,miss⟩ := has_extra all bound (large p (by omega))
    exact miss hv

theorem pack_room (width : 3*d≤m) (many : d+5≤2*D) (top : D+j≤d) :
    m-D < j+(D-j-1)*((m-1)/2+1-D-j) := by
  have large := Nat.mul_le_mul_right ((m-1)/2+1-D-j) (by omega : 4≤D-j-1)
  by_cases five : 5≤D-j-1
  · have := Nat.mul_le_mul_right ((m-1)/2+1-D-j) five
    omega
  have tie : 2*D=d+5 ∧ d=D+j := by omega
  have odd : d=2*(D-3)+1 := by omega
  by_cases same : m=3*d
  · have eq : (m-1)/2=3*(D-3)+1 := by omega
    omega
  omega

theorem far_bound (inside : ∀u,A u → InTour c u) (stock : Picks D A) (hl : D≤m) :
    Covered (m-D) (Rest c A) := by
  apply (pick_or_cover _ _).resolve_left;intro over
  have total : Picks (D+(m-D+1)) (InTour c) :=
    picks_join stock over (fun _ h v => v.2 h) inside (fun _ v => v.1)
  have cap : Covered m (InTour c) := ⟨c.v,fun _ h => h⟩
  obtain ⟨v,h,t⟩ := has_extra total cap (by omega)
  exact t h

theorem high_supply (hx : c.Out x) (no : ¬ Has n (m+1) G.blue) (_p : Picks D (Mask G c x))
    (bound : Covered D (Mask G c x)) (two : 2≤D) (room : 2*D≤m) :
    ∃z,∀u,After G c x u → u≠z →
     Picks ((m-1)/2+1-D) (fun v => Rest c (After G c x) v ∧ G.red u v) := by
  let A := After G c x
  have cv : Covered D A := bound.map (fun i => c.v (step m i))
  have good : ∃z,∀u,A u → u≠z → Picks ((m-1)/2) (Pure G c u) := by
    by_cases bad : ∃u,A u ∧ ¬Picks ((m-1)/2) (Pure G c u)
    · obtain ⟨_,⟨i,hi,rfl⟩,low⟩ := bad
      have miss := (pick_or_cover ((m-1)/2-1) (Pure G c (c.v (step m i)))).resolve_left
        (by rwa [show (m-1)/2-1+1=(m-1)/2 by omega])
      refine ⟨c.v (step m i),?_⟩
      rintro _ ⟨j,hj,rfl⟩ e
      exact at_most_one_low c hx no hi hj (fun t => e (by rw [t])) miss
    exact ⟨0,fun u h _ => Classical.byContradiction (fun g => bad ⟨u,h,g⟩)⟩
  obtain ⟨z,hz⟩ := good
  refine ⟨z,?_⟩
  intro u hu ne
  apply picks_mono (drop_set (p:=(m-1)/2+1-D) (hz u hu ne) (cv.erase hu) (by omega)) (Nat.le_refl _)
  rintro v ⟨h,away⟩
  exact ⟨⟨h.1,fun v => away ⟨v,h.2.1.symm⟩⟩,h.2.2.1⟩


/-- This argument works on *any* blue cycle, with no restriction
on whether the unmatched vertex is present. -/
theorem middle_plain (hx : c.Out x) (no : ¬ Has n (m+1) G.blue) (p : Picks D (Mask G c x))
    (top : ∀u,c.Out u → Covered D (Mask G c u))
    (out : m+k≤n) (hk : 2≤k) (lo : D≤d) (big : d+5≤2*D)
    (wide : 2*D+d+3≤m) (long : D+k+d≤m) (length : 3*d≤m) :
    Has n (2*k+d) G.red := by
  let A := After G c x
  let V := Rest c A
  have stop : Stuck G c := fun ⟨z,_⟩ => no ⟨z⟩
  obtain ⟨R,_⟩ := regions_of c stop hx p
  have inside : ∀u,A u → InTour c u := fun _ h => in_after h
  have cv := far_bound inside R.size (by omega)
  obtain ⟨z,rich⟩ := high_supply hx no p (top _ hx) (by omega) (by omega)
  have last : ∀a,A a → G.red a x := by
    rintro _ ⟨i,hi,rfl⟩
    exact G.rsymm _ _ (G.otherwise hx.1 (c.bound _ (step_lt hi.1)) (hx.2 _ (step_lt hi.1))
      (no_next c stop hx hi))
  have make : ∀a,A a → ∀q,q≤d+1-D →
      ∃b g,A b ∧ Row V q g ∧ Arc G (fun t => A t ∨ Used g q t) (D+q) a b := by
    intro a ha q le
    obtain ⟨f,e,g,S,first⟩ := anchored_pack R.size ha (by omega) cv rich (by omega : q≤D-1)
      (fun j hj => pack_room length big (by omega))
    have links : ∀i,i+1<D → ¬Used e q i → G.red (f i) (f (i+1)) :=
      fun i hi _ => R.red _ _ (S.row.mem _ (by omega)) (S.row.mem _ hi)
        (fun eq => by have := S.row.inj i (i+1) (by omega) hi eq;omega)
    have path := chain S R.ba R.bv R.av links (by omega)
    rw [first] at path
    exact ⟨_,g,S.row.mem (D-1) (by omega),S.ways,path⟩
  obtain ⟨y,hy,yx⟩ := has_extra (c.outsiders (k:=2) (by decide) (by omega)) (one_cover x) (by decide)
  by_cases direct : ∃a,A a ∧ G.red y a
  · obtain ⟨a,ha,ya⟩ := direct
    obtain ⟨b,g,hb,gv,path⟩ := make a ha (d+1-D) (by omega)
    rw [show D+(d+1-D)=d+1 by omega] at path
    apply close_gap c hx hy (Ne.symm yx) out hk top wide long _ ya (last _ hb)
    obtain ⟨l,u,row,t⟩ := path
    exact ⟨l,u,row.mapPred (by
      rintro _ (h|⟨i,hi,rfl⟩)
      · exact inside _ h
      exact (gv.mem _ hi).1),t⟩
  have all : ∀v,V v → G.red y v := by
    intro v hv
    apply G.otherwise hy.1 hv.1.bd (hy.ne hv.1)
    intro blue
    obtain ⟨a,ha,off⟩ := has_extra R.size ((spokes_cov c (top y hy)).erase (x:=v) ⟨hv.1,blue⟩) (by omega)
    have u := inside _ ha
    exact off ⟨⟨u,(G.cover _ _ hy.1 u.bd (hy.ne u)).resolve_left
      (fun h => direct ⟨a,ha,h⟩)⟩,R.av.ne ha hv⟩
  obtain ⟨a,ha,ne⟩ := has_extra R.size (one_cover z) (by omega)
  obtain ⟨b,g,hb,gv,path⟩ := make a ha (d-D) (by omega)
  obtain ⟨v,⟨hv,av⟩,free⟩ := has_extra (rich a ha ne) (used_cov g (d-D)) (by omega)
  have head := Arc.one (G:=G) (P:=fun u => u=v) hv.1.bd rfl
  have arc := head.join path (by
    rintro _ rfl (h|h)
    · exact hv.2 h
    exact free h) (G.rsymm _ _ av)
  rw [show 1+(D+(d-D))=d+1 by omega] at arc
  apply close_gap c hx hy (Ne.symm yx) out hk top wide long _ (all _ hv) (last _ hb)
  obtain ⟨l,u,row,t⟩ := arc
  exact ⟨l,u,row.mapPred (by
    rintro _ (rfl|h|⟨i,hi,rfl⟩)
    · exact hv.1
    · exact inside _ h
    exact (gv.mem _ hi).1),t⟩

#print axioms Degree.stretch_from
#print axioms Degree.anchored_pack
#print axioms Degree.high_supply
#print axioms Degree.middle_plain
end WildCycles.Degree
