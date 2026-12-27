import NearGapXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem tight_ends
    (R : Regions G A V X D) (ac : Count D A) (vc : Count (D+w) V)
    (miss : ∀u,X u → Covered D (Missing G A V u))
    (only : ∀u v,A u → A v → u≠v → ¬G.blue u v)
    (large : 4≤D)
    (qc : Count q Q) (qx : ∀u,Q u → X u) (pos : 2≤q)
    (off : ∀u,A u → ¬V (mate u) → Q (mate u) ∧ G.red (mate u) u) :
    ∃f a b z u i l,Row Q q f ∧ a≠b ∧ z≠u ∧
      Arm G A V (f 0) a z i ∧ Arm G A V (f (q-1)) b u l ∧
      Covered (w+q) (Loose A V a b) := by
  let Z := fun u => A u ∧ ¬V (mate u)
  have cost : Covered q Z := by
    apply restrict_cov (qc.2.map mate)
    exact fun u h => ⟨mate u,(off u h.1 h.2).1,mate_back _⟩
  rcases pick_or_cover 1 Z with two|one
  · obtain ⟨a,b,ha,hb,ab⟩ := two_points two (by omega)
    obtain ⟨x,xa⟩ := off a ha.1 ha.2
    obtain ⟨y,yb⟩ := off b hb.1 hb.2
    obtain ⟨f,row,left,right⟩ := ends_row qc.1 pos x y (fun e => ab (mate_inj e))
    obtain ⟨e,_,cap,pool⟩ := free_count ac vc cost
    have cheap : Covered (w+q) (Loose A V a b) := by
      apply restrict_cov (pool.2.weaken cap)
      rintro v ⟨h,no|t|t⟩
      · exact ⟨h,no⟩
      · exact False.elim (ha.2 (by rw [←t,mate_back];exact h))
      exact False.elim (hb.2 (by rw [←t,mate_back];exact h))
    refine ⟨f,a,b,a,b,1,1,row,ab,ab,?_,?_,cheap⟩
    · rw [left];exact ⟨ha.1,xa,.inl ⟨rfl,rfl⟩⟩
    rw [right];exact ⟨hb.1,yb,.inl ⟨rfl,rfl⟩⟩
  rcases pick_or_cover 0 Z with sing|none
  · obtain ⟨a,ha⟩ := first_at sing (by omega)
    obtain ⟨x,xa⟩ := off a ha.1 ha.2
    obtain ⟨y,hy,ne⟩ := has_extra qc.1 (one_cover (mate a)) (by omega)
    obtain ⟨f,row,left,right⟩ := ends_row qc.1 pos x hy (Ne.symm ne)
    have trip : Picks 3 (fun b => A b ∧ V (mate b)) := by
      apply picks_mono (drop_set (p:=3) ac.1 one (by omega)) (Nat.le_refl _)
      exact fun _ t => ⟨t.1,Classical.byContradiction (fun u => t.2 ⟨t.1,u⟩)⟩
    obtain ⟨b,z,l,ba,arm,bz⟩ := arm_small R large trip (miss _ (qx _ hy)) a
    obtain ⟨e,_,cap,pool⟩ := free_count ac vc one
    have cheap : Covered (w+q) (Loose A V a b) := by
      apply restrict_cov ((pool.2.add (one_cover (mate b))).weaken (by omega : e+1≤w+q))
      rintro v ⟨h,no|t|t⟩
      · exact .inl ⟨h,no⟩
      · exact False.elim (ha.2 (by rw [←t,mate_back];exact h))
      exact .inr (by rw [←t,mate_back])
    refine ⟨f,a,b,a,z,1,l,row,ba.symm,?_,?_,?_,cheap⟩
    · intro e
      rcases bz with h|h
      · exact ba (h.symm.trans e.symm)
      exact only _ _ arm.1 ha.1 ba (by
        have edge := (G.pair (R.ba _ arm.1) (by rw [←h,←e];exact R.ba _ ha.1) (has_mate b)).2
        rwa [←h,←e] at edge)
    · rw [left];exact ⟨ha.1,xa,.inl ⟨rfl,rfl⟩⟩
    rwa [right]
  obtain ⟨f,row,a,b,z,u,i,l,ab,zu,left,right⟩ :=
    choose_ends R only miss large qx qc.1 (by omega) (fun _ => qc.2) off
  exact ⟨f,a,b,z,u,i,l,row,ab,zu,left,right,(lock_count ac vc none a b).weaken (by omega)⟩

theorem abundant {U : Nat}
    (R : Regions G A V c.Out D) (ac : Count D A) (vc : Count (D+w) V)
    (miss : ∀u,c.Out u → Covered D (Missing G A V u))
    (only : ∀u v,A u → A v → u≠v → ¬G.blue u v)
    (lim : k≤D+1) (upper : 2≤r → k≤D) (large : 5≤D)
    (size : n=m+k) (hk : 4≤k) (low : 1≤r) (low' : r=1 → 1≤U) (gk : r<k)
    (rate : k+U=w+2*r) (qc : Count L Q) (pl : 2≤L) (room : L<D) (short : L<k)
    (margin : L+r≤k → r+2≤L+U ∧ (r+2=L+U → 3≤r+U))
    (qx : ∀u,Q u → c.Out u)
    (off : ∀u,A u → ¬V (mate u) → Q (mate u) ∧ G.red (mate u) u)
    (rich : ∀x,c.Out x → ¬Q x → ∀v,A v → G.red x v)
    (poor : ∀x y,Q x → Q y → x≠y → Common G V D x y)
    (extra : ∀y,Q y → Picks (w+1) (fun v => V v ∧ G.red y v)) :
    Has n (D+(2*k-r)) G.red := by
  let P := fun u => c.Out u ∧ ¬Q u
  let h := (2*k-r)/2+1
  obtain ⟨q,le,pc,cap⟩ := upto Q h
  have small : q<k := Nat.lt_of_le_of_lt (count_le pc qc.2) short
  have big : k+q≤2*k-r → q≠h := by unfold h;omega
  have limq : 2*q≤2*k-r+2 := by unfold h at le;omega
  have full : q=1 → Covered q Q := fun v => cap.resolve_left (by unfold h;omega)
  have pos : 1≤q := by
    by_cases lo : q=0
    · obtain ⟨v,hv⟩ := first_at qc.1 (by omega)
      obtain ⟨_,u⟩ := cap.resolve_left (by unfold h;omega)
      obtain ⟨i,hi,_⟩ := u _ hv;omega
    omega
  obtain ⟨f,row,ends⟩ := choose_ends R only miss (by omega) qx pc pos full off
  have xc : Count k c.Out := ⟨c.outsiders (by omega) (by omega),c.outside_cover (by omega)⟩
  have px : ∀u,P u → c.Out u := fun _ h => h.1
  have pq : Sep P Q := fun _ t p => t.2 p
  have good : ∀x,P x → ∀v,A v → G.red x v := fun _ h => rich _ h.1 h.2
  by_cases tall : k+q≤2*k-r
  · have cv := cap.resolve_left (big tall)
    have fullP : Count (k-q) P := (show Count (q+(k-q)) c.Out by
      rw [show q+(k-q)=k by omega];exact xc).split ⟨pc,cv⟩ qx
    have stock : ∀x,P x → Picks w (fun v => V v ∧ G.red x v) := by
      intro x h
      apply picks_mono (drop_set (p:=w) vc.1 (miss _ h.1) (by omega)) (Nat.le_refl _)
      exact fun _ t => ⟨t.1,Classical.byContradiction (fun u => t.2 ⟨.inr t.1,u⟩)⟩
    have same : q=L := Nat.le_antisymm (count_le pc qc.2) (count_le qc.1 cv)
    subst L
    obtain ⟨a1,a2⟩ := margin (by omega)
    obtain ⟨f,a,b,z,v,i,l,row,ab,zu,left,right,pool⟩ := tight_ends R ac vc miss only (by omega) qc qx pl off
    exact near_gap R ac fullP px qx pq pl room (by omega) lim (by omega) (by omega) rate low low'
      a1 a2 row poor left right zu ab good stock pool (by omega) extra
  have avail : Picks (min (k-q) (2*k-r+1-2*q)) P := by
    rcases cap with done|cv
    · unfold h at done;exact ⟨id,by intro i hi;omega,by intro i hi s hs;omega⟩
    exact drop_set xc.1 cv (by omega)
  obtain ⟨a,b,z,u,i,l,ab,zu,left,right⟩ := ends
  exact join_return R px qx pq pos limq (by omega) row poor left right zu
    (finish_body R avail px left right ab good (upper (by omega)) (.inl large) (by omega) limq small)

#print axioms Track.abundant

theorem near_ring {U : Nat}
    (H : PairedRing (G:=G) c) (hx : c.Out x) (no : ¬ Has n (m+1) G.blue)
    (many : Picks D (Mask G c x)) (top : ∀u,c.Out u → Covered D (Mask G c u))
    (lim : k≤D+1) (upper : 2≤r → k≤D) (large : 5≤D)
    (low : 1≤r) (low' : r=1 → 1≤U) (gk : r<k)
    (rate : k+U=m-2*D+2*r) (hk : 4≤k)
    (qc' : Count L (ExceptionalBase G c x)) (pl : 2≤L) (room : L<D)
    (margin : L+r≤k → r+2≤L+U ∧ (r+2=L+U → 3≤r+U))
    (size : n=m+k) (half : 2*D≤m)  :
    Has n (D+(2*k-r)) G.red := by
  let A := After G c x
  let V := Rest c A
  let Q := ExceptionalBase G c x
  let w := m-2*D
  have stop : Stuck G c := fun ⟨d,_⟩ => no ⟨d⟩
  obtain ⟨R,only⟩ := regions_of c stop hx many
  have miss : ∀u,c.Out u → Covered D (Missing G A V u) := by
    intro u hu;apply restrict_cov (missed hu (top _ hu))
    exact fun _ t => ⟨t.1.elim in_after (fun l => l.1),t.2⟩
  have ac : Count D A := ⟨R.size,(top _ hx).map (fun i => c.v (step m i))⟩
  have vc : Count (D+w) V := by
    have ring : Count (D+(D+w)) (InTour c) := by
      rw [show D+(D+w)=m by unfold w;omega]
      exact ⟨⟨c.v,fun i h => ⟨i,h,rfl⟩,c.simple⟩,c.v,fun _ e => e⟩
    exact ring.split ac (fun _ h => in_after h)
  have xc : Count k c.Out := ⟨c.outsiders (by omega) (by omega),c.outside_cover (by omega)⟩
  have off : ∀a,A a → ¬V (mate a) → Q (mate a) ∧ G.red (mate a) a := by
    intro a ha gone
    have z : mate a<n := by obtain ⟨i,h,rfl⟩ := in_after ha;exact H i h
    have edge := G.pair (R.ba _ ha) z (has_mate _)
    have old : ¬A (mate a) := fun h => only _ _ ha h (has_mate _).2 edge.2
    have out : c.Out (mate a) := ⟨z,fun i hi e => gone ⟨⟨i,hi,e.symm⟩,old⟩⟩
    obtain ⟨i,hi,eq⟩ := ha
    exact ⟨⟨out,i,hi,by rw [eq];exact G.bsymm _ _ edge.2⟩,G.rsymm _ _ edge.1⟩
  have rich : ∀y,c.Out y → ¬Q y → ∀a,A a → G.red y a := by
    rintro y hy ok _ ⟨i,hi,rfl⟩
    exact G.otherwise hy.1 (c.bound _ (step_lt hi.1)) (hy.2 _ (step_lt hi.1))
      (fun b => ok ⟨hy,i,hi,b⟩)
  have mv : m=2*D+w := by unfold w;omega


  have thin : Covered (k-1) Q := by
    apply restrict_cov (xc.2.erase hx)
    rintro y ⟨oy,i,hi,b⟩
    exact ⟨oy,fun e => no_next c stop hx hi (e ▸ b)⟩
  have qx : ∀u,Q u → c.Out u := fun _ h => h.1
  apply abundant R ac vc miss only lim upper large size hk low low' gk (by omega) qc' pl room
    (by have := count_le qc'.1 thin;omega) margin qx off rich
  · intro y z hy hz _
    obtain ⟨f,mem,inj⟩ := many
    refine ⟨fun i => Hpos (J:=G) c (f i),?_,?_⟩
    · intro i hi
      have l := common_H hx no hy (mem i hi)
      exact ⟨l.1,l.2,(common_H hx no hz (mem i hi)).2⟩
    intro i j hi hj e
    exact inj _ _ hi hj (H_injective (G:=G) (c:=c) (mem _ hi).1 (mem _ hj).1 e)
  exact fun _ h => reliable_count h (by omega) (top _ hx) (top _ h.1) (by omega)

#check near_ring
#print axioms Track.near_ring
end WildCycles.Track
