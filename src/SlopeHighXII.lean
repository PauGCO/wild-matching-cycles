import TwoSlackXII
set_option autoImplicit false
set_option maxHeartbeats 6200000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}

variable {F : Nat → Prop} {e : Nat → Nat}

theorem double_arm_rise {U : Nat}
    (no : ¬ Has n (m+1) G.blue) (ring : ∀v,V v → InTour c v)
    (R : Regions G A V c.Out D) (ac : Count D A) (vc : Count (D+w) V)
    (pc : Count (k-q) P) (px : ∀u,P u → c.Out u)
    (top : ∀u,c.Out u → Covered D (Mask G c u))
    (mates : Covered q (fun u => A u ∧ ¬V (mate u)))
    (ha : A a) (hb : A b) (ne : a≠b)
    (rich : ∀x,P x → ∀v,A v → G.red x v)
    (iso : ∀a,A a → ¬(A (mate a) ∨ P (mate a)))
    (scale : k+U=w+2*r) (four : 4≤U) (five : U≤5)
    (hq : 1≤q) (lim : k≤D) (size : n=m+k) (mv : m=2*D+w)
    (slope : k+r≤D+5) (order : j+q+r+1=k) (pos : 0<j)
    (need : U+q<r+3) :
    ∃g,Row (fun v => V v ∧ ¬(v=mate a ∨ v=mate b)) j g ∧
      Arc G (fun v => (A v ∨ P v) ∨ Used g j v) (D+(k-q)+j) b a := by
  let B := r+3-(U+q)
  have posB : 0<B := by unfold B;omega
  have ap : Sep A P := fun _ h t => R.ax _ h (px _ t)
  have dense : m<3*(D+w-1-j) := by omega
  obtain ⟨E,low,high,ec⟩ := free_count ac vc mates
  by_cases extra : Picks B (Later P)
  · obtain ⟨W,sz,mw,wp⟩ := reserve_pairs extra
    have pcost := count_le (picks_mono (Q:=P) sz.1 (Nat.le_refl _) wp) pc.2
    have stock : Picks (k-q-2*B) (fun x => P x ∧ ¬W x ∧ Picks w (fun v => V v ∧ G.red x v)) := by
      apply picks_mono (drop_set (p:=k-q-2*B) pc.1 sz.2 (by omega)) (Nat.le_refl _)
      rintro x ⟨h,hw⟩
      refine ⟨h,hw,?_⟩
      apply picks_mono (drop_set (p:=w) vc.1 (missed (px _ h) (top _ (px _ h))) (by omega)) (Nat.le_refl _)
      exact fun _ t => ⟨t.1,Classical.byContradiction (fun u => t.2 ⟨ring _ t.1,u⟩)⟩
    refine guard_finish no ring R ac vc pc px ha hb sz mw wp rich
      (guard_start R ac pc px ec.2 ha hb ne (by omega) (by omega) mw wp stock ?_) (by omega) dense
    intro i hi
    have t : 2≤w-2-i ∧ q+2≤k-q-2*B-i := by unfold B at *;omega
    have f := Nat.mul_le_mul_right (w-2-i) (show (q+1)+1≤k-q-2*B-i by omega)
    have big := Nat.mul_le_mul_left (q+1) t.1
    rw [Nat.add_mul,Nat.one_mul] at f
    omega
  have count : D+(k-q)=(n+1)/2+(B-1) := by unfold B;omega
  have bd : ∀u,A u ∨ P u → u<2*((n+1)/2) := by
    intro v h
    have : v<n := h.elim (R.ba _) (fun t => (px _ t).1)
    omega
  have pairs := pair_stock (j:=B-1) ac.1 pc.1 ap bd iso (by omega)
  obtain ⟨W,sz,mw,wp⟩ := reserve_pairs pairs
  have stock := few_contacts ring R ac vc pc px top ec mw wp iso count
    (by rwa [show B-1+1=B by omega])
  refine guard_finish no ring R ac vc pc px ha hb sz mw wp rich
    (guard_start R ac pc px ec.2 ha hb ne (by omega) (by omega) mw wp stock ?_) (by omega) dense
  intro i hi
  have t : i+2≤w+1-2 := by unfold B at *;omega
  have big := Nat.mul_le_mul_left (E-i) (show 2≤w+1-2-i by omega)
  omega

theorem paired_return_rise {U : Nat}
    (no : ¬ Has n (m+1) G.blue) (ring : ∀v,V v → InTour c v)
    (R : Regions G A V c.Out D) (ac : Count D A) (vc : Count (D+w) V)
    (pc : Count (k-q) P) (px : ∀u,P u → c.Out u)
    (top : ∀u,c.Out u → Covered D (Mask G c u))
    (mates : Covered q (fun u => A u ∧ ¬V (mate u)))
    (rich : ∀x,P x → ∀v,A v → G.red x v)
    (stock : ∀x,P x → Picks w (fun v => V v ∧ G.red x v))
    (iso : ∀a,A a → ¬(A (mate a) ∨ P (mate a)))
    (scale : k+U=w+2*r) (four : 4≤U) (five : U≤5)
    (hq : 1≤q) (lim : k≤D) (size : n=m+k) (mv : m=2*D+w)
    (slope : k+r≤D+5) (need : U+q<r+3)
    (tall : k+q≤2*k-r) (rr : U≤r) (large : 5≤D)
    (left : Arm G A V x a (mate a) 2) (right : Arm G A V y b (mate b) 2) (ne : a≠b) :
    ∃j g,j+q+1≤D ∧ Row (fun v => V v ∧ ¬(v=mate a ∨ v=mate b)) j g ∧
      Arc G (fun v => (A v ∨ P v) ∨ Used g j v)
        (D+(2*k-r)-(2-1+(q+(q-1))+(2-1))) b a := by
  by_cases short : 2*k-r≤k+q+1
  · exact plain_path R ac vc mates pc px left right ne rich stock lim large hq tall (by omega)
      (by omega) (by intro s j h l;omega)
  let j := k-(q+r+1)
  obtain ⟨g,h,bg⟩ := double_arm_rise (j:=j) no ring R ac vc pc px top mates left.1 right.1 ne
     rich iso scale four five hq lim size mv slope (by unfold j;omega) (by unfold j;omega) need
  exact ⟨j,g,by unfold j;omega,h,by rw [show D+(2*k-r)-(2-1+(q+(q-1))+(2-1))=D+(k-q)+j by unfold j;omega];exact bg⟩

theorem late_split_rise {U : Nat}
    (no : ¬ Has n (m+1) G.blue) (ring : ∀v,V v → InTour c v)
    (R : Regions G A V c.Out D) (ac : Count D A) (vc : Count (D+w) V)
    (top : ∀u,c.Out u → Covered D (Mask G c u))
    (miss : ∀u,c.Out u → Covered D (Missing G A V u))
    (only : ∀u v,A u → A v → u≠v → ¬G.blue u v)
    (lim : k≤D) (large : 5≤D)
    (scale : k+U=w+2*r) (four : 4≤U) (five : U≤5)
    (size : n=m+k) (mv : m=2*D+w) (slope : k+r≤D+5) (rr : U≤r) (gk : r<k)
    (qx : ∀u,Q u → c.Out u) (some : ∃u,Q u)
    (off : ∀u,A u → ¬V (mate u) → Q (mate u) ∧ G.red (mate u) u)
    (rich : ∀x,c.Out x → ¬Q x → ∀v,A v → G.red x v)
    (poor : ∀x y,Q x → Q y → x≠y → Common G V D x y)
    (arms : ∀h,h+2≤D → Covered h (Unclaimed A V) → ∀x,Q x → Supply G A V x) :
    Has n (D+(2*k-r)) G.red := by
  let P := fun u => c.Out u ∧ ¬Q u
  let h := (2*k-r)/2+1
  obtain ⟨q,le,pc,cap⟩ := upto Q h
  have small : q<k := by unfold h at le;omega
  have big : k+q≤2*k-r → q≠h := by unfold h;omega
  have limq : 2*q≤2*k-r+2 := by unfold h at le;omega
  have full : q=1 → Covered q Q := fun v => cap.resolve_left (by unfold h;omega)
  have pos : 1≤q := by
    by_cases lo : q=0
    · obtain ⟨v,hv⟩ := some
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
    have cost : Covered q (fun u => A u ∧ ¬V (mate u)) := by
      apply restrict_cov (cv.map mate)
      exact fun u t => ⟨mate u,(off u t.1 t.2).1,mate_back _⟩
    have stock : ∀x,P x → Picks w (fun v => V v ∧ G.red x v) := by
      intro x h
      apply picks_mono (drop_set (p:=w) vc.1 (miss _ h.1) (by omega)) (Nat.le_refl _)
      exact fun _ t => ⟨t.1,Classical.byContradiction (fun u => t.2 ⟨.inr t.1,u⟩)⟩
    by_cases easy : r+3≤U+q
    · obtain ⟨a,b,z,u,i,l,ab,zu,left,right⟩ := ends
      have ii : i=1 ∨ i=2 := left.2.2.imp And.left And.left
      have ll : l=1 ∨ l=2 := right.2.2.imp And.left And.left
      exact join_return R px qx pq pos limq (by omega) row poor left right zu
        (plain_path R ac vc cost fullP px left right ab good stock lim large pos tall (by omega)
          gk (fun _ _ ord inc => soft_cost scale four rr (by omega) easy ord inc))
    have iso : ∀a,A a → ¬(A (mate a) ∨ P (mate a)) := by
      intro a ha
      rintro (v|v)
      · exact only _ _ ha v (has_mate _).2 (G.pair (R.ba _ ha) (R.ba _ v) (has_mate _)).2
      exact v.2 (off a ha (fun h => R.vx _ h v.1)).1
    obtain ⟨E,_,eh,ec⟩ := free_count ac vc cost
    have supply := arms E (by omega) ec.2
    obtain ⟨a,b,ab,left,right⟩ := take_arms R (supply _ (row.mem 0 pos)) (supply _ (row.mem (q-1) (by omega)))
    exact join_return R px qx pq pos limq (by omega) row poor left right (fun e => ab (mate_inj e))
      (paired_return_rise no ring R ac vc fullP px top cost good stock iso scale four five pos lim
        size mv slope (by omega) tall rr large left right ab)
  have avail : Picks (min (k-q) (2*k-r+1-2*q)) P := by
    rcases cap with done|cv
    · unfold h at done;exact ⟨id,by intro i hi;omega,by intro i hi s hs;omega⟩
    exact drop_set xc.1 cv (by omega)
  obtain ⟨a,b,z,u,i,l,ab,zu,left,right⟩ := ends
  exact join_return R px qx pq pos limq (by omega) row poor left right zu
    (finish_body R avail px left right ab good lim (.inl large) (by omega) limq small)

theorem hard_ring_rise {U : Nat}
    (H : PairedRing (G:=G) c) (hx : c.Out x) (no : ¬ Has n (m+1) G.blue)
    (many : Picks D (Mask G c x)) (top : ∀u,c.Out u → Covered D (Mask G c u))
    (lim : k≤D) (large : 5≤D)
    (scale : k+U=m-2*D+2*r) (four : 4≤U) (five : U≤5)
    (size : n=m+k) (half : 2*D≤m) (slope : k+r≤D+5) (rr : U≤r) (gk : r<k) :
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
  have xc := c.outsiders (k:=k) (by omega) (by omega)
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
  by_cases some : ∃u,Q u
  · apply late_split_rise no (fun _ z => z.1) R ac vc top miss only lim large scale four five
      size mv slope rr gk (fun _ h => h.1) some off rich
    · intro y z hy hz _
      obtain ⟨f,mem,inj⟩ := many
      refine ⟨fun i => Hpos (J:=G) c (f i),?_,?_⟩
      · intro i hi
        have l := common_H hx no hy (mem i hi)
        exact ⟨l.1,l.2,(common_H hx no hz (mem i hi)).2⟩
      intro i j hi hj e
      exact inj _ _ hi hj (H_injective (G:=G) (c:=c) (mem _ hi).1 (mem _ hj).1 e)
    exact fun _ space pool _ h => tap hx no h many pool space
  have isolated : ∀a,A a → V (mate a) := by
    intro a ha
    exact Classical.byContradiction (fun u => some ⟨_,(off _ ha u).1⟩)
  have clean : ∀y,c.Out y → Sep (Mask G c y) (Shifted m (Mask G c x)) := by
    rintro y oy _ b ⟨i,hi,rfl⟩
    exact some ⟨y,oy,i,hi,b.2⟩
  obtain ⟨y,hy,sy⟩ := empty_side R no hx many xc (by omega) (by omega) (fun _ z => z.1) isolated clean
  apply late_split_rise (Q:=fun v => v=y) no (fun _ z => z.1) R ac vc top miss only lim large scale four five
    size mv slope rr gk (by rintro _ rfl;exact hy) ⟨y,rfl⟩
  · exact fun a h u => False.elim (u (isolated a h))
  · exact fun y h _ => rich y h (fun t => some ⟨_,t⟩)
  · rintro _ _ rfl rfl ne;exact False.elim (ne rfl)
  rintro _ _ _ _ rfl;exact sy

#print axioms Track.double_arm_rise
#print axioms Track.paired_return_rise
#print axioms Track.late_split_rise
#print axioms Track.hard_ring_rise
end WildCycles.Track
