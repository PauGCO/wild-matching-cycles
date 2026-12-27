import ArmsXI
import NearFitXI
import OpenJoinXI
import TerminalFitXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem near_join (R : Regions G A V X D) (px : ∀u,P u → X u)
    (qx : ∀u,Q u → X u) (pq : Sep P Q) (hq : 1≤q) (scale : p+q=k) (lim : k≤D+r) (pr : r≤p)
    (large : 4≤D)
    (row : Row Q q f) (poor : ∀x y,Q x → Q y → x≠y → Common G V D x y)
    (left : Arm G (fun u => A u ∨ P u) V (f 0) a z i)
    (right : Arm G (fun u => A u ∨ P u) V (f (q-1)) b u l) (zu : z≠u)
    (rich : ∀x,P x → ∀v,A v → G.red x v)
    (fit : Fit G A P (fun v => V v ∧ ¬(v=z ∨ v=u)) F (D+p) j a b)
    (order : j+(i-1+(l-1))+r=p+1) : Has n (D+(2*k-r)) G.red := by
  obtain ⟨g,rg,body⟩ := frame_arc fit (by omega) R.ba (fun _ t => R.bv _ t.1)
    (fun _ h => R.bx _ (px _ h)) (fun _ h t => R.av _ h t.1)
    (fun _ h t => R.vx _ t.1 (px _ h)) R.red rich
  let Y := fun v => V v ∧ ¬Used g j v
  have Yx : Sep Y X := fun _ h => R.vx _ h.1
  have R' : Regions G A Y X D :=
    ⟨R.size,R.ba,fun _ t => R.bv _ t.1,R.bx,fun _ h t => R.av _ h t.1,R.ax,Yx,R.red⟩
  have av : Sep (fun v => A v ∨ P v) V := by
    rintro u (h|h) t
    · exact R.av _ h t
    exact R.vx _ t (px _ h)
  have cut : ∀ x a v i,Arm G (fun u => A u ∨ P u) V x a v i →
      Covered (i-1) (fun t => V t ∧ t=v) := by
    rintro _ _ v _ ⟨h,_,⟨rfl,rfl⟩|⟨rfl,_⟩⟩
    · exact ⟨id,by rintro _ ⟨t,rfl⟩;exact False.elim (av _ h t)⟩
    exact restrict_cov (one_cover v) (fun _ t => t.2)
  have ban := (used_cov g j).add ((cut _ _ _ _ left).add (cut _ _ _ _ right))
  let T := fun i v => (Y v ∧ v≠z ∧ v≠u) ∧ G.red (f i) v ∧ G.red (f (i+1)) v
  have stock : ∀t,t<q-1 → Picks (q-1) (T t) := by
    intro t ht
    have ne : f t≠f (t+1) := by
      intro e;have := row.inj t (t+1) (by omega) (by omega) e;omega
    have common := poor _ _ (row.mem t (by omega)) (row.mem (t+1) (by omega)) ne
    apply picks_mono (drop_set (p:=q-1) common ban (by omega)) (Nat.le_refl _)
    rintro v ⟨⟨hv,m⟩,free⟩
    exact ⟨⟨⟨hv,fun h => free (.inl h)⟩,fun e => free (.inr (.inl ⟨hv,e⟩)),
      fun e => free (.inr (.inr ⟨hv,e⟩))⟩,m⟩
  obtain ⟨v,rv,ok⟩ := finish_gaps (k:=q-1) T (fun _ => False) id
    (by intro i h bad;contradiction) (by intro i j hi hj bad;contradiction)
    (fun t h _ => stock _ h)
  have rowv : Row (fun v => Y v ∧ v≠z ∧ v≠u) (q-1) v :=
    ⟨fun _ h => (ok _ h).1,rv.inj⟩
  have path := weave f v (by omega : q-1<q) row rowv (fun _ h => R.bx _ (qx _ h))
    (fun _ h => R.bv _ h.1.1) (fun _ h t => Yx _ t.1 (qx _ h))
    (fun t ht => ⟨(ok t ht).2.1,G.rsymm _ _ (ok t ht).2.2⟩) (by intro t h q;omega)
  have left' : Arm G (fun u => A u ∨ P u) Y (f 0) a z i := by
    rcases left with ⟨h,t,hg|⟨v,e,k⟩⟩
    · exact ⟨h,t,.inl hg⟩
    exact ⟨h,t,.inr ⟨v,⟨e,by rintro ⟨l,h,rfl⟩;exact (rg.mem _ h).2 (.inl rfl)⟩,k⟩⟩
  have right' : Arm G (fun u => A u ∨ P u) Y (f (q-1)) b u l := by
    rcases right with ⟨h,t,hg|⟨v,e,k⟩⟩
    · exact ⟨h,t,.inl hg⟩
    exact ⟨h,t,.inr ⟨v,⟨e,by rintro ⟨l,h,rfl⟩;exact (rg.mem _ h).2 (.inr rfl)⟩,k⟩⟩
  obtain ⟨v,t,back,start,fin⟩ := open_side R' qx left' right' zu path
  have dis : Sep (fun v => (A v ∨ P v) ∨ Used g j v) (fun v => Q v ∨ Y v) := by
    rintro v ((h|h)|h) (t|t)
    · exact R.ax _ h (qx _ t)
    · exact R.av _ h t.1
    · exact pq _ h t
    · exact R.vx _ t.1 (px _ h)
    · obtain ⟨i,hi,rfl⟩ := h;exact R.vx _ (rg.mem _ hi).1 (qx _ t)
    exact t.2 h
  have done := (body.join back dis start).close (by omega) fin
  rwa [show D+p+j+(i-1+(q+(q-1))+(l-1))=D+(2*k-r) by omega] at done

theorem near_gap {H : Nat}
    (R : Regions G A V X D) (ac : Count D A)
    (pc : Count p P) (px : ∀u,P u → X u)
    (qx : ∀u,Q u → X u) (pq : Sep P Q) (hq : 2≤q) (room : q<D) (scale : p+q=k) (lim : k≤D+1)
    (large : 4≤D) (pos : r≤p) (kw : k+H=w+2*r)
    (low : 1≤r) (low' : r=1 → 1≤H)
    (margin : r+2≤q+H) (plus : r+2=q+H → 3≤r+H)
    (row : Row Q q f) (poor : ∀x y,Q x → Q y → x≠y → Common G V D x y)
    (left : Arm G A V (f 0) a z i) (right : Arm G A V (f (q-1)) b u l) (zu : z≠u) (ne : a≠b)
    (rich : ∀x,P x → ∀v,A v → G.red x v)
    (stock : ∀x,P x → Picks w (fun v => V v ∧ G.red x v))
    (pool : Covered B (Loose A V a b)) (bound : B≤w+q)
    (extra : ∀y,Q y → Picks (w+1) (fun v => V v ∧ G.red y v)) :
    Has n (D+(2*k-r)) G.red := by
  have ii : i=1 ∨ i=2 := left.2.2.imp And.left And.left
  have ll : l=1 ∨ l=2 := right.2.2.imp And.left And.left
  have ap : Sep A P := fun _ h t => R.ax _ h (px _ t)
  let W := fun v => V v ∧ ¬(v=z ∨ v=u)
  by_cases short : p+1<i-1+(l-1)+r
  · apply join_return R px qx pq (by omega) (by omega : 2*q≤2*k-r+2) large row poor left right zu
    have low : Fit G A P W (fun _ => False) (D+(p-1)) 0 a b :=
      base_fit (picks_mono ac.1 (by omega) (fun _ h => h))
        (picks_mono pc.1 (by omega) (fun _ t => t)) ap left.1 right.1 ne (by omega) (by omega)
    obtain ⟨g,rg,arc⟩ := frame_arc low (by omega) R.ba (fun _ t => R.bv _ t.1)
      (fun _ h => R.bx _ (px _ h)) (fun _ h t => R.av _ h t.1)
      (fun _ h t => R.vx _ t.1 (px _ h)) R.red rich
    exact ⟨0,g,by omega,rg,by rw [show D+(2*k-r)-(i-1+(q+(q-1))+(l-1))=D+(p-1)+0 by omega];exact arc⟩
  have C : Board G A P W (Loose A V a b) (D+p) p (B) (w-(i-1+(l-1))) a b := by
    refine ⟨ac.sum pc ap,?_,ap,pool,?_⟩
    · apply picks_mono pc.1 (Nat.le_refl _)
      intro v hv;refine ⟨hv,?_⟩
      by_cases small : w<i-1+(l-1)
      · exact ⟨id,by intro i hi;omega,by intro i hi;omega⟩
      have ban := (arm_cov R left).add (arm_cov R right)
      apply picks_mono (drop_set (p:=w-(i-1+(l-1))) (stock _ hv) ban (by omega)) (Nat.le_refl _)
      rintro t ⟨h,f⟩
      refine ⟨⟨h.1,?_⟩,h.2⟩
      rintro (e|e)
      · exact f (.inl ⟨h.1,e⟩)
      exact f (.inr ⟨h.1,e⟩)
    intro v h no
    have m : A (mate v) := Classical.byContradiction (fun e => no ⟨h.1,.inl e⟩)
    exact ⟨m,fun e => no ⟨h.1,.inr (.inl e)⟩,fun e => no ⟨h.1,.inr (.inr e)⟩,
      G.rsymm _ _ (G.pair (R.bv _ h.1) (R.ba _ m) (has_mate _)).1⟩

  have add : ∀y,Q y → Picks (w+1-(i-1+(l-1))) (fun v => W v ∧ G.red y v) := by
    intro y hy
    have ban := (arm_cov R left).add (arm_cov R right)
    apply picks_mono (drop_set (p:=w+1-(i-1+(l-1))) (extra _ hy) ban (by omega)) (Nat.le_refl _)
    rintro v ⟨h,no⟩
    refine ⟨⟨h.1,?_⟩,h.2⟩
    rintro (e|e)
    · exact no (.inl ⟨h.1,e⟩)
    exact no (.inr ⟨h.1,e⟩)
  let j := p+1-(i-1+(l-1)+r)
  have order : j+(i-1+(l-1))+r=p+1 := by unfold j;omega
  have left' : Arm G (fun t => A t ∨ P t) V (f 0) a z i := ⟨.inl left.1,left.2⟩
  have right' : Arm G (fun t => A t ∨ P t) V (f (q-1)) b u l := ⟨.inl right.1,right.2⟩
  rcases near_fit (r:=r) (H:=H) (q:=q) C (base_fit ac.1 pc.1 ap left.1 right.1 ne (by omega) (by omega))
      left.1 right.1 (by omega) low low' margin plus bound ii ll order
      (add _ (row.mem 0 (by omega))) (add _ (row.mem (q-1) (by omega))) with done|openL|openR
  · exact near_join R px qx pq (by omega) scale (by omega) pos large row poor left' right' zu rich done order
  · obtain ⟨li,le,y,v,hy,hv,red,hit,fit⟩ := openL
    have lhs : Arm G (fun t => A t ∨ P t) V (f 0) y v 2 := ⟨hy,red,.inr ⟨rfl,hv.1,hit⟩⟩
    apply near_join (F:=Loose A V a b) (j:=j-1) R px qx pq (by omega) scale (by omega) pos large row poor
      lhs right' (fun e => hv.2 (.inr e)) rich _ (by omega)
    exact fit_change fit (fun _ h => ⟨h.1.1,fun t => t.elim h.2 (fun z => h.1.2 (.inr z))⟩)
  obtain ⟨li,le,y,v,hy,hv,red,hit,r,s,t,H,ends⟩ := openR
  have rhs : Arm G (fun t => A t ∨ P t) V (f (q-1)) y v 2 := ⟨hy,red,.inr ⟨rfl,hv.1,hit⟩⟩
  have fit : Fit G A P (fun z => W z ∧ z≠v) (Loose A V a b) (D+p) (j-1) a y :=
    ⟨_,_,_,H,ends.symm⟩
  apply near_join (F:=Loose A V a b) (j:=j-1) R px qx pq (by omega) scale (by omega) pos large row poor
    left' rhs (fun e => hv.2 (.inl e.symm)) rich _ (by omega)
  exact fit_change fit (fun _ h => ⟨h.1.1,fun t => t.elim (fun z => h.1.2 (.inl z)) h.2⟩)

end WildCycles.Track
