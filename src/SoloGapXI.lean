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

theorem solo_fit
    (C : Board G A P V F L p B (w-(i-1+(l-1))) a b)
    (base : Fit G A P V F L 0 a b) (ha : A a) (hb : A b)
    (scale : w=p+1) (bound : B≤w+1)
    (ii : i=1 ∨ i=2) (ll : l=1 ∨ l=2)
    (all : j+(i-1+(l-1))=p)
    (xred : Picks (w-(i-1+(l-1))) (fun v => V v ∧ G.red x v))
    (yred : Picks (w-(i-1+(l-1))) (fun v => V v ∧ G.red y v)) :
    Fit G A P V F L j a b ∨
      (i=1 ∧ 1≤j ∧ Opened G A P V F L (j-1) b x) ∨
      (l=1 ∧ 1≤j ∧ Opened G A P V F L (j-1) a y) := by
  by_cases zero : j=0
  · subst j;exact .inl base
  by_cases good : Fit G A P V F L j a b
  · exact .inl good
  right;apply Classical.byContradiction;intro no
  have work : Fit G A P V F L (j-1) a b := by
    refine grow C ha hb base ?_
    intro z hz
    have := rectangle (by omega : 2≤p-z) (by omega : 3≤w-(i-1+(l-1))-z)
    omega
  obtain ⟨f,e,g,H,en⟩ := work
  have normal : ∃f e, Frame G A P V F L (j-1) f e g ∧ f 0=a ∧ f (L-1)=b := by
    rcases en with t|t
    · exact ⟨_,_,H,t⟩
    exact ⟨_,_,rev H,by simpa only [Nat.sub_zero] using t.2,by simpa only [Nat.sub_self] using t.1⟩
  obtain ⟨r,s,W,ra,rb⟩ := normal
  let t := if i=1 then 2 else 0
  let z := if l=1 then 2 else 0
  have ticket := terminal_jam (x:=x) (y:=y) (t:=t) (s:=z) C W ra rb ha hb
    (by rwa [show j-1+1=j by omega])
    (by
      by_cases direct : i=1
      · right;refine ⟨?_,fun h => no (.inl ⟨direct,by omega,h⟩)⟩
        rwa [show t+(j-1)=w-(i-1+(l-1)) by unfold t;rw [if_pos direct];omega]
      left;exact if_neg direct)
    (by
      by_cases direct : l=1
      · right;refine ⟨?_,fun h => no (.inr ⟨direct,by omega,h⟩)⟩
        rwa [show z+(j-1)=w-(i-1+(l-1)) by unfold z;rw [if_pos direct];omega]
      left;exact if_neg direct) (by omega) (by omega)
  rw [show w-(i-1+(l-1))-(j-1)=2 by omega] at ticket
  unfold t z at ticket
  rcases ii with rfl|rfl <;> rcases ll with rfl|rfl <;>
    simp only [↓reduceIte,Nat.reduceEqDiff] at ticket <;>
    first
    | rw [show p-(j-1)=1 by omega] at ticket;omega
    | rw [show p-(j-1)=2 by omega] at ticket;omega
    | rw [show p-(j-1)=3 by omega] at ticket;omega

theorem solo_gap
    (R : Regions G A V X D) (ac : Count D A)
    (pc : Count p P) (px : ∀u,P u → X u)
    (qx : ∀u,Q u → X u) (pq : Sep P Q) (hq : 1≤q) (scale : p+q=k) (lim : k≤D)
    (large : 4≤D) (pos : 1≤p) (kw : w=k) (one : q=1)
    (row : Row Q q f) (poor : ∀x y,Q x → Q y → x≠y → Common G V D x y)
    (left : Arm G A V (f 0) a z i) (right : Arm G A V (f (q-1)) b u l) (zu : z≠u) (ne : a≠b)
    (rich : ∀x,P x → ∀v,A v → G.red x v)
    (stock : ∀x,P x → Picks w (fun v => V v ∧ G.red x v))
    (pool : Covered B (Loose A V a b)) (bound : B≤w+2) (cut : Loose A V a b z)
    (extra : ∀y,Q y → Picks (w) (fun v => V v ∧ G.red y v)) :
    Has n (D+(2*k-1)) G.red := by
  have ii : i=1 ∨ i=2 := left.2.2.imp And.left And.left
  have ll : l=1 ∨ l=2 := right.2.2.imp And.left And.left
  have ap : Sep A P := fun _ h t => R.ax _ h (px _ t)
  let W := fun v => V v ∧ ¬(v=z ∨ v=u)
  by_cases short : p<i-1+(l-1)
  · apply join_return R px qx pq hq (by omega : 2*q≤2*k-1+2) large row poor left right zu
    have low : Fit G A P W (fun _ => False) ((D)+0) 0 a b :=
      base_fit (picks_mono ac.1 (by omega) (fun _ h => h))
        ⟨id,by intro i hi;omega,by intro i hi l hl;omega⟩ ap left.1 right.1 ne (by omega) (by omega)
    obtain ⟨g,rg,arc⟩ := frame_arc low (by omega) R.ba (fun _ t => R.bv _ t.1)
      (fun _ h => R.bx _ (px _ h)) (fun _ h t => R.av _ h t.1)
      (fun _ h t => R.vx _ t.1 (px _ h)) R.red rich
    exact ⟨0,g,by omega,rg,by rw [show D+(2*k-1)-(i-1+(q+(q-1))+(l-1))=D+0+0 by omega];exact arc⟩
  let F := fun v => Loose A V a b v ∧ v≠z
  have C : Board G A P W F (D+p) p (B-1) (w-(i-1+(l-1))) a b := by
    refine ⟨ac.sum pc ap,?_,ap,pool.erase cut,?_⟩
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
    intro v h apart
    have no : ¬Loose A V a b v := fun t => apart ⟨t,fun eq => h.2 (.inl eq)⟩
    have m : A (mate v) := Classical.byContradiction (fun e => no ⟨h.1,.inl e⟩)
    exact ⟨m,fun e => no ⟨h.1,.inr (.inl e)⟩,fun e => no ⟨h.1,.inr (.inr e)⟩,
      G.rsymm _ _ (G.pair (R.bv _ h.1) (R.ba _ m) (has_mate _)).1⟩

  have add : ∀y,Q y → Picks (w-(i-1+(l-1))) (fun v => W v ∧ G.red y v) := by
    intro y hy
    have ban := (arm_cov R left).add (arm_cov R right)
    apply picks_mono (drop_set (p:=w-(i-1+(l-1))) (extra _ hy) ban (by omega)) (Nat.le_refl _)
    rintro v ⟨h,no⟩
    refine ⟨⟨h.1,?_⟩,h.2⟩
    rintro (e|e)
    · exact no (.inl ⟨h.1,e⟩)
    exact no (.inr ⟨h.1,e⟩)
  let j := p-(i-1+(l-1))
  have order : j+(i-1+(l-1))=p := by unfold j;omega
  have left' : Arm G (fun t => A t ∨ P t) V (f 0) a z i := ⟨.inl left.1,left.2⟩
  have right' : Arm G (fun t => A t ∨ P t) V (f (q-1)) b u l := ⟨.inl right.1,right.2⟩
  rcases solo_fit C (base_fit ac.1 pc.1 ap left.1 right.1 ne (by omega) (by omega))
      left.1 right.1 (by omega) (by omega) ii ll order
      (add _ (row.mem 0 hq)) (add _ (row.mem (q-1) (by omega))) with done|openL|openR
  · exact general_join R px qx pq hq scale lim large row poor left' right' zu rich done order
  · obtain ⟨li,le,y,v,hy,hv,red,hit,fit⟩ := openL
    have lhs : Arm G (fun t => A t ∨ P t) V (f 0) y v 2 := ⟨hy,red,.inr ⟨rfl,hv.1,hit⟩⟩
    apply general_join (F:=F) (j:=j-1) R px qx pq hq scale lim large row poor
      lhs right' (fun e => hv.2 (.inr e)) rich _ (by omega)
    exact fit_change fit (fun _ h => ⟨h.1.1,fun t => t.elim h.2 (fun z => h.1.2 (.inr z))⟩)
  obtain ⟨li,le,y,v,hy,hv,red,hit,r,s,t,H,ends⟩ := openR
  have rhs : Arm G (fun t => A t ∨ P t) V (f (q-1)) y v 2 := ⟨hy,red,.inr ⟨rfl,hv.1,hit⟩⟩
  have fit : Fit G A P (fun z => W z ∧ z≠v) F (D+p) (j-1) a y :=
    ⟨_,_,_,H,ends.symm⟩
  apply general_join (F:=F) (j:=j-1) R px qx pq hq scale lim large row poor
    left' rhs (fun e => hv.2 (.inl e.symm)) rich _ (by omega)
  exact fit_change fit (fun _ h => ⟨h.1.1,fun t => t.elim (fun z => h.1.2 (.inl z)) h.2⟩)

end WildCycles.Track
