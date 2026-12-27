import TerminalFitXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}


theorem first_gap {E : Nat}
    (R : Regions G A V X D) (ac : Count D A)
    (pc : Count p P) (px : ∀u,P u → X u)
    (qx : ∀u,Q u → X u) (pq : Sep P Q) (hq : 1≤q) (scale : p+q=k) (lim : k≤D)
    (large : 4≤D) (pos : 1≤p) (kw : w=k+1)
    (row : Row Q q f) (poor : ∀x y,Q x → Q y → x≠y → Common G V D x y)
    (left : Arm G A V (f 0) a z i) (right : Arm G A V (f (q-1)) b u l) (zu : z≠u) (ne : a≠b)
    (rich : ∀x,P x → ∀v,A v → G.red x v)
    (stock : ∀x,P x → Picks w (fun v => V v ∧ G.red x v))
    (pool : Covered B (Loose A V a b)) (bound : B≤w+q+1+E) (tiny : E≤1)
    (extra : ∀y,Q y → Picks (w+E) (fun v => V v ∧ G.red y v)) :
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

  have add : ∀y,Q y → Picks (w+E-(i-1+(l-1))) (fun v => W v ∧ G.red y v) := by
    intro y hy
    have ban := (arm_cov R left).add (arm_cov R right)
    apply picks_mono (drop_set (p:=w+E-(i-1+(l-1))) (extra _ hy) ban (by omega)) (Nat.le_refl _)
    rintro v ⟨h,no⟩
    refine ⟨⟨h.1,?_⟩,h.2⟩
    rintro (e|e)
    · exact no (.inl ⟨h.1,e⟩)
    exact no (.inr ⟨h.1,e⟩)
  let j := p-(i-1+(l-1))
  have order : j+(i-1+(l-1))=p := by unfold j;omega
  have left' : Arm G (fun t => A t ∨ P t) V (f 0) a z i := ⟨.inl left.1,left.2⟩
  have right' : Arm G (fun t => A t ∨ P t) V (f (q-1)) b u l := ⟨.inl right.1,right.2⟩
  rcases terminal_fit C (base_fit ac.1 pc.1 ap left.1 right.1 ne (by omega) (by omega))
      left.1 right.1 hq (by omega) bound tiny ii ll order
      (add _ (row.mem 0 hq)) (add _ (row.mem (q-1) (by omega))) with done|openL|openR
  · exact general_join R px qx pq hq scale lim large row poor left' right' zu rich done order
  · obtain ⟨li,le,y,v,hy,hv,red,hit,fit⟩ := openL
    have lhs : Arm G (fun t => A t ∨ P t) V (f 0) y v 2 := ⟨hy,red,.inr ⟨rfl,hv.1,hit⟩⟩
    apply general_join (F:=Loose A V a b) (j:=j-1) R px qx pq hq scale lim large row poor
      lhs right' (fun e => hv.2 (.inr e)) rich _ (by omega)
    exact fit_change fit (fun _ h => ⟨h.1.1,fun t => t.elim h.2 (fun z => h.1.2 (.inr z))⟩)
  obtain ⟨li,le,y,v,hy,hv,red,hit,r,s,t,H,ends⟩ := openR
  have rhs : Arm G (fun t => A t ∨ P t) V (f (q-1)) y v 2 := ⟨hy,red,.inr ⟨rfl,hv.1,hit⟩⟩
  have fit : Fit G A P (fun z => W z ∧ z≠v) (Loose A V a b) (D+p) (j-1) a y :=
    ⟨_,_,_,H,ends.symm⟩
  apply general_join (F:=Loose A V a b) (j:=j-1) R px qx pq hq scale lim large row poor
    left' rhs (fun e => hv.2 (.inl e.symm)) rich _ (by omega)
  exact fit_change fit (fun _ h => ⟨h.1.1,fun t => t.elim (fun z => h.1.2 (.inl z)) h.2⟩)

#print axioms Track.first_gap
end WildCycles.Track
