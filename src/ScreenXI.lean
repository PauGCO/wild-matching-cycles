import GuardXI
set_option autoImplicit false
set_option maxHeartbeats 6200000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}

variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}


def Paint (G : Game n) (W : Nat → Prop) : Game n where
  red := fun u v => G.red u v ∧ ((¬W u ∧ ¬W v) ∨ Wild u v)
  blue := fun u v => G.blue u v ∨ ((W u ∨ W v) ∧ ¬Wild u v)
  rsymm := by
    rintro u v ⟨red,h|h⟩
    · exact ⟨G.rsymm _ _ red,.inl h.symm⟩
    exact ⟨G.rsymm _ _ red,.inr ⟨h.1.symm,h.2.symm⟩⟩
  bsymm := by
    rintro u v (blue|⟨w,off⟩)
    · exact .inl (G.bsymm _ _ blue)
    exact .inr ⟨w.symm,fun h => off ⟨h.1.symm,h.2.symm⟩⟩
  cover := by
    intro u v hu hv ne
    rcases G.cover _ _ hu hv ne with red|blue
    · by_cases h : Wild u v
      · exact .inl ⟨red,.inr h⟩
      by_cases wild : W u ∨ W v
      · exact .inr (.inr ⟨wild,h⟩)
      exact .inl ⟨red,.inl ⟨fun h => wild (.inl h),fun h => wild (.inr h)⟩⟩
    exact .inr (.inl blue)
  both := by
    intro u v hu hv ne
    constructor
    · rintro ⟨⟨red,h|h⟩,blue⟩
      · refine (G.both _ _ hu hv ne).mp ⟨red,blue.resolve_right ?_⟩
        rintro ⟨a|a,_⟩
        · exact h.1 a
        exact h.2 a
      exact h
    intro w
    have := (G.both _ _ hu hv ne).mpr w
    exact ⟨⟨this.1,.inr w⟩,.inl this.2⟩

theorem unpaint (H : Fit (Paint G W) A P V F L N a b) (mw : Mates W) (vw : Sep V W) :
    Guard G A P V W L N N a b := by
  obtain ⟨f,e,g,h,ends⟩ := H
  refine ⟨f,e,g,F,⟨⟨h.S.row,h.S.gaps,h.S.ways,?_⟩,h.bare,h.paid⟩,ends,?_⟩
  · intro j hj;exact ⟨(h.S.edge j hj).1.1,(h.S.edge j hj).2.1⟩
  intro j hj
  have good : ∀u,(Paint G W).red u (g j) → ¬W u := by
    rintro u ⟨_,e|e⟩ w
    · exact e.1 w
    have eq := mate_unique (has_mate u) e
    exact vw _ (h.S.ways.mem j hj) (eq ▸ mw _ w)
  exact ⟨good _ (h.S.edge j hj).1,good _ (h.S.edge j hj).2⟩

theorem prepare (R : Regions G A V X D) (ac : Count D A) (vc : Count (D+w) V)
    (mates : Covered q (fun u => A u ∧ ¬V (mate u))) (pc : Count p P) (px : ∀u,P u → X u)
    (left : Arm G A V x a z i) (right : Arm G A V y b u l) (ne : a≠b)
    (stock : ∀x,P x → Picks w (fun v => V v ∧ G.red x v))
    (lim : p<D) (large : 2≤D)
    (sz : Count (2*B) W) (mw : Mates W) (wp : ∀v,W v → P v)
    (num : ∀s,s<N → s≤p-2*B ∧ s+2≤w-(i-1+(l-1)) ∧ w+q+2<(p-2*B-s)*(w-(i-1+(l-1))-s)+s) :
    Guard G A P (fun v => V v ∧ ¬(v=z ∨ v=u)) W (D+p) N N a b := by
  let T := fun v => V v ∧ ¬(v=z ∨ v=u)
  have ap : Sep A P := fun _ h t => R.ax _ h (px _ t)
  have vw : Sep V W := fun _ h t => R.vx _ h (px _ (wp _ t))
  have C : Board (Paint G W) A P T (Loose A V a b) (D+p) (p-2*B) (w+q+2)
      (w-(i-1+(l-1))) a b := by
    refine ⟨ac.sum pc ap,?_,ap,lock_count ac vc mates a b,?_⟩
    · have le := count_le (picks_mono (Q:=P) sz.1 (Nat.le_refl _) wp) pc.2
      apply picks_mono (drop_set (p:=p-2*B) pc.1 sz.2 (by omega)) (Nat.le_refl _)
      rintro v ⟨hv,off⟩;refine ⟨hv,?_⟩
      by_cases small : w<i-1+(l-1)
      · exact ⟨id,by intro i hi;omega,by intro i hi;omega⟩
      have ban := (arm_cov R left).add (arm_cov R right)
      apply picks_mono (drop_set (p:=w-(i-1+(l-1))) (stock _ hv) ban (by omega)) (Nat.le_refl _)
      rintro t ⟨h,f⟩
      refine ⟨⟨h.1,?_⟩,h.2,.inl ⟨off,vw _ h.1⟩⟩
      rintro (e|e)
      · exact f (.inl ⟨h.1,e⟩)
      exact f (.inr ⟨h.1,e⟩)
    intro v h no
    have mv : A (mate v) := Classical.byContradiction (fun e => no ⟨h.1,.inl e⟩)
    exact ⟨mv,fun e => no ⟨h.1,.inr (.inl e)⟩,fun e => no ⟨h.1,.inr (.inr e)⟩,
      (Paint G W).rsymm _ _ ((Paint G W).pair (R.bv _ h.1) (R.ba _ mv) (has_mate _)).1⟩
  have fit := grow C left.1 right.1 (base_fit ac.1 pc.1 ap left.1 right.1 ne large lim) num
  exact unpaint fit mw (fun _ h => vw _ h.1)
#print axioms Track.prepare
end WildCycles.Track
