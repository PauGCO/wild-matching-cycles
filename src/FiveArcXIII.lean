import PairChoiceXIII
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem widen_arc (h : Arc G P s a b) (sub : ∀u,P u → Q u) : Arc G Q s a b := by
  obtain ⟨len,f,rf,bd,st,en,link⟩ := h
  exact ⟨len,f,rf.mapPred sub,bd,st,en,link⟩

def TripleSet (x u v : Nat) (i : Nat) : Prop :=
  (i=mate u ∨ i=u) ∨ (i=x ∨ (i=v ∨ i=mate v))

theorem five_arc (R : Regions G A V X D) (hx : X x)
    (hu : V u ∧ A (mate u) ∧ G.red x u)
    (hv : V v ∧ A (mate v) ∧ G.red x v) (ne : u≠v) :
    Arc G (TripleSet x u v) 5 (mate u) (mate v) := by
  have nm : mate u≠mate v := fun e => ne (mate_inj e)
  have st : Arc G (fun i => i=mate u ∨ i=u) 2 (mate u) u :=
    Arc.two (R.ba _ hu.2.1) (R.bv _ hu.1) (R.av.ne hu.2.1 hu.1) (.inl rfl) (.inr rfl)
      (G.rsymm _ _ (G.pair (R.bv _ hu.1) (R.ba _ hu.2.1) (has_mate _)).1)
  have en : Arc G (fun i => i=v ∨ i=mate v) 2 v (mate v) :=
    Arc.two (R.bv _ hv.1) (R.ba _ hv.2.1) (R.av.ne hv.2.1 hv.1).symm (.inl rfl) (.inr rfl)
      (G.pair (R.bv _ hv.1) (R.ba _ hv.2.1) (has_mate _)).1
  have mid := (Arc.one (G:=G) (P:=fun i => i=x) (R.bx _ hx) rfl).join en (by
    rintro _ rfl (eq|eq)
    · exact R.vx.ne hv.1 hx eq.symm
    exact R.ax.ne hv.2.1 hx eq.symm) hv.2.2
  refine st.join mid ?_ (G.rsymm _ _ hu.2.2)
  rintro i (rfl|rfl) (eq|eq|eq)
  · exact R.ax.ne hu.2.1 hx eq
  · exact R.av.ne hu.2.1 hv.1 eq
  · exact nm eq
  · exact R.vx.ne hu.1 hx eq
  · exact ne eq
  exact R.av.ne hv.2.1 hu.1 eq.symm

theorem chain_arms (R : Regions G A V X D) (pv : Picks p P)
    (px : ∀u,P u → X u) (rich : ∀u,P u → ∀v,A v → G.red u v)
    (qc : Picks t Q) (qx : ∀u,Q u → X u) (pq : Sep P Q)
    (arms : Picks (2*t) (fun v => V v ∧ A (mate v) ∧ ∀x,Q x → G.red x v))
    (lim : p+2*t<D) :
    ∃a b,A a ∧ A b ∧ (2≤D → a≠b) ∧ Arc G (fun v => A v ∨ V v ∨ X v) (D+p+3*t) a b := by
  induction t generalizing D A V X Q with
  | zero =>
    obtain ⟨f,mem,inj⟩ := R.size
    obtain ⟨g,gm,gi⟩ := pv
    have ap : Sep A P := fun _ h t => R.ax _ h (px _ t)
    have arc := weave (G:=G) f g (by omega : p<D) (show Row A D f from ⟨mem,inj⟩)
       (show Row P p g from ⟨gm,gi⟩) R.ba (fun u h => R.bx _ (px _ h)) ap
       (fun i hi => ⟨G.rsymm _ _ (rich _ (gm _ hi) _ (mem _ (by omega))),
        rich _ (gm _ hi) _ (mem _ (by omega))⟩)
       (fun i _ hi => R.red _ _ (mem _ (by omega)) (mem _ hi)
         (fun e => by have := inj i (i+1) (by omega) hi e;omega))
    refine ⟨_,_,mem 0 (by omega),mem (D-1) (by omega),?_,?_⟩
    · intro hd eq;have := inj 0 (D-1) (by omega) (by omega) eq;omega
    exact widen_arc arc (fun u h => h.imp_right (fun v => Or.inr (px u v)))
  | succ t ih =>
    obtain ⟨x,hx⟩ := first_at qc (by omega)
    obtain ⟨u,hu⟩ := first_at arms (by omega)
    obtain ⟨v,hv,ne⟩ := has_extra arms (one_cover u) (by omega)
    have ua := hu.2.1
    have va := hv.2.1
    let A' := fun i => A i ∧ ¬(i=mate u ∨ i=mate v)
    let V' := fun i => V i ∧ ¬(i=u ∨ i=v)
    let X' := fun i => X i ∧ ¬i=x
    let Q' := fun i => Q i ∧ ¬i=x
    have R' : Regions G A' V' X' (D-2) :=
      ⟨drop_set (p:=D-2) R.size ((one_cover (mate u)).add (one_cover (mate v))) (by omega),
       fun i h => R.ba i h.1,fun i h => R.bv i h.1,fun i h => R.bx i h.1,
       fun i h l => R.av i h.1 l.1,fun i h l => R.ax i h.1 l.1,
       fun i h l => R.vx i h.1 l.1,fun _ _ h l => R.red _ _ h.1 l.1⟩
    have rem : Picks (2*t) (fun w => V' w ∧ A' (mate w) ∧ ∀y,Q' y → G.red y w) := by
      refine picks_mono (drop_set (p:=2*t) arms ((one_cover u).add (one_cover v)) (by omega))
        (Nat.le_refl _) ?_
      rintro w ⟨⟨a,b,c⟩,free⟩
      exact ⟨⟨a,free⟩,⟨b,fun h => free (h.imp mate_inj mate_inj)⟩,fun y h => c y h.1⟩
    have pc' : ∀i,P i → X' i := fun i h => ⟨px i h,pq.ne h hx⟩
    obtain ⟨a,b,ha,hb,_,body⟩ := ih R' pc' (fun i h _ l => rich i h _ l.1)
      (show Picks t Q' from drop_set qc (one_cover x) (by omega))
      (fun i h => ⟨qx _ h.1,h.2⟩) (fun i h l => pq i h l.1) rem (by omega)
    have first := five_arc R (qx _ hx) ⟨hu.1,ua,hu.2.2 _ hx⟩ ⟨hv.1,va,hv.2.2 _ hx⟩
      (show u≠v from Ne.symm ne)
    have only : ∀i,TripleSet x u v i →
        ((i=mate u ∨ i=mate v) ∧ A i) ∨ ((i=u ∨ i=v) ∧ V i) ∨ (i=x ∧ X i) := by
      rintro _ ((rfl|rfl)|rfl|rfl|rfl)
      · exact .inl ⟨.inl rfl,ua⟩
      · exact .inr (.inl ⟨.inl rfl,hu.1⟩)
      · exact .inr (.inr ⟨rfl,qx _ hx⟩)
      · exact .inr (.inl ⟨.inr rfl,hv.1⟩)
      exact .inl ⟨.inr rfl,va⟩
    have sep : Sep (TripleSet x u v) (fun i => A' i ∨ V' i ∨ X' i) := by
      intro i h b
      rcases only _ h with r|r|r <;> rcases b with b|b|b
      · exact b.2 r.1
      · exact R.av _ r.2 b.1
      · exact R.ax _ r.2 b.1
      · exact R.av _ b.1 r.2
      · exact b.2 r.1
      · exact R.vx _ r.2 b.1
      · exact R.ax _ b.1 r.2
      · exact R.vx _ b.1 r.2
      exact b.2 r.1
    have all := first.join body sep (R.red _ _ va ha.1 (fun e => ha.2 (.inr e.symm)))
    rw [show 5+(D-2+p+3*t)=D+p+3*(t+1) by omega] at all
    refine ⟨_,_,ua,hb.1,fun _ e => hb.2 (.inl e.symm),widen_arc all ?_⟩
    rintro i (h|h|h|h)
    · exact (only _ h).imp And.right (fun t => t.imp And.right And.right)
    · exact .inl h.1
    · exact .inr (.inl h.1)
    exact .inr (.inr h.1)

#print axioms Track.five_arc
#print axioms Track.chain_arms
end WildCycles.Track
