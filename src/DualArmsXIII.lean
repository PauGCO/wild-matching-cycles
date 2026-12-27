import FiveArcXIII
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem dual_arms (R : Regions G A V X D) (pv : Picks p P)
    (px : ∀u,P u → X u) (rich : ∀u,P u → ∀v,A v → G.red u v)
    (qc : Picks q Q) (qx : ∀u,Q u → X u) (pq : Sep P Q)
    (arms : Picks (2*(q+t)) (fun v => V v ∧ A (mate v) ∧ ∀x,Q x → G.red x v))
    (yc : Picks t Y) (yx : ∀u,Y u → X u) (py : Sep P Y) (qy : Sep Q Y)
    (rate : ∀y,Y y → Picks (2*t) (fun v => V v ∧ A (mate v) ∧ G.red y v))
    (lim : p+2*(q+t)<D) :
    ∃a b,A a ∧ A b ∧ (2≤D → a≠b) ∧ Arc G (fun v => A v ∨ V v ∨ X v) (D+p+3*(q+t)) a b := by
  induction t generalizing D A V X Y with
  | zero =>
    exact chain_arms R pv px rich qc qx pq arms lim
  | succ t ih =>
    obtain ⟨x,hx⟩ := first_at yc (by omega)
    have fresh := rate _ hx
    obtain ⟨u,hu⟩ := first_at fresh (by omega)
    obtain ⟨v,hv,ne⟩ := has_extra fresh (one_cover u) (by omega)
    have ua := hu.2.1
    have va := hv.2.1
    let A' := fun i => A i ∧ ¬(i=mate u ∨ i=mate v)
    let V' := fun i => V i ∧ ¬(i=u ∨ i=v)
    let X' := fun i => X i ∧ ¬i=x
    let Y' := fun i => Y i ∧ ¬i=x
    have R' : Regions G A' V' X' (D-2) :=
      ⟨drop_set (p:=D-2) R.size ((one_cover (mate u)).add (one_cover (mate v))) (by omega),
       fun i h => R.ba i h.1,fun i h => R.bv i h.1,fun i h => R.bx i h.1,
       fun i h l => R.av i h.1 l.1,fun i h l => R.ax i h.1 l.1,
       fun i h l => R.vx i h.1 l.1,fun _ _ h l => R.red _ _ h.1 l.1⟩
    have rem : Picks (2*(q+t)) (fun w => V' w ∧ A' (mate w) ∧ ∀y,Q y → G.red y w) := by
      refine picks_mono (drop_set (p:=2*(q+t)) arms ((one_cover u).add (one_cover v)) (by omega))
        (Nat.le_refl _) ?_
      rintro w ⟨⟨a,b,c⟩,free⟩
      exact ⟨⟨a,free⟩,⟨b,fun h => free (h.imp mate_inj mate_inj)⟩,c⟩
    have remain : ∀y,Y' y → Picks (2*t) (fun w => V' w ∧ A' (mate w) ∧ G.red y w) := by
      intro y h
      refine picks_mono (drop_set (p:=2*t) (rate _ h.1) ((one_cover u).add (one_cover v)) (by omega))
        (Nat.le_refl _) ?_
      rintro w ⟨⟨a,b,c⟩,free⟩
      exact ⟨⟨a,free⟩,⟨b,fun h => free (h.imp mate_inj mate_inj)⟩,c⟩
    have pc' : ∀i,P i → X' i := fun i h => ⟨px i h,py.ne h hx⟩
    have qc' : ∀i,Q i → X' i := fun i h => ⟨qx i h,qy.ne h hx⟩
    obtain ⟨a,b,ha,hb,_,body⟩ := ih R' pc' (fun i h _ l => rich i h _ l.1)
      qc' rem (show Picks t Y' from drop_set yc (one_cover x) (by omega))
      (fun i h => ⟨yx _ h.1,h.2⟩) (fun i h l => py i h l.1) (fun i h l => qy i h l.1) remain (by omega)
    have first := five_arc R (yx _ hx) hu hv
      (show u≠v from Ne.symm ne)
    have only : ∀i,TripleSet x u v i →
        ((i=mate u ∨ i=mate v) ∧ A i) ∨ ((i=u ∨ i=v) ∧ V i) ∨ (i=x ∧ X i) := by
      rintro _ ((rfl|rfl)|rfl|rfl|rfl)
      · exact .inl ⟨.inl rfl,ua⟩
      · exact .inr (.inl ⟨.inl rfl,hu.1⟩)
      · exact .inr (.inr ⟨rfl,yx _ hx⟩)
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
    rw [show 5+(D-2+p+3*(q+t))=D+p+3*(q+(t+1)) by omega] at all
    refine ⟨_,_,ua,hb.1,fun _ e => hb.2 (.inl e.symm),widen_arc all ?_⟩
    rintro i (h|h|h|h)
    · exact (only _ h).imp And.right (fun t => t.imp And.right And.right)
    · exact .inl h.1
    · exact .inr (.inl h.1)
    exact .inr (.inr h.1)

#print axioms Track.dual_arms
end WildCycles.Track
