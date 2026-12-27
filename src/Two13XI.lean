import Lone13XI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem two13 (R : Regions G A V X 5) (ac : Count 5 A) (vc : Count (5+2) V)
    (pc : Picks 3 P) (px : ∀u,P u → X u)
    (rich : ∀x,P x → ∀v,A v → G.red x v)
    (hx : X x) (hy : X y) (nx : ¬P x) (ny : ¬P y) (xy : x≠y)
    (off : ∀a,A a → ¬V (mate a) → mate a=x ∨ mate a=y)
    (poor : Common G V 5 x y)
    (stock : ∀u,P u → Picks 2 (fun v => V v ∧ G.red u v)) : Has n 13 G.red := by
  let T := fun v => V v ∧ G.red x v ∧ G.red y v
  have cost : Covered 2 (fun a => A a ∧ ¬V (mate a)) := by
    apply restrict_cov (((one_cover x).add (one_cover y)).map mate)
    exact fun a h => ⟨_,off a h.1 h.2,mate_back _⟩
  obtain ⟨E,_,eh,ec⟩ := free_count ac vc cost
  have pool : Covered 4 (Unclaimed A V) := ec.2.weaken (by omega)
  obtain ⟨b,hb,out⟩ := has_extra poor pool (by decide)
  have mb : A (mate b) := Classical.byContradiction (fun u => out ⟨hb.1,u⟩)
  have rb := spoke13 R hb.1 mb
  have get : ∀a,∃v,T v ∧ a≠v ∧ b≠v := by
    intro a
    obtain ⟨v,hv,s⟩ := has_extra poor ((one_cover a).add (one_cover b)) (by decide)
    exact ⟨v,hv,fun e => s (.inl e.symm),fun e => s (.inr e.symm)⟩
  by_cases two : ∃a,T a ∧ a≠b ∧ A (mate a)
  · obtain ⟨a,ha,ab,ma⟩ := two
    obtain ⟨v,hv,av,bv⟩ := get a
    exact c13_two R pc px rich ma mb (fun e => ab (mate_inj e)) hx hy nx ny xy ha.1 hb.1 hv.1 ab av bv
      (G.rsymm _ _ (spoke13 R ha.1 ma)) (G.rsymm _ _ ha.2.1) hv.2.1 (G.rsymm _ _ hv.2.2) hb.2.2 rb
  have four : Picks 4 (fun v => T v ∧ v≠b) := drop_set poor (one_cover b) (by decide)
  have loose : ∀v,T v ∧ v≠b → Unclaimed A V v :=
    fun v h => ⟨h.1.1,fun t => two ⟨v,h.1,h.2,t⟩⟩
  have mx : A (mate x) := by
    apply Classical.byContradiction;intro gone
    have low : Covered 1 (fun a => A a ∧ ¬V (mate a)) := by
      apply restrict_cov ((one_cover y).map mate)
      intro a h
      have ne : mate a≠x := by intro e;apply gone;rw [←e,mate_back];exact h.1
      exact ⟨_,(off _ h.1 h.2).resolve_left ne,mate_back _⟩
    obtain ⟨l,_,le,lc⟩ := free_count ac vc low
    have := count_le (picks_mono four (Nat.le_refl _) loose) lc.2
    omega
  obtain ⟨z,hz⟩ := first_at pc (by decide)
  obtain ⟨a,ha,ab⟩ := has_extra (stock _ hz) (one_cover b) (by decide)
  obtain ⟨v,hv,av,bv⟩ := get a
  have xb : mate x≠mate b := fun e => R.vx _ hb.1 (mate_inj e ▸ hx)
  by_cases ma : A (mate a)
  · have xa : mate x≠mate a := fun e => R.vx _ ha.1 (mate_inj e ▸ hx)
    exact c13_across R pc px rich mx mb ma xb xa (fun e => ab (mate_inj e.symm)) hx hy hz nx ny xy
      ha.1 hb.1 hv.1 ab av bv (G.rsymm _ _ (G.pair (R.bx _ hx) (R.ba _ mx) (has_mate _)).1)
      hv.2.1 (G.rsymm _ _ hv.2.2) hb.2.2 rb ha.2 (spoke13 R ha.1 ma)
  have ta : T a := (all_if_full four loose pool (v:=a) ⟨ha.1,ma⟩).1
  exact c13_mixed R pc px rich mx mb xb hx hy hz nx ny xy ha.1 hb.1 hv.1 ab av bv
    (G.rsymm _ _ rb) (G.rsymm _ _ hb.2.2) hv.2.2 (G.rsymm _ _ hv.2.1) ta.2.1 (G.rsymm _ _ ha.2)

#print axioms Track.two13
end WildCycles.Track
