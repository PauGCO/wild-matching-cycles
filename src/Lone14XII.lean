import SixPatternsXII
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem spoke14 (R : Regions G A V X 6) (hv : V v) (hm : A (mate v)) :
    G.red v (mate v) := (G.pair (R.bv _ hv) (R.ba _ hm) (has_mate _)).1

theorem lone14 (R : Regions G A V X 6) (pc : Picks 4 P) (px : ∀u,P u → X u)
    (rich : ∀x,P x → ∀v,A v → G.red x v)
    (hy : X y) (ny : ¬P y) (pool : Covered h (Unclaimed A V)) (sm : h≤3)
    (extra : Picks (h+2) (fun v => V v ∧ G.red y v))
    (basic : ∀u,P u → Picks 1 (fun v => V v ∧ G.red u v))
    (thin : Picks (h+3) (fun v => V v ∧ G.red y v) ∨
      ((∀u,P u → Picks 2 (fun v => V v ∧ G.red u v))
       ∧ (∃u,P u ∧ Picks 3 (fun v => V v ∧ G.red u v)))) : Has n 14 G.red := by
  let J := fun v => (V v ∧ G.red y v) ∧ A (mate v)
  have both : Picks 2 J := by
    apply picks_mono (drop_set (p:=2) extra pool (by omega)) (Nat.le_refl _)
    exact fun _ t => ⟨t.1,Classical.byContradiction (fun u => t.2 ⟨t.1.1,u⟩)⟩
  obtain ⟨a,ha⟩ := first_at both (by decide)
  obtain ⟨b,hb,ba⟩ := has_extra both (one_cover a) (by decide)
  have ab : a≠b := Ne.symm ba
  have ra := G.rsymm _ _ (spoke14 R ha.1.1 ha.2)
  have rb := spoke14 R hb.1.1 hb.2
  have mab : mate a≠mate b := fun e => ab (mate_inj e)
  apply Classical.byContradiction;intro no
  have hit : ∀u,P u → ∀v,V v → G.red u v → A (mate v) → ∀a b,J a → J b → a≠b → v=a ∨ v=b := by
    intro u hu v hv r hm i j hi hj ij
    apply Classical.byContradiction;intro away
    have vi : i≠v := fun e => away (.inl e.symm)
    have vj : j≠v := fun e => away (.inr e.symm)
    exact no (six_three R pc px rich hi.2 hj.2 hm (fun e => ij (mate_inj e))
      (fun e => vi (mate_inj e)) (fun e => vj (mate_inj e)) hy hu ny hi.1.1 hj.1.1 hv ij vi vj
      (G.rsymm _ _ (spoke14 R hi.1.1 hi.2)) (G.rsymm _ _ hi.1.2) hj.1.2
      (spoke14 R hj.1.1 hj.2) r (spoke14 R hv hm))
  let T := fun u v => Unclaimed A V v ∧ G.red u v
  have dis : ∀u z,P u → P z → u≠z → Sep (T u) (T z) := by
    intro u z hu hz uz v t l
    exact no (six_both R pc px rich ha.2 hb.2 mab hy hu hz ny uz ha.1.1 hb.1.1 t.1.1
      ab (by rintro rfl;exact t.1.2 ha.2) (by rintro rfl;exact t.1.2 hb.2)
      ra (G.rsymm _ _ ha.1.2) hb.1.2 rb t.2 (G.rsymm _ _ l.2))
  obtain ⟨u,hu,off⟩ : ∃u,P u ∧ ¬∃v,T u v := by
    apply Classical.byContradiction;intro all
    have supply : ∀x,P x → Picks 1 (T x) := by
      intro x hx
      obtain ⟨v,hv⟩ := Classical.byContradiction (p:=∃v,T x v) (fun h => all ⟨x,hx,h⟩)
      exact ⟨fun _ => v,fun _ _ => hv,by intro i j hi hj;omega⟩
    have := count_le (distinct_supply pc T supply dis (fun _ _ _ t => t.1)) pool
    omega
  have see : ∀v,V v → G.red u v → A (mate v) := fun v hv r =>
    Classical.byContradiction (fun t => off ⟨v,⟨hv,t⟩,r⟩)
  rcases thin with high|⟨stock,more⟩
  · have three : Picks 3 J := by
      apply picks_mono (drop_set (p:=3) high pool (by omega)) (Nat.le_refl _)
      exact fun _ t => ⟨t.1,Classical.byContradiction (fun u => t.2 ⟨t.1.1,u⟩)⟩
    obtain ⟨v,hv⟩ := first_at (basic _ hu) (by decide)
    have two : Picks 2 (fun z => J z ∧ z≠v) := drop_set three (one_cover v) (by decide)
    obtain ⟨i,hi⟩ := first_at two (by decide)
    obtain ⟨j,hj,free⟩ := has_extra two (one_cover i) (by decide)
    exact (hit _ hu _ hv.1 hv.2 (see _ hv.1 hv.2) i j hi.1 hj.1 (Ne.symm free)).elim
      (fun e => hi.2 e.symm) (fun e => hj.2 e.symm)
  have redB : G.red u b := by
    obtain ⟨v,hv,ne⟩ := has_extra (stock _ hu) (one_cover a) (by decide)
    have eq := (hit _ hu _ hv.1 hv.2 (see v hv.1 hv.2) a b ha hb ab).resolve_left ne
    rw [←eq];exact hv.2
  have just : Covered 2 J := by
    apply restrict_cov ((one_cover a).add (one_cover b))
    intro v hv
    by_cases av : a=v
    · exact .inl av.symm
    exact .inr ((hit _ hu b hb.1.1 redB hb.2 a v ha hv av).resolve_left ba).symm
  have all : ∀v,Unclaimed A V v → G.red y v := by
    have ps : Picks h (fun v => Unclaimed A V v ∧ G.red y v) := by
      apply picks_mono (drop_set (p:=h) extra just (by omega)) (Nat.le_refl _)
      exact fun _ t => ⟨⟨t.1.1,fun v => t.2 ⟨t.1,v⟩⟩,t.1.2⟩
    exact fun _ h => (all_if_full ps (fun _ t => t.1) pool h).2
  obtain ⟨z,hz,sz⟩ := more
  obtain ⟨v,hv,free⟩ := has_extra sz ((one_cover a).add (one_cover b)) (by decide)
  have loose : Unclaimed A V v := ⟨hv.1,fun e => free (hit _ hz _ hv.1 hv.2 e a b ha hb ab)⟩
  have zu : z≠u := by rintro rfl;exact off ⟨v,loose,hv.2⟩
  exact no (six_bridge R pc px rich ha.2 hb.2 mab hy hz hu ny zu ha.1.1 hb.1.1 hv.1
    ab (fun e => free (.inl e.symm)) (fun e => free (.inr e.symm))
    ra (G.rsymm _ _ ha.1.2) (all _ loose) (G.rsymm _ _ hv.2) redB rb)
#print axioms Track.lone14
end WildCycles.Track
