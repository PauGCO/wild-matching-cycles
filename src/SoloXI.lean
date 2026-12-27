import SlimXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem arm_or_all
    (R : Regions G A V c.Out D) (ac : Count D A) (vc : Count (D+w) V)
    (lt : 4≤D) (ha : ∀u,A u → InTour c u) (hv : ∀u,V u → InTour c u)
    (top : ∀u,c.Out u → Covered D (Mask G c u))
    (oy : c.Out y) (off : ∀u,A u → ¬V (mate u) → mate u=y)
    (none : ∀v,V v → G.red y v → ¬A (mate v)) :
    ∀a,A a → G.red y a := by
  intro a aa
  apply Classical.byContradiction;intro absent
  have cap := spokes_cov c (top _ oy)
  have cut : Spoke G c y a :=
    ⟨ha _ aa,(G.cover _ _ oy.1 (R.ba _ aa) (oy.ne (ha _ aa))).resolve_left absent⟩
  let Z := fun u => A u ∧ ¬V (mate u)
  have sub : ∀u,Z u → u=mate y := fun u t => by rw [←off _ t.1 t.2,mate_back]
  have claim : ∀l,Covered l Z → Covered (D-(l+1)) (fun v => V v ∧ Spoke G c y v) →
      l≤1 → False := by
    intro l z reduced small
    obtain ⟨E,_,eh,pool⟩ := free_count ac vc z
    obtain ⟨v,p,free⟩ := has_extra vc.1 (pool.2.add reduced) (by omega)
    have red : G.red y v := G.otherwise oy.1 (R.bv _ p) (oy.ne (hv _ p))
      (fun b => free (.inr ⟨p,hv _ p,b⟩))
    exact free (.inl ⟨p,none _ p red⟩)
  rcases pick_or_cover 0 Z with ex|empty
  · obtain ⟨b,t⟩ := first_at ex (by omega)
    have e := off _ t.1 t.2
    have pair := G.pair (R.ba _ t.1) oy.1 (by rw [←e];exact has_mate b)
    have ne : b≠a := by rintro rfl;exact absent (G.rsymm _ _ pair.1)
    have cb : Spoke G c y b := ⟨ha _ t.1,G.bsymm _ _ pair.2⟩
    apply claim 1 (restrict_cov (one_cover (mate y)) sub) _ (by omega)
    rw [show D-(1+1)=D-1-1 by omega]
    apply restrict_cov ((cap.erase cut).erase (x:=b) ⟨cb,ne⟩)
    exact fun _ h => ⟨⟨h.2,fun e => R.av _ aa (e ▸ h.1)⟩,fun e => R.av _ t.1 (e ▸ h.1)⟩
  apply claim 0 empty _ (by omega)
  apply restrict_cov (cap.erase cut)
  exact fun _ h => ⟨h.2,fun e => R.av _ aa (e ▸ h.1)⟩

theorem single_arm
    (R : Regions G A V X D) (ac : Count D A) (vc : Count (D+w) V)
    (lt : 4≤D) (cost : Covered 1 (fun u => A u ∧ ¬V (mate u)))
    (link : ∀u,A u → ¬V (mate u) → G.red x u)
    (miss : Covered D (Missing G A V x))
    (hit : ∃v,V v ∧ G.red x v ∧ A (mate v)) :
    Slim G A V (fun u => u=x) 1 w := by
  obtain ⟨z,hz,xz,az⟩ := hit
  let a := mate z
  have left : Arm G A V x a z 2 :=
    ⟨az,xz,.inr ⟨rfl,hz,G.rsymm _ _ (G.pair (R.bv _ hz) (R.ba _ az) (has_mate _)).1⟩⟩
  have row : Row (fun u => u=x) 1 (fun _ => x) :=
    ⟨fun _ _ => rfl,by intro i j hi hj;omega⟩
  rcases pick_or_cover 0 (fun u => A u ∧ ¬V (mate u)) with one|none
  · obtain ⟨b,hb⟩ := first_at one (by omega)
    have ne : a≠b := by intro e;exact hb.2 (by rw [←e];unfold a;rw [mate_back];exact hz)
    obtain ⟨E,_,cap,pool⟩ := free_count ac vc cost
    have cheap : Covered (w+1+1) (Loose A V a b) := by
      apply restrict_cov ((pool.2.weaken cap).add (one_cover (mate a)))
      rintro v ⟨h,no|t|t⟩
      · exact .inl ⟨h,no⟩
      · exact .inr (by rw [←t,mate_back])
      exact False.elim (hb.2 (by rw [←t,mate_back];exact h))
    exact ⟨_,a,b,z,b,2,1,_,row,ne,fun e => R.av _ hb.1 (e ▸ hz),left,
      ⟨hb.1,link _ hb.1 hb.2,.inl ⟨rfl,rfl⟩⟩,cheap,.inr (by omega)⟩
  have trip : Picks 3 (fun b => A b ∧ V (mate b)) := by
    apply picks_mono (drop_set (p:=3) ac.1 none (by omega)) (Nat.le_refl _)
    exact fun _ t => ⟨t.1,Classical.byContradiction (fun u => t.2 ⟨t.1,u⟩)⟩
  obtain ⟨b,u,l,ba,right,bz⟩ := arm_small R lt trip miss a
  refine ⟨_,a,b,z,u,2,l,_,row,ba.symm,?_,left,right,lock_count ac vc none a b,.inr (by omega)⟩
  intro e
  rcases bz with h|h
  · exact R.av _ right.1 ((e.trans h) ▸ hz)
  exact ba (by unfold a;rw [e,h,mate_back])

#print axioms Track.arm_or_all
#print axioms Track.single_arm
end WildCycles.Track
