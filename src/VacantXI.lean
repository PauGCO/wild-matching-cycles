import MixedXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem one_empty (ac : Picks D A) (pc : Picks p P) (ap : Sep A P)
    (bd : ∀u,A u ∨ P u → u<2*h)
    (iso : ∀a,A a → ¬(A (mate a) ∨ P (mate a)))
    (order : D+p+1=h+B) (few : ¬Picks (B+1) (Later P)) (pos : 1≤h) :
    Covered 2 (fun v => v<2*h ∧ ¬(A v ∨ P v) ∧ ¬(A (mate v) ∨ P (mate v))) := by
  let T := fun v => v<2*h ∧ ¬(A v ∨ P v) ∧ ¬(A (mate v) ∨ P (mate v))
  by_cases some : ∃z,T z
  · obtain ⟨z,hz⟩ := some
    have cv := (pick_or_cover B (Later P)).resolve_left few
    have all := picks_join (W:=fun u => A u ∨ P u) ac pc ap
      (fun _ z => .inl z) (fun _ z => .inr z)
    let Y := fun v => (A v ∨ P v) ∧ ¬Later P v
    have vY : Picks (h-1) Y := drop_set all cv (by omega)
    have ne : ∀v,T v → Sep Y (fun u => u=v) := by
      rintro v t _ y rfl;exact t.2.1 y.1
    apply restrict_cov ((one_cover z).add (one_cover (mate z)))
    intro v hv;apply Classical.byContradiction;intro bad
    have zz : Picks 2 (fun u => u=z ∨ u=v) :=
      picks_join (Count.single z).1 (Count.single v).1
        (by rintro _ rfl eq;exact bad (.inl eq.symm)) (fun _ => Or.inl) (fun _ => Or.inr)
    have large : Picks (h+1) (fun u => Y u ∨ (u=z ∨ u=v)) := by
      rw [show h+1=h-1+2 by omega]
      exact picks_join vY zz (fun _ y a => a.elim (ne z hz _ y) (ne v hv _ y)) (fun _ => Or.inl) (fun _ => Or.inr)
    obtain ⟨u,hu,mu,lt⟩ := boxes large (by
      rintro _ (t|rfl|rfl);exact bd _ t.1;exact hz.1;exact hv.1)
    rcases hu with hu|rfl|rfl
    · rcases mu with mu|me|me
      · have hp := hu.1.resolve_left (fun f => iso _ f mu.1)
        have hm := mu.1.resolve_left (fun f => iso _ f (by rw [mate_back];exact .inr hp))
        exact hu.2 ⟨hp,hm,lt⟩
      · exact hz.2.2 (by rw [←me,mate_back];exact hu.1)
      exact hv.2.2 (by rw [←me,mate_back];exact hu.1)
    · rcases mu with mu|me|me
      · exact hz.2.2 mu.1
      · omega
      exact bad (.inr me.symm)
    rcases mu with mu|me|me
    · exact hv.2.2 mu.1
    · exact bad (.inr (by rw [←me,mate_back]))
    omega
  exact ⟨id,fun _ h => False.elim (some ⟨_,h⟩)⟩

theorem extra_contacts {E : Nat}
    (ring : ∀v,V v → InTour c v) (R : Regions G A V c.Out D)
    (ac : Count D A) (vc : Count (D+w) V)
    (pc : Count p P) (px : ∀u,P u → c.Out u)
    (top : ∀u,c.Out u → Covered D (Mask G c u))
    (ec : Count E (Unclaimed A V)) (mw : Mates W) (wp : ∀v,W v → P v)
    (iso : ∀a,A a → ¬(A (mate a) ∨ P (mate a)))
    (order : D+p+1=(n+1)/2+B) (few : ¬Picks (B+1) (Later P)) (pos : 1≤n) :
    Picks (E-2) (fun x => P x ∧ ¬W x ∧ Picks (w+1) (fun v => V v ∧ G.red x v)) := by
  have ap : Sep A P := fun _ h t => R.ax _ h (px _ t)
  have bd : ∀u,A u ∨ P u → u<2*((n+1)/2) := by
    intro v h
    have : v<n := h.elim (R.ba _) (fun t => (px _ t).1)
    omega
  have cv := one_empty ac.1 pc.1 ap bd iso order few (by omega)
  by_cases sm : E≤2
  · exact ⟨id,by intro i hi;omega,by intro i hi j hj;omega⟩
  obtain ⟨f,mem,inj⟩ := drop_set (p:=E-2) ec.1 cv (by omega)
  refine ⟨fun i => mate (f i),?_,fun i j a b e => inj _ _ a b (mate_inj e)⟩
  intro i hi
  obtain ⟨v,t⟩ := mem _ hi
  have inside := R.bv _ v.1
  have pv : P (mate (f i)) := by
    apply Classical.byContradiction;intro miss
    exact t ⟨by omega,fun z => z.elim (fun h => R.av _ h v.1) (fun h => R.vx _ v.1 (px _ h)),
      fun z => z.elim v.2 miss⟩
  have mv : V (mate (mate (f i))) := by rw [mate_back];exact v.1
  exact ⟨pv,fun h => R.vx _ mv (px _ (wp _ (mw _ h))),
    better vc (px _ pv) ring (top _ (px _ pv)) mv⟩

#print axioms Track.one_empty
#print axioms Track.extra_contacts
end WildCycles.Track
