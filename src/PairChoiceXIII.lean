import ProtectedXIII
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

def SafeV (A V : Nat → Prop) (a b v : Nat) :=
  V v ∧ A (mate v) ∧ ¬(v=mate a ∨ v=mate b)

theorem low_blue_choice (hx : c.Out x) (no : ¬ Has n (m+1) G.blue) (many : Picks D (Mask G c x))
    (top : ∀u,c.Out u → Covered D (Mask G c u))
    (px : ∀v,P v → c.Out v)
    (clean : ∀y,P y → Sep (Mask G c y) (Shifted m (Mask G c x)))
    (stock : Picks B (Later P)) (rate : m=2*D+w) :
    Picks B (fun u => P u ∧ Covered ((D+w)/2) (Mask G c u)) := by
  obtain ⟨f,mem,inj⟩ := stock
  let T := fun u => P u ∧ Covered ((D+w)/2) (Mask G c u)
  have ex : ∀u, Later P u → ∃v,(v=u ∨ v=mate u) ∧ T v := by
    intro u hu
    obtain ⟨r,_,first⟩ := measure (top u (px _ hu.1))
    obtain ⟨s,_,second⟩ := measure (top (mate u) (px _ hu.2.1))
    have cap := pair_capacity no (px _ hu.1) (px _ hu.2.1) hx (has_mate _)
      (clean _ hu.1) (clean _ hu.2.1) first.1 second.1 many
    by_cases sm : r≤(D+w)/2
    · refine ⟨u,.inl rfl,hu.1,?_⟩
      obtain ⟨z,hz⟩ := first.2
      refine ⟨z,fun i hi => ?_⟩
      obtain ⟨l,hl,e⟩ := hz i hi
      exact ⟨l,by omega,e⟩
    refine ⟨mate u,.inr rfl,hu.2.1,?_⟩
    obtain ⟨z,hz⟩ := second.2
    refine ⟨z,fun i hi => ?_⟩
    obtain ⟨l,hl,e⟩ := hz i hi
    exact ⟨l,by omega,e⟩
  let g := fun i => if h : i<B then Classical.choose (ex _ (mem _ h)) else 0
  have ok : ∀ i,i<B → (g i=f i ∨ g i=mate (f i)) ∧ T (g i) := by
    intro i hi;unfold g;rw [dif_pos hi];exact Classical.choose_spec (ex _ (mem _ hi))
  refine ⟨g,fun i hi => (ok i hi).2,?_⟩
  intro i j hi hj eq
  have a := (mem _ hi).2.2
  have b := (mem _ hj).2.2
  apply inj _ _ hi hj
  rcases (ok _ hi).1 with l|l <;> rcases (ok _ hj).1 with r|r <;> rw [l,r] at eq
  · exact eq
  · rw [eq,mate_back] at a;omega
  · rw [←eq,mate_back] at b;omega
  exact mate_inj eq

theorem protected_return (R : Regions G A V c.Out D)
    (ac : Count D A) (vc : Count (D+w) V) (pc : Count p P) (px : ∀u,P u → c.Out u)
    (ring : ∀v,V v → InTour c v) (ec : Covered h (Unclaimed A V))
    (ha : A a) (hb : A b) (ne : a≠b) (large : 2≤D) (lt : p<D)
    (stock : Picks B (fun u => P u ∧ Covered ((D+w)/2) (Mask G c u)))
    (count : j≤2*B) (room : (D+w)/2+h+2+j≤D+w) :
    Fit G A P (fun v => V v ∧ ¬(v=mate a ∨ v=mate b))
      (fun _ => False) (D+p) j a b := by
  have ap : Sep A P := fun _ h t => R.ax _ h (px _ t)
  have use : Picks B (fun u => P u ∧ Picks j (fun v => SafeV A V a b v ∧ G.red u v)) := by
    refine picks_mono stock (Nat.le_refl _) ?_
    rintro u ⟨hu,cap⟩
    have rem := ((missed (px _ hu) cap).add ec).add ((one_cover (mate a)).add (one_cover (mate b)))
    refine ⟨hu,picks_mono (drop_set (p:=j) vc.1 rem (by omega)) (Nat.le_refl _) ?_⟩
    rintro v ⟨hv,out⟩
    exact ⟨⟨hv,Classical.byContradiction (fun h => out (.inl (.inr ⟨hv,h⟩))),
      fun eq => out (.inr eq)⟩,Classical.byContradiction (fun h => out (.inl (.inl ⟨ring _ hv,h⟩)))⟩
  have C : Board G A P (SafeV A V a b) (fun _ => False) (D+p) B 0 j a b := by
    refine ⟨ac.sum pc ap,use,ap,⟨id,by intro v hv;contradiction⟩,?_⟩
    intro v h _
    exact ⟨h.2.1,fun e => h.2.2 (.inl (by rw [←e,mate_back])),
      fun e => h.2.2 (.inr (by rw [←e,mate_back])),
      G.rsymm _ _ (G.pair (R.bv _ h.1) (R.ba _ h.2.1) (has_mate _)).1⟩
  obtain ⟨f,e,g,H,ends⟩ := all_protected C ha hb (base_fit ac.1 pc.1 ap ha hb ne large lt) count (Nat.le_refl _)
  exact ⟨f,e,g,⟨⟨H.S.row,H.S.gaps,H.S.ways.mapPred (fun _ h => ⟨h.1,h.2.2⟩),H.S.edge⟩,
    H.bare,H.paid⟩,ends⟩

#print axioms Track.low_blue_choice
#print axioms Track.protected_return
end WildCycles.Track
