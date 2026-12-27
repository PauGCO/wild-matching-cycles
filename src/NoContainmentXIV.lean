import SharingXIV
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem escape_even (hx : c.Out x) (no : ¬ Has n (m+1) G.blue) (many : Picks D (Mask G c x))
    (top0 : Covered D (Mask G c x))
    (nr : ¬ Has n (D+(2*k-1)) G.red) (size : n=m+k)
    (len : m=2*D+(k-2)) (hk : 4≤k) (d : k≤D) :
    ∃y i,c.Out y ∧ Mask G c y i ∧ ¬G.blue x (c.v i) := by
  apply Classical.byContradiction;intro fail
  let A := After G c x
  let V := Rest c A
  let S := fun v => InTour c v ∧ G.blue x v
  let W := fun v => V v ∧ ¬S v
  have stop : Stuck G c := fun ⟨r,_⟩ => no ⟨r⟩
  have inc : ∀u,c.Out u → ∀v,InTour c v → G.blue u v → S v := by
    rintro u hu v ⟨i,hi,rfl⟩ b
    exact ⟨⟨i,hi,rfl⟩,Classical.byContradiction (fun h => fail ⟨u,i,hu,⟨hi,b⟩,h⟩)⟩
  obtain ⟨R,only⟩ := regions_of c stop hx many
  have sv : ∀v,S v → V v := by
    intro v h;refine ⟨h.1,?_⟩
    rintro ⟨i,hi,rfl⟩;exact no_next c stop hx hi h.2
  have even : ∀u,u<n → mate u<n := by intro u hu;unfold mate;split <;> omega
  have top : ∀u,c.Out u → Covered D (Mask G c u) := by
    intro u hu;apply restrict_cov top0
    exact fun i h => ⟨h.1,(inc u hu _ ⟨i,h.1,rfl⟩ h.2).2⟩
  have ac : Count D A := ⟨R.size,top0.map (fun i => c.v (step m i))⟩
  have vc : Count (D+(k-2)) V := by
    have ring : Count (D+(D+(k-2))) (InTour c) := by
      rw [show D+(D+(k-2))=m by omega]
      exact ⟨⟨c.v,fun i h => ⟨i,h,rfl⟩,c.simple⟩,c.v,fun _ e => e⟩
    exact ring.split ac (fun _ h => in_after h)
  have sc : Count D S := by
    obtain ⟨f,mem,inj⟩ := many
    refine ⟨⟨fun i => c.v (f i),fun i hi => ⟨⟨f i,(mem _ hi).1,rfl⟩,(mem _ hi).2⟩,?_⟩,?_⟩
    · exact fun i j hi hj e => inj _ _ hi hj (c.simple _ _ (mem _ hi).1 (mem _ hj).1 e)
    apply restrict_cov (top0.map c.v)
    rintro v ⟨⟨i,hi,rfl⟩,b⟩
    exact ⟨i,⟨hi,b⟩,rfl⟩
  have wc : Count (k-2) W := vc.split sc sv
  have xc : Picks k c.Out := c.outsiders (by omega) (by omega)
  have avoid : ∀u,c.Out u → ∀a,A a → ¬G.blue u a :=
    fun u hu a ha b => R.av _ ha (sv _ (inc _ hu _ (in_after ha) b))
  have iso : ∀a,A a → V (mate a) := by
    intro a ha
    have bd := even _ (R.ba _ ha)
    have edge := (G.pair (R.ba _ ha) bd (has_mate _)).2
    refine ⟨?_,fun h => only _ _ ha h (has_mate _).2 edge⟩
    apply Classical.byContradiction;intro bad
    exact avoid _ ⟨bd,fun i hi e => bad ⟨i,hi,e.symm⟩⟩ _ ha (G.bsymm _ _ edge)
  have zero : Covered 0 (fun a => A a ∧ ¬ V (mate a)) := ⟨id,fun _ h => False.elim (h.2 (iso _ h.1))⟩
  obtain ⟨E,_,eh,ec⟩ := free_count ac vc zero
  have clean : ∀y,c.Out y → Sep (Mask G c y) (Shifted m (Mask G c x)) := by
    rintro y hy _ b ⟨i,hi,rfl⟩;exact avoid _ hy _ ⟨i,hi,rfl⟩ b.2
  apply nr
  apply one_more_place R xc hk (by omega)
    (fun u hu a ha => G.otherwise hu.1 (R.ba _ ha) (R.ax.ne ha hu).symm (avoid _ hu _ ha)) wc.1
    (fun _ t => t.1) (fun u hu v h => G.otherwise hu.1 (R.bv _ h.1) (R.vx.ne h.1 hu).symm
      (fun blue => h.2 (inc _ hu _ h.1.1 blue))) sv (fun _ s w => w.2 s) sc.2 (ec.2.weaken (by omega))
  · intro u hu rest
    have bd := even _ hu.1
    have ring : InTour c (mate u) := Classical.byContradiction
      (fun bad => rest ⟨bd,fun i hi e => bad ⟨i,hi,e.symm⟩⟩)
    have e := G.pair hu.1 bd (has_mate _)
    exact ⟨_,inc _ hu _ ring e.2,e.1⟩
  exact fun unique u y hu hy h => spots_of_pairs hx no many top unique clean sc.1 (fun _ s => s.1) (by omega) hu hy h

#check escape_even
#print axioms Track.escape_even
end WildCycles.Track
