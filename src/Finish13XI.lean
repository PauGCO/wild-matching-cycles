import Stock13XI
import Two13XI
import FiveStartsXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem finish13
    (H : PairedRing (G:=G) c) (hx : c.Out x) (no : ¬ Has n (m+1) G.blue)
    (many : Picks 5 (Mask G c x)) (top : ∀u,c.Out u → Covered 5 (Mask G c u))
    (length : m=12) (size : n=17) (small : Covered 2 (ExceptionalBase G c x)) :
    Has n 13 G.red := by
  let A := After G c x
  let V := Rest c A
  let Q := ExceptionalBase G c x
  let w := 2
  have stop : Stuck G c := fun ⟨d,_⟩ => no ⟨d⟩
  obtain ⟨R,only⟩ := regions_of c stop hx many
  have ac : Count 5 A := ⟨R.size,(top _ hx).map (fun i => c.v (step m i))⟩
  have vc : Count (5+w) V := by
    have ring : Count (5+(5+w)) (InTour c) := by
      rw [show 5+(5+w)=m by unfold w;omega]
      exact ⟨⟨c.v,fun i h => ⟨i,h,rfl⟩,c.simple⟩,c.v,fun _ e => e⟩
    exact ring.split ac (fun _ h => in_after h)
  have xc := c.outsiders (k:=5) (by omega) (by omega)
  have off : ∀a,A a → ¬V (mate a) → Q (mate a) ∧ G.red (mate a) a := by
    intro a ha gone
    have z : mate a<n := by obtain ⟨i,h,rfl⟩ := in_after ha;exact H i h
    have edge := G.pair (R.ba _ ha) z (has_mate _)
    have old : ¬A (mate a) := fun h => only _ _ ha h (has_mate _).2 edge.2
    have out : c.Out (mate a) := ⟨z,fun i hi e => gone ⟨⟨i,hi,e.symm⟩,old⟩⟩
    obtain ⟨i,hi,eq⟩ := ha
    exact ⟨⟨out,i,hi,by rw [eq];exact G.bsymm _ _ edge.2⟩,G.rsymm _ _ edge.1⟩
  have miss : ∀u,c.Out u → Covered 5 (Missing G A V u) := by
    intro u hu;apply restrict_cov (missed hu (top _ hu))
    exact fun _ t => ⟨t.1.elim in_after (fun l => l.1),t.2⟩
  have rich : ∀y,c.Out y → ¬Q y → ∀a,A a → G.red y a := by
    rintro y hy ok _ ⟨i,hi,rfl⟩
    exact G.otherwise hy.1 (c.bound _ (step_lt hi.1)) (hy.2 _ (step_lt hi.1))
      (fun b => ok ⟨hy,i,hi,b⟩)
  have stock : ∀u,c.Out u → Picks 2 (fun v => V v ∧ G.red u v) := by
    intro u hu
    apply picks_mono (drop_set (p:=2) vc.1 (miss _ hu) (by decide)) (Nat.le_refl _)
    exact fun _ t => ⟨t.1,Classical.byContradiction (fun u => t.2 ⟨.inr t.1,u⟩)⟩
  have full : Count 5 c.Out := ⟨xc,c.outside_cover (by omega)⟩
  have qx : ∀u,Q u → c.Out u := fun _ h => h.1
  have conclude : ∀y,c.Out y → (∀u,Q u → u=y) → ∀h,h≤3 → Covered h (Unclaimed A V) →
      Picks (h+2) (fun v => V v ∧ G.red y v) → Has n 13 G.red := by
    intro y hy solo h le pool extra
    let P := fun u => c.Out u ∧ u≠y
    have pc : Picks 4 P := drop_set xc (one_cover y) (by decide)
    have px : ∀u,P u → c.Out u := fun _ t => t.1
    have clean : ∀u,P u → Sep (Mask G c u) (Shifted m (Mask G c x)) := by
      rintro u hu v t ⟨i,hi,rfl⟩
      exact hu.2 (solo _ ⟨hu.1,i,hi,t.2⟩)
    exact lone13 R pc px (fun u t => rich _ t.1 (fun z => t.2 (solo _ z)))
      hy (fun t => t.2 rfl) pool le extra (fun _ t => stock _ t.1)
      (stock13 hx no length size many top vc.1 pc px clean)
  obtain ⟨q,hq,qc⟩ := measure small
  by_cases two : q=2
  · subst q
    obtain ⟨y,hy⟩ := first_at qc.1 (by decide)
    obtain ⟨z,hz,zy⟩ := has_extra qc.1 (one_cover y) (by decide)
    have pair : Picks 2 (fun u => u=y ∨ u=z) :=
      picks_join (Count.single y).1 (Count.single z).1 (by rintro _ rfl rfl;exact zy rfl)
        (fun _ t => .inl t) (fun _ t => .inr t)
    have sub : ∀u,u=y ∨ u=z → Q u := by rintro _ (rfl|rfl) <;> assumption
    have cap : ∀a,A a → ¬V (mate a) → mate a=y ∨ mate a=z :=
      fun a t u => all_if_full pair sub qc.2 (off a t u).1
    have poor : Common G V 5 y z := by
      obtain ⟨f,mem,inj⟩ := many
      refine ⟨fun i => Hpos (J:=G) c (f i),?_,?_⟩
      · intro i hi
        have l := common_H hx no hy (mem i hi)
        exact ⟨l.1,l.2,(common_H hx no hz (mem i hi)).2⟩
      intro i j hi hj e
      exact inj _ _ hi hj (H_injective (G:=G) (c:=c) (mem _ hi).1 (mem _ hj).1 e)
    have pc : Count 3 (fun u => c.Out u ∧ ¬Q u) := full.split qc qx
    exact two13 R ac vc pc.1 (fun _ t => t.1) (fun _ t => rich _ t.1 t.2) hy.1 hz.1
      (fun t => t.2 hy) (fun t => t.2 hz) (Ne.symm zy) cap poor (fun _ t => stock _ t.1)
  by_cases some : ∃u,Q u
  · obtain ⟨y,hy⟩ := some
    have solo : ∀u,Q u → u=y := by
      intro u hu
      obtain ⟨f,t⟩ := qc.2
      obtain ⟨i,hi,ei⟩ := t u hu
      obtain ⟨l,hl,el⟩ := t y hy
      rw [←ei,←el,show i=l by omega]
    have cost : Covered 1 (fun a => A a ∧ ¬V (mate a)) := by
      apply restrict_cov ((one_cover y).map mate)
      exact fun a h => ⟨_,solo _ (off a h.1 h.2).1,mate_back _⟩
    obtain ⟨E,_,eh,ec⟩ := free_count ac vc cost
    apply conclude _ hy.1 solo 3 (by decide) (ec.2.weaken (by unfold w at eh;omega))
    obtain ⟨f,mr,inj⟩ := many
    exact ⟨fun i => Hpos (J:=G) c (f i),fun _ h => common_H hx no hy (mr _ h),
      fun i j hi hj e => inj _ _ hi hj (H_injective (G:=G) (c:=c) (mr _ hi).1 (mr _ hj).1 e)⟩
  have isolated : ∀a,A a → V (mate a) := by
    intro a ha
    exact Classical.byContradiction (fun u => some ⟨_,(off _ ha u).1⟩)
  have bd : ∀v,A v ∨ c.Out v → v<2*9 := by
    intro v h
    have : v<n := h.elim (R.ba _) (fun t => t.1)
    omega
  have iso : ∀a,A a → ¬(A (mate a) ∨ c.Out (mate a)) := by
    intro a ha u
    exact u.elim (fun t => R.av _ t (isolated _ ha)) (R.vx _ (isolated _ ha))
  obtain ⟨z,hz⟩ := first_at (pair_stock (j:=1) R.size xc R.ax bd iso (by decide)) (by decide)
  have clean : ∀u,c.Out u → Sep (Mask G c u) (Shifted m (Mask G c x)) := by
    rintro u hu v t ⟨i,hi,rfl⟩
    exact some ⟨u,hu,i,hi,t.2⟩
  obtain ⟨y,hy,surplus⟩ := extra13 hx no length many vc.1 clean hz.1 hz.2.1
  have cost : Covered 0 (fun a => A a ∧ ¬V (mate a)) :=
    ⟨id,fun _ h => False.elim (h.2 (isolated _ h.1))⟩
  obtain ⟨E,_,eh,ec⟩ := free_count ac vc cost
  exact conclude _ hy (fun u h => False.elim (some ⟨u,h⟩)) 2 (by decide)
    (ec.2.weaken (by unfold w at eh;omega)) surplus

theorem rare13 : RareTest 13 2 := by
  intro J c H no x hx p top small
  exact finish13 H hx no p top (by decide) (by decide) small

#print axioms Track.finish13
#print axioms Track.rare13
end WildCycles.Track
