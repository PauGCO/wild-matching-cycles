import Lone14XII
import Stock14XII
import FiveStartsXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem both_six
    (H : PairedRing (G:=G) c) (hx : c.Out x) (no : ¬ Has n (m+1) G.blue)
    (many : Picks 6 (Mask G c x)) (top : ∀u,c.Out u → Covered 6 (Mask G c u))
    (length : 13≤m ∧ m≤14) (size : n=m+5) :
    Has n 14 G.red := by
  let A := After G c x
  let V := Rest c A
  let Q := ExceptionalBase G c x
  let w := m-12
  have width : 1≤w ∧ w≤2 := by unfold w;omega
  have stop : Stuck G c := fun ⟨d,_⟩ => no ⟨d⟩
  obtain ⟨R,only⟩ := regions_of c stop hx many
  have ac : Count 6 A := ⟨R.size,(top _ hx).map (fun i => c.v (step m i))⟩
  have vc : Count (6+w) V := by
    have ring : Count (6+(6+w)) (InTour c) := by
      rw [show 6+(6+w)=m by unfold w;omega]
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
  have miss : ∀u,c.Out u → Covered 6 (Missing G A V u) := by
    intro u hu;apply restrict_cov (missed hu (top _ hu))
    exact fun _ t => ⟨t.1.elim in_after (fun l => l.1),t.2⟩
  have rich : ∀y,c.Out y → ¬Q y → ∀a,A a → G.red y a := by
    rintro y hy ok _ ⟨i,hi,rfl⟩
    exact G.otherwise hy.1 (c.bound _ (step_lt hi.1)) (hy.2 _ (step_lt hi.1))
      (fun b => ok ⟨hy,i,hi,b⟩)

  have stock : ∀u,c.Out u → Picks w (fun v => V v ∧ G.red u v) := by
    intro u hu
    apply picks_mono (drop_set (p:=w) vc.1 (miss _ hu) (by omega)) (Nat.le_refl _)
    exact fun _ t => ⟨t.1,Classical.byContradiction (fun u => t.2 ⟨.inr t.1,u⟩)⟩
  have full : Count 5 c.Out := ⟨xc,c.outside_cover (by omega)⟩
  have qx : ∀u,Q u → c.Out u := fun _ h => h.1
  obtain ⟨q,hq,qc⟩ := measure (restrict_cov full.2 qx)
  have cost : Covered q (fun a => A a ∧ ¬V (mate a)) := by
    apply restrict_cov (qc.2.map mate)
    exact fun a h => ⟨_,(off _ h.1 h.2).1,mate_back _⟩
  obtain ⟨E,_,eh,ec⟩ := free_count ac vc cost
  by_cases pos : 2≤q
  · by_cases endgame : 4≤q ∨ (q=3 ∧ m=14)
    · exact near_ring (U:=m-13) (k:=5) (r:=2) H hx no many top
        (by decide) (by intro;decide) (by decide) (by decide) (by omega) (by decide)
        (by omega) (by decide) qc pos (by omega) (by omega) size (by omega)
    have poor : ∀y z,Q y → Q z → y≠z → Common G V 6 y z := by
      intro y z hy hz _
      obtain ⟨f,mem,inj⟩ := many
      refine ⟨fun i => Hpos (J:=G) c (f i),?_,?_⟩
      · intro i hi
        have l := common_H hx no hy (mem i hi)
        exact ⟨l.1,l.2,(common_H hx no hz (mem i hi)).2⟩
      intro i j hi hj e
      exact inj _ _ hi hj (H_injective (G:=G) (c:=c) (mem _ hi).1 (mem _ hj).1 e)
    let P := fun u => c.Out u ∧ ¬Q u
    have pc : Count (5-q) P := (show Count (q+(5-q)) c.Out by
      rw [show q+(5-q)=5 by omega];exact full).split qc qx
    have supply : ∀v,Q v → Supply G A V v := fun _ h => tap hx no h many ec.2 (by unfold w at eh;omega)
    obtain ⟨f,row,_⟩ := ordered_row id qc.1
    obtain ⟨a,b,ab,left,right⟩ := take_arms R (supply _ (row.mem 0 (by omega)))
      (supply _ (row.mem (q-1) (by omega)))
    exact join_return (k:=5) (r:=2) R (P:=P) (fun _ t => t.1) qx (fun _ t z => t.2 z)
      (by omega) (by omega) (by decide) row poor left right (fun e => ab (mate_inj e))
      (plain_path R ac vc cost pc (fun _ t => t.1) left right ab (fun _ t => rich _ t.1 t.2)
        (fun _ t => stock _ t.1) (by decide) (by decide) (by omega) (by omega) (by decide)
        (by decide) (by intro i j h l;omega))
  have conclude : ∀y,c.Out y → (∀u,Q u → u=y) →
      Picks (E+2) (fun v => V v ∧ G.red y v) →
      (m=13 → Picks (E+3) (fun v => V v ∧ G.red y v)) → Has n 14 G.red := by
    intro y hy solo extra surplus
    let P := fun u => c.Out u ∧ u≠y
    have pc : Picks 4 P := drop_set xc (one_cover y) (by decide)
    have px : ∀u,P u → c.Out u := fun _ t => t.1
    have clean : ∀u,P u → Sep (Mask G c u) (Shifted m (Mask G c x)) := by
      rintro u hu v t ⟨i,hi,rfl⟩
      exact hu.2 (solo _ ⟨hu.1,i,hi,t.2⟩)

    apply lone14 R pc px (fun u t => rich _ t.1 (fun z => t.2 (solo _ z)))
      hy (fun t => t.2 rfl) ec.2 (by omega) extra (fun _ t => picks_mono (stock _ t.1) (by omega) (fun _ z => z))
    by_cases small : m=13
    · exact .inl (surplus small)
    have vc8 : Picks 8 V := picks_mono vc.1 (by unfold w;omega) (fun _ t => t)
    exact .inr ⟨fun u t => picks_mono (stock _ t.1) (by unfold w;omega) (fun _ z => z),
      stock14 hx no (by omega) (by omega) many top vc8 pc px clean⟩
  by_cases some : ∃u,Q u
  · obtain ⟨y,hy⟩ := some
    have solo : ∀u,Q u → u=y := by
      intro u hu
      obtain ⟨f,t⟩ := qc.2
      obtain ⟨i,hi,ei⟩ := t u hu
      obtain ⟨l,hl,el⟩ := t y hy
      rw [←ei,←el,show i=l by omega]

    have all : Picks 6 (fun v => V v ∧ G.red y v) := by
      obtain ⟨f,mr,inj⟩ := many
      exact ⟨fun i => Hpos (J:=G) c (f i),fun _ h => common_H hx no hy (mr _ h),
        fun i j hi hj e => inj _ _ hi hj (H_injective (G:=G) (c:=c) (mr _ hi).1 (mr _ hj).1 e)⟩
    exact conclude y hy.1 solo (picks_mono all (by omega) (fun _ z => z))
      (fun _ => picks_mono all (by omega) (fun _ z => z))
  have isolated : ∀a,A a → V (mate a) := by
    intro a ha
    exact Classical.byContradiction (fun u => some ⟨_,(off _ ha u).1⟩)
  have bd : ∀v,A v ∨ c.Out v → v<2*10 := by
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

  have vc7 : Picks (m-6) V := picks_mono vc.1 (by unfold w;omega) (fun _ t => t)
  obtain ⟨y,hy,surplus⟩ := extra14 hx no length many vc7 clean hz.1 hz.2.1
  have none : Covered 0 (fun a => A a ∧ ¬V (mate a)) :=
    ⟨id,fun _ h => False.elim (h.2 (isolated _ h.1))⟩
  obtain ⟨e,_,le,ec'⟩ := free_count ac vc none
  have := count_le ec.1 ec'.2
  exact conclude _ hy (fun u h => False.elim (some ⟨u,h⟩))
    (picks_mono surplus (by omega) (fun _ t => t))
    (fun _ => picks_mono surplus (by unfold w at le;omega) (fun _ t => t))
#check both_six
#print axioms Track.both_six
end WildCycles.Track
