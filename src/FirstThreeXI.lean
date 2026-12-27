import FirstGapXI
set_option autoImplicit false
set_option maxHeartbeats 6200000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}

variable {F : Nat → Prop} {e : Nat → Nat}


theorem first_ends {E : Nat}
    (R : Regions G A V X D) (ac : Count D A) (vc : Count (D+w) V)
    (xc : Count k X) (qc : Count q Q) (qx : ∀u,Q u → X u)
    (miss : ∀u,X u → Covered D (Missing G A V u))
    (lim : k≤D) (large : 4≤D) (kw : w=k+1) (pos : 1≤q) (small : q<k)
    (rich : ∀x,X x → ¬Q x → ∀v,A v → G.red x v)
    (poor : ∀x y,Q x → Q y → x≠y → Common G V D x y)
    (only : ∀u v,A u → A v → u≠v → ¬G.blue u v)
    (off : ∀u,A u → ¬V (mate u) → Q (mate u) ∧ G.red (mate u) u)
    (cost : Covered h (fun u => A u ∧ ¬V (mate u)))
    (bound : h+1≤q+E) (tiny : E≤1)
    (extra : ∀y,Q y → Picks (w+E) (fun v => V v ∧ G.red y v)) :
    Has n (D+(2*k-1)) G.red := by
  let P := fun u => X u ∧ ¬Q u
  have px : ∀u,P u → X u := fun _ h => h.1
  have pq : Sep P Q := fun _ t p => t.2 p
  have good : ∀x,P x → ∀v,A v → G.red x v := fun _ h => rich _ h.1 h.2
  have fullP : Count (k-q) P := (show Count (q+(k-q)) X by
      rw [show q+(k-q)=k by omega];exact xc).split qc qx
  have stock : ∀x,P x → Picks w (fun v => V v ∧ G.red x v) := by
    intro x h
    apply picks_mono (drop_set (p:=w) vc.1 (miss _ h.1) (by omega)) (Nat.le_refl _)
    exact fun _ t => ⟨t.1,Classical.byContradiction (fun u => t.2 ⟨.inr t.1,u⟩)⟩
  obtain ⟨f,row,a,b,z,u,i,l,ab,zu,left,right⟩ :=
    choose_ends R only miss large qx qc.1 pos (fun _ => qc.2) off
  exact first_gap R ac fullP px qx pq pos (by omega) lim large (by omega) kw row poor left right
    zu ab good stock (lock_count ac vc cost a b) (by omega) tiny extra

theorem first_three
    (H : PairedRing (G:=G) c) (hx : c.Out x) (no : ¬ Has n (m+1) G.blue)
    (many : Picks D (Mask G c x)) (top : ∀u,c.Out u → Covered D (Mask G c u))
    (lim : k≤D) (large : 4≤D)
    (scale : k+1=m-2*D) (hk : 4≤k)
    (size : n=m+k) (half : 2*D≤m)  :
    Has n (D+(2*k-1)) G.red := by
  let A := After G c x
  let V := Rest c A
  let Q := ExceptionalBase G c x
  let w := m-2*D
  have stop : Stuck G c := fun ⟨d,_⟩ => no ⟨d⟩
  obtain ⟨R,only⟩ := regions_of c stop hx many
  have miss : ∀u,c.Out u → Covered D (Missing G A V u) := by
    intro u hu;apply restrict_cov (missed hu (top _ hu))
    exact fun _ t => ⟨t.1.elim in_after (fun l => l.1),t.2⟩
  have ac : Count D A := ⟨R.size,(top _ hx).map (fun i => c.v (step m i))⟩
  have vc : Count (D+w) V := by
    have ring : Count (D+(D+w)) (InTour c) := by
      rw [show D+(D+w)=m by unfold w;omega]
      exact ⟨⟨c.v,fun i h => ⟨i,h,rfl⟩,c.simple⟩,c.v,fun _ e => e⟩
    exact ring.split ac (fun _ h => in_after h)
  have xc : Count k c.Out := ⟨c.outsiders (by omega) (by omega),c.outside_cover (by omega)⟩
  have off : ∀a,A a → ¬V (mate a) → Q (mate a) ∧ G.red (mate a) a := by
    intro a ha gone
    have z : mate a<n := by obtain ⟨i,h,rfl⟩ := in_after ha;exact H i h
    have edge := G.pair (R.ba _ ha) z (has_mate _)
    have old : ¬A (mate a) := fun h => only _ _ ha h (has_mate _).2 edge.2
    have out : c.Out (mate a) := ⟨z,fun i hi e => gone ⟨⟨i,hi,e.symm⟩,old⟩⟩
    obtain ⟨i,hi,eq⟩ := ha
    exact ⟨⟨out,i,hi,by rw [eq];exact G.bsymm _ _ edge.2⟩,G.rsymm _ _ edge.1⟩
  have rich : ∀y,c.Out y → ¬Q y → ∀a,A a → G.red y a := by
    rintro y hy ok _ ⟨i,hi,rfl⟩
    exact G.otherwise hy.1 (c.bound _ (step_lt hi.1)) (hy.2 _ (step_lt hi.1))
      (fun b => ok ⟨hy,i,hi,b⟩)
  have mv : m=2*D+w := by unfold w;omega


  have thin : Covered (k-1) Q := by
    apply restrict_cov (xc.2.erase hx)
    rintro y ⟨oy,i,hi,b⟩
    exact ⟨oy,fun e => no_next c stop hx hi (e ▸ b)⟩
  obtain ⟨q,le,qc⟩ := measure thin
  have qx : ∀u,Q u → c.Out u := fun _ h => h.1
  by_cases pos : 1≤q
  · have cost : Covered q (fun u => A u ∧ ¬V (mate u)) := by
      apply restrict_cov (qc.2.map mate)
      exact fun u h => ⟨mate u,(off u h.1 h.2).1,mate_back _⟩
    have ext : ∀y,Q y → Picks (w+1) (fun v => V v ∧ G.red y v) :=
      fun _ h => reliable_count h (by omega) (top _ hx) (top _ h.1) (by omega)
    apply first_ends R ac vc xc qc qx miss lim large (by omega) pos (by omega) rich _ only off cost
        (by omega) (by omega) ext
    intro y z hy hz _
    obtain ⟨f,mem,inj⟩ := many
    refine ⟨fun i => Hpos (J:=G) c (f i),?_,?_⟩
    · intro i hi
      have l := common_H hx no hy (mem i hi)
      exact ⟨l.1,l.2,(common_H hx no hz (mem i hi)).2⟩
    intro i j hi hj e
    exact inj _ _ hi hj (H_injective (G:=G) (c:=c) (mem _ hi).1 (mem _ hj).1 e)
  have none : ∀y,¬Q y := by
    intro y h
    obtain ⟨_,mem⟩ := qc.2
    obtain ⟨i,hi,_⟩ := mem _ h;omega
  have isolated : ∀a,A a → V (mate a) := by
    intro a ha;exact Classical.byContradiction (fun u => none _ (off a ha u).1)
  have cost : Covered 0 (fun u => A u ∧ ¬V (mate u)) :=
    ⟨id,fun _ h => False.elim (h.2 (isolated _ h.1))⟩
  apply first_ends (E:=0) R ac vc xc (Count.single x) (by rintro _ rfl;exact hx)
    miss lim large (by omega) (by omega) (by omega) (fun y h _ => rich _ h (none y))
    (by rintro _ _ rfl rfl e;exact False.elim (e rfl)) only
    (fun _ h u => False.elim (u (isolated _ h))) cost (by omega) (by omega)
  rintro _ rfl
  apply picks_mono (drop_set (p:=w) vc.1 (miss _ hx) (by omega)) (Nat.le_refl _)
  exact fun _ t => ⟨t.1,Classical.byContradiction (fun u => t.2 ⟨.inr t.1,u⟩)⟩

#print axioms Track.first_three
end WildCycles.Track
