import RateXI
set_option autoImplicit false
set_option maxHeartbeats 6200000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}

variable {F : Nat → Prop} {e : Nat → Nat}

theorem border_ring
    (H : PairedRing (G:=G) c) (hx : c.Out x) (no : ¬ Has n (m+1) G.blue)
    (many : Picks D (Mask G c x)) (top : ∀u,c.Out u → Covered D (Mask G c u))
    (lim : k≤D) (large : 4≤D)
    (shape : (r=1 ∧ D=k+1 ∧ Cap G m D) ∨ r=2) (scale : k+4=m-2*D+2*r) (hk : 4≤k)
    (size : n=m+k) (half : 2*D≤m)  :
    Has n (D+(2*k-r)) G.red := by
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

  have lo : 1≤r := by omega
  have hi : r≤2 := by omega
  have slope : k+2≤D+r := by omega
  have run := fun (q : Nat) (Y : Nat → Prop) (qc : Count q Y) (qx : ∀u,Y u → c.Out u)
    (pos : 1≤q) (small : q<k) => finish_border R ac vc xc qc qx miss lim large scale lo hi slope pos small
  by_cases some : ∃u,Q u
  · have thin : Covered (k-1) Q := by
      apply restrict_cov (xc.2.erase hx)
      rintro y ⟨oy,i,hi,b⟩
      exact ⟨oy,fun e => no_next c stop hx hi (e ▸ b)⟩
    obtain ⟨q,le,qc⟩ := measure thin
    have pos : 1≤q := by
      obtain ⟨u,hu⟩ := some
      obtain ⟨_,mem⟩ := qc.2
      obtain ⟨_,lt,_⟩ := mem _ hu;omega
    apply run q Q qc (fun _ z => z.1) pos (by omega) rich
    · intro y z hy hz _
      obtain ⟨f,mem,inj⟩ := many
      refine ⟨fun i => Hpos (J:=G) c (f i),?_,?_⟩
      · intro i hi
        have l := common_H hx no hy (mem i hi)
        exact ⟨l.1,l.2,(common_H hx no hz (mem i hi)).2⟩
      intro i j hi hj e
      exact inj _ _ hi hj (H_injective (G:=G) (c:=c) (mem _ hi).1 (mem _ hj).1 e)
    rcases shape with ⟨rfl,eq,cap⟩|rfl
    · have cost : Covered q (fun u => A u ∧ ¬V (mate u)) := by
        apply restrict_cov (qc.2.map mate)
        exact fun u t => ⟨mate u,(off u t.1 t.2).1,mate_back _⟩
      exact capped_one hx no cap many large qc pos (by omega) cost ac vc
    exact capped_two R ac vc miss only large qc (fun _ z => z.1) pos off
  apply run 1 (fun v => v=x) (Count.single x) (by rintro _ rfl;exact hx) (by omega) (by omega)
  · exact fun y h _ => rich y h (fun t => some ⟨_,t⟩)
  · rintro _ _ rfl rfl ne;exact False.elim (ne rfl)
  rcases shape with ⟨rfl,eq,cap⟩|rfl
  · have cost : Covered 0 (fun u => A u ∧ ¬V (mate u)) :=
      ⟨id,fun _ h => False.elim (some ⟨_,(off _ h.1 h.2).1⟩)⟩
    exact capped_none hx no cap many large (by omega) cost ac vc
  exact capped_two R ac vc miss only large (Count.single x) (by rintro _ rfl;exact hx)
    (by omega) (fun _ h u => False.elim (some ⟨_,(off _ h u).1⟩))

#print axioms Track.border_ring
end WildCycles.Track
