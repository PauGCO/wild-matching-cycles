import Alternating
import CliqueSum
import High
import RoutesXI
set_option autoImplicit false
set_option maxHeartbeats 6200000
namespace WildCycles.Folds
open Split Degree
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}

theorem high_set (hx : c.Out x) (no : ¬ Has n (m+1) G.blue) (p : Picks D (Mask G c x))
    (two : 2≤D) :
    ∃A, Count (D-1) A ∧ (∀u,A u → InTour c u) ∧ (∀u,A u → Picks ((m-1)/2) (Pure G c u)) := by
  let L := After G c x
  have stop : Stuck G c := fun ⟨z,_⟩ => no ⟨z⟩
  have stock := (regions_of c stop hx p).1.size
  have len := c.long
  have good : ∃z,∀u,L u → u≠z → Picks ((m-1)/2) (Pure G c u) := by
    by_cases bad : ∃u,L u ∧ ¬Picks ((m-1)/2) (Pure G c u)
    · obtain ⟨_,⟨i,hi,rfl⟩,low⟩ := bad
      have miss := (pick_or_cover ((m-1)/2-1) (Pure G c (c.v (step m i)))).resolve_left
        (by rwa [show (m-1)/2-1+1=(m-1)/2 by omega])
      refine ⟨c.v (step m i),?_⟩
      rintro _ ⟨j,hj,rfl⟩ e
      exact at_most_one_low c hx no hi hj (fun t => e (by rw [t])) miss
    exact ⟨0,fun u h _ => Classical.byContradiction (fun g => bad ⟨u,h,g⟩)⟩
  obtain ⟨z,hz⟩ := good
  obtain ⟨f,mem,inj⟩ := drop_set (p:=D-1) stock (one_cover z) (by omega)
  refine ⟨Used f (D-1),Count.row (P:=fun u => After G c x u ∧ u≠z) f ⟨mem,inj⟩,?_,?_⟩
  · rintro _ ⟨i,hi,rfl⟩;exact in_after (mem _ hi).1
  rintro _ ⟨i,hi,rfl⟩;exact hz _ (mem _ hi).1 (mem _ hi).2

theorem power (high : ∀u,A u → Picks ((m-1)/2) (Pure G c u))
    (sub : ∀u,A u → InTour c u)
    (miss : ∀i,i<k → Covered D (Avoid G (InTour c) (f i)))
    (easy : Covered (D-1) (Avoid G (InTour c) (f 0)) ∨ ∀v,InTour c v → InTour c (mate v))
    (bd : 1≤D) (length : d+D≤(m-1)/2+1) :
    Supply G (InTour c) A f k d := by
  intro u hu i hi
  have stock := high _ hu
  have basic : Picks ((m-1)/2) (fun v => InTour c v ∧ u≠v ∧ G.red u v) :=
    picks_mono stock (Nat.le_refl _) (fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩)
  by_cases e : i=0
  · subst i;rcases easy with b|b
    · exact ⟨_,_,basic,b,by rw [if_pos rfl];omega⟩
    have mv := b _ (sub _ hu)
    have edge := G.pair (sub _ hu).bd mv.bd (has_mate _)
    have away : Sep (Pure G c u) (fun v => v=mate u) := by
      rintro _ h rfl;exact h.2.2.2 edge.2
    exact ⟨_,_,picks_join stock (Count.single _).1 away
      (fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩) (by rintro _ rfl;exact ⟨mv,(has_mate _).2,edge.1⟩),
      miss _ hi,by rw [if_pos rfl];omega⟩
  exact ⟨_,_,basic,miss _ hi,by rw [if_neg e];omega⟩

end WildCycles.Folds
