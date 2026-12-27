import RowsXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem diagonal13 (test5 : RingTest 13 13 5) : RingTest 13 13 4 := by
  intro J c H no ⟨x,hx,p⟩ _
  apply Classical.byContradiction;intro nr
  have stop : ¬Has (target 13 13) (13-1+1) J.blue := no
  have cap : ∀U : Tour (target 13 13) (13-1) J.blue,
      PairedRing (G:=J) U → ∀u,U.Out u → Covered 4 (Mask J U u) := by
    intro C h u hu
    apply (pick_or_cover 4 _).resolve_left;intro four
    have cov : ∀v,C.Out v → Covered (13-1) (Mask J C v) :=
      fun _ _ => ⟨id,fun i t => ⟨i,t.1,rfl⟩⟩
    obtain ⟨j,_,ub,w⟩ := largest C cov
    have ge := count_le four (ub _ hu)
    obtain ⟨a,ha,att⟩ := w.resolve_left (by omega)
    have half := half_ring C ha (fun ⟨c,_⟩ => stop ⟨c⟩) att
    have test : RingTest 13 13 j := by
      rcases (by omega : j=5 ∨ j=6) with rfl|rfl
      · exact test5
      exact edge_test (by decide) (by decide) (by decide)
    exact nr (test J C h no ⟨a,ha,att⟩ ub)
  exact nr (trim_peak (k:=5) (d:=3) H hx stop (by decide) p cap (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide))

def PairThirteen : Prop := RingTest 13 13 5 ∧ RingTest 13 14 5

theorem pair_thirteen : Tests13 ↔ PairThirteen := by
  constructor
  · intro test
    exact ⟨test 13 5 (by unfold Listed13 interval13;decide),
      test 14 5 (by unfold Listed13 interval13;decide)⟩
  rintro ⟨a,b⟩ t j ⟨lo,_,l,h⟩
  by_cases late : 15≤t
  · exact three_ring (by decide) late
  rcases (by omega : t=13 ∨ t=14) with rfl|rfl <;> change 3≤j at l <;> change j≤6 at h <;>
    rcases (by omega : j=3 ∨ j=4 ∨ j=5 ∨ j=6) with rfl|rfl|rfl|rfl
  · exact new_test (by decide) (by decide) (by decide)
  · exact diagonal13 a
  · exact a
  · exact edge_test (by decide) (by decide) (by decide)
  · exact new_test (by decide) (by decide) (by decide)
  · exact new_test (by decide) (by decide) (by decide)
  · exact b
  exact edge_test (by decide) (by decide) (by decide)

theorem last_five (d : DiracStatement) (w : WeakStatement) :
    FullFormula ↔ PairThirteen ∧ RestrictedFive := by
  rw [conditional_five d w,pair_thirteen]

theorem thirteen_if (p : PairThirteen) (ht : 13≤t) : Exact 13 t (answer 13 t) :=
  through_thirteen tests_verified (pair_thirteen.mpr p) (by decide) ht (by decide)
#check pair_thirteen
#check thirteen_if
#check last_five
#print axioms Track.diagonal13
#print axioms Track.pair_thirteen
#print axioms Track.last_five
#print axioms Track.thirteen_if
end WildCycles.Track
