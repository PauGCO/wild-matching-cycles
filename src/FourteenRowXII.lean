import BothSixXII
import ThirteenXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem six_diag : RingTest 14 14 6 := by
  intro J c H no ⟨x,hx,p⟩ top
  exact both_six H hx no p top (by decide) (by decide)

theorem six_step : RingTest 14 15 6 := by
  intro J c H no ⟨x,hx,p⟩ top
  exact both_six H hx no p top (by decide) (by decide)

theorem high_cap14 (len : 14≤t) (bound : 3≤D)
    (J : Game (target 14 t)) (nr : ¬Has (target 14 t) 14 J.red)
    (nb : ¬Has (target 14 t) t J.blue)
    (step : ∀j,D<j → 2*j≤t-1 → RingTest 14 t j) :
    ∀C : Tour (target 14 t) (t-1) J.blue, PairedRing (G:=J) C →
      ∀v,C.Out v → Covered D (Mask J C v) := by
  intro C h u hu
  apply (pick_or_cover D _).resolve_left;intro over
  have cov : ∀v,C.Out v → Covered (t-1) (Mask J C v) :=
    fun _ _ => ⟨id,fun i z => ⟨i,z.1,rfl⟩⟩
  obtain ⟨j,_,ub,w⟩ := largest C cov
  have ge := count_le over (ub _ hu)
  obtain ⟨a,ha,att⟩ := w.resolve_left (by omega)
  have no : ¬ Has (target 14 t) (t-1+1) J.blue := by
    rw [show t-1+1=t by omega];exact nb
  have half := half_ring C ha (fun ⟨c,_⟩ => no ⟨c⟩) att
  exact nr (step j (by omega) half J C h nb ⟨a,ha,att⟩ ub)

theorem four_diag (test : RingTest 14 14 5) : RingTest 14 14 4 := by
  intro J c H no ⟨x,hx,p⟩ _
  apply Classical.byContradiction;intro nr
  have cap := high_cap14 (D:=4) (by decide : 14≤14) (by decide) J nr no (by
    intro j ge le
    rcases (by omega : j=5 ∨ j=6) with rfl|rfl
    · exact test
    exact six_diag)
  exact nr (walk_peak (k:=5) H hx no (by decide) p cap (by decide) (by decide)
    (by decide) (by decide))

theorem five_step14 : RingTest 14 15 5 := by
  intro J c H no ⟨x,hx,p⟩ _
  apply Classical.byContradiction;intro nr
  have cap := high_cap14 (D:=5) (by decide : 14≤15) (by decide) J nr no (by
    intro j ge le
    rcases (by omega : j=6 ∨ j=7) with rfl|rfl
    · exact six_step
    exact edge_test (by decide) (by decide) (by decide))
  exact nr (smaller_peak H hx no (by decide) (by decide) (by decide) p cap)

theorem six_more : RingTest 14 16 6 := by
  intro J c H no ⟨x,hx,p⟩ top
  exact even_high (k:=5) (r:=2) H hx no p top (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem table14 (test : RingTest 14 14 5) : Tests14 23 := by
  intro t j _ h
  obtain ⟨lo,_,l,r,_⟩ := h
  by_cases late : 17≤t
  · exact three_ring (by decide) late
  rcases (by omega : t=14 ∨ t=15 ∨ t=16) with rfl|rfl|rfl
  · change 2≤j at l;change j≤6 at r
    rcases (by omega : j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6) with rfl|rfl|rfl|rfl|rfl
    · exact new_test (by decide) (by decide) (by decide)
    · exact new_test (by decide) (by decide) (by decide)
    · exact four_diag test
    · exact test
    exact six_diag
  · change 3≤j at l;change j≤7 at r
    rcases (by omega : j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7) with rfl|rfl|rfl|rfl|rfl
    · exact new_test (by decide) (by decide) (by decide)
    · exact new_test (by decide) (by decide) (by decide)
    · exact five_step14
    · exact six_step
    exact edge_test (by decide) (by decide) (by decide)
  change 3≤j at l;change j≤7 at r
  rcases (by omega : j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7) with rfl|rfl|rfl|rfl|rfl
  · exact new_test (by decide) (by decide) (by decide)
  · exact new_test (by decide) (by decide) (by decide)
  · exact new_test (by decide) (by decide) (by decide)
  · exact six_more
  exact edge_test (by decide) (by decide) (by decide)

#check table14
#print axioms Track.six_diag
#print axioms Track.six_step
#print axioms Track.high_cap14
#print axioms Track.four_diag
#print axioms Track.five_step14
#print axioms Track.six_more
#print axioms Track.table14
end WildCycles.Track
