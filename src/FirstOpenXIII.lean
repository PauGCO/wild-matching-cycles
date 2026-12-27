import FifteenXIII
import ExceptFiveXII
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem cap15 (J : Game (target 15 16)) (nr : ¬ Has (target 15 16) 15 J.red)
    (nb : ¬ Has (target 15 16) 16 J.blue)
    (step : ∀j,D<j → j≤6 → RingTest 15 16 j) : Cap J (16-1) D := by
  intro C u hu
  apply (pick_or_cover D _).resolve_left;intro over
  have cov : ∀v,C.Out v → Covered (16-1) (Mask J C v) :=
    fun _ _ => ⟨id,fun i t => ⟨i,t.1,rfl⟩⟩
  obtain ⟨j,_,ub,w⟩ := largest C cov
  have ge := count_le over (ub _ hu)
  obtain ⟨a,ha,att⟩ := w.resolve_left (by omega)
  have h : PairedRing (G:=J) C := by
    intro i hi;have sz := C.bound _ hi
    change C.v i<20 at sz;change mate (C.v i)<20
    unfold mate;split <;> omega
  have six := (final_height (by decide : 15≤15) (by decide : 15≤16)
     (by unfold Five Tie;omega) J nr nb C h ha att ub).2 rfl rfl
  exact nr (step j ge six J C h nb ⟨a,ha,att⟩ ub)

theorem medium15 (test : RingTest 15 16 6) : RingTest 15 16 5 := by
  intro J c _ no ⟨x,hx,p⟩ _
  apply Classical.byContradiction;intro nr
  have cap := cap15 (D:=5) J nr no (by intro j lo hi;rw [show j=6 by omega];exact test)
  exact nr (perfect_peak hx no (by decide) (by decide) p cap (by decide))

theorem below15 (test : RingTest 15 16 6) : RingTest 15 16 4 := by
  intro J c _ no ⟨x,hx,p⟩ top
  apply Classical.byContradiction;intro nr
  have cap := cap15 (D:=4) J nr no (by
    intro j lo hi
    rcases (by omega : j=5 ∨ j=6) with rfl|rfl
    · exact medium15 test
    exact test)
  exact nr (tight_capped (k:=5) (d:=5) hx no p top cap (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide))

theorem first_open : Exact 15 16 20 ↔ RingTest 15 16 6 := by
  constructor
  · intro h J c _ no _ _
    exact (h.1 J).resolve_right no
  intro test
  apply exact_of_upper (by decide : 3≤15) (by decide : 15≤16)
  refine lift_off (by decide) (by decide) (diagonal_multiples (by decide : 2≤5)).1 ?_
  apply dense_reduction (by decide) (by decide)
  intro _ J C H no ⟨x,hx,p⟩
  apply Classical.byContradiction;intro nr
  have cap := cap15 (D:=3) J nr no (by
    intro j lo hi
    rcases (by omega : j=4 ∨ j=5 ∨ j=6) with rfl|rfl|rfl
    · exact below15 test
    · exact medium15 test
    exact test)
  obtain ⟨j,_,ub,w⟩ := largest C (cap C)
  have ge := count_le p (ub _ hx)
  obtain ⟨a,ha,att⟩ := w.resolve_left (by omega)
  change 2≤j at ge
  have direct : RingTest 15 16 j := by
    rcases (by omega : j=2 ∨ j=3) with rfl|rfl <;> exact new_test (by decide) (by decide) (by decide)
  exact nr (direct J C H no ⟨a,ha,att⟩ ub)

#check first_open
#print axioms Track.first_open
end WildCycles.Track
