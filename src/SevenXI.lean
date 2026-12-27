import EightXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem tied14 (later : RingTest 12 14 5) : RingTest 12 14 4 := by
  intro J c H no ⟨x,hx,p⟩ _
  apply Classical.byContradiction;intro nr
  have stop : ¬Has (target 12 14) (14-1+1) J.blue := no
  have cap : ∀U : Tour (target 12 14) (14-1) J.blue,
      PairedRing (G:=J) U → ∀u,U.Out u → Covered 4 (Mask J U u) := by
    intro C h u hu
    apply (pick_or_cover 4 _).resolve_left;intro four
    have cov : ∀v,C.Out v → Covered (14-1) (Mask J C v) :=
      fun _ _ => ⟨id,fun i t => ⟨i,t.1,rfl⟩⟩
    obtain ⟨j,_,ub,w⟩ := largest C cov
    have ge := count_le four (ub _ hu)
    obtain ⟨a,ha,att⟩ := w.resolve_left (by omega)
    have half := half_ring C ha (fun ⟨c,_⟩ => stop ⟨c⟩) att
    have test : RingTest 12 14 j := by
      rcases (by omega : j=5 ∨ j=6) with rfl|rfl
      · exact later
      exact edge_test (by decide) (by decide) (by decide)
    exact nr (test J C h no ⟨a,ha,att⟩ ub)
  exact nr (walk_peak (k:=4) H hx stop (by decide) p cap (by decide) (by decide) (by decide) (by decide))

def last7 := last8.filter (fun z => !(z==(12,14,4)))
def SevenLeft : Prop := ∀z ∈ last7,RingTest z.1 z.2.1 z.2.2
theorem count7 : last7.length=7 ∧ last7.Nodup := by decide
theorem table7 : last7 = [(10,10,3),(11,11,4),(11,12,4),
    (12,12,4),(12,13,4),(12,13,5),(12,14,5)] := by decide

theorem finite7 : SevenLeft ↔ EightLeft := by
  constructor
  · intro test z hz
    by_cases h : z=(12,14,4)
    · rw [h];exact tied14 (test (12,14,5) (by decide))
    exact test z (List.mem_filter.mpr ⟨hz,by simp [h]⟩)
  intro test z hz
  exact test z (List.mem_filter.mp hz).1


theorem seven_strip : FullFormula ↔ SevenLeft ∧ ThreeStrip := by rw [finite7,final_strip]
theorem seven_peaks : FullFormula ↔ SevenLeft ∧ Unresolved := by rw [finite7,final_peaks]
theorem seven_five (d : DiracStatement) (w : WeakStatement) :
    FullFormula ↔ SevenLeft ∧ Tests13 ∧ RestrictedFive := by rw [finite7,final_five d w]

#check seven_strip
#check seven_peaks
#check seven_five
#print axioms Track.tied14
#print axioms Track.count7
#print axioms Track.table7
#print axioms Track.finite7
#print axioms Track.seven_strip
#print axioms Track.seven_peaks
#print axioms Track.seven_five
end WildCycles.Track
