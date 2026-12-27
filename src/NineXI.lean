import TrioRingXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

def EdgeTest (s t D : Nat) : Prop :=
  let k := bases s t
  let d := doubles s t
  let w := t-1-2*D
  (k≤D ∧ d≤D ∧ D-d+2=k ∧ w+2≤k ∧ w+3≤D) ∨ (s=10 ∧ t=11 ∧ D=4)

instance (s t D : Nat) : Decidable (EdgeTest s t D) := by unfold EdgeTest;dsimp;infer_instance

theorem edge_test (hs : 10≤s) (ht : s≤t) (test : EdgeTest s t D) : RingTest s t D := by
  intro J c H no ⟨x,hx,p⟩ top
  obtain ⟨size,hk,le,order,width⟩ := standard_sizes (by omega : 7≤s) ht
  have nb : ¬ Has (target s t) (t-1+1) J.blue := by rw [show t-1+1=t by omega];exact no
  have half := half_ring c hx (fun ⟨z,_⟩ => nb ⟨z⟩) p
  have large : 4≤bases s t := by unfold bases target thirds;split <;> omega
  rcases test with ⟨lim,_,eq,lo,gap⟩|⟨rfl,rfl,rfl⟩
  · have ans := penultimate_ring (r:=D-doubles s t) H hx nb p top lim size half large eq lo gap
    rwa [show D+(2*bases s t-(D-doubles s t))=s by omega] at ans
  exact trio_ring H hx nb p top rfl (by decide) (by decide)

def last9 := last18.filter (fun z => !decide (EdgeTest z.1 z.2.1 z.2.2))
def NineLeft : Prop := ∀z ∈ last9,RingTest z.1 z.2.1 z.2.2

theorem count9 : last9.length=9 ∧ last9.Nodup := by decide
theorem table9 : last9 = [(10,10,3),(11,11,3),(11,11,4),(11,12,4),
    (12,12,4),(12,13,4),(12,13,5),(12,14,4),(12,14,5)] := by decide

theorem finite9 : NineLeft ↔ Eighteen := by
  constructor
  · intro test z hz
    by_cases h : EdgeTest z.1 z.2.1 z.2.2
    · have range : last18.all (fun z => decide (10≤z.1 ∧ z.1≤z.2.1)) := by decide
      have size := of_decide_eq_true (List.all_eq_true.mp range z hz)
      exact edge_test size.1 size.2 h
    exact test z (List.mem_filter.mpr ⟨hz,by simp [h]⟩)
  intro test z hz
  exact test z (List.mem_filter.mp hz).1

theorem reduced9 : FullFormula ↔ NineLeft ∧ ThreeStrip := by rw [finite9,reduced18]
theorem peaks9 : FullFormula ↔ NineLeft ∧ PeaksLeft := by rw [finite9,peaks_reduction]
theorem five9 (d : DiracStatement) (w : WeakStatement) :
    FullFormula ↔ NineLeft ∧ Tests13 ∧ RestrictedFive := by rw [finite9,remaining_five d w]

#check reduced9
#check peaks9
#check five9
#print axioms Track.edge_test
#print axioms Track.count9
#print axioms Track.table9
#print axioms Track.finite9
#print axioms Track.reduced9
#print axioms Track.peaks9
#print axioms Track.five9
end WildCycles.Track
