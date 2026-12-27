import TrimPeakXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem diagonal12 : RingTest 12 12 4 := by
  intro J c H no ⟨x,hx,p⟩ _
  apply Classical.byContradiction;intro nr
  have stop : ¬Has (target 12 12) (12-1+1) J.blue := no
  have cap : ∀U : Tour (target 12 12) (12-1) J.blue,
      PairedRing (G:=J) U → ∀u,U.Out u → Covered 4 (Mask J U u) := by
    intro C h u hu
    apply (pick_or_cover 4 _).resolve_left;intro four
    have cov : ∀v,C.Out v → Covered (12-1) (Mask J C v) :=
      fun _ _ => ⟨id,fun i t => ⟨i,t.1,rfl⟩⟩
    obtain ⟨j,_,ub,w⟩ := largest C cov
    have ge := count_le four (ub _ hu)
    obtain ⟨a,ha,att⟩ := w.resolve_left (by omega)
    have half := half_ring C ha (fun ⟨c,_⟩ => stop ⟨c⟩) att
    have test : RingTest 12 12 j := by
      have := show j=5 by omega
      subst j;exact edge_test (by decide) (by decide) (by decide)
    exact nr (test J C h no ⟨a,ha,att⟩ ub)
  exact nr (trim_peak (k:=5) (d:=2) H hx stop (by decide) p cap (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide))

def last4 := last5.filter (fun z => !(z==(12,12,4)))
def FourLeft : Prop := ∀z ∈ last4,RingTest z.1 z.2.1 z.2.2
theorem count4 : last4.length=4 ∧ last4.Nodup := by decide
theorem table4 : last4 = [(11,11,4),(11,12,4),(12,13,5),(12,14,5)] := by decide

theorem finite4 : FourLeft ↔ FiveLeft := by
  constructor
  · intro test z hz
    by_cases h : z=(12,12,4)
    · rw [h];exact diagonal12
    exact test z (List.mem_filter.mpr ⟨hz,by simp [h]⟩)
  intro test z hz
  exact test z (List.mem_filter.mp hz).1

theorem below_trim (hs : 13≤s) (ht : s≤t)
    (J : Game (target s t)) (bad : Obstruction s t J) (peak : Peak (s:=s) (t:=t) J D)
    (old : Above (bases s t) (doubles s t) D (slack s t)) :
    t-1≤2*D+doubles s t := by
  obtain ⟨size,hk,le,order,width⟩ := standard_sizes (by omega : 7≤s) ht
  obtain ⟨c,H,x,hx,p⟩ := peak.att
  have no : ¬Has (target s t) (t-1+1) J.blue := by
    rw [show t-1+1=t by omega];exact bad.nb
  have shape : 2≤doubles s t ∧ bases s t≤D+1 ∧ doubles s t<D := by
    have numer : 2≤doubles s t ∧ bases s t≤doubles s t+3 ∧
        (slack s t≤1 → bases s t≤doubles s t+2) := by
      unfold slack doubles bases target thirds;split <;> omega
    unfold Above at old;omega
  apply Nat.le_of_not_gt;intro lo
  by_cases thin : t-1≤3*D
  · have res := trim_peak (k:=bases s t) H hx no (by omega) p peak.top shape.1 shape.2.2
      (by omega) hk shape.2.1 thin
    rw [order] at res;exact bad.nr res
  have test : NewTest (t-1) (bases s t) (doubles s t) D := by unfold NewTest;omega
  exact bad.nr (new_test (by omega) ht test J c H bad.nb ⟨x,hx,p⟩ (peak.top c H))

def TightLeft : Prop :=
  ∀s t D, 13≤s → s≤t → t<startThree s →
    Above (bases s t) (doubles s t) D (slack s t) →
    D<doubles s t+bases s t → t-1≤2*D+doubles s t →
    ∀J : Game (target s t), Obstruction s t J → Peak (s:=s) (t:=t) J D →
    (∀c : Tour (target s t) (t-1) J.blue, PairedRing (G:=J) c →
       ∀x, c.Out x → Picks D (Mask J c x) →
       ∀l, Count l (ExceptionalBase J c x) → Needs (bases s t) (doubles s t) D (slack s t) l) →
    False

theorem four_strip : FullFormula ↔ FourLeft ∧ ThreeStrip := by rw [finite4,five_strip]
theorem four_peaks : FullFormula ↔ FourLeft ∧ TightLeft := by
  rw [finite4,five_peaks]
  constructor
  · rintro ⟨fin,all⟩
    refine ⟨fin,?_⟩
    intro s t D hs ht near order bound _
    exact all s t D hs ht near order bound
  rintro ⟨fin,all⟩
  refine ⟨fin,?_⟩
  intro s t D hs ht near order bound J bad peak need
  exact all s t D hs ht near order bound (below_trim hs ht J bad peak order) J bad peak need

theorem four_alternative (d : DiracStatement) (w : WeakStatement) :
    FullFormula ↔ FourLeft ∧ Tests13 ∧ RestrictedFive := by rw [finite4,five_alternative d w]

#check four_strip
#check four_peaks
#check four_alternative
#print axioms Track.diagonal12
#print axioms Track.count4
#print axioms Track.table4
#print axioms Track.finite4
#print axioms Track.below_trim
#print axioms Track.four_strip
#print axioms Track.four_peaks
#print axioms Track.four_alternative
end WildCycles.Track
