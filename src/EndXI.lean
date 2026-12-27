import LastXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

def EdgeThree (s t D : Nat) : Prop :=
  (slack s t=3 ∧ D=doubles s t+2) ∨
    (D+1=doubles s t+bases s t ∧ 2*D≤t-1 ∧ t-1≤2*D+1)

theorem edge_three (hs : 10≤s) (ht : s<t) (cases : EdgeThree s t D) :
    RingTest s t D := by
  intro J c H no ⟨x,hx,p⟩ top
  obtain ⟨size,_,le,order,width⟩ := standard_sizes (by omega : 7≤s) (by omega : s≤t)
  have nb : ¬ Has (target s t) (t-1+1) J.blue := by rwa [show t-1+1=t by omega]
  have shape : 4≤bases s t ∧ bases s t≤doubles s t+2 := by
    unfold doubles bases target thirds;split <;> omega
  rcases cases with ⟨gap,g⟩|⟨g,half,low⟩
  · unfold slack at gap
    have sol := second_three (k:=bases s t) H hx nb p top (by omega) (by omega)
      (by omega) (by omega) size (by omega)
    rwa [show D+(2*bases s t-2)=s by omega] at sol
  have sol := last_three (k:=bases s t) (r:=bases s t-1) H hx nb p top (by omega) (by omega)
    size half shape.1 (by omega) (by omega)
  rwa [show D+(2*bases s t-(bases s t-1))=s by omega] at sol

def taken (s t D : Nat) : Bool :=
    decide ((t=2*s-8 ∧ D=s-6) ∨ (D=s-5 ∧ s<t ∧ t≤2*s-8))

def last27 := last36.filter (fun z => !taken z.1 z.2.1 z.2.2)
def TwentySeven : Prop := ∀z ∈ last27, RingTest z.1 z.2.1 z.2.2

theorem final_count : last27.length=27 ∧ last27.Nodup := by decide

theorem final_finite : TwentySeven ↔ ThirtySix := by
  constructor
  · intro test z hz
    by_cases h : taken z.1 z.2.1 z.2.2
    · have range : last36.all (fun z => decide (10≤z.1 ∧ z.1≤12 ∧ z.2.2≤z.1-5 ∧ 2*z.2.2≤z.2.1-1)) := by decide
      have size := of_decide_eq_true (List.all_eq_true.mp range z hz)
      unfold taken at h
      have hit := of_decide_eq_true h
      apply edge_three size.1 (by omega)
      unfold EdgeThree slack doubles bases target thirds;split <;> omega
    exact test z (List.mem_filter.mpr ⟨hz,by simp [h]⟩)
  intro test z hz
  exact test z (List.mem_filter.mp hz).1

theorem final_reduction : FullFormula ↔ TwentySeven ∧ ShortStrip := by
  rw [final_finite,sharp_reduction]

theorem odd_core (rest : ∀s t D,14≤s → s+2≤t → t<stepIX s → target s t%2=1 →
    slack s t=3 → 3*target s t<5*s+6 →
    ((D=doubles s t+1 ∧ tau s t≤1) ∨ (doubles s t+3≤D ∧ D+2≤doubles s t+bases s t)) →
    Closed s t D) : StrongOdd := by
  apply odd_three
  intro s t D hs ht near odd gap size casework
  by_cases inside : (D=doubles s t+1 ∧ tau s t≤1) ∨ (doubles s t+3≤D ∧ D+2≤doubles s t+bases s t)
  · exact rest s t D hs ht near odd gap size inside
  intro J bad peak
  obtain ⟨c,H,x,hx,p⟩ := peak.att
  apply bad.nr
  have ok : EdgeThree s t D := by
    have half := peak.range.2.2.1
    have hk : 5≤bases s t := by unfold bases target thirds;split <;> omega
    unfold EdgeThree
    by_cases eq : D=doubles s t+2
    · exact .inl ⟨gap,eq⟩
    unfold slack at gap
    right;omega
  exact edge_three (by omega) (by omega) ok J c H bad.nb ⟨x,hx,p⟩ (peak.top c H)

#check final_reduction
#check odd_core
#print axioms Track.edge_three
#print axioms Track.final_count
#print axioms Track.final_finite
#print axioms Track.final_reduction
#print axioms Track.odd_core
end WildCycles.Track
