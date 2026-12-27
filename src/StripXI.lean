import ThreeNowXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem high_first (hs : 11≤s) (endrow : s≤12) (ht : t=2*s-8) (eq : D=s-7) :
    RingTest s t D := by
  intro J c H no ⟨x,hx,p⟩ top
  have nb : ¬ Has (target s t) (t-1+1) J.blue := by rw [show t-1+1=t by omega];exact no
  have size : target s t=t-1+4 := by unfold target thirds;split <;> omega
  have sol := first_three H hx nb p top (by omega) (by omega) (by omega) (by omega) size (by omega)
  rwa [show D+(2*4-1)=s by omega] at sol

def last25 := last27.filter (fun z => !(z.2.1==2*z.1-8 && z.2.2==z.1-7))
def TwentyFive : Prop := ∀z ∈ last25,RingTest z.1 z.2.1 z.2.2

theorem count25 : last25.length=25 ∧ last25.Nodup := by decide

theorem finite25 : TwentyFive ↔ TwentySeven := by
  constructor
  · intro test z hz
    by_cases h : z.2.1=2*z.1-8 ∧ z.2.2=z.1-7
    · have range : last27.all (fun z => decide (10≤z.1 ∧ z.1≤12 ∧ (z.1=10 → z.2.1≤11))) := by decide
      have size := of_decide_eq_true (List.all_eq_true.mp range z hz)
      exact high_first (by omega) (by omega) h.1 h.2
    exact test z (List.mem_filter.mpr ⟨hz,by simp;omega⟩)
  intro test z hz
  exact test z (List.mem_filter.mp hz).1

def ThreeStrip : Prop := ∀s t, 13≤s → s≤t → t<startThree s → Forces (target s t) s t

theorem reduced : FullFormula ↔ TwentyFive ∧ ThreeStrip := by
  rw [finite25,final_finite,new_finite,finite_exact]
  constructor
  · intro full
    refine ⟨(critical_split.mp full).1,?_⟩
    intro s t hs ht _
    have val := (full s t (by omega) ht).1
    rwa [show answer s t=target s t by unfold answer;split <;> omega] at val
  rintro ⟨tests,strip⟩ s t hs ht
  by_cases low : s≤12
  · exact through_twelve tests hs ht low
  by_cases near : t<startThree s
  · rw [show answer s t=target s t by unfold answer;split <;> omega]
    exact exact_of_upper hs ht (strip s t (by omega) ht near)
  have anchor : s<startThree s := by unfold startThree thirds;omega
  exact three_later (t:=startThree s-1) (by omega) (by omega)
    (strip s _ (by omega) (by omega) (by omega)) (by omega)

theorem five_route (d : DiracStatement) (w : WeakStatement) :
    FullFormula ↔ TwentyFive ∧ Tests13 ∧ RestrictedFive := by
  rw [finite25,final_finite,new_finite,finite_exact,profiles_iff d w]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1⟩,fun h => ⟨h.1,h.2.1,h.2.2,restricted_odd_verified⟩⟩

#check reduced
#check five_route
#print axioms Track.count25
#print axioms Track.finite25
#print axioms Track.reduced
#print axioms Track.five_route
end WildCycles.Track
