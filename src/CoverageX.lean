import PeakX
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace WildCycles.Degree
open Split Critical
variable {n m k i j x y z u v s t a b d r p q : Nat} {J : Game n} {P Q W : Nat → Prop} {f : Nat → Nat}

variable {D : Nat} {G : Game (target s t)}

def Closed (s t D : Nat) :=
  ∀ G : Game (target s t), Obstruction s t G → Peak (s:=s) (t:=t) G D → False

def Required (F : Nat → Nat → Nat → Prop) : Prop :=
  ∀s t D, 13≤s → s≤t → t<stepIX s → F s t D → Closed s t D

def SmallCase : Prop := Required (fun s t D => Small s t D ∧ D≤doubles s t)
def LargeCase : Prop := Required (fun s t D => doubles s t+2≤D)
def RegularBorder : Prop := Required (fun s t D => Border s t D ∧ 2≤slack s t)
def ShortBorder : Prop := Required (fun s t D => Border s t D ∧ slack s t≤1)
def FinalCase : Prop := Required Last

theorem reject (small : SmallCase) (large : LargeCase) (reg : RegularBorder)
    (short : ShortBorder) (last : FinalCase)
    (hs : 13≤s) (ht : s≤t) (near : t<stepIX s) (bad : Obstruction s t G) : False := by
  obtain ⟨D,peak⟩ := get_peak bad
  rcases partition hs ht peak with m|l|b|c
  · exact small s t D hs ht near m G bad peak
  · exact large s t D hs ht near l G bad peak
  · by_cases wide : 2≤slack s t
    · exact reg s t D hs ht near ⟨b,wide⟩ G bad peak
    exact short s t D hs ht near ⟨b,by omega⟩ G bad peak
  exact last s t D hs ht near c G bad peak

theorem odd_of_cases (small : SmallCase) (large : LargeCase) (reg : RegularBorder) :
    StrongOdd := by
  intro s t hs ht near odd drop
  refine ⟨false,?_⟩
  intro G bad _ x y _ _ _
  have s13 : 13≤s := by omega
  have st : s≤t := by omega
  obtain ⟨D,peak⟩ := get_peak bad
  obtain ⟨gap,no⟩ := odd_only (D:=D) hs ht odd drop
  rcases partition s13 st peak with m|l|b|c
  · exact small s t D s13 st near m G bad peak
  · exact large s t D s13 st near l G bad peak
  · exact reg s t D s13 st near ⟨b,by omega⟩ G bad peak
  exact no c

theorem five_of_cases (small : SmallCase) (large : LargeCase) (short : ShortBorder)
    (last : FinalCase) : FiveAfter14 := by
  intro s t hs ht five _
  have h : 13≤s := by omega
  have near : t<stepIX s := by unfold Five Tie at five;unfold stepIX;omega
  refine ⟨true,?_⟩
  intro G bad _ x y _
  obtain ⟨D,peak⟩ := get_peak bad
  obtain ⟨lim,_⟩ := five_only (D:=D) hs ht five
  rcases partition h ht peak with m|l|b|c
  · exact small s t D h ht near m G bad peak
  · exact large s t D h ht near l G bad peak
  · exact short s t D h ht near ⟨b,lim⟩ G bad peak
  exact last s t D h ht near c G bad peak

theorem all_cases (full : FullFormula) (F : Nat → Nat → Nat → Prop) : Required F := by
  intro s t D hs ht _ _ G bad _
  have force := (full s t (by omega) ht).1
  rw [show answer s t=target s t by unfold answer;split <;> omega] at force
  exact bad.nr ((force G).resolve_right bad.nb)

/-- An equivalence with the explicit remaining obligations. -/
theorem coverage :
    FullFormula ↔ Tests10to12 ∧ SmallCase ∧ LargeCase ∧ RegularBorder ∧ ShortBorder ∧ FinalCase := by
  constructor
  · intro full
    exact ⟨(critical_split.mp full).1,all_cases full _,all_cases full _,all_cases full _,
      all_cases full _,all_cases full _⟩
  rintro ⟨tests,sm,lg,reg,sh,last⟩
  refine critical_split.mpr ⟨tests,?_⟩
  intro s t hs ht near
  exact ⟨false,fun _ bad _ => reject sm lg reg sh last hs ht near bad⟩

#check odd_of_cases
#check five_of_cases
#check coverage
#print axioms Degree.odd_of_cases
#print axioms Degree.five_of_cases
#print axioms Degree.coverage
end WildCycles.Degree
