import ResultXI
set_option autoImplicit false
set_option maxHeartbeats 6200000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}

variable {F : Nat → Prop} {e : Nat → Nat}

def OddRemaining : Prop :=
  ∀s t D,14≤s → s+2≤t → t<stepIX s → target s t%2=1 →
   3≤slack s t → 3*target s t<5*s+6 →
   ((D=doubles s t+1 ∧ slack s t=3 ∧ tau s t≤1) ∨
    (D=doubles s t+2 ∧ slack s t=3) ∨
    (doubles s t+3≤D ∧ D<doubles s t+bases s t ∧ slack s t≤D-doubles s t ∧ slack s t≤5)) →
    Closed s t D

theorem size_cut (hs : 14≤s) (ht : s≤t) (scale : 5*s+6≤3*target s t) :
    Closed s t D := by
  intro J bad peak
  obtain ⟨C,H,_⟩ := peak.att
  have nb : ¬ Has (target s t) (t-1+1) J.blue := by rw [show t-1+1=t by omega];exact bad.nb
  have size := (standard_sizes (by omega : 7≤s) ht).1
  apply late (by omega) H size ⟨scale,.inl (by omega)⟩ _ _ nb bad.nr
  · unfold bases target;split <;> omega
  unfold bases target thirds;split <;> omega

theorem odd_cut (rest : OddRemaining) : StrongOdd := by
  intro s t hs ht near odd drop
  refine ⟨false,?_⟩
  intro J bad _ x y _ _ _
  obtain ⟨D,peak⟩ := get_peak bad
  have le : s≤t := by omega
  obtain ⟨gap,no⟩ := odd_only (D:=D) hs ht odd drop
  have max : 3*target s t<5*s+6 := by
    exact (Nat.lt_of_not_ge (fun h => size_cut (D:=D) (by omega) le h _ bad peak))
  have par : slack s t%2=1 := by
    have := (standard_sizes (by omega : 7≤s) le).1
    have := (standard_sizes (by omega : 7≤s) le).2.2.2.2
    unfold slack;omega
  rcases partition (by omega) le peak with small|big|border|last
  · exact small_closed (by omega) le small.1 small.2 _ bad peak
  · by_cases hard : Narrow s t D
    · apply rest s t D hs ht near odd gap max _ _ bad peak
      unfold Narrow at hard;dsimp only at hard;omega
    exact shrink (by omega) le big hard _ bad peak
  · apply rest s t D hs ht near odd gap max _ _ bad peak
    apply Or.inl
    have width := peak.range.2.2.2.2.1
    obtain ⟨size,hk,top,order,stock⟩ := standard_sizes (by omega : 7≤s) le
    unfold Border at border
    unfold slack at gap par ⊢
    unfold tau at border ⊢
    omega
  exact no last

#print axioms Track.size_cut
#print axioms Track.odd_cut
end WildCycles.Track
