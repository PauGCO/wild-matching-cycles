import EvenHighXI
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

def Corner (s t D : Nat) := s=3*D-2 ∧ 5≤D ∧ t=s+1

theorem even_shape (hs : 13≤s) (ht : s≤t) (near : t<startThree s) (first : ¬Five s t) :
    slack s t=2 ∧ bases s t≤doubles s t+3 ∧ 5≤bases s t := by
  have rem : s%3=0 ∨ s%3=1 ∨ s%3=2 := by omega
  unfold Five Tie at first
  unfold startThree thirds at near
  unfold slack doubles bases target thirds
  rcases rem with r|r|r <;> split <;> omega

theorem even_front (hs : 13≤s) (ht : s≤t) (near : t<startThree s)
    (old : Above (bases s t) (doubles s t) D (slack s t))
    (lim : D<doubles s t+bases s t) (trim : t-1≤2*D+doubles s t)
    (J : Game (target s t)) (bad : Obstruction s t J) (peak : Peak (s:=s) (t:=t) J D) :
    Five s t ∨ Corner s t D := by
  by_cases first : Five s t
  · exact .inl first
  right
  have shape := even_shape hs ht near first
  clear first near
  obtain ⟨size,hk,le,order,width⟩ := standard_sizes (by omega : 7≤s) ht
  have half := peak.range.2.2.1
  unfold Above at old
  unfold slack at shape old
  have big : bases s t≤D := by omega
  by_cases high : t-1+3≤3*D
  · obtain ⟨c,H,x,hx,p⟩ := peak.att
    have no : ¬ Has (target s t) (t-1+1) J.blue := by
      rw [show t-1+1=t by omega];exact bad.nb
    have red := even_high (k:=bases s t) (r:=D-doubles s t) H hx no p (peak.top c H)
       big (by omega) (by omega) size half (by omega) (by omega) (by omega) (by omega) high
    rw [show D+(2*bases s t-(D-doubles s t))=s by omega] at red
    exact False.elim (bad.nr red)
  unfold Corner;omega

def SixLengths (s t : Nat) := Five s t ∨ (s%3=1 ∧ t=s+1)

theorem corner_order (_hs : 13≤s) (corner : Corner s t D) :
    s%3=1 ∧ t=s+1 ∧ t-1=3*D-2 ∧ bases s t=D ∧ target s t=4*D-2 := by
  unfold Corner at corner;unfold bases target thirds;split <;> omega

#check even_front
#print axioms Track.even_front
#print axioms Track.corner_order
end WildCycles.Track
