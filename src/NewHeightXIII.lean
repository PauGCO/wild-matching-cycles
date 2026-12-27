import FiveHeightXIII
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

def lastDegree (s t : Nat) := (t-1+2*(s-thirds s))/5

theorem upper_five (hs : 15≤s) (ht : s≤t) (f : Five s t)
    (J : Game (target s t)) (nr : ¬ Has (target s t) s J.red)
    (nb : ¬ Has (target s t) t J.blue) (C : Tour (target s t) (t-1) J.blue)
    (H : PairedRing (G:=J) C) :
    ∀x,C.Out x → Covered (lastDegree s t) (Mask J C x) := by
  let k := thirds s
  let d := s-2*k
  let U := t-1-(k+2*d)
  have size : target s t=t-1+k := by
    unfold Five Tie at f;unfold k target;split <;> omega
  have num : s=2*k+d ∧ k+2*d+U=t-1 ∧ U≤1 ∧ 5≤k ∧ d≤k ∧ k≤d+U+1 ∧ k≤d+2 := by
    unfold Five Tie at f;unfold U d k thirds;omega
  have no : ¬ Has (target s t) (t-1+1) J.blue := by rw [show t-1+1=t by omega];exact nb
  obtain ⟨D,bound,top,att⟩ := largest C (half_bound (q:=k) (by omega : 10≤s) H (by omega) no nr)
  suffices D≤lastDegree s t from fun x h => (top _ h).weaken this
  apply Nat.le_of_not_gt;intro bad
  have height : k+2*(t-1-2*D)<D+U ∧ d+3≤D := by
    unfold lastDegree at bad
    change (t-1+2*(s-k))/5<D at bad
    omega
  obtain ⟨x,hx,p⟩ := att.resolve_left (by omega)
  have half := half_ring C hx (fun ⟨v,_⟩ => no ⟨v⟩) p
  have red := five_height (r:=D-d) (k:=k) (u:=U) H hx no p top
     (by omega) (by omega) (by omega) size half num.2.2.1 (by omega)
     (by omega) (by omega) (.inl height.1) (by omega)
  rw [show D+(2*k-(D-d))=s by omega] at red
  exact nr red

theorem tall_test (hs : 15≤s) (ht : s≤t) (f : Five s t)
    (high : lastDegree s t<D) : RingTest s t D := by
  intro J C H no ⟨x,hx,p⟩ _
  exact Classical.byContradiction fun nr =>
    Nat.not_lt_of_ge (count_le p (upper_five hs ht f J nr no C H _ hx)) high

#check upper_five
#check tall_test
#print axioms Track.upper_five
#print axioms Track.tall_test
end WildCycles.Track
