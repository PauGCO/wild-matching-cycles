import SixLengthsXI
import CornerRingXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem five_needed (hs : 13≤s) (ht : s≤t) (near : t<startThree s)
    (old : Above (bases s t) (doubles s t) D (slack s t))
    (lim : D<doubles s t+bases s t) (trim : t-1≤2*D+doubles s t)
    (J : Game (target s t)) (bad : Obstruction s t J) (peak : Peak (s:=s) (t:=t) J D) :
    Five s t := by
  rcases even_front hs ht near old lim trim J bad peak with f|c
  · exact f
  obtain ⟨_,_,len,_,size⟩ := corner_order hs c
  obtain ⟨order,large,next⟩ := c
  obtain ⟨u,H,x,hx,p⟩ := peak.att
  have no : ¬ Has (target s t) (t-1+1) J.blue := by
    rw [show t-1+1=t by omega];exact bad.nb
  have red := corner_ring H hx no p (peak.top u H) large len (by omega)
  rw [←order] at red;exact False.elim (bad.nr red)

def FiveStarts := ∀s t,13≤s → s≤t → Five s t → Forces (target s t) s t

theorem five_only : FullFormula ↔ FiveStarts := by
  constructor
  · intro full s t hs ht f
    exact six_lengths.mp full s t hs ht (.inl f)
  intro starts
  apply peaks_only.mpr
  intro s t D hs ht near old bound trim _ J bad peak _
  have ok := five_needed hs ht near old bound trim J bad peak
  exact bad.nr ((starts s t hs ht ok J).resolve_right bad.nb)

theorem next13 : RingTest 13 14 5 := by
  intro J c H no ⟨x,hx,p⟩ top
  exact corner_ring H hx no p top (by decide) (by decide) (by decide)

theorem only13 : Tests13 ↔ RareTest 13 2 := by
  rw [rare_tests];exact ⟨And.left,fun h => ⟨h,rare_of next13⟩⟩

theorem thirteen_self_iff : Exact 13 13 17 ↔ Tests13 := by
  constructor
  · intro diag;apply pair_thirteen.mpr
    exact ⟨fun J _ _ no _ _ => ((diag.1 J).resolve_right no),next13⟩
  intro tests
  exact through_thirteen tests_verified tests (by decide) (by decide) (by decide)

theorem thirteen_row_iff : Exact 13 13 17 ↔ ∀t,13≤t → Exact 13 t (answer 13 t) := by
  constructor
  · exact fun base _ ht => through_thirteen tests_verified (thirteen_self_iff.mp base)
      (by decide) ht (by decide)
  exact fun row => row 13 (by decide)

#check five_only
#check only13
#check thirteen_row_iff
#print axioms Track.five_needed
#print axioms Track.five_only
#print axioms Track.next13
#print axioms Track.only13
#print axioms Track.thirteen_self_iff
#print axioms Track.thirteen_row_iff
end WildCycles.Track
