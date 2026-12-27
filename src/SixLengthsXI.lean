import ThinThirteenXI
import EvenFrontXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

def SixStarts := ∀s t, 13≤s → s≤t → SixLengths s t → Forces (target s t) s t

theorem six_lengths : FullFormula ↔ SixStarts := by
  constructor
  · intro full s t hs ht _
    have val := (full s t (by omega) ht).1
    rwa [show answer s t=target s t by unfold answer;split <;> omega] at val
  intro starts
  apply peaks_only.mpr
  intro s t D hs ht near old bound trim _ J bad peak _
  have ok : SixLengths s t := by
    rcases even_front hs ht near old bound trim J bad peak with f|c
    · exact .inl f
    have facts := corner_order hs c
    exact .inr ⟨facts.1,facts.2.1⟩
  exact bad.nr ((starts s t hs ht ok J).resolve_right bad.nb)

def NoSupply (J : Game n) (c : Tour n m J.blue) (x : Nat) :=
   Covered 1 (ExceptionalBase J c x) ∧
   ∀y,c.Out y → (∀u,ExceptionalBase J c x u → u=y) →
      ¬Supply J (After J c x) (Rest c (After J c x)) y

theorem corner_limit (hs : 13≤s) (shape : Corner s t D)
    (J : Game (target s t)) (bad : Obstruction s t J) (peak : Peak (s:=s) (t:=t) J D)
    (c : Tour (target s t) (t-1) J.blue) (H : PairedRing (G:=J) c)
    (x : Nat) (hx : c.Out x) (p : Picks D (Mask J c x)) : NoSupply J c x := by
  obtain ⟨_,_,len,_,size⟩ := corner_order hs shape
  obtain ⟨order,large,next⟩ := shape
  have no : ¬ Has (target s t) (t-1+1) J.blue := by
    rw [show t-1+1=t by omega];exact bad.nb
  have nr : ¬Has (target s t) (D+(2*D-2)) J.red := by
    rw [show D+(2*D-2)=s by omega];exact bad.nr
  constructor
  · have cov : Covered D (ExceptionalBase J c x) :=
      restrict_cov (c.outside_cover (k:=D) (by omega)) (fun _ z => z.1)
    obtain ⟨q,_,qc⟩ := measure cov
    by_cases two : 2≤q
    · exact False.elim (nr (even_many (k:=D) (r:=2) H hx no p (peak.top c H)
       (by omega) large (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
       (by omega) qc two))
    obtain ⟨g,b⟩ := qc.2
    exact ⟨g,fun _ e => by obtain ⟨i,hi,e⟩ := b _ e;exact ⟨i,by omega,e⟩⟩
  intro y hy single sup
  exact nr (single_ring (k:=D) (r:=2) H hx no p (peak.top c H)
       (by omega) large (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
       (by omega) hy single sup)

#check six_lengths
#check corner_limit
#print axioms Track.six_lengths
#print axioms Track.corner_limit
end WildCycles.Track
