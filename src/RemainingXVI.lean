import SpaceXVI
import RowXVI
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace WildCycles.Finish
open Split
variable {n b c a j k i l u v x y z f g e r w B m D : Nat} {G : Game n}
  {p q s h t : List Nat} {P V J Y A : Nat → Prop} {R : Adj}
variable {M α L v₀ H₀ N : Nat} {H Q X : Nat → Prop} {l₁ l₂ t₁ t₂ : List Nat} {d₀ : Int}
variable {C : Tour n m G.blue} {I : Nat → Prop} {d : Nat}
open Critical Degree Folds Track

/-- In a counterexample the two exceptional assignments cannot always be
selected last. The bounds are on actual exceptional and matching counts. -/
theorem Prepared.tight (o : Prepared G C A P V Q H p q k D N w M u)
    (W : Window n m k d D g w u) (no : ¬ Has n (m+1) G.blue)
    (bad : ¬Has n (2*k+d) G.red) (le : N+u≤g) (pos : 1≤w)
    (ord : 2*k+d≤m+1) (big : 6≤k) :
    3≤w ∧ k≤2*w+1 ∧ D≤2*w+M+(if N+u=g then 0 else 1) := by
  have pm := o.pairs
  have shift := W.shift
  have size := W.length
  by_cases eq : N+u=g
  · have bound : ¬w+M+(w-1)+2≤D :=
      fun h => bad (o.spacious (r:=0) (i:=w-1) W no (by omega) (by omega) (by omega) h)
    rw [if_pos eq];omega
  have bound : ¬w+M+w+2≤D :=
    fun h => bad (o.spacious (r:=g-(N+u)) (i:=w) W no (by omega) (by omega) (by omega) h)
  rw [if_neg eq];omega

/-- Only the restricted local construction is needed from this point.
All parameters, graphs and lists are universally quantified. -/
def RestrictedExtension : Prop :=
  ∀ n m k d D g w u N M, Window n m k d D g w u →
    6≤k → 2*k+d≤m+1 → 1≤N → N+u≤g → 3≤w → k≤2*w+1 →
    D≤2*w+M+(if N+u=g then 0 else 1) →
    ∀ G : Game n, ∀ C : Tour n m G.blue, PairedRing (G:=G) C →
    (∀ y,C.Out y → Covered D (Mask G C y)) →
    ∀ x,C.Out x → Picks D (Mask G C x) →
    ∀ A P V H p q,Prepared G C A P V (ExceptionalBase G C x) H p q k D N w M u →
    ¬Has n (m+1) G.blue → Has n (2*k+d) G.red

theorem sufficient16 (solve : RestrictedExtension) : FullFormula := by
  apply last_window.mpr
  intro s t D hs ht five lo hi height ex G bad peak _
  by_cases small : s≤15
  · have up := (throughFifteen (by omega : 3≤s) ht small).1
    rw [show answer s t=target s t by unfold answer;split <;> omega] at up
    exact bad.nr ((up G).resolve_right bad.nb)
  obtain ⟨C,pair,x,hx,p⟩ := peak.att
  obtain ⟨k,d,g,w,u,W,eq⟩ := parameters hs ht five lo hi peak.range.2.2.1 ex
  have no : ¬Has (target s t) (t-1+1) G.blue := by
    rw [show t-1+1=t by omega];exact bad.nb
  have nr : ¬Has (target s t) (2*k+d) G.red := by rw [←eq];exact bad.nr
  have top := peak.top C pair
  obtain ⟨N,qc⟩ := numberQ W C x
  obtain ⟨pos,le⟩ := remainder W pair top hx p no nr qc
  obtain ⟨A,P,V,H,l,q,M,o⟩ := prepareQ W pair top hx p no qc pos
  have big : 6≤k := by have := W.offset;omega
  have order : 2*k+d≤t-1+1 := by omega
  have pw : 1≤w := by
    have := height.1
    have := W.length
    have := W.shift
    have := W.split
    have := W.offset
    have := W.unit
    have : thirds s=k := by unfold thirds;omega
    omega
  obtain ⟨width,gap,last⟩ := o.tight W no nr le pw order big
  exact nr (solve _ _ _ _ _ _ _ _ _ _ W big order pos le width gap last G C pair top
    x hx p _ _ _ _ _ _ o no)

def AfterFifteen :=
  ∀s t,16≤s → s≤t → Five s t → Exact s t (answer s t)

theorem afterFifteen : FullFormula ↔ AfterFifteen := by
  constructor
  · exact fun f s t hs ht _ => f s t (by omega) ht
  intro f s t hs ht
  by_cases sm : s≤15
  · exact throughFifteen hs ht sm
  by_cases five : Five s t
  · exact f s t (by omega) ht five
  exact except_five hs ht five

#check sufficient16
#check afterFifteen
#print axioms Finish.Prepared.tight
#print axioms Finish.sufficient16
#print axioms Finish.afterFifteen
end WildCycles.Finish
