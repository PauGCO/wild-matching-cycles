import LeastXVI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Finish
open Split Critical Degree Folds Track
variable {s t : Nat}

theorem oneLater (hs : 16≤s) (ht : s≤t) (f : Five s t) (known : Earlier (s+t))
    (ok : s=16 ∨ (s=17 ∧ t=18)) : Exact s t (answer s t) := by
  rw [show answer s t=target s t by unfold answer;split <;> omega]
  apply exact_of_upper (by omega) ht
  intro J
  apply Classical.byContradiction
  intro bad
  exact False.elim (by
    have := smallest hs ht f known J (fun r => bad (.inl r)) (fun b => bad (.inr b))
    omega)

theorem exact1616 : Exact 16 16 21 := by
  refine oneLater (s:=16) (t:=16) (by decide) (by decide) (by unfold Five Critical.Tie;omega)
    ?_ (.inl rfl)
  intro a b ha hb h
  exact throughFifteen ha hb (by omega)

theorem throughSixteen (hs : 3≤s) (ht : s≤t) (sm : s≤16) : Exact s t (answer s t) := by
  by_cases lo : s≤15
  · exact throughFifteen hs ht lo
  by_cases f : Five s t
  · have eq : s=16 := by omega
    have right : t=16 := by unfold Five Critical.Tie at f;omega
    subst eq right
    exact exact1616
  exact except_five hs ht f

theorem nextRow (base : Exact 17 17 22) (ht : 17≤t) : Exact 17 t (answer 17 t) := by
  by_cases f : Five 17 t
  · rcases (by unfold Five Critical.Tie at f;omega : t=17 ∨ t=18) with rfl|rfl
    · exact base
    refine oneLater (by decide) (by decide) f ?_ (.inr ⟨rfl,rfl⟩)
    intro a b ha hb h
    by_cases sm : a≤16
    · exact throughSixteen ha hb sm
    have eq : a=17 := by omega
    have right : b=17 := by omega
    subst eq right
    exact base
  exact except_five (by decide) ht f

def AfterSixteen :=
  ∀s t,17≤s → s≤t → Five s t → Exact s t (answer s t)

theorem afterSixteen : FullFormula ↔ AfterSixteen := by
  constructor
  · exact fun f s t hs ht _ => f s t (by omega) ht
  intro f s t hs ht
  by_cases sm : s≤16
  · exact throughSixteen hs ht sm
  by_cases five : Five s t
  · exact f s t (by omega) ht five
  exact except_five hs ht five

theorem dichotomy16 (hs : 3≤s) (ht : s≤t) :
    Exact s t (answer s t) ∨ (17≤s ∧ Five s t ∧ Exact s t (answer s t+1)) := by
  by_cases lo : s≤16
  · exact .inl (throughSixteen hs ht lo)
  exact (sharp_dichotomy hs ht).imp_right (fun z => ⟨by omega,z.2⟩)

theorem diagonal17 : Exact 17 17 22 ↔ RingTest 17 17 6 := by
  constructor
  · intro h J C _ no _ _;exact (h.1 J).resolve_right no
  intro test
  apply exact_of_upper (by decide : 3≤17) (by decide : 17≤17)
  intro J
  apply Classical.byContradiction
  intro avoid
  have nr : ¬Has (target 17 17) 17 J.red := fun e => avoid (.inl e)
  have nb : ¬Has (target 17 17) 17 J.blue := fun e => avoid (.inr e)
  have hs : 16≤17 := by decide
  have ht : 17≤17 := by decide
  have f : Five 17 17 := by unfold Five Critical.Tie;omega
  have known : Earlier (17+17) := by
    intro a b ha hb h
    exact throughSixteen ha hb (by omega)
  have bad := obstruction (by decide : 10≤17) ht known nr nb
  obtain ⟨D,peak⟩ := get_peak bad
  obtain ⟨lo,hi,ex⟩ := localBounds hs ht f J bad peak
  obtain ⟨C,pair,x,hx,p⟩ := peak.att
  have height := final_height (by decide : 15≤17) ht f J nr nb C pair hx p (peak.top C pair)
  obtain ⟨k,d,g,w,u,W,eq⟩ := parameters (by decide) ht f lo hi peak.range.2.2.1 ex
  have no : ¬Has (target 17 17) (17-1+1) J.blue := nb
  have badred : ¬Has (target 17 17) (2*k+d) J.red := by rw [←eq];exact nr
  have top := peak.top C pair
  obtain ⟨N,qc⟩ := numberQ W C x
  obtain ⟨pos,le⟩ := remainder W pair top hx p no badred qc
  obtain ⟨A,P,V,H,l,q,M,o⟩ := prepareQ W pair top hx p no qc pos
  have := W.length
  have := W.shift
  have := W.split
  have := W.offset
  have := W.unit
  have := W.positive
  have pw : 1≤w := by have := height.1;unfold thirds at this;omega
  have bound := o.tight W no badred le pw (by omega) (by omega)
  have degree : D=6 := by omega
  subst degree
  exact nr (test J C pair nb ⟨x,hx,p⟩ top)

def Restricted17 : Prop :=
  ∀ n m k d D g w u N M, Window n m k d D g w u →
    6≤k → (k=6 → (u=0 ∧ g=1 ∧ w=4 ∧ N=1 ∧ 5≤d)) → 2*k+d≤m+1 → 1≤N → N+u≤g → 3≤w → k≤2*w+1 →
    D≤2*w+M+(if N+u=g then 0 else 1) →
    ∀ G : Game n, ∀ C : Tour n m G.blue, PairedRing (G:=G) C →
    (∀ y,C.Out y → Covered D (Mask G C y)) →
    ∀ x,C.Out x → Picks D (Mask G C x) →
    ∀ A P V H p q,Prepared G C A P V (ExceptionalBase G C x) H p q k D N w M u →
    ¬Has n (m+1) G.blue → Has n (2*k+d) G.red

theorem sufficient17 (solve : Restricted17) : FullFormula := by
  apply sufficient16
  intro n m k d D g w u N M W big order pos le width gap last G C pair top x hx p A P V H l q o no
  have := W.shift
  have := W.split
  have := W.length
  have := W.unit
  by_cases small : k=6 ∧ u=1
  · obtain ⟨eq,unit⟩ := small
    have wn : w=3 := by omega
    have ge : g=2 := by omega
    have nn : N=1 := by omega
    subst eq wn ge nn unit
    exact sixShort W hx p o no
  exact solve n m k d D g w u N M W big (by intro h;omega) order pos le width gap last G C
    pair top x hx p A P V H l q o no

#check exact1616
#check throughSixteen
#check nextRow
#check afterSixteen
#check diagonal17
#check sufficient17
#print axioms Finish.sixShort
#print axioms Finish.localBounds
#print axioms Finish.smallest
#print axioms Finish.exact1616
#print axioms Finish.throughSixteen
#print axioms Finish.nextRow
#print axioms Finish.afterSixteen
#print axioms Finish.dichotomy16
#print axioms Finish.diagonal17
#print axioms Finish.sufficient17
end WildCycles.Finish

