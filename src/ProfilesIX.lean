import CutIX
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace WildCycles.Critical
open Split
variable {n s t x y : Nat} {J : Game n}

/-- With a low red degree, a matched vertex cannot be omitted from
a blue (t-1)-cycle. At odd t this also covers equality at floor(t/2). -/
theorem compulsory_matched (low : Covered ((t+1)/2-1) (Neighbours n J.red x))
    (hx : x<n) (hy : mate x<n) (no : ¬ Has n t J.blue)
    (U : Tour n (t-1) J.blue) : InTour U x := by
  apply Classical.byContradiction;intro absent
  have h : U.Out x := ⟨hx,fun i hi e => absent ⟨i,hi,e.symm⟩⟩
  have l := U.long
  have pair := J.pair hx hy (has_mate x)
  have reduce := low.erase (x:=mate x) ⟨hy,(has_mate x).2,pair.1⟩
  have cnt := opposite (J:=J.swap) U h no (D:=(t+1)/2-1-1)
    (restrict_cov reduce (by
      rintro u ⟨a,b,c,d⟩
      exact ⟨⟨a,b,c⟩,fun e => d (e.symm ▸ pair.2)⟩))
  omega

theorem distinct_low (hs : 14≤s) (ht : s≤t) {G : Game (target s t)}
    (hx : x<target s t)
    (low : Covered (threshold (target s t) s - 1) (Neighbours (target s t) G.red x))
    (other : Covered ((t+1)/2-1) (Neighbours (target s t) G.blue y)) : x≠y := by
  intro eq;subst y
  have small : threshold (target s t) s - 1 + ((t+1)/2 - 1) + 1 < target s t := by
    unfold threshold target thirds;split <;> omega
  obtain ⟨i,hi,miss⟩ := ((low.add other).add (one_cover x)).miss small
  have ne : x≠i := fun g => miss (.inr g.symm)
  rcases G.cover _ _ hx hi ne with r|b
  · exact miss (.inl (.inl ⟨hi,ne,r⟩))
  exact miss (.inl (.inr ⟨hi,ne,b⟩))

structure TwoLow (s t : Nat) (G : Game (target s t)) (x y : Nat) : Prop where
  xlt : x<target s t
  ylt : y<target s t
  ne : x≠y
  rx : Covered (threshold (target s t) s - 1) (Neighbours (target s t) G.red x)
  bylow : Covered ((t+1)/2 - 1) (Neighbours (target s t) G.blue y)
  useX : mate x<target s t → ∀U : Tour (target s t) (t-1) G.blue, InTour U x
  useY : s=t → mate y<target s t → ∀U : Tour (target s t) (s-1) G.red, InTour U y

theorem two_low (di : DiracStatement) (we : WeakStatement) (hs : 14≤s) (ht : s≤t)
    {G : Game (target s t)} (bad : Obstruction s t G) : ∃x y,TwoLow s t G x y := by
  have big : t+2≤target s t := by unfold target thirds;split <;> omega
  have ty : threshold (target s t) t = (t+1)/2 := by
    unfold threshold target thirds;split <;> omega
  have tx : threshold (target s t) s ≤ (t+1)/2 := by
    unfold threshold target thirds;split <;> omega
  obtain ⟨x,hx,a⟩ := low_sharp di we (by omega) (by omega) big (by omega) bad.nr bad.nb
    (bad.redLengths 3 (by decide) (by omega))
  obtain ⟨y,hy,b⟩ := low_sharp (J:=G.swap) (s:=t) (t:=s) di we (by omega) (by omega)
    (by omega) (by omega) bad.nb bad.nr (bad.blueLengths 3 (by decide) (by omega))
  rw [ty] at b
  refine ⟨x,y,hx,hy,distinct_low hs ht hx a b,a,b,?_,?_⟩
  · intro mx
    have cap : Covered ((t+1)/2-1) (Neighbours (target s t) G.red x) := by
      obtain ⟨f,h⟩ := a
      refine ⟨f,?_⟩;intro u p
      obtain ⟨j,hj,e⟩ := h u p
      exact ⟨j,by omega,e⟩
    exact compulsory_matched cap hx mx bad.nb
  intro eq my
  subst s
  exact compulsory_matched (J:=G.swap) b hy my bad.nr

def RestrictedFive : Prop := ∀s t, 14≤s → s≤t → Five s t →
  ∃side : Bool, ∀G : Game (target s t), Obstruction s t G →
    Maximal (s:=s) (t:=t) side G → ∀x y, TwoLow s t G x y → False

def RestrictedOdd : Prop := ∀s t, 14≤s → s+2≤t → t<stepIX s → target s t%2=1 →
    cost (t-2) s+2≤target s t →
    ∃side : Bool, ∀G : Game (target s t), Obstruction s t G →
      Maximal (s:=s) (t:=t) side G → ∀x y, TwoLow s t G x y → Marked (target s t) t G x → False

theorem profiles_iff (di : DiracStatement) (we : WeakStatement) :
    FullFormula ↔ Tests10to12 ∧ Tests13 ∧ RestrictedFive ∧ RestrictedOdd := by
  constructor
  · intro full
    obtain ⟨checks,extra,five,rest⟩ := (five_iff di we).mp full
    refine ⟨checks,extra,?_,?_⟩
    · intro s t hs ht f
      obtain ⟨side,done⟩ := five s t hs ht f
      exact ⟨side,fun G bad sat _ _ _ => done G bad sat⟩
    intro s t hs ht near odd drop
    obtain ⟨side,done⟩ := rest s t hs ht near odd drop
    exact ⟨side,fun G bad sat x _ _ => done G bad sat x⟩
  rintro ⟨checks,extra,five,rest⟩
  apply (sharper_split di we).mpr
  refine ⟨checks,extra,?_⟩
  intro s t hs ht near e
  by_cases f : Five s t
  · obtain ⟨side,done⟩ := five s t hs ht f
    refine ⟨side,?_⟩
    intro G bad sat
    obtain ⟨x,y,h⟩ := two_low di we hs ht bad
    exact done G bad sat x y h
  have odd := e.resolve_right (fun r => f (.inl r))
  have ge : s+2≤t := Nat.le_of_not_gt (fun z => f ((arithmetic_five hs ht).mpr ⟨e,.inl z⟩))
  obtain ⟨side,done⟩ := rest s t hs ge near odd ((price_two hs ht e).mpr f)
  refine ⟨side,?_⟩
  intro G bad sat
  obtain ⟨x,y,h⟩ := two_low di we hs ht bad
  have small : threshold (target s t) s≤t/2 := by unfold threshold target thirds;split <;> omega
  have lx : Low (target s t) t G.red x := by
    obtain ⟨g,b⟩ := h.rx
    refine ⟨h.xlt,g,?_⟩;intro u p
    obtain ⟨j,hj,eq⟩ := b u p
    exact ⟨j,by omega,eq⟩
  exact done G bad sat x y h (mark_low hs ht e f bad lx)
end WildCycles.Critical
