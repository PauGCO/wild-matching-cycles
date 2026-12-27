import LowVertex
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace WildCycles.Critical
open Split
variable {n s t x : Nat} {J : Game n}

/-- Every blue (t-1)-cycle must use x. Deleting its whole wild pair
still forces a blue (t-2)-cycle. The mate has many red neighbours. -/
structure Marked (n t : Nat) (G : Game n) (x : Nat) : Prop where
  low : Low n t G.red x
  paired : mate x<n
  high : Picks (t-t/2+1) (Neighbours n G.red (mate x))
  all : ∀U : Tour n (t-1) G.blue, InTour U x
  shorter : ∃U : Tour n (t-2) G.blue, U.Out x ∧ U.Out (mate x)

theorem low_exists (dirac : DiracStatement) (weak : WeakStatement)
    (hs : 14≤s) (ht : s+2≤t) {G : Game (target s t)} (bad : Obstruction s t G) :
    ∃x, Low (target s t) t G.red x := by
  apply Classical.byContradiction;intro none
  apply dense_any dirac weak hs ht bad
  intro x hx
  rcases pick_or_cover (t/2-1) (Neighbours (target s t) G.red x) with many|few
  · rwa [show t/2-1+1=t/2 by omega] at many
  exact False.elim (none ⟨x,hx,few⟩)

theorem mark_low (hs : 14≤s) (ht : s≤t) (e : Exceptional s t) (far : ¬Five s t)
    {G : Game (target s t)} (bad : Obstruction s t G) (low : Low (target s t) t G.red x) :
    Marked (target s t) t G x := by
  have two := (price_two hs ht e).mpr far
  have bound := low.1
  have hy : mate x<target s t := by
    obtain ⟨U⟩ := bad.ring
    let V : Tour (target s t) (t-1) G.blue :=
      ⟨U.v,U.long,fun j hj => Nat.lt_of_lt_of_le (U.bound j hj) (Nat.sub_le _ _),U.simple,U.link⟩
    obtain ⟨j,hj,h⟩ := compulsory low bad.nb V
    change U.v j=x at h
    have lt := U.bound j hj
    unfold evenPart at lt
    unfold mate;split <;> omega
  exact ⟨low,hy,high_mate hs two ht bad low hy,compulsory low bad.nb,
    pair_omission bad.blue (by omega) two low.1 hy⟩

def CoreFive : Prop := ∀s t, 14≤s → s≤t → Five s t → Exclude s t

def OddRest : Prop := ∀s t, 14≤s → s+2≤t → t<stepIX s → target s t%2=1 →
    cost (t-2) s+2≤target s t →
    ∃side : Bool, ∀J : Game (target s t), Obstruction s t J →
      Maximal (s:=s) (t:=t) side J → ∀x, Marked (target s t) t J x → False

theorem five_iff (dirac : DiracStatement) (weak : WeakStatement) :
    FullFormula ↔ Tests10to12 ∧ Tests13 ∧ CoreFive ∧ OddRest := by
  constructor
  · intro full
    obtain ⟨checks,extra,gap⟩ := through13_split.mp full
    refine ⟨checks,extra,?_,?_⟩
    · intro s t hs ht f
      have := ((arithmetic_five hs ht).mp f).2
      exact gap s t hs ht (by unfold stepIX thirds;omega)
    intro s t hs ht near _ _
    obtain ⟨side,done⟩ := gap s t hs (by omega) near
    exact ⟨side,fun J bad sat _ _ => done J bad sat⟩
  rintro ⟨checks,extra,five,rest⟩
  apply (sharper_split dirac weak).mpr
  refine ⟨checks,extra,?_⟩
  intro s t hs ht near e
  by_cases f : Five s t
  · exact five s t hs ht f
  have odd := e.resolve_right (fun r => f (.inl r))
  have ge : s+2≤t := Nat.le_of_not_gt (fun z => f ((arithmetic_five hs ht).mpr ⟨e,.inl z⟩))
  obtain ⟨side,done⟩ := rest s t hs ge near odd ((price_two hs ht e).mpr f)
  refine ⟨side,?_⟩
  intro G bad sat
  obtain ⟨x,low⟩ := low_exists dirac weak hs ge bad
  exact done G bad sat x (mark_low hs ht e f bad low)

/-- The offset two case with s equal to 1 modulo 3 really is in OddRest. -/
theorem example16 : Exceptional 16 18 ∧ ¬Five 16 18 ∧
    cost 16 16+2=target 16 18 ∧ target 16 18=23 := by
  unfold Exceptional Five Tie cost answer target thirds
  decide
end WildCycles.Critical
