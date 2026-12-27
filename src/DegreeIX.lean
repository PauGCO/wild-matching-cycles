import Omit
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace WildCycles.Critical
open Split
variable {n m k s t D x : Nat} {J : Game n}

def Neighbours (n : Nat) (E : Adj) (x v : Nat) : Prop := v<n ∧ x≠v ∧ E x v

theorem degree_from_omission (below : Below n s t J.red) (hs : 4≤s)
    (drop : cost (s-1) t < n) (no : ¬ Has n s J.red) (hx : x<n)
    (ok : n%2=0 ∨ x=n-1) :
    Picks (s/2+(if mate x<n then 1 else 0)) (Neighbours n J.blue x) := by
  obtain ⟨R,hr⟩ := red_omitting below hs drop hx ok
  let P := fun v => v<n ∧ x≠v ∧ J.blue x v ∧ ¬J.red x v
  have count : Picks (s/2) P := by
    rcases pick_or_cover (s/2-1) P with h|h
    · rwa [show s/2-1+1=s/2 by omega] at h
    have := opposite R hr no h
    omega
  split
  · rename_i h
    have pair := J.pair hx h (has_mate x)
    have one : Picks 1 (fun v => v=mate x) :=
      ⟨fun _ => mate x,fun _ _ => rfl,fun _ _ _ _ _ => by omega⟩
    exact picks_join count one (by rintro _ q rfl;exact q.2.2.2 pair.1)
      (fun _ q => ⟨q.1,q.2.1,q.2.2.1⟩) (by rintro _ rfl;exact ⟨h,(has_mate x).2,pair.2⟩)
  exact picks_mono count (Nat.le_refl _) (fun _ q => ⟨q.1,q.2.1,q.2.2.1⟩)

theorem local_floor {G : Game (target s t)} (bad : Obstruction s t G)
    (hs : 10≤s) (drop : cost (s-1) t < target s t)
    (U : Tour (target s t) (t-1) G.blue) (hx : U.Out x)
    (ok : target s t%2=0 ∨ x=target s t-1) (bound : Covered D (Mask G U x)) :
    s/2+1+(if mate x<target s t then 1 else 0) ≤ D+bases s t := by
  obtain ⟨R,hr⟩ := red_omitting bad.red (by omega) drop hx.1 ok
  exact forced_degree U R hx hr bad.nr (by unfold bases;have := U.long
                                            ;unfold target thirds at *;split <;> omega) bound

def Tie (s t : Nat) : Prop := (s=t ∧ s%3=2) ∨ (t=s+1 ∧ s%3=0)
def Exceptional (s t : Nat) : Prop := target s t%2=1 ∨ Tie s t

theorem price_test (hs : 10≤s) (ht : s≤t) :
    cost (t-1) s < target s t ↔ ¬ Tie s t := by
  unfold cost answer Tie target thirds
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem price_red (hs : 10≤s) (ht : s≤t) :
    cost (s-1) t < target s t ↔ (s%3=1 ∨ (s=t ∧ s%3=0)) := by
  unfold cost answer target thirds
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

def MinDegree (n d : Nat) (E : Adj) : Prop :=
  ∀x,x<n → Picks d (Neighbours n E x)

theorem minimum_red (hs : 10≤s) (ht : s≤t) (easy : ¬Exceptional s t)
    {G : Game (target s t)} (bad : Obstruction s t G) :
    MinDegree (target s t) (t/2+1) G.red := by
  have even : target s t%2=0 := by unfold Exceptional at easy;omega
  have drop := (price_test hs ht).mpr (fun e => easy (.inr e))
  intro x hx
  have high := degree_from_omission (J:=G.swap) bad.blue (by omega) drop bad.nb hx (.inl even)
  rwa [if_pos (show mate x<target s t by unfold mate;split <;> omega)] at high

theorem enough (hs : 10≤s) (ht : s≤t) :
    target s t+2≤3*(t/2+1) ∧ s≤2*(t/2+1) ∧ s≤target s t := by
  unfold target thirds
  split <;> omega

/-- This switching argument uses a separate graph-theoretic implication.
    The paper deduces it from Dirac and Brandt--Faudree--Goddard.
    There is no Lean proof of this hypothesis in the project. -/
def DenseTheory : Prop :=
  ∀s t, 10≤s → s≤t → ¬Exceptional s t → ∀G : Game (target s t),
    Has (target s t) 3 G.red → MinDegree (target s t) (t/2+1) G.red →
    Has (target s t) s G.red ∨ Has (target s t) t G.blue

def Boundary (l : Nat) : Prop :=
  ∀s t, l≤s → s≤t → t<stepIX s → Exceptional s t → Exclude s t

theorem close_regular (dense : DenseTheory) (hs : 10≤s) (ht : s≤t)
    (easy : ¬Exceptional s t) : Exclude s t := by
  refine ⟨true,?_⟩
  intro G bad _
  exact (dense s t hs ht easy G (bad.redLengths 3 (by decide) (by omega))
    (minimum_red hs ht easy bad)).elim bad.nr bad.nb

theorem narrow {l : Nat} (hl : 10≤l) (dense : DenseTheory) (work : Boundary l) : Gap l := by
  intro s t hs ht near
  by_cases k : Exceptional s t
  · exact work s t hs ht near k
  exact close_regular dense (by omega) ht k

theorem boundary_iff (dense : DenseTheory) : Boundary 10 ↔ FullFormula :=
  ⟨fun work => critical_iff.mp (narrow (by decide) dense work),
   fun full s t hs ht near _ => critical_iff.mpr full s t hs ht near⟩

theorem boundary_split (dense : DenseTheory) :
    FullFormula ↔ Tests10to12 ∧ Boundary 13 := by
  constructor
  · intro full
    obtain ⟨checks,work⟩ := critical_split.mp full
    exact ⟨checks,fun s t hs ht near _ => work s t hs ht near⟩
  rintro ⟨checks,rest⟩
  exact critical_split.mpr ⟨checks,narrow (by decide) dense rest⟩
end WildCycles.Critical
