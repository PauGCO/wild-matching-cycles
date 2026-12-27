import RowNine
import Shorter

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace WildCycles.Critical
open Split
variable {s t l : Nat} {J : Game (target s t)}

def Profile (J : Game (target s t)) (c : Tour (target s t) (t-1) J.blue) : Prop :=
  Crowded J c (doubles s t) (allowance s t) ∧
  ∃D, allowance s t < D ∧ D ≤ highCap s ∧ 2*D ≤ t-1 ∧ Difficult s t D ∧
      (∃x,c.Out x ∧ Picks D (Mask J c x)) ∧ (∀y,c.Out y → Covered D (Mask J c y))

theorem all_rings (hs : 10≤s) (ht : s≤t)
    (nr : ¬ Has (target s t) s J.red) (nb : ¬ Has (target s t) t J.blue)
    (c : Tour (target s t) (t-1) J.blue) (H : PairedRing (G:=J) c) : Profile J c := by
  have seven : 7≤s := by omega
  have no : ¬ Has (target s t) (t-1+1) J.blue := by rwa [show t-1+1=t by omega]
  have stop : Stuck J c := fun ⟨d,_⟩ => no ⟨d⟩
  have space : t-1+thirds s≤target s t := by unfold target;split <;> omega
  obtain ⟨D,le,bnd,eq⟩ := largest c (improved_mask seven nr c space stop (.inl no))
  have large : allowance s t < D := by
    apply Nat.lt_of_not_ge
    intro little
    exact nr (sparse_at seven ht little J c H bnd)
  obtain ⟨x,hx,p⟩ := eq.resolve_left (by omega)
  exact ⟨profile_necessary seven ht J c H nr,D,large,le,half_ring c hx stop p,
    necessaryIX (by omega) ht J c H nb nr large le ⟨x,hx,p⟩ bnd,⟨x,hx,p⟩,bnd⟩

/-- Conditions holding together in a smallest counterexample. -/
structure Obstruction (s t : Nat) (J : Game (target s t)) : Prop where
  nr : ¬Has (target s t) s J.red
  nb : ¬Has (target s t) t J.blue
  red : Below (target s t) s t J.red
  blue : Below (target s t) t s J.blue
  redLengths : ∀a, 3≤a → a<s → Has (target s t) a J.red
  blueLengths : ∀a, 3≤a → a<t → Has (target s t) a J.blue
  ring : Has (evenPart (target s t)) (t-1) J.blue
  every : ∀c : Tour (target s t) (t-1) J.blue, PairedRing (G:=J) c → Profile J c

theorem obstruction (hs : 10≤s) (ht : s≤t) (known : Earlier (s+t))
    (nr : ¬Has (target s t) s J.red) (nb : ¬Has (target s t) t J.blue) :
    Obstruction s t J := by
  have red := inherited (G:=J) known (by omega) nb
  have blue := inherited (G:=J.swap) (s:=t) (t:=s) (by rwa [Nat.add_comm]) (by omega) nr
  exact ⟨nr,nb,red,blue,fun a ha lt => prefix_cycle red ha lt (red_cost hs ht ha lt) (Nat.le_refl _),
    fun a ha lt => prefix_cycle blue ha lt (blue_cost hs ht ha lt) (Nat.le_refl _),
    prefix_cycle blue (by omega) (by omega) (blue_near hs ht) (Nat.sub_le _ _),
    all_rings hs ht nr nb⟩

def Maximal (side : Bool) (J : Game (target s t)) : Prop :=
  if side then Saturated (target s t) s J.red else Saturated (target s t) t J.blue

/-- The colour to be maximized may depend on the pair of lengths. -/
def Exclude (s t : Nat) : Prop :=
  ∃side : Bool, ∀J : Game (target s t), Obstruction s t J → Maximal (s:=s) (t:=t) side J → False

def Gap (l : Nat) : Prop := ∀s t, l≤s → s≤t → t<stepIX s → Exclude s t

theorem use_exclusion (hs : 10≤s) (ht : s≤t) (known : Earlier (s+t))
    (exclude : Exclude s t) : Forces (target s t) s t := by
  intro G
  by_cases r : Has (target s t) s G.red
  · exact .inl r
  by_cases b : Has (target s t) t G.blue
  · exact .inr b
  exfalso
  obtain ⟨side,stop⟩ := exclude
  cases side
  · obtain ⟨K,nr,nb,full⟩ := maximize G.swap b r
    exact stop K.swap (obstruction hs ht known nb nr) full
  obtain ⟨K,nr,nb,full⟩ := maximize G r b
  exact stop K (obstruction hs ht known nr nb) full

theorem from_gap (base : 10≤l)
    (seed : ∀s t, 3≤s → s≤t → s<l → Exact s t (answer s t)) (work : Gap l) : FullFormula := by
  suffices all : ∀m, Earlier m by
    intro s t hs ht;exact all (s+t+1) s t hs ht (by omega)
  intro m
  induction m with
  | zero => intro a b _ _ h;omega
  | succ m ih =>
    intro s t hs ht small
    by_cases earlier : s+t<m
    · exact ih s t hs ht earlier
    by_cases first : s<l
    · exact seed s t hs ht first
    have big : 10≤s := by omega
    have known : Earlier (s+t) := by rwa [show s+t=m by omega]
    rw [show answer s t=target s t by unfold answer;split <;> omega]
    apply exact_of_upper (by omega) ht
    by_cases near : t<stepIX s
    · exact use_exclusion big ht known (work s t (by omega) ht near)
    have st : s<t := by unfold stepIX at near;omega
    have prev := (known s (t-1) hs (by omega) (by omega)).1
    rw [show answer s (t-1)=target s (t-1) by unfold answer;split <;> omega] at prev
    exact lift_off (by omega) st prev (extendIX (by omega) ht (by omega))

theorem to_gap (base : 10≤l) (full : FullFormula) : Gap l := by
  intro s t hs ht _
  refine ⟨true,?_⟩
  intro J bad _
  have force := (full s t (by omega) ht).1
  rw [show answer s t=target s t by unfold answer;split <;> omega] at force
  exact bad.nr ((force J).resolve_right bad.nb)

/-- No computer-search assumptions. -/
theorem critical_iff : Gap 10 ↔ FullFormula :=
  ⟨from_gap (by decide) (fun _ _ h t l => verified_final h t (.inl (by omega))),to_gap (by decide)⟩

/-- The external part is an explicit hypothesis on the right. -/
theorem critical_split : FullFormula ↔ Tests10to12 ∧ Gap 13 := by
  constructor
  · intro full
    exact ⟨(final_split.mp full).1,to_gap (by decide) full⟩
  rintro ⟨tests,rest⟩
  exact from_gap (by decide) (fun _ _ h t l => through_twelve tests h t (by omega)) rest
end WildCycles.Critical
