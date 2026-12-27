import Manifest

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace WildCycles
open Split
variable {s t : Nat}

/-- The exact external verification obligation. No instance is assumed as an axiom.
    The extra Crowded predicate is deliberately omitted. -/
def RingTest (s t D : Nat) : Prop :=
  ∀ (J : Game (target s t)) (c : Tour (target s t) (t-1) J.blue),
      PairedRing (G:=J) c → ¬Has (target s t) t J.blue →
      (∃x,c.Out x ∧ Picks D (Mask J c x)) →
      (∀y,c.Out y → Covered D (Mask J c y)) → Has (target s t) s J.red

def FiniteChecks : Prop := ∀s t D, listed s t D → RingTest s t D

def RangeRest : Prop := ∀s t, 13≤s → s≤t → t<stepIX s → AtRing s t

theorem finite_at (checks : FiniteChecks) (hs : 9≤s) (maxs : s≤12) (ht : s≤t)
    (start : s=9 → 11≤t) (hi : t<cutoff s) : AtRing s t := by
  intro J c H no _ D lo lim half hard att uni
  exact checks s t D (table_covers hs maxs ht start hi lo lim half hard) J c H no att uni

theorem remaining_split (checks : FiniteChecks) : RangeRest ↔ FullFormula := by
  rw [← final_equivalence]
  constructor
  · intro rest s t hs ht start hi
    by_cases small : s≤12
    · exact finite_at checks hs small ht start hi
    exact rest s t (by omega) ht (by unfold cutoff at hi; split at hi <;> omega)
  intro val s t hs ht hi
  exact val s t (by omega) ht (by omega) (by unfold cutoff;split <;> omega)

theorem interval_extension (checks : FiniteChecks) (hs : 9≤s) (maxs : s≤12) (ht : s≤t) :
    Extension s t := by
  by_cases easy : s=9 ∧ t≤10
  · intro J _ no
    have force := (verifiedIX (by omega) ht (.inr (.inl easy))).1
    rw [show answer s t=target s t by unfold answer;split <;> omega] at force
    exact (force J).resolve_right no
  by_cases wide : cutoff s≤t
  · exact step_every hs ht wide
  have work := finite_at checks hs maxs ht (by omega) (by omega)
  have seven : 7≤s := by omega
  apply dense_reduction seven ht
  intro _ J c H no _
  apply Classical.byContradiction
  intro nr
  have nb : ¬ Has (target s t) (t-1+1) J.blue := by rwa [show t-1+1=t by omega]
  have stop : Stuck J c := fun ⟨d,_⟩ => nb ⟨d⟩
  have space : t-1+thirds s≤target s t := by unfold target;split <;> omega
  have cap := improved_mask seven nr c space stop (.inl nb)
  obtain ⟨D,le,bnd,eq⟩ := largest c cap
  have large : allowance s t < D := by
    apply Nat.lt_of_not_ge
    intro little
    exact nr (sparse_at seven ht little J c H bnd)
  obtain ⟨x,hx,p⟩ := eq.resolve_left (by omega)
  have hard := necessaryIX hs ht J c H no nr large le ⟨x,hx,p⟩ bnd
  exact nr (work J c H no (profile_necessary seven ht J c H nr)
    D large le (half_ring c hx stop p) hard ⟨x,hx,p⟩ bnd)

theorem upper_prefix (checks : FiniteChecks) (hs : 9≤s) (maxs : s≤12) (ht : s≤t) :
    Forces (target s t) s t := by
  induction t using Nat.strongRecOn generalizing s with
  | ind t ih =>
    by_cases start : t=9
    · have eq : s=9 := by omega
      subst s; subst t;exact nine_nine.1
    have ext := interval_extension checks hs maxs ht
    by_cases diag : s=t
    · subst t
      exact lift_diag_at ((ih (s-1) (by omega) (s:=s-1) (by omega) (by omega)
        (by omega)).mono (previous_diag (by omega))) ext
    exact lift_off (by omega) (by omega) (ih (t-1) (by omega) (s:=s) hs maxs (by omega)) ext

/-- Conditional only on the finite ring tests, with no hypothesis about larger rows. -/
theorem first_twelve (checks : FiniteChecks) (hs : 3≤s) (ht : s≤t) (maxs : s≤12) :
    Exact s t (answer s t) := by
  by_cases low : s≤8
  · exact rows8 hs ht low
  rw [show answer s t=target s t by unfold answer;split <;> omega]
  exact exact_of_upper (by omega) ht (upper_prefix checks (by omega) maxs ht)

theorem split_both : FullFormula ↔ FiniteChecks ∧ RangeRest := by
  constructor
  · intro full
    have tests : FiniteChecks := by
      intro s t D list J _ _ no _ _
      have bounds : 9≤s ∧ s≤t := by
        apply Classical.byContradiction
        intro bad
        have empty : intervalIX s t=(1,0) := by
          unfold intervalIX
          repeat rw [if_neg (by omega)]
        unfold listed at list
        rw [empty] at list
        simp at list
        omega
      have force := (full s t (by omega) bounds.2).1
      rw [show answer s t=target s t by unfold answer;split <;> omega] at force
      exact (force J).resolve_right no
    exact ⟨tests,(remaining_split tests).mpr full⟩
  rintro ⟨h,k⟩
  exact (remaining_split h).mp k

end WildCycles
