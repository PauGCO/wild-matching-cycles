import Seven
import Bound
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace WildCycles
open Split
variable {n m k s t D x : Nat} {G : Game n}

/-- No two consecutive positions can be blue neighbours of the same outsider. -/
theorem half_ring (c : Tour n m G.blue) (hx : c.Out x) (stop : Stuck G c)
    (many : Picks D (Mask G c x)) : 2*D≤m := by
  obtain ⟨f,hf,inj⟩ := many
  have one : Picks D (Mask G c x) := ⟨f,hf,inj⟩
  let Q := fun i => ∃ j,Mask G c x j ∧ step m j=i
  have two : Picks D Q :=
    ⟨fun i => step m (f i),fun i hi => ⟨f i,hf i hi,rfl⟩,
      fun i j hi hj e => inj i j hi hj (step_inj (hf _ hi).1 (hf _ hj).1 e)⟩
  have sep : Sep (Mask G c x) Q := by
    rintro _ a ⟨i,h,rfl⟩
    exact no_next c stop hx h a.2
  have more := picks_join (W:=fun i => i<m) one two sep (fun _ h => h.1)
    (by rintro _ ⟨i,h,rfl⟩;exact step_lt h.1)
  have cov : Covered m (fun i => i<m) := ⟨id,fun i hi => ⟨i,hi,rfl⟩⟩
  apply Nat.le_of_not_gt;intro bad
  obtain ⟨i,h,nh⟩ := has_extra more cov (by omega)
  exact nh h

theorem short_rows (hs : 3≤s) (ht : s≤t) (sm : s≤7) : Exact s t (answer s t) := by
  have cases : s=3 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · by_cases eq : t=3
    · subst t;exact triangles
    · rw [show answer 3 t=t by unfold answer target thirds;split <;> (try split) <;> omega]
      exact triangle_row (by omega)
  · rw [show answer 4 t=t+1 by unfold answer target thirds;split <;> (try split) <;> omega]
    exact four_row ht
  · rw [show answer 5 t=t+1 by unfold answer target thirds;split <;> (try split) <;> omega]
    exact five_row ht
  · rw [show answer 6 t=target 6 t by unfold answer;split <;> omega]
    exact six_row ht
  · rw [show answer 7 t=t+2 by unfold answer target thirds;split <;> (try split) <;> omega]
    exact seven_row ht

/-- All conclusions in this region are unconditional. -/
theorem verified_region (hs : 3≤s) (ht : s≤t) (zone : s≤7 ∨ boundVIII s ≤ t) :
    Exact s t (answer s t) := by
  by_cases sm : s≤7
  · exact short_rows hs ht sm
  have big := zone.resolve_left sm
  have st := (bound_sizes (s:=s) (by omega)).1
  rw [show answer s t=t+thirds s-1 by unfold answer target;split <;> (try split) <;> omega]
  exact rowVIII (by omega) big

/-- Precise unsolved implication in this approach. D is an attained maximum. -/
def RemainingVIII : Prop :=
  ∀ s t, 8≤s → s≤t → t<nextCut s →
    ∀ (J : Game (target s t)) (c : Tour (target s t) (t-1) J.blue),
      PairedRing (G:=J) c → ¬Has (target s t) t J.blue →
      Crowded J c (doubles s t) (allowance s t) →
      ∀D,allowance s t < D → D ≤ highCap s → 2*D ≤ t-1 →
      (∃x,c.Out x ∧ Picks D (Mask J c x)) →
      (∀y,c.Out y → Covered D (Mask J c y)) → Has (target s t) s J.red

theorem reduceVIII (work : RemainingVIII) : DenseRemaining := by
  intro s t hs ht _ J c H no _
  by_cases seven : s=7
  · subst s
    have tar : target 7 t=t+2 := by unfold target thirds;split <;> omega
    have force : Forces (target 7 t) 7 t := by rw [tar];exact (seven_row ht).1
    exact (force J).resolve_right no
  apply Classical.byContradiction
  intro nr
  have nb : ¬ Has (target s t) (t-1+1) J.blue := by rwa [show t-1+1=t by omega]
  have stop : Stuck J c := fun ⟨d,_⟩ => nb ⟨d⟩
  have space : t-1+thirds s≤target s t := by unfold target;split <;> omega
  have cap := improved_mask hs nr c space stop (.inl nb)
  by_cases wide : nextCut s≤t
  · have total : 3*s≤target s t+2*thirds s := by
      unfold nextCut at wide
      unfold target
      split <;> omega
    exact nr (sparse_at hs ht (next_allowance hs ht wide) J c H (uniform_mask hs nr c space total nb))
  obtain ⟨D,le,bnd,eq⟩ := largest c cap
  have large : allowance s t < D := by
    apply Nat.lt_of_not_ge
    intro little
    exact nr (sparse_at hs ht little J c H bnd)
  obtain ⟨x,hx,p⟩ := eq.resolve_left (by omega)
  exact nr (work s t (by omega) ht (by omega) J c H no (profile_necessary hs ht J c H nr)
    D large le (half_ring c hx stop p) ⟨x,hx,p⟩ bnd)

/-- A conditional theorem, with the remaining hypothesis explicit. -/
theorem conditionalVIII (work : RemainingVIII) : FullFormula := by
  intro s t hs ht
  by_cases small : s≤7
  · exact short_rows hs ht small
  rw [show answer s t=target s t by unfold answer;split <;> omega]
  exact conditional_six_up (reduceVIII work) (by omega) ht

theorem remaining_iff : RemainingVIII ↔ FullFormula := by
  refine ⟨conditionalVIII,?_⟩
  intro full s t hs ht _ J _ _ no _ _ _ _ _ _ _
  have claim := (full s t (by omega) ht).1
  rw [show answer s t=target s t by unfold answer;split <;> omega] at claim
  exact (claim J).resolve_right no

theorem twenty_fifty : Exact 20 50 56 := rowVIII (by decide) (by decide)
theorem twenty : Exact 20 44 50 := rowVIII (by decide) (by decide)
theorem hundred : Exact 100 205 238 := rowVIII (by decide) (by decide)

end WildCycles
