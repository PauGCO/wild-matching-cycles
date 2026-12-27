import AllDegrees
import Next
import Seed99
import Seed910

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace WildCycles
open Split
variable {s t : Nat}

theorem nine_nine : Exact 9 9 12 :=
  exact_of_upper (by decide) (by decide) Diagonal.seed99

theorem nine_ten : Exact 9 10 12 :=
  exact_of_upper (by decide) (by decide) Offset.seed910

theorem verifiedIX (hs : 3≤s) (ht : s≤t)
    (zone : s≤8 ∨ (s=9 ∧ t≤10) ∨ boundIX s≤t) : Exact s t (answer s t) := by
  rcases zone with low|⟨rfl,le⟩|hi
  · exact rows8 hs ht low
  · have cases : t=9 ∨ t=10 := by omega
    rcases cases with rfl|rfl
    · exact nine_nine
    · exact nine_ten
  exact exactIX hs ht (.inr hi)

/-- A finite starting interval per row. The length of this interval is unbounded. -/
def cutoff (s : Nat) := if s=9 then 13 else stepIX s

theorem step_every (hs : 9≤s) (ht : s≤t) (wide : cutoff s≤t) : Extension s t := by
  unfold cutoff at wide
  split at wide
  · subst s;exact nine_step wide
  exact extendIX hs ht wide

theorem continue_row (hs : 9≤s) (hb : s≤t) (base : Forces (target s t) s t)
    (wide : cutoff s≤t+1) {u : Nat} (le : t≤u) : Exact s u (answer s u) := by
  have lu : s≤u := by omega
  rw [show answer s u=target s u by unfold answer;split <;> omega]
  apply exact_of_upper (by omega) lu
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases start : u=t
    · subst u;exact base
    exact lift_off (by omega) (by omega) (ih (u-1) (by omega) (by omega) (by omega))
      (step_every hs lu (by omega))

/-- The arithmetic tests are necessary conditions for an obstruction to this approach. -/
def Difficult (s t D : Nat) : Prop :=
  let m := t-1
  let k := bases s t
  let d := doubles s t
  let r := s-D
  (D≤d → m<k+2*d+D+6 ∨ m<k+d+2*D+1) ∧
  (d<D → m<2*D+d+3 ∨ m<D+k+d) ∧
  (r+4≤D → k<r ∧
    (r+1≤2*k → target s t<3*D+r+2) ∧
    (r+3≤2*k → (2*k-r-1)*(m-(2*D+(r-k)+1))≤D))

theorem necessaryIX {D : Nat} (hs : 9≤s) (ht : s≤t)
    (J : Game (target s t)) (c : Tour (target s t) (t-1) J.blue) (H : PairedRing (G:=J) c)
    (no : ¬ Has (target s t) t J.blue) (nr : ¬Has (target s t) s J.red)
    (lo : allowance s t<D) (hi : D≤highCap s)
    (att : ∃x,c.Out x ∧ Picks D (Mask J c x))
    (uni : ∀u,c.Out u → Covered D (Mask J c u)) : Difficult s t D := by
  have nb : ¬Has (target s t) (t-1+1) J.blue := by rwa [show t-1+1=t by omega]
  have stop : Stuck J c := fun ⟨u,_⟩ => nb ⟨u⟩
  obtain ⟨eq,hk,top,form,sz⟩ := standard_sizes (by omega) ht
  have hd : 1≤doubles s t := by unfold doubles bases target thirds;split <;> omega
  have two : 2≤D := by unfold allowance at lo;omega
  have big : 2≤s-D := by unfold highCap thirds at hi;omega
  obtain ⟨x,hx,p⟩ := att
  have ne : ¬Has (target s t) (2*bases s t+doubles s t) J.red := by rwa [form]
  have bad : ¬Has (target s t) (D+(s-D)) J.red := by rwa [show D+(s-D)=s by omega]
  unfold Difficult
  dsimp only
  constructor
  · intro l
    apply Classical.byContradiction;intro reject
    exact ne (Bridge.splice_cycle c H stop hx eq hk top two l p uni (by omega) (by omega))
  constructor
  · intro l
    apply Classical.byContradiction;intro reject
    exact ne (middle_cycle c H stop hx (by omega) hk hd l p uni (by omega) (by omega))
  intro enough
  have short : bases s t<s-D := by
    apply Nat.lt_of_not_ge;intro ge
    exact bad (high_cycle c stop hx p uni big enough (by omega) (.inl nb))
  refine ⟨short,?_,?_⟩
  · intro le
    apply Nat.lt_of_not_ge;intro ge
    exact bad (deficit_cycle c nb hx p uni big enough eq le short ge)
  intro le
  apply Nat.le_of_not_gt;intro gt
  have pos : 0<t-1-(2*D+(s-D-bases s t)+1) := by
    apply Nat.pos_of_ne_zero;intro e
    rw [e,Nat.mul_zero] at gt;omega
  exact bad (packed_ring c nb hx p uni enough eq le short gt (by omega))

def AtRing (s t : Nat) : Prop :=
  ∀ (J : Game (target s t)) (c : Tour (target s t) (t-1) J.blue),
      PairedRing (G:=J) c → ¬Has (target s t) t J.blue →
      Crowded J c (doubles s t) (allowance s t) →
      ∀D,allowance s t < D → D ≤ highCap s → 2*D ≤ t-1 → Difficult s t D →
      (∃x,c.Out x ∧ Picks D (Mask J c x)) →
      (∀y,c.Out y → Covered D (Mask J c y)) → Has (target s t) s J.red

def RemainderIX : Prop :=
  ∀s t, 9≤s → s≤t → (s=9 → 11≤t) → t<cutoff s → AtRing s t

theorem of_remaining_IX (work : RemainderIX) : Remainder := by
  intro s t hs ht _ _ J c H no p D lo hi cap att uni
  have nb : ¬ Has (target s t) (t-1+1) J.blue := by rwa [show t-1+1=t by omega]
  by_cases easy : s≤8 ∨ (s=9 ∧ t≤10)
  · have ok := (verifiedIX (by omega) ht (easy.imp_right Or.inl)).1
    rw [show answer s t=target s t by unfold answer;split <;> omega] at ok
    exact (ok J).resolve_right no
  have nine : 9≤s := by omega
  apply Classical.byContradiction;intro nr
  by_cases wide : cutoff s≤t
  · unfold cutoff at wide;split at wide
    · subst s
      have pos : 4≤D := by unfold allowance doubles bases target thirds at lo;split at lo <;> omega
      obtain ⟨x,hx,g⟩ := att
      exact nr (Next.large_three c H nb (by unfold target thirds;split <;> omega)
        (by omega) hx pos g uni)
    have st : s<t := by unfold stepIX thirds at wide;omega
    have space : target s t=t-1+thirds s := by unfold target thirds;split <;> omega
    exact all_degrees (d:=s-2*thirds s) nine (by unfold thirds;omega)
      (by unfold thirds;omega) (by unfold thirds;omega) space
      (by unfold stepIX thirds at wide;unfold thirds;omega) nr c H nb
  exact nr (work s t nine ht (by omega) (by omega) J c H no p D lo hi cap
    (necessaryIX nine ht J c H no nr lo hi att uni) att uni)

theorem final_equivalence : RemainderIX ↔ FullFormula := by
  refine ⟨fun h => from_remainder (of_remaining_IX h),?_⟩
  intro full s t hs ht _ _ J _ _ no _ _ _ _ _ _ _ _
  have claim := (full s t (by omega) ht).1
  rw [show answer s t=target s t by unfold answer;split <;> omega] at claim
  exact (claim J).resolve_right no

end WildCycles
