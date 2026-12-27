import GrowthXI
import FiniteXI
set_option autoImplicit false
set_option maxHeartbeats 6200000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}

variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}


def startAt (s : Nat) := 2*s+7-3*thirds s

theorem band_ring (hs : 13≤s) (ht : startAt s ≤ t) : RingTest s t D := by
  intro J c H no att top
  obtain ⟨x,hx,p⟩ := att
  have st : s<t := by unfold startAt thirds at ht;omega
  have nb : ¬ Has (target s t) (t-1+1) J.blue := by rw [show t-1+1=t by omega];exact no
  have stop : Stuck J c := fun ⟨z,_⟩ => nb ⟨z⟩
  let k := thirds s
  let d := s-2*k
  let U := t-1-(k+2*d)
  have size : target s t=t-1+k := by unfold target k;split <;> omega
  have facts : 5≤k ∧ 3≤d ∧ d≤k ∧ k≤d+2 ∧ 2*k+d=s ∧ 6≤U ∧ t-1=k+2*d+U := by
    unfold U d k;unfold startAt thirds at *;omega
  have half := half_ring c hx stop p
  apply Classical.byContradiction;intro nr
  have upper := half_bound (q:=k) (by omega : 10≤s) H (by omega) nb nr
  have lim := count_le p (upper _ hx)
  apply nr;apply Eq.mp (congrArg (fun z => Has (target s t) z J.red) facts.2.2.2.2.1)
  by_cases lo : D≤d
  · by_cases tiny : D≤1
    · exact sparse_subset (q:=k) c H size (by omega) (by omega) (by omega) top (by omega) (by omega)
    by_cases low : 2*D≤d+1
    · exact low_cycle H hx nb p top size (by omega) low (by omega) (by omega) (by omega) (by omega)
    exact middle_cycle_free hx nb p top (by omega) (by omega) (by omega)
      (by omega) (by omega) lo (by omega) (by omega)
  by_cases mid : 2*D+d+3≤t-1
  · exact middle_cycle c H stop hx (by omega) (by omega) (by omega) (by omega) p top mid (by omega)
  have work : D-d<k → 2*D+k+1≤t-1+(D-d) ∨ (∃U,k+U=t-1-2*D+2*(D-d) ∧
        6≤U ∧ U≤D-d ∧ target s t≤t-1+k+1 ∧ target s t+6≤t-1+k+U ∧ k+(D-d)≤D+2*U+2) := by
    intro _
    by_cases gap : U≤D-d
    · exact .inr ⟨U,by omega⟩
    exact .inl (by omega)
  have sol := broad (k:=k) (r:=D-d) H hx nb p top (by omega) (by omega) (by omega)
    (by omega) (by omega) work half
  rwa [show D+(2*k-(D-d))=2*k+d by omega] at sol

theorem band_step (hs : 13≤s) (ht : startAt s≤t) : Extension s t := by
  apply dense_reduction (by omega) (by unfold startAt thirds at ht;omega)
  intro _ J c H no ⟨z,hz,p⟩
  have cov : ∀u,c.Out u → Covered (t-1) (Mask J c u) :=
    fun _ _ => ⟨id,fun i h => ⟨i,h.1,rfl⟩⟩
  obtain ⟨D,_,top,w⟩ := largest c cov
  have pos := count_le p (top _ hz)
  exact band_ring hs ht J c H no (w.resolve_left (by omega)) top

theorem row_forward (hs : 13≤s) (ht : startAt s≤t+1) (base : Forces (target s t) s t)
    (le : t≤u) : Exact s u (answer s u) := by
  have st : s<t := by unfold startAt thirds at ht;omega
  rw [show answer s u=target s u by unfold answer;split <;> omega]
  apply exact_of_upper (by omega) (by omega)
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases eq : u=t
    · subst u;exact base
    exact lift_off (by omega) (by omega) (ih (u-1) (by omega) (by omega)) (band_step hs (by omega))

def FirstStrip : Prop := ∀s t,13≤s → s≤t → t<startAt s → Forces (target s t) s t
theorem strip_iff : FullFormula ↔ FiniteLeft ∧ FirstStrip := by
  constructor
  · intro full
    refine ⟨finite_equiv.mp (critical_split.mp full).1,?_⟩
    intro s t hs ht _
    have val := (full s t (by omega) ht).1
    rwa [show answer s t=target s t by unfold answer;split <;> omega] at val
  rintro ⟨tests,strip⟩ s t hs ht
  by_cases low : s≤12
  · exact through_twelve (finite_equiv.mpr tests) hs ht low
  by_cases near : t<startAt s
  · rw [show answer s t=target s t by unfold answer;split <;> omega]
    exact exact_of_upper hs ht (strip s t (by omega) ht near)
  have anchor : s<startAt s := by unfold startAt thirds;omega
  exact row_forward (t:=startAt s-1) (by omega) (by omega)
    (strip s _ (by omega) (by omega) (by omega)) (by omega)

#print axioms Track.band_ring
#print axioms Track.band_step
#print axioms Track.row_forward
#print axioms Track.strip_iff
end WildCycles.Track
