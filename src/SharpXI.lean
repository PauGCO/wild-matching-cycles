import FourStepXI
set_option autoImplicit false
set_option maxHeartbeats 6200000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}

variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}


theorem next_step (hs : 13≤s) (ht : threshold s≤t) : Extension s t := by
  apply dense_reduction (by omega) (by unfold threshold thirds at ht;omega)
  intro _ J c H no ⟨z,hz,p⟩
  have cov : ∀u,c.Out u → Covered (t-1) (Mask J c u) :=
    fun _ _ => ⟨id,fun i h => ⟨i,h.1,rfl⟩⟩
  obtain ⟨D,_,top,w⟩ := largest c cov
  have pos := count_le p (top _ hz)
  exact four_ring hs ht J c H no (w.resolve_left (by omega)) top

theorem all_later (hs : 13≤s) (ht : threshold s≤t+1) (base : Forces (target s t) s t)
    (le : t≤u) : Exact s u (answer s u) := by
  have st : s<t := by unfold threshold thirds at ht;omega
  rw [show answer s u=target s u by unfold answer;split <;> omega]
  apply exact_of_upper (by omega) (by omega)
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases eq : u=t
    · subst u;exact base
    exact lift_off (by omega) (by omega) (ih (u-1) (by omega) (by omega)) (next_step hs (by omega))

def ShortStrip : Prop := ∀s t,13≤s → s≤t → t<threshold s → Forces (target s t) s t

theorem late_small (hs : 10≤s) (endrow : s≤12) (ht : t=2*s-7)
    (hi : s-8<D) : RingTest s t D := by
  intro J c H no att top
  obtain ⟨x,hx,p⟩ := att
  have nb : ¬ Has (target s t) (t-1+1) J.blue := by rw [show t-1+1=t by omega];exact no
  have stop : Stuck J c := fun ⟨z,_⟩ => nb ⟨z⟩
  let d := s-8
  have size : target s t=t-1+4 := by unfold target thirds;split <;> omega
  apply Eq.mp (congrArg (fun z => Has (target s t) z J.red) (show 2*4+d=s by unfold d;omega))
  by_cases mid : 2*D+d+3≤t-1
  · exact middle_cycle c H stop hx (by omega) (by omega) (by unfold d;omega) (by unfold d;omega)
      p top mid (by unfold d at *;omega)
  exact Classical.byContradiction (uncapped (k:=4) (d:=d) (U:=4) H hx nb p top (by omega) (by unfold d;omega)
    (by unfold d;omega) (by omega) (by omega) (by omega) size (by unfold d;omega) hi (by omega))

def last36 := remaining.filter (fun z => !(z.2.1==2*z.1-7 && decide (z.1-8<z.2.2)))
def ThirtySix : Prop := ∀z ∈ last36,RingTest z.1 z.2.1 z.2.2

theorem finite_count : last36.length=36 ∧ last36.Nodup := by decide

theorem new_finite : ThirtySix ↔ Forty := by
  constructor
  · intro test z hz
    by_cases h : z.2.1=2*z.1-7 ∧ z.1-8<z.2.2
    · have range : remaining.all (fun z => decide (10≤z.1 ∧ z.1≤12)) := by decide
      have size := of_decide_eq_true (List.all_eq_true.mp range z hz)
      exact late_small size.1 size.2 h.1 h.2
    exact test z (List.mem_filter.mpr ⟨hz,by simp;omega⟩)
  intro test z hz
  exact test z (List.mem_filter.mp hz).1

theorem sharp_reduction : FullFormula ↔ ThirtySix ∧ ShortStrip := by
  rw [new_finite,finite_exact]
  constructor
  · intro full
    refine ⟨(critical_split.mp full).1,?_⟩
    intro s t hs ht _
    have val := (full s t (by omega) ht).1
    rwa [show answer s t=target s t by unfold answer;split <;> omega] at val
  rintro ⟨tests,strip⟩ s t hs ht
  by_cases low : s≤12
  · exact through_twelve tests hs ht low
  by_cases near : t<threshold s
  · rw [show answer s t=target s t by unfold answer;split <;> omega]
    exact exact_of_upper hs ht (strip s t (by omega) ht near)
  have anchor : s<threshold s := by unfold threshold thirds;omega
  exact all_later (t:=threshold s-1) (by omega) (by omega)
    (strip s _ (by omega) (by omega) (by omega)) (by omega)

theorem odd_three (rest : ∀s t D,14≤s → s+2≤t → t<stepIX s → target s t%2=1 →
    slack s t=3 → 3*target s t<5*s+6 →
    ((D=doubles s t+1 ∧ tau s t≤1) ∨ (doubles s t+2≤D ∧ D<doubles s t+bases s t)) →
    Closed s t D) : StrongOdd := by
  apply odd_cut
  intro s t D hs ht near odd gap size casework
  have shape : 5≤bases s t ∧ slack s t%2=1 := by
    unfold slack doubles bases target thirds
    unfold target thirds at odd;split <;> (try split at odd) <;> omega
  by_cases zone : 4≤slack s t
  · have go : threshold s≤t := by
      unfold threshold;unfold slack doubles bases target thirds at zone;unfold thirds;split at zone <;> omega
    intro J bad peak
    obtain ⟨c,H,x,hx,p⟩ := peak.att
    exact bad.nr (four_ring (by omega) go J c H bad.nb ⟨x,hx,p⟩ (peak.top c H))
  exact rest s t D hs ht near odd (by omega) size (by omega)

#check sharp_reduction
#check all_later
#print axioms Track.next_step
#print axioms Track.all_later
#print axioms Track.late_small
#print axioms Track.finite_count
#print axioms Track.new_finite
#print axioms Track.sharp_reduction
#print axioms Track.odd_three
end WildCycles.Track
