import FourteenRowXII
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem high_two_ring (hs : 13≤s) (ht : s≤t)
    (rate : t-1=bases s t+2*doubles s t+2)
    (large : 5≤bases s t ∧ 3≤doubles s t ∧ bases s t≤doubles s t+3)
    (high : bases s t≤D) (big : doubles s t+2≤D) :
    RingTest s t D := by
  intro J c H no ⟨x,hx,p⟩ top
  obtain ⟨size,hk,le,order,width⟩ := standard_sizes (by omega : 7≤s) ht
  have nb : ¬ Has (target s t) (t-1+1) J.blue := by rw [show t-1+1=t by omega];exact no
  have half := half_ring c hx (fun ⟨z,_⟩ => nb ⟨z⟩) p
  by_cases hi : t-1+3≤3*D
  · have red := even_high (k:=bases s t) (r:=D-doubles s t) H hx nb p top
      high (by omega) (by omega) size half (by omega) (by omega) (by omega) (by omega) hi
    rwa [show D+(2*bases s t-(D-doubles s t))=s by omega] at red
  have red := corner_ring H hx nb p top (by omega) (by omega) (by omega)
  rwa [show 3*D-2=s by omega] at red

theorem two_any (hs : 13≤s) (ht : s≤t)
    (rate : t-1=bases s t+2*doubles s t+2) :
    RingTest s t D := by
  obtain ⟨size,hk,le,order,width⟩ := standard_sizes (by omega : 7≤s) ht
  have large : 5≤bases s t ∧ 3≤doubles s t ∧ bases s t≤doubles s t+3 := by
    unfold doubles bases target thirds;split <;> omega
  by_cases direct : NewTest (t-1) (bases s t) (doubles s t) D
  · exact new_test (by omega) ht direct
  unfold NewTest at direct
  by_cases high : bases s t≤D
  · exact high_two_ring hs ht rate large high (by omega)
  intro J c H no ⟨x,hx,p⟩ _
  apply Classical.byContradiction;intro nr
  have nb : ¬ Has (target s t) (t-1+1) J.blue := by rw [show t-1+1=t by omega];exact no
  have cap : ∀u : Tour (target s t) (t-1) J.blue,
      PairedRing (G:=J) u → ∀v,u.Out v → Covered D (Mask J u v) := by
    intro C h u hu
    apply (pick_or_cover D _).resolve_left;intro over
    have cov : ∀v,C.Out v → Covered (t-1) (Mask J C v) :=
      fun _ _ => ⟨id,fun i z => ⟨i,z.1,rfl⟩⟩
    obtain ⟨j,_,ub,w⟩ := largest C cov
    have ge := count_le over (ub _ hu)
    obtain ⟨a,ha,att⟩ := w.resolve_left (by omega)
    exact nr (high_two_ring (D:=j) hs ht rate large (by omega) (by omega) J C h no ⟨a,ha,att⟩ ub)
  have red := trim_peak (d:=doubles s t) H hx nb size p cap (by omega) (by omega)
    (by omega) hk (by omega) (by omega)
  exact nr (by rwa [order] at red)

def startTwo (s : Nat) := 2*s+3-3*thirds s

theorem two_steps (hs : 13≤s) (ht : startTwo s≤t ∨ (s=t ∧ s%3=0)) :
    RingTest s t D := by
  by_cases high : startThree s≤t
  · exact three_ring hs high
  have len : s≤t := by unfold startTwo thirds at ht;omega
  apply two_any hs len
  unfold startThree thirds at high
  unfold startTwo thirds at ht
  unfold doubles bases target thirds;split <;> omega

theorem step_two (hs : 13≤s) (ht : startTwo s≤t ∨ (s=t ∧ s%3=0)) :
    Extension s t := by
  have len : s≤t := by unfold startTwo thirds at ht;omega
  apply dense_reduction (by omega) len
  intro _ J c H no ⟨z,hz,p⟩
  have cov : ∀u,c.Out u → Covered (t-1) (Mask J c u) :=
    fun _ _ => ⟨id,fun i h => ⟨i,h.1,rfl⟩⟩
  obtain ⟨D,_,top,w⟩ := largest c cov
  have pos := count_le p (top _ hz)
  exact two_steps hs ht J c H no (w.resolve_left (by omega)) top

theorem later_two (hs : 13≤s) (ht : startTwo s≤t+1) (base : Forces (target s t) s t)
    (le : t≤u) : Exact s u (answer s u) := by
  have st : s≤t := by unfold startTwo thirds at ht;omega
  rw [show answer s u=target s u by unfold answer;split <;> omega]
  apply exact_of_upper (by omega) (by omega)
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases eq : u=t
    · subst u;exact base
    exact lift_off (by omega) (by omega) (ih (u-1) (by omega) (by omega))
      (step_two hs (.inl (by omega)))

theorem jump_three (hs : 15≤s) (triple : s%3=0)
    (prior : Forces (target (s-1) (s-1)) (s-1) (s-1)) : Exact s s (target s s) := by
  apply exact_of_upper (by omega) (by omega)
  exact lift_diag_at (prior.mono (previous_diag (s:=s) (by omega)))
    (step_two (by omega) (.inr ⟨rfl,triple⟩))
#check two_any
#check later_two
#check jump_three
#print axioms Track.high_two_ring
#print axioms Track.two_any
#print axioms Track.two_steps
#print axioms Track.step_two
#print axioms Track.later_two
#print axioms Track.jump_three
end WildCycles.Track
