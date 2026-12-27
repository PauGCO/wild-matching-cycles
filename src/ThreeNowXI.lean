import FirstThreeXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

def startThree (s : Nat) := 2*s+4-3*thirds s

theorem three_ring (hs : 13≤s) (ht : startThree s≤t) : RingTest s t D := by
  by_cases full : threshold s≤t
  · exact four_ring hs full
  intro J c H no ⟨x,hx,p⟩ top
  have st : s<t := by unfold startThree thirds at ht;omega
  have nb : ¬ Has (target s t) (t-1+1) J.blue := by rw [show t-1+1=t by omega];exact no
  have stop : Stuck J c := fun ⟨z,_⟩ => nb ⟨z⟩
  let k := thirds s
  let d := s-2*k
  have size : target s t=t-1+k := by unfold target k;split <;> omega
  have facts : 5≤k ∧ 3≤d ∧ d≤k ∧ k≤d+2 ∧ 2*k+d=s ∧ t-1=k+2*d+3 := by
    unfold d k;unfold startThree thirds at ht;unfold threshold thirds at full;unfold thirds;omega
  apply Eq.mp (congrArg (fun z => Has (target s t) z J.red) facts.2.2.2.2.1)
  by_cases lo : D≤d
  · by_cases tiny : D≤1
    · exact sparse_subset (q:=k) c H size (by omega) (by omega) (by omega) top (by omega) (by omega)
    by_cases low : 2*D≤d+1
    · exact low_cycle H hx nb p top size (by omega) low (by omega) (by omega) (by omega) (by omega)
    exact middle_cycle_free hx nb p top (by omega) (by omega) (by omega)
      (by omega) (by omega) lo (by omega) (by omega)
  by_cases mid : 2*D+d+3≤t-1
  · exact middle_cycle c H stop hx (by omega) (by omega) (by omega) (by omega) p top mid (by omega)
  apply Classical.byContradiction;intro nr
  have half := half_ring c hx stop p
  have upper := half_bound (q:=k) (by omega : 10≤2*k+d) H (by omega) nb nr
  have lim := count_le p (upper _ hx)
  by_cases one : D=d+1
  · have sol := first_three H hx nb p top (by omega) (by omega) (by omega) (by omega) size half
    exact nr (by rwa [show D+(2*k-1)=2*k+d by omega] at sol)
  by_cases two : D=d+2
  · have sol := second_three H hx nb p top (by omega) (by omega) (by omega) (by omega) size half
    exact nr (by rwa [show D+(2*k-2)=2*k+d by omega] at sol)
  have sol := third_ring (r:=D-d) H hx nb p top (by omega) (by omega) (by omega)
    size half (by omega) (by omega) (by omega)
  exact nr (by rwa [show D+(2*k-(D-d))=2*k+d by omega] at sol)

theorem odd_verified : StrongOdd := by
  apply odd_three
  intro s t D hs ht near odd gap size casework J bad peak
  have go : startThree s≤t := by
    unfold startThree thirds;unfold slack doubles bases target thirds at gap;split at gap <;> omega
  obtain ⟨c,H,x,hx,p⟩ := peak.att
  exact bad.nr (three_ring (by omega) go J c H bad.nb ⟨x,hx,p⟩ (peak.top c H))

theorem restricted_odd_verified : RestrictedOdd := strong_odd_iff.mp odd_verified

theorem three_step (hs : 13≤s) (ht : startThree s≤t) : Extension s t := by
  apply dense_reduction (by omega) (by unfold startThree thirds at ht;omega)
  intro _ J c H no ⟨z,hz,p⟩
  have cov : ∀u,c.Out u → Covered (t-1) (Mask J c u) :=
    fun _ _ => ⟨id,fun i h => ⟨i,h.1,rfl⟩⟩
  obtain ⟨D,_,top,w⟩ := largest c cov
  have pos := count_le p (top _ hz)
  exact three_ring hs ht J c H no (w.resolve_left (by omega)) top

theorem three_later (hs : 13≤s) (ht : startThree s≤t+1) (base : Forces (target s t) s t)
    (le : t≤u) : Exact s u (answer s u) := by
  have st : s<t := by unfold startThree thirds at ht;omega
  rw [show answer s u=target s u by unfold answer;split <;> omega]
  apply exact_of_upper (by omega) (by omega)
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases eq : u=t
    · subst u;exact base
    exact lift_off (by omega) (by omega) (ih (u-1) (by omega) (by omega)) (three_step hs (by omega))

#check odd_verified
#check restricted_odd_verified
#check three_later
#print axioms Track.three_ring
#print axioms Track.odd_verified
#print axioms Track.restricted_odd_verified
#print axioms Track.three_step
#print axioms Track.three_later
end WildCycles.Track
