import PlusLocalXII
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

def UpStep (s t n : Nat) : Prop :=
  ∀J : Game n, Has (evenPart n) (t-1) J.blue → ¬Has n t J.blue → Has n s J.red

theorem upper_step (hs : 14≤s) (ht : s≤t) : UpStep s t (t+thirds s) := by
  by_cases exc : s=t ∧ s%3=0
  · have eq : target s t=t+thirds s := by unfold target;rw [if_pos exc];omega
    rw [←eq];exact step_two (by omega) (.inr exc)
  intro J h no
  let k := thirds s+1
  let d := s-2*k
  let U := t-1-(k+2*d)
  have size : t+thirds s=t-1+k := by unfold k;omega
  have facts : 6≤k ∧ 2≤d ∧ (d+3≤k ∧ k≤d+5) ∧ t-1=k+2*d+U ∧
      (3≤U ∧ k≤d+U+1) ∧ 2*k+d=s := by unfold U d k thirds;omega
  obtain ⟨C⟩ := h
  have le : evenPart (t+thirds s) ≤ t+thirds s := Nat.sub_le _ _
  let T : Tour (t+thirds s) (t-1) J.blue :=
    ⟨C.v,C.long,fun i hi => Nat.lt_of_lt_of_le (C.bound i hi) le,C.simple,C.link⟩
  have H : PairedRing (G:=J) T := by
    intro i hi
    obtain ⟨v,hv,pair⟩ := prefix_matched _ (C.bound i hi)
    change mate (C.v i) < _
    rw [mate_unique (has_mate _) pair]
    omega
  have nb : ¬ Has (t+thirds s) (t-1+1) J.blue := by rw [show t-1+1=t by omega];exact no
  have cov : ∀u,T.Out u → Covered (t-1) (Mask J T u) :=
    fun _ _ => ⟨id,fun i z => ⟨i,z.1,rfl⟩⟩
  obtain ⟨D,_,top,w⟩ := largest T cov
  obtain ⟨hk,hd,range,scale,enough,eq⟩ := facts
  apply Eq.mp (congrArg (fun z => Has (t+thirds s) z J.red) eq)
  rcases w with rfl|⟨x,hx,p⟩
  · exact sparse_subset (q:=k) T H size (by omega) (by omega) (by omega) top (by omega) (by omega)
  exact plus_local H hx nb p top size hk hd range scale enough

theorem upper_lift (hs : 14≤s) (ht : s≤t)
    (diag : s=t → Forces (evenPart (t+thirds s)) (s-1) (s-1))
    (off : s<t → Forces (evenPart (t+thirds s)) s (t-1)) :
    Forces (t+thirds s) s t := by
  intro J
  by_cases b : Has (t+thirds s) t J.blue
  · exact Or.inr b
  have le : evenPart (t+thirds s)≤t+thirds s := Nat.sub_le _ _
  have ext := upper_step hs ht
  by_cases eq : s=t
  · subst t
    by_cases r : Has (s+thirds s) s J.red
    · exact Or.inl r
    rcases diag rfl (J.cut le) with red|blue
    · exact Or.inr (ext J.swap red r)
    exact Or.inl (ext J blue b)
  rcases off (by omega) (J.cut le) with red|blue
  · exact Or.inl (red.enlarge le)
  exact Or.inl (ext J blue b)

theorem one_more (hs : 4≤s) (ht : s≤t) : Forces (t+thirds s) s t := by
  induction t using Nat.strongRecOn generalizing s with
  | ind t ih =>
    by_cases small : s≤13
    · exact (all_thirteen (by omega) ht small).1.mono (by unfold answer target;split <;> split <;> omega)
    apply upper_lift (by omega) ht
    · intro eq;subst t
      exact (ih (s-1) (by omega) (s:=s-1) (by omega) (by omega)).mono (by unfold evenPart thirds;omega)
    intro lt
    exact (ih (t-1) (by omega) (s:=s) hs (by omega)).mono (by unfold evenPart;omega)

#check one_more
#print axioms Track.upper_step
#print axioms Track.upper_lift
#print axioms Track.one_more
end WildCycles.Track
