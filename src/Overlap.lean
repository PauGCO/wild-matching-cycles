import ReserveXI
import JamXI
import CriticalChoices
import ReversedRingXI
import EightPaths
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace WildCycles.Split.Next
open Eight Degree Track Folds
variable {n m k D x y z : Nat} {G : Game n} {c : Tour n m G.blue}
variable {V : Nat → Prop}

/-- If a set S of contacts is closed under two steps, then S together
    with its successors fills the ring. -/
theorem fillRing {P : Nat → Prop} (cx : Covered D P)
    (some : ∃i, i<m ∧ P i) (closed : ∀ i, P i → P (step m (step m i))) :
    m≤2*D := by
  let T := fun i => P i ∨ (∃j,P j ∧ step m j=i)
  have succ : ∀i,T i → T (step m i) := by
    rintro i (h|⟨j,h,rfl⟩)
    · exact .inr ⟨i,h,rfl⟩
    exact .inl (closed j h)
  obtain ⟨i,hi,yes⟩ := some
  have go : ∀r,r<m → T (rotateAt m i r) := by
    intro r hr
    induction r with
    | zero => simpa [rotateAt,hi] using (show T i from .inl yes)
    | succ r ih =>
      rw [←show step m r = r+1 from if_pos hr,rot_step hi (by omega)]
      exact succ _ (ih (by omega))
  apply Nat.le_of_not_gt
  intro small
  obtain ⟨j,hj,out⟩ := (cx.add (cx.map (step m))).miss (n:=m) (by omega)
  let r := if i≤j then j-i else m+j-i
  have hit := go r (by unfold r;split <;> omega)
  rw [show rotateAt m i r=j by unfold rotateAt r;split <;> split <;> omega] at hit
  exact out hit

/-- An outsider y touching an anchor has a common red neighbour outside
    the anchors with every other outsider z, provided 2D < m. If z missed
    all such neighbours, the two-step rule applied in both directions
    would make z blue to the contacts of x and to their second successors. -/
theorem meet (hx : c.Out x) (no : ¬ Has n (m+1) G.blue) (p : Picks D (Mask G c x))
    (top : ∀w,c.Out w → Covered D (Mask G c w)) (space : 2*D<m)
    (hy : c.Out y) (hit : ¬∀a,After G c x a → ¬G.blue y a)
    (hz : c.Out z) (ne : y≠z) :
    ∃v,Rest c (After G c x) v ∧ G.red v z ∧ G.red v y := by
  apply Classical.byContradiction
  intro none
  obtain ⟨i,hi,yi⟩ : ∃i, Mask G c x i ∧ G.blue y (c.v (step m i)) := by
    apply Classical.byContradiction
    intro h
    exact hit (by rintro _ ⟨j,hj,rfl⟩ b; exact h ⟨j,hj,b⟩)
  have see : ∀j,j<m → Rest c (After G c x) (c.v j) → G.red y (c.v j) →
      Mask G c z j := by
    intro j h v r
    exact ⟨h,(G.cover _ _ hz.1 (c.bound _ h) (hz.2 _ h)).resolve_left
      (fun a => none ⟨_,v,G.rsymm _ _ a,G.rsymm _ _ r⟩)⟩
  have second : ∀j,Mask G c x j → Mask G c z (step m (step m j)) := by
    intro j hj
    have h := common_H hx no ⟨hy,i,hi,yi⟩ hj
    exact see _ (step_lt (step_lt hj.1)) h.1 h.2
  have first : ∀j,Mask G c x j → Mask G c z j := by
    intro j hj
    have rest : Rest c (After G c x) (c.v j) := by
      refine ⟨⟨_,hj.1,rfl⟩,?_⟩
      rintro ⟨l,hl,e⟩
      exact no_next c (fun ⟨v,_⟩ => no ⟨v⟩) hx hl (by rw [e];exact hj.2)
    apply see j hj.1 rest
    apply G.otherwise hy.1 (c.bound _ hj.1) (hy.2 _ hj.1)
    intro blue
    exact no_cross c no hy hz ne (i:=step m i) (j:=j) ⟨step_lt hi.1,yi⟩
      ⟨hj.1,blue⟩ (second i hi).2 (second j hj).2
  exact Nat.not_le.mpr space (fillRing (top _ hx) ⟨i,hi.1,hi⟩
    (fun j h => all_if_full p first (top _ hz) (second j h)))

def Spare (G : Game n) (V : Nat → Prop) (x y z : Nat) :=
  ∀u, ∃v, v≠u ∧ Share G V x y z v

theorem Spare.flip (s : Spare G V x y z) : Spare G V y x z := by
  intro u
  obtain ⟨v,ne,h,r⟩ := s u
  exact ⟨v,ne,h,r.imp And.symm Or.symm⟩

theorem Spare.swap (s : Spare G V x y z) : Spare G V x z y := by
  intro u
  obtain ⟨v,ne,h,r⟩ := s u
  refine ⟨v,ne,h,?_⟩
  rcases r with a|b|e
  · exact .inr (.inl a)
  · exact .inl b
  exact .inr (.inr e.symm)
end WildCycles.Split.Next
