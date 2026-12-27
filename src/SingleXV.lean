import ClosePair
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace WildCycles.Finish
open Split Critical Degree
variable {n m k i j x y : Nat} {G : Game n} {C : Tour n m G.blue}
variable {P F : Nat → Prop}

theorem both_before (no : ¬ Has n (m+1) G.blue) (hx : C.Out x) (hy : C.Out y)
    (w : Wild x y) (hi : i<m)
    (l : G.blue x (C.v j)) (r : G.blue y (C.v j))
    (near : j=step m i ∨ j=step m (step m i)) :
    G.red x (C.v i) ∧ G.red y (C.v i) := by
  have stop : Stuck G C := fun ⟨V,_⟩ => no ⟨V⟩
  have edge := (G.pair hx.1 hy.1 w).2
  refine ⟨G.otherwise hx.1 (C.bound _ hi) (hx.2 _ hi) ?_,
          G.otherwise hy.1 (C.bound _ hi) (hy.2 _ hi) ?_⟩
  · intro b
    rcases near with rfl|rfl
    · exact no_next C stop hx ⟨hi,b⟩ l
    exact no (jump_pair hx hy w.2 edge hi b r)
  intro b
  rcases near with rfl|rfl
  · exact no_next C stop hy ⟨hi,b⟩ r
  exact no (jump_pair hy hx w.2.symm (G.bsymm _ _ edge) hi b l)

/-- A single unavailable position causes no loss if an internal join is permitted. -/
theorem one_missing (no : ¬ Has n (m+1) G.blue) (hx : C.Out x) (hy : C.Out y)
    (w : Wild x y) (many : Picks k P) (bd : ∀u,P u → u<m) (dense : m<3*k)
    (miss : ∀i j,P i → P j → i≠j → F i ∨ F j) :
    (∃i,P i ∧ F i ∧ (G.red x (C.v i) ∨ G.red y (C.v i))) ∨
    (∃i,P i ∧ G.red x (C.v i) ∧ G.red y (C.v i)) := by
  by_cases ok : ∃i,P i ∧ F i ∧ (G.red x (C.v i) ∨ G.red y (C.v i))
  · exact .inl ok
  right
  have blue : ∀i,P i → F i → G.blue x (C.v i) ∧ G.blue y (C.v i) := by
    intro i p q
    exact ⟨(G.cover _ _ hx.1 (C.bound _ (bd _ p)) (hx.2 _ (bd _ p))).resolve_left
      (fun r => ok ⟨i,p,q,.inl r⟩),(G.cover _ _ hy.1 (C.bound _ (bd _ p)) (hy.2 _ (bd _ p))).resolve_left
      (fun r => ok ⟨i,p,q,.inr r⟩)⟩
  obtain ⟨i,hi,h⟩ := close_positions many bd dense
  have pick : ∃j,P j ∧ i≠j ∧ (j=step m i ∨ j=step m (step m i)) := by
    rcases h with l|r
    · exact ⟨_,l,(step_ne C.long (bd _ hi)).symm,.inl rfl⟩
    exact ⟨_,r,(step_twice_ne C.long (bd _ hi)).symm,.inr rfl⟩
  obtain ⟨j,hj,ne,near⟩ := pick
  rcases miss _ _ hi hj ne with t|t
  · obtain ⟨l,r⟩ := blue _ hi t
    exact ⟨j,hj,both_next no hx hy w (bd _ hi) l r near⟩
  obtain ⟨l,r⟩ := blue _ hj t
  exact ⟨i,hi,both_before no hx hy w (bd _ hi) l r near⟩

#print axioms Finish.both_before
#print axioms Finish.one_missing
end WildCycles.Finish
