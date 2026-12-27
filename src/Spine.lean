import Retreat
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace WildCycles.Split.DFS
variable {n l r L h k d p u i j m s B z : Nat} {G : Game n} {a x f : Nat → Nat}

/-- If the root's partner was popped, it still sees all later stack positions
in red. It can replace position 1 in the far-edge argument. -/
theorem first_edge (S : State G L r a x) (no : ¬Seed G m L) (length : 3≤m) (len : 2≤L) :
    ∃f,Row (fun t => t<n) L f ∧ G.red (f 0) (f 1) ∧
      ∀i j,i+m ≤ j+1 → j<L → G.red (f i) (f j) := by
  rcases S.root (by omega) with ⟨eq,_⟩|⟨_,eq⟩|⟨h,all⟩
  · omega
  · have e := has_mate (a 0)
    rw [eq] at e
    exact ⟨a,S.stack,(G.pair (S.stack.mem _ (by omega)) (S.stack.mem _ (by omega)) e).1,
      fun i j l hj => far S no length (by omega) l hj⟩
  let f := fun i => if i=1 then mate (a 0) else a i
  have sm : mate (a 0)<n := by obtain ⟨i,hi,e⟩ := h;rw [←e];exact S.saved.mem _ hi
  refine ⟨f,⟨?_,?_⟩,(G.pair (S.stack.mem 0 (by omega)) sm (has_mate _)).1,?_⟩
  · intro i hi;unfold f;split
    · exact sm
    exact S.stack.mem _ hi
  · intro i j hi hj e;unfold f at e;split at e <;> split at e
    · omega
    · exact False.elim (S.sep _ ⟨j,hj,e.symm⟩ h)
    · exact False.elim (S.sep _ ⟨i,hi,e⟩ h)
    exact S.stack.inj i j hi hj e
  intro i j l hj;unfold f;rw [if_neg (by omega : ¬j=1)]
  split
  · exact all j (by omega) hj
  exact far S no length (by omega) l hj

theorem reach_even (H : Row (fun t => t<n) L f) (hk : 2 ≤ k) (hm : k+1 ≤ m)
    (fit : m+k ≤ L) (no : ∀i j,i+m ≤ j+1 → j<L → G.red (f i) (f j)) :
    Has n (2*k) G.red := by
  let P := fun u => ∃i,i<k ∧ f i=u
  let Q := fun u => ∃i,i<k ∧ f (m+i)=u
  have F : Row P k (f) :=
    ⟨fun i hi => ⟨i,hi,rfl⟩,fun i j hi hj e => H.inj _ _ (by omega) (by omega) e⟩
  have T : Row Q k (fun i => f (m+i)) := by
    refine ⟨fun i hi => ⟨i,hi,rfl⟩,?_⟩
    intro i j hi hj e
    have := H.inj (m+i) (m+j) (by omega) (by omega) e;omega
  apply even_ring hk F T
  · rintro _ ⟨i,hi,rfl⟩ ⟨j,hj,e⟩
    have := H.inj _ _ (by omega) (by omega) e;omega
  · rintro _ ⟨i,hi,rfl⟩; exact H.mem _ (by omega)
  · rintro _ ⟨i,hi,rfl⟩; exact H.mem _ (by omega)
  · intro i hi
    exact ⟨no i (m+i) (by omega) (by omega),G.rsymm _ _
      (no (step k i) (m+i) (by unfold step;split <;> omega) (by omega))⟩

theorem reach_odd (H : Row (fun t => t<n) L f) (hk : 2 ≤ k) (hm : k+1 ≤ m)
    (fit : m+1+k ≤ L) (no : ∀i j,i+m ≤ j+1 → j<L → G.red (f i) (f j))
    (red : G.red (f 0) (f 1)) : Has n (2*k+1) G.red := by
  let P := fun u => ∃i,i<k+1 ∧ f i=u
  let Q := fun u => ∃i,i<k ∧ f (m+1+i)=u
  have F : Row P (k+1) (fun i => f (step (k+1) i)) := by
    refine ⟨fun i hi => ⟨_,step_lt hi,rfl⟩,?_⟩
    intro i j hi hj e
    exact step_inj hi hj (H.inj (step (k+1) i) (step (k+1) j)
      (by have := step_lt hi;omega) (by have := step_lt hj;omega) e)
  have T : Row Q k (fun i => f (m+1+i)) := by
    refine ⟨fun i hi => ⟨i,hi,rfl⟩,?_⟩
    intro i j hi hj e
    have := H.inj (m+1+i) (m+1+j) (by omega) (by omega) e;omega
  apply odd_ring hk F T
  · rintro _ ⟨i,hi,rfl⟩ ⟨j,hj,e⟩
    have := H.inj _ _ (by omega) (by omega) e;omega
  · rintro _ ⟨i,hi,rfl⟩; exact H.mem _ (by omega)
  · rintro _ ⟨i,hi,rfl⟩; exact H.mem _ (by omega)
  · intro i hi
    exact ⟨no _ _ (by unfold step;split <;> omega) (by omega),G.rsymm _ _
      (no (step (k+1) (i+1)) (m+1+i) (by unfold step;split <;> omega) (by omega))⟩
  · dsimp only
    rw [show step (k+1) k=0 from if_neg (by omega),show step (k+1) 0=1 from if_pos (by omega)]
    exact red

end WildCycles.Split.DFS
