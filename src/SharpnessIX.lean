import StrictIX
/- The extra point in strict_at_target requires the prohibition of red C_s.
   This example preserves the board size, parity and maximum matching. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace WildCycles.Sharpness
open Critical

/-- Two blue cliques sharing only vertex zero, with the fixed wild matching. -/
def exampleGame : Game 21 where
  red := fun u v => (0<u ∧ u<6 ∧ 6≤v) ∨ (0<v ∧ v<6 ∧ 6≤u) ∨ Wild u v
  blue := fun u v => u=0 ∨ v=0 ∨ (u<6 ↔ v<6)
  rsymm u v h := by unfold Wild at *;omega
  bsymm u v h := by omega
  cover u v _ _ _ := by unfold Wild;omega
  both u v _ _ _ := by unfold Wild;omega

def ring : Tour 21 15 exampleGame.blue where
  v := fun i => i+6
  long := by decide
  bound := by intro i hi;omega
  simple := by intro i j _ _ h;omega
  link := by intro i _;change _=0 ∨ _=0 ∨ (i+6<6 ↔ step 15 i+6<6);omega

theorem absent : ¬ Has 21 17 exampleGame.blue := by
  rintro ⟨U⟩
  have shift : ∃ C : Tour 21 17 exampleGame.blue, ∀i,1≤i → i<17 → C.v i≠0 := by
    by_cases zero : InTour U 0
    · obtain ⟨j,hj,e⟩ := zero
      refine ⟨U.shift hj,?_⟩
      intro i lo hi h
      have z := (U.shift hj).simple i 0 hi (by decide)
        (h.trans (show (U.shift hj).v 0=0 by
          change U.v (rotateAt 17 j 0)=0
          rwa [rotateAt,Nat.add_zero,if_pos hj]).symm)
      omega
    exact ⟨U,fun i _ h e => zero ⟨i,h,e⟩⟩
  obtain ⟨C,pos⟩ := shift
  have same : ∀j,j<16 → (C.v (j+1)<6 ↔ C.v 1<6) := by
    intro j
    induction j with
    | zero => intro _;exact Iff.rfl
    | succ j ih =>
      intro hi
      have h := C.link (j+1) (by omega)
      rw [show step 17 (j+1)=j+1+1 by exact if_pos (by omega)] at h
      change C.v (j+1)=0 ∨ C.v (j+1+1)=0 ∨ (C.v (j+1)<6 ↔ C.v (j+1+1)<6) at h
      exact ((h.resolve_left (pos _ (by omega) (by omega))).resolve_left
        (pos _ (by omega) (by omega))).symm.trans (ih (by omega))
  have distinct : ∀i j,i<16 → j<16 → C.v (i+1)=C.v (j+1) → i=j := by
    intro i j hi hj e
    have := C.simple _ _ (by omega) (by omega) e
    omega
  by_cases left : C.v 1<6
  · have cov : Covered 6 (fun u => u<6) := ⟨id,fun i h => ⟨i,h,rfl⟩⟩
    obtain ⟨j,hj,free⟩ := cov.escape (p:=16) (by decide) _ distinct
    exact free ((same _ hj).mpr left)
  have cov : Covered 15 (fun u => 6≤u ∧ u<21) :=
    ⟨fun i => i+6,by rintro i ⟨a,b⟩;exact ⟨i-6,by omega,by dsimp only;omega⟩⟩
  obtain ⟨j,hj,free⟩ := cov.escape (p:=16) (by decide) _ distinct
  exact free ⟨Nat.le_of_not_gt (fun h => left ((same _ hj).mp h)), C.bound _ (by omega)⟩

/-- The extra point in the new inequality is lost if red C_14 is allowed.
    The two red degrees are exactly 1 and 16. -/
theorem sharp_example :
    target 14 17=21 ∧ Wild 0 1 ∧ ring.Out 0 ∧ ring.Out 1 ∧
    ¬Has 21 17 exampleGame.blue ∧ Has 21 14 exampleGame.red ∧
    Covered 1 (Neighbours 21 exampleGame.red 0) ∧ Picks 1 (Neighbours 21 exampleGame.red 0) ∧
    Covered 16 (Neighbours 21 exampleGame.red 1) ∧ Picks 16 (Neighbours 21 exampleGame.red 1) := by
  have ha : ring.Out 0 := ⟨by decide,by intro i _;change 0≠i+6;omega⟩
  have hb : ring.Out 1 := ⟨by decide,by intro i _;change 1≠i+6;omega⟩
  refine ⟨by decide,⟨rfl,by decide⟩,ha,hb,absent,?_,?_,?_,?_,?_⟩
  · apply Classical.byContradiction;intro no
    apply no_universal ring ha (k:=5) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) no absent
    intro u _ _;exact .inl rfl
  · refine ⟨fun _ => 1,?_⟩
    intro u h
    simp only [Neighbours,exampleGame,Wild] at h
    exact ⟨0,by decide,by dsimp only;omega⟩
  · exact ⟨fun _ => 1,fun _ _ => by change Neighbours 21 exampleGame.red 0 1;unfold Neighbours exampleGame Wild;exact ⟨by decide,by decide,Or.inr (Or.inr ⟨by decide,by decide⟩)⟩,
      by intro i j hi hj _;omega⟩
  · refine ⟨fun i => if i=0 then 0 else i+5,?_⟩
    intro u h
    simp only [Neighbours,exampleGame,Wild] at h
    by_cases g : u=0
    · exact ⟨0,by decide,by simp [g]⟩
    exact ⟨u-5,by omega,by dsimp only;split <;> omega⟩
  refine ⟨fun i => if i=0 then 0 else i+5,?_,?_⟩
  · intro i hi
    simp only [Neighbours,exampleGame,Wild]
    split <;> omega
  intro i j hi hj e
  dsimp only at e
  split at e <;> split at e <;> omega

#check sharp_example
#print axioms Sharpness.sharp_example
end WildCycles.Sharpness
