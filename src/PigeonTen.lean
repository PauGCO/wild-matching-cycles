import Assembly
import Panel
set_option autoImplicit false
set_option maxHeartbeats 32000000
namespace WildCycles.Ring.G10
open Split
abbrev Board := Panel 10
variable (P : Board)
def WM (i j : Nat) := j < 13 ∧ i ≠ j ∧ P.r i j ∧ P.b i j
theorem inject (k : Nat) (hk : k≤6) (A : Nat → Prop)
    (lim : ∀i j, i<k → WM P (2*i+1) j → A j) : Picks k A := by
  classical
  have pick : ∀i,∃j,i<k → WM P (2*i+1) j := by
    intro i
    by_cases h : i<k
    · obtain ⟨j,hj⟩ := P.matched (2*i+1) (by omega)
      exact ⟨j,fun _ => hj⟩
    exact ⟨0,fun hi => False.elim (h hi)⟩
  let f := fun i => Classical.choose (pick i)
  have wf : ∀i,i<k → WM P (2*i+1) (f i) := fun i h => Classical.choose_spec (pick i) h
  refine ⟨f,fun i h => lim _ _ h (wf _ h),?_⟩
  intro i j hi hj e
  have z := wf _ hi
  rw [e] at z
  obtain ⟨bd,ni,r,b⟩ := z
  obtain ⟨_,nj,t,u⟩ := wf _ hj
  apply Classical.byContradiction
  intro bad
  exact P.one (f j) (2*i+1) (2*j+1) bd (by omega) (by omega) ni.symm nj.symm
    (by omega) (P.rs r) (P.bs b) (P.rs t) (P.bs u)
theorem limited (a b c d : Nat)
    (lim : ∀i j, i<5 → WM P (2*i+1) j → j=a ∨ j=b ∨ j=c ∨ j=d) : False := by
  have p := inject P 5 (by decide) _ lim
  obtain ⟨_,h,t⟩ := has_extra p ((one_cover a).add ((one_cover b).add ((one_cover c).add (one_cover d)))) (by decide)
  exact t h
end WildCycles.Ring.G10
