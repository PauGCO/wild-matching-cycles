import High
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace WildCycles.Degree
open Split
variable {n m k i j x y z u v s t a b d r p q w L D h : Nat} {G : Game n}
variable {P Q X A V : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}

variable {l : Nat}
section
variable {f u v : Nat → Nat}
-- A version of Split.stretch_pack retaining the first base.

end

theorem far_bound (inside : ∀u,A u → InTour c u) (stock : Picks D A) (hl : D≤m) :
    Covered (m-D) (Rest c A) := by
  apply (pick_or_cover _ _).resolve_left;intro over
  have total : Picks (D+(m-D+1)) (InTour c) :=
    picks_join stock over (fun _ h v => v.2 h) inside (fun _ v => v.1)
  have cap : Covered m (InTour c) := ⟨c.v,fun _ h => h⟩
  obtain ⟨v,h,t⟩ := has_extra total cap (by omega)
  exact t h

end WildCycles.Degree
