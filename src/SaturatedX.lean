import Assembly
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace WildCycles.Degree
open Split
variable {n m k i j x y z u v s t a b d r p q w : Nat} {G : Game n} {P Q X A V : Nat → Prop}
variable {D : Nat} {c : Tour n m G.blue}

theorem all_if_full (stock : Picks D P) (sub : ∀u,P u → V u)
    (bound : Covered D V) (hv : V v) : P v := by
  apply Classical.byContradiction
  intro no
  have pos : 1≤D := by
    obtain ⟨_,cover⟩ := bound
    obtain ⟨i,hi,_⟩ := cover _ hv
    omega
  obtain ⟨u,hu,off⟩ := has_extra stock (bound.erase hv) (by omega)
  exact off ⟨sub _ hu,fun e => no (e ▸ hu)⟩

end WildCycles.Degree
