import EdgeXI
import HardXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem plus_four {U : Nat}
    (H : PairedRing (G:=G) c) (hx : c.Out x) (no : ¬ Has n (m+1) G.blue)
    (many : Picks D (Mask G c x)) (top : ∀u,c.Out u → Covered D (Mask G c u))
    (lim : k≤D) (hk : 4≤k) (scale : k+U=m-2*D+2*r) (four : 4≤U) (five : U≤5) (alt : 5≤k ∨ U=4)
    (size : n=m+k) (half : 2*D≤m) (slope : k+r≤D+2) (lo : 1≤r) (gk : r<k)
    (one : r=1 → D=k+1 ∧ U=4 ∧ Cap G m D) :
    Has n (D+(2*k-r)) G.red := by
  by_cases edge : r=1 ∨ (r=2 ∧ U=4)
  · have shape : (r=1 ∧ D=k+1 ∧ Cap G m D) ∨ r=2 := by
      rcases edge with eq|h
      · exact .inl ⟨eq,(one eq).1,(one eq).2.2⟩
      exact .inr h.1
    have eq : U=4 := edge.elim (fun h => (one h).2.1) And.right
    exact border_ring H hx no many top lim (by omega) shape (by omega) hk size half
  by_cases high : U≤r
  · exact hard_ring H hx no many top lim (by omega) scale four five size half slope high gk
  have : 5≤D := by omega
  exact longer H hx no many top (by omega) lim (by omega) (by omega) (by omega)
    (fun _ => by omega) half

end WildCycles.Track
