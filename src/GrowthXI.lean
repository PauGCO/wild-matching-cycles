import Bound
import FlanksXI
set_option autoImplicit false
set_option maxHeartbeats 6200000
namespace WildCycles.Track
open Split Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}

variable {F : Nat → Prop} {e : Nat → Nat}

/-- At a failed extension, the matching allows a stronger cap at half the order. -/
theorem half_bound (hs : 10≤s) (H : PairedRing (G:=G) c)
    (out : m+q≤n) (nb : ¬ Has n (m+1) G.blue) (nr : ¬ Has n s G.red) :
    ∀z,c.Out z → Covered (max (s-q-1) ((s-1)/2)) (Mask G c z) := by
  obtain ⟨D,sml,top,w⟩ := largest c (adaptive_mask (by omega) nr c out nb)
  have lim : D≤max (s-q-1) ((s-1)/2) := by
    apply Nat.le_of_not_gt;intro bad
    obtain ⟨x,hx,p⟩ := w.resolve_left (by omega)
    have half := half_ring c hx (fun ⟨z,_⟩ => nb ⟨z⟩) p
    unfold adaptive halfCap at sml
    have sol := long_ring (r:=s-D) (k:=s-D) H hx nb p top (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) half
    rw [show D+(2*(s-D)-(s-D))=s by omega] at sol
    exact nr sol
  intro z hz
  obtain ⟨f,mem⟩ := top _ hz
  exact ⟨f,by intro i h;obtain ⟨j,hj,e⟩ := mem _ h;exact ⟨j,by omega,e⟩⟩

end WildCycles.Track
