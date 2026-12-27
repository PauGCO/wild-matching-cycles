import SlopeHighXII
import SlopeLowXII
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem plus_high {U : Nat}
    (H : PairedRing (G:=G) c) (hx : c.Out x) (no : ¬ Has n (m+1) G.blue)
    (many : Picks D (Mask G c x)) (top : ∀u,c.Out u → Covered D (Mask G c u))
    (size : n=m+k) (hk : 6≤k) (hd : 2≤d) (range : d+3≤k ∧ k≤d+5)
    (scale : m=k+2*d+U) (enough : 3≤U ∧ k≤d+U+1)
    (big : k≤D) : Has n (2*k+d) G.red := by
  apply Classical.byContradiction;intro nr
  have half := half_ring c hx (fun ⟨z,_⟩ => no ⟨z⟩) many
  have upper := half_bound (q:=k) (by omega : 10≤2*k+d) H (by omega) no nr
  have lim := count_le many (upper _ hx)
  apply nr
  rw [show 2*k+d=D+(2*k-(D-d)) by omega]
  by_cases near : U≤D-d ∧ U≤5
  · by_cases odd : U=3
    · exact third_ring_rise H hx no many top big (by omega) (by omega) size half
        (by omega) (by omega) (by omega)
    exact hard_ring_rise (U:=U) H hx no many top big (by omega) (by omega) (by omega)
      (by omega) size half (by omega) (by omega) (by omega)
  apply broad (k:=k) (r:=D-d) H hx no many top (by omega) big (by omega) (.inl (by omega))
    (by omega) _ half
  intro _
  by_cases gap : U≤D-d
  · exact .inr ⟨U,by omega⟩
  exact .inl (by omega)

theorem plus_local {U : Nat}
    (H : PairedRing (G:=G) c) (hx : c.Out x) (no : ¬ Has n (m+1) G.blue)
    (many : Picks D (Mask G c x)) (top : ∀u,c.Out u → Covered D (Mask G c u))
    (size : n=m+k) (hk : 6≤k) (hd : 2≤d) (range : d+3≤k ∧ k≤d+5)
    (scale : m=k+2*d+U) (enough : 3≤U ∧ k≤d+U+1) :
    Has n (2*k+d) G.red := by
  have order : 2*k+d≤m+1 := by omega
  by_cases high : k≤D
  · exact plus_high H hx no many top size hk hd range scale enough high
  by_cases small : D≤1
  · exact sparse_subset (q:=k) c H size (by omega) (by omega) (by omega) top (by omega) (by omega)
  by_cases low : 2*D≤d+1
  · exact low_cycle H hx no many top size (by omega) low (by omega) (by omega) (by omega) order
  by_cases lo : D≤d
  · exact tight_free hx no many top (by omega) (by omega) (by omega) (by omega) hd lo
      (by omega) (by omega)
  by_cases wide : 2*D+d+2≤m
  · exact tight_middle c H (fun ⟨u,_⟩ => no ⟨u⟩) hx (by omega) (by omega) (by omega)
      (by omega) many top wide (by omega)
  apply Classical.byContradiction;intro nr
  have cap : ∀C : Tour n m G.blue,PairedRing (G:=G) C →
      ∀v,C.Out v → Covered D (Mask G C v) := by
    intro C h u hu
    apply (pick_or_cover D _).resolve_left;intro over
    have cov : ∀v,C.Out v → Covered m (Mask G C v) :=
      fun _ _ => ⟨id,fun i z => ⟨i,z.1,rfl⟩⟩
    obtain ⟨j,_,ub,w⟩ := largest C cov
    have ge := count_le over (ub _ hu)
    obtain ⟨a,ha,att⟩ := w.resolve_left (by omega)
    exact nr (plus_high h ha no att ub size hk hd range scale enough (by omega))
  exact nr (trim_peak H hx no size many cap hd (by omega) (by omega) (by omega)
    (by omega) (by omega))

#check plus_local
#print axioms Track.plus_high
#print axioms Track.plus_local
end WildCycles.Track
