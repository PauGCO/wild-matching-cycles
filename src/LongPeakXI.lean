import LongCapXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem walk_peak
    (H : PairedRing (G:=G) c) (hx : c.Out x) (no : ¬ Has n (m+1) G.blue) (width : m=3*D+1)
    (many : Picks D (Mask G c x))
    (top : ∀u : Tour n m G.blue,PairedRing (G:=G) u → ∀v,u.Out v → Covered D (Mask G u v))
    (large : 3≤D) (size : n=m+k) (small : 2≤k) (bound : k≤D+1) :
    Has n (2*k+D) G.red := by
  by_cases pair : ∃y,c.Out y ∧ Picks D (Mask G c y) ∧ mate y<n
  · obtain ⟨y,hy,p,b⟩ := pair
    apply capped_peak H hy no width p (top c H) large size small bound
    intro C a sw _ _
    apply top C _ a sw.1
    intro i hi
    rcases sw.2.2.2 _ ⟨i,hi,rfl⟩ with ⟨j,h,e⟩|e
    · rw [←e];exact H _ h
    rwa [e]
  apply one_peak hx no width many (top c H) large size small bound
  intro u hu ne
  apply (pick_or_cover (D-1) _).resolve_left
  rw [show D-1+1=D by omega]
  intro p
  have bx : n≤mate x := Nat.le_of_not_gt (fun b => pair ⟨x,hx,many,b⟩)
  have bu : n≤mate u := Nat.le_of_not_gt (fun b => pair ⟨u,hu,p,b⟩)
  have := hx.1
  have := hu.1
  unfold mate at bx bu;split at bx <;> split at bu <;> omega

theorem tied11 (later : RingTest 11 11 4) : RingTest 11 11 3 := by
  intro J c H no ⟨x,hx,p⟩ _
  apply Classical.byContradiction;intro nr
  have stop : ¬Has (target 11 11) (11-1+1) J.blue := no
  have cap : ∀U : Tour (target 11 11) (11-1) J.blue,
      PairedRing (G:=J) U → ∀u,U.Out u → Covered 3 (Mask J U u) := by
    intro C h u hu
    apply (pick_or_cover 3 _).resolve_left;intro four
    have cov : ∀v,C.Out v → Covered (11-1) (Mask J C v) :=
      fun _ _ => ⟨id,fun i t => ⟨i,t.1,rfl⟩⟩
    obtain ⟨j,_,ub,w⟩ := largest C cov
    have ge := count_le four (ub _ hu)
    obtain ⟨a,ha,att⟩ := w.resolve_left (by omega)
    have half := half_ring C ha (fun ⟨c,_⟩ => stop ⟨c⟩) att
    have test : RingTest 11 11 j := by
      rcases (by omega : j=4 ∨ j=5) with rfl|rfl
      · exact later
      exact edge_test (by decide) (by decide) (by decide)
    exact nr (test J C h no ⟨a,ha,att⟩ ub)
  exact nr (walk_peak (k:=4) H hx stop (by decide) p cap (by decide) (by decide) (by decide) (by decide))

#print axioms Track.walk_peak
#print axioms Track.tied11
end WildCycles.Track
