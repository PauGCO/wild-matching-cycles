import EdgeXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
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

theorem uncapped {U : Nat}
    (H : PairedRing (G:=G) c) (hx : c.Out x) (no : ¬ Has n (m+1) G.blue)
    (many : Picks D (Mask G c x)) (top : ∀u,c.Out u → Covered D (Mask G c u))
    (hk : 4≤k) (hd : d≤k) (slope : k≤d+2)
    (four : 4≤U) (five : U≤5) (alt : 5≤k ∨ U=4)
    (size : n=m+k) (order : m=k+2*d+U) (lo : d<D) (wide : m<2*D+d+3)
    (nr : ¬Has n (2*k+d) G.red) : False := by
  have all : ∀ (C : Tour n m G.blue),PairedRing (G:=G) C →
      ∀E y,C.Out y → Picks E (Mask G C y) → (∀u,C.Out u → Covered E (Mask G C u)) →
      D≤E → (E=d+1 → Cap G m E) → False := by
    intro C HC E y hy p bound lower extra
    have half := half_ring C hy (fun ⟨z,_⟩ => no ⟨z⟩) p
    have upper := half_bound (q:=k) (by omega : 10≤2*k+d) HC (by omega) no nr
    have lim := count_le p (upper _ hy)
    have sol := plus_four (k:=k) (r:=E-d) (U:=U) HC hy no p bound (by omega) hk
      (by omega) four five alt size half (by omega) (by omega) (by omega)
      (fun e => ⟨by omega,by omega,extra (by omega)⟩)
    exact nr (by rwa [show E+(2*k-(E-d))=2*k+d by omega] at sol)
  apply all c H D x hx many top (Nat.le_refl _)
  intro eq C z hz
  have paired : PairedRing (G:=G) C := by
    intro i hi
    have := C.bound i hi
    unfold mate;split <;> omega
  apply (pick_or_cover D _).resolve_left;intro zhigh
  have cov : ∀u,C.Out u → Covered m (Mask G C u) :=
    fun _ _ => ⟨id,fun i h => ⟨i,h.1,rfl⟩⟩
  obtain ⟨E,_,bound,b⟩ := largest C cov
  have pos := count_le zhigh (bound _ hz)
  obtain ⟨y,hy,p⟩ := b.resolve_left (by omega)
  exact all C paired E y hy p bound (by omega) (by intro h;omega)

def threshold (s : Nat) := 2*s+5-3*thirds s

theorem four_ring (hs : 13≤s) (ht : threshold s≤t) : RingTest s t D := by
  by_cases old : startAt s ≤ t
  · exact band_ring hs old
  intro J c H no att top
  obtain ⟨x,hx,p⟩ := att
  have st : s<t := by unfold threshold thirds at ht;omega
  have nb : ¬ Has (target s t) (t-1+1) J.blue := by rw [show t-1+1=t by omega];exact no
  have stop : Stuck J c := fun ⟨z,_⟩ => nb ⟨z⟩
  let k := thirds s
  let d := s-2*k
  let U := t-1-(k+2*d)
  have size : target s t=t-1+k := by unfold target k;split <;> omega
  have facts : 5≤k ∧ 3≤d ∧ d≤k ∧ k≤d+2 ∧ 2*k+d=s ∧ 4≤U ∧ U≤5 ∧ t-1=k+2*d+U := by
    unfold U d k;unfold threshold thirds at ht;unfold startAt thirds at old;unfold thirds;omega
  apply Eq.mp (congrArg (fun z => Has (target s t) z J.red) facts.2.2.2.2.1)
  by_cases lo : D≤d
  · by_cases tiny : D≤1
    · exact sparse_subset (q:=k) c H size (by omega) (by omega) (by omega) top (by omega) (by omega)
    by_cases low : 2*D≤d+1
    · exact low_cycle H hx nb p top size (by omega) low (by omega) (by omega) (by omega) (by omega)
    exact middle_cycle_free hx nb p top (by omega) (by omega) (by omega)
      (by omega) (by omega) lo (by omega) (by omega)
  by_cases mid : 2*D+d+3≤t-1
  · exact middle_cycle c H stop hx (by omega) (by omega) (by omega) (by omega) p top mid (by omega)
  exact Classical.byContradiction (uncapped (U:=U) H hx nb p top (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) size (by omega) (by omega) (by omega))

#print axioms Track.plus_four
#print axioms Track.uncapped
#print axioms Track.four_ring
end WildCycles.Track
