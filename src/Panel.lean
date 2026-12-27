import Arcs
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace WildCycles.Ring
open Split
/-- A relabelled board for the local certificates. Only ring vertices and
    the outsider at index m+1 are required to have partners. -/
structure Panel (m : Nat) where
  r : Adj
  b : Adj
  rs : ∀{i j}, r i j → r j i
  bs : ∀{i j}, b i j → b j i
  casesAt : ∀i j,i<m+3 → j<m+3 → i≠j → r i j ∨ b i j
  matched : ∀i, (i<m ∨ i=m+1) → ∃j,j<m+3 ∧ i≠j ∧ r i j ∧ b i j
  one : ∀i j k,i<m+3 → j<m+3 → k<m+3 → i≠j → i≠k → j≠k →
    r i j → b i j → r i k → b i k → False
  nr : ¬ Has (m+3) 9 r
  nb : ¬ Has (m+3) (m+1) b

variable {m n i x y z u v k : Nat} {G : Game n}

theorem transfer {f : Nat → Nat} {E : Adj} (hf : Row (fun j => j<n) n f)
    (h : Has n k (fun i j => E (f i) (f j))) : Has n k E := by
  obtain ⟨c⟩ := h
  exact ⟨⟨fun i => f (c.v i),c.long,fun i hi => hf.mem _ (c.bound _ hi),fun i j hi hj e =>
    c.simple _ _ hi hj (hf.inj _ _ (c.bound _ hi) (c.bound _ hj) e),c.link⟩⟩

theorem relay (c : Tour n m G.blue) (H : PairedRing (G:=G) c)
    (sz : n=m+3) (hx : c.Out x) (hy : c.Out y) (hz : c.Out z) (xy : x≠y)
    (xz : x≠z) (yz : y≠z) (ym : mate y<n)
    (nr : ¬Has n 9 G.red) (nb : ¬Has n (m+1) G.blue) :
    ∃P : Panel m,(∀a,a<m → P.b a (step m a)) ∧
      (∀i,i<m → G.blue x (c.v i) → P.b m i) ∧
      (∀i,i<m → G.red x (c.v i) → P.r m i) ∧
      (∀i,i<m → G.red y (c.v i) → P.r (m+1) i) ∧
      (∀i,i<m → G.red z (c.v i) → P.r (m+2) i) := by
  subst n
  let f := fun j => if j<m then c.v j else if j=m then x else if j=m+1 then y else z
  have sm : ∀i,i<m → f i=c.v i := by intro i hi;exact if_pos hi
  have X : f m=x := by simp [f]
  have Y : f (m+1)=y := by simp [f];omega
  have Z : f (m+2)=z := by simp [f];omega
  have choices : ∀i,i<m+3 → i<m ∨ i=m ∨ i=m+1 ∨ i=m+2 := by intros;omega
  have hf : Row (fun t => t<m+3) (m+3) f := by
    constructor
    · intro i hi
      rcases choices i hi with h|rfl|rfl|rfl
      · rw [sm i h];exact c.bound _ h
      · rw [X];exact hx.1
      · rw [Y];exact hy.1
      rw [Z];exact hz.1
    intro i j hi hj e
    rcases choices i hi with l|rfl|rfl|rfl <;> rcases choices j hj with h|rfl|rfl|rfl <;>
      (try rw [sm _ l] at e) <;> (try rw [sm _ h] at e) <;>
      (try simp only [X,Y,Z,xy,xz,yz,Ne.symm xy,Ne.symm xz,Ne.symm yz] at e)
    all_goals first | contradiction | rfl | exact c.simple _ _ l h e | exact False.elim (hx.2 _ h e) |
      exact False.elim (hy.2 _ h e) | exact False.elim (hz.2 _ h e) |
      exact False.elim (hx.2 _ l e.symm) | exact False.elim (hy.2 _ l e.symm) |
      exact False.elim (hz.2 _ l e.symm)
  have onto : ∀w,w<m+3 → ∃j,j<m+3 ∧ f j=w := by
    intro w hw
    by_cases h : ∃j,j<m ∧ c.v j=w
    · obtain ⟨j,hj,e⟩ := h;exact ⟨j,by omega,(sm j hj).trans e⟩
    have out : c.Out w := ⟨hw,fun j hj e => h ⟨j,hj,e.symm⟩⟩
    rcases (c.outside_cover (k:=3) (by omega)).exhaust3 hx hy hz xy yz xz out with e|e|e
    · exact ⟨m,by omega,X.trans e.symm⟩
    · exact ⟨m+1,by omega,Y.trans e.symm⟩
    exact ⟨m+2,by omega,Z.trans e.symm⟩
  have ne : ∀i j,i<m+3 → j<m+3 → i≠j → f i≠f j :=
    fun i j hi hj neq e => neq (hf.inj i j hi hj e)
  have mates : ∀i,(i<m ∨ i=m+1) → ∃j,j<m+3 ∧ i≠j ∧ G.red (f i) (f j) ∧ G.blue (f i) (f j) := by
    intro i hi
    have ok : mate (f i)<m+3 := by
      rcases hi with h|rfl
      · rw [sm _ h];exact H i h
      rw [Y];exact ym
    obtain ⟨j,hj,e⟩ := onto _ ok
    have w : Wild (f i) (f j) := by rw [e];exact has_mate _
    exact ⟨j,hj,fun neq => w.2 (congrArg f neq),G.pair (hf.mem i (by omega)) (hf.mem j hj) w⟩
  have single : ∀i j k,i<m+3 → j<m+3 → k<m+3 → i≠j → i≠k → j≠k →
      G.red (f i) (f j) → G.blue (f i) (f j) → G.red (f i) (f k) → G.blue (f i) (f k) → False := by
    intro i j k hi hj hk ij ik jk r b r' b'
    exact ne _ _ hj hk jk (mate_unique
      ((G.both _ _ (hf.mem _ hi) (hf.mem _ hj) (ne _ _ hi hj ij)).mp ⟨r,b⟩)
      ((G.both _ _ (hf.mem _ hi) (hf.mem _ hk) (ne _ _ hi hk ik)).mp ⟨r',b'⟩))
  let P : Panel m := ⟨fun i j => G.red (f i) (f j),fun i j => G.blue (f i) (f j),
    fun {_ _} e => G.rsymm _ _ e,fun {_ _} e => G.bsymm _ _ e,
    fun i j hi hj neq => G.cover _ _ (hf.mem _ hi) (hf.mem _ hj) (ne _ _ hi hj neq),
    mates,single,fun h => nr (transfer hf h),fun h => nb (transfer hf h)⟩
  refine ⟨P,?_,?_,?_,?_,?_⟩
  · intro j hj
    change G.blue (f j) (f (step m j))
    rw [sm j hj,sm _ (step_lt hj)]
    exact c.link j hj
  · intro i hi h
    change G.blue (f m) (f i)
    rwa [X,sm i hi]
  · intro i hi h
    change G.red (f m) (f i)
    rwa [X,sm i hi]
  · intro i hi h
    change G.red (f (m+1)) (f i)
    rwa [Y,sm i hi]
  intro i hi h
  change G.red (f (m+2)) (f i)
  rwa [Z,sm i hi]

end WildCycles.Ring
