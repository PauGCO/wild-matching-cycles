import TagsTwelveXI
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace WildCycles.Table
open Split Critical Degree Folds Track Ring
structure OddDesk (n m s D : Nat) where
  r : Adj
  b : Adj
  rs : ∀{i j}, r i j → r j i
  bs : ∀{i j}, b i j → b j i
  casesAt : ∀i j,i<n → j<n → i≠j → r i j ∨ b i j
  matched : ∀i, (i<m ∨ (m<i ∧ i+1<n)) → ∃j,j<n ∧ i≠j ∧ r i j ∧ b i j
  one : ∀i j k,i<n → j<n → k<n → i≠j → i≠k → j≠k →
    r i j → b i j → r i k → b i k → False
  cap : ∀j,m≤j → j<n → Covered D (fun i => i<m ∧ b j i)
  nr : ¬ Has n s r
  nb : ¬ Has n (m+1) b

variable {m n i x y z u v k s D : Nat} {G : Game n}

theorem assign_odd (extra : n=m+4) (c : Tour n m G.blue) (H : PairedRing (G:=G) c) (hx : c.Out x)
    (nr : ¬Has n s G.red) (nb : ¬Has n (m+1) G.blue)
    (cap : ∀y,c.Out y → Covered D (Mask G c y)) :
    ∃P : OddDesk n m s D,(∀i,i<m → P.b i (step m i)) ∧ ∀i,i<m → G.blue x (c.v i) → P.b m i := by
  obtain ⟨g,row,mono⟩ := ordered_row id (drop_set (p:=n-m-1)
    (c.outsiders (k:=n-m) (by omega) (by omega)) (one_cover x) (by omega))
  have good := row.mem
  have inj := row.inj
  let f := fun j => if j<m then c.v j else if j=m then x else g (j-m-1)
  have sm : ∀i,i<m → f i=c.v i := fun i h => if_pos h
  have mid : f m=x := by simp [f]
  have gt : ∀i,m<i → f i=g (i-m-1) := by
    intro i hi;unfold f;rw [if_neg (by omega),if_neg (by omega)]
  have out : ∀i,m≤i → i<n → c.Out (f i) := by
    intro i hi lt
    by_cases h : i=m
    · rwa [h,mid]
    rw [gt i (by omega)];exact (good _ (by omega)).1
  have hf : Row (fun i => i<n) n f := by
    constructor
    · intro i hi
      by_cases h : i<m
      · rw [sm i h];exact c.bound i h
      exact (out i (by omega) hi).1
    intro i j hi hj e
    by_cases h : i<m
    · rw [sm _ h] at e
      by_cases l : j<m
      · rw [sm _ l] at e;exact c.simple _ _ h l e
      exact False.elim ((out _ (by omega) hj).2 _ h e.symm)
    by_cases l : j<m
    · rw [sm _ l] at e
      exact False.elim ((out _ (by omega) hi).2 _ l e)
    by_cases u : i=m
    · by_cases v : j=m
      · omega
      rw [u,mid,gt j (by omega)] at e
      exact False.elim ((good (j-m-1) (by omega)).2 e.symm)
    by_cases v : j=m
    · rw [v,mid,gt i (by omega)] at e
      exact False.elim ((good (i-m-1) (by omega)).2 e)
    rw [gt i (by omega),gt j (by omega)] at e
    have := inj (i-m-1) (j-m-1) (by omega) (by omega) e
    omega
  have ne : ∀i j,i<n → j<n → i≠j → f i≠f j := fun _ _ h t s e => s (hf.inj _ _ h t e)
  have mates : ∀i,(i<m ∨ (m<i ∧ i+1<n)) → ∃j,j<n ∧ i≠j ∧ G.red (f i) (f j) ∧ G.blue (f i) (f j) := by
    intro i hi
    have ok : mate (f i)<n := by
      rcases hi with h|⟨h,close⟩
      · rw [sm _ h];exact H _ h
      have bound := hf.mem (i+1) close
      have le : g (i-m-1)≤g (i+1-m-1) := mono _ _ (by omega) (by omega)
      have ne : f i≠f (i+1) := fun e => (by omega : i≠i+1) (hf.inj _ _ (by omega) close e)
      rw [gt i h,gt (i+1) (by omega)] at ne
      rw [gt (i+1) (by omega)] at bound
      rw [gt _ h];unfold mate;split <;> omega
    obtain ⟨j,hj,e⟩ := (Count.row f hf).closed (range n) (by rintro _ ⟨u,h,rfl⟩;exact hf.mem u h) _ ok
    have w : Wild (f i) (f j) := by rw [e];exact has_mate _
    exact ⟨j,hj,fun neq => w.2 (congrArg f neq),G.pair (hf.mem i (by omega)) (hf.mem _ hj) w⟩
  have single : ∀i j k,i<n → j<n → k<n → i≠j → i≠k → j≠k →
      G.red (f i) (f j) → G.blue (f i) (f j) → G.red (f i) (f k) → G.blue (f i) (f k) → False := by
    intro i j k hi hj hk ij ik jk r b r' b'
    exact ne _ _ hj hk jk (mate_unique
      ((G.both _ _ (hf.mem _ hi) (hf.mem _ hj) (ne _ _ hi hj ij)).mp ⟨r,b⟩)
      ((G.both _ _ (hf.mem _ hi) (hf.mem _ hk) (ne _ _ hi hk ik)).mp ⟨r',b'⟩))
  have top : ∀j,m≤j → j<n → Covered D (fun i => i<m ∧ G.blue (f j) (f i)) := by
    intro j h l;apply restrict_cov (cap _ (out j h l))
    exact fun i hi => ⟨hi.1,by rw [←sm _ hi.1];exact hi.2⟩
  let P : OddDesk n m s D := ⟨fun i j => G.red (f i) (f j),fun i j => G.blue (f i) (f j),
    fun {_ _} e => G.rsymm _ _ e,fun {_ _} e => G.bsymm _ _ e,
    fun i j hi hj neq => G.cover _ _ (hf.mem _ hi) (hf.mem _ hj) (ne _ _ hi hj neq),
    mates,single,top,fun h => nr (transfer hf h),fun h => nb (transfer hf h)⟩
  refine ⟨P,?_,?_⟩
  · intro j hj
    change G.blue (f j) (f (step m j))
    rw [sm j hj,sm _ (step_lt hj)]
    exact c.link j hj
  intro j hj edge
  change G.blue (f m) (f j)
  rwa [mid,sm j hj]

theorem forbid6odd {n m s : Nat} (P : OddDesk n m s 5) (x a0 a1 a2 a3 a4 a5 : Nat)
    (lo : m≤x) (hi : x<n) (l0 : a0<a1) (l1 : a1<a2) (l2 : a2<a3) (l3 : a3<a4) (l4 : a4<a5) (lt : a5<m)
    (b0 : P.b x a0) (b1 : P.b x a1) (b2 : P.b x a2) (b3 : P.b x a3) (b4 : P.b x a4) (b5 : P.b x a5) : False := by
  have c0 := P.cap x lo hi
  have c1 := c0.erase (x:=a0) ⟨by omega,b0⟩
  have c2 := c1.erase (x:=a1) ⟨⟨by omega,b1⟩,by omega⟩
  have c3 := c2.erase (x:=a2) ⟨⟨⟨by omega,b2⟩,by omega⟩,by omega⟩
  have c4 := c3.erase (x:=a3) ⟨⟨⟨⟨by omega,b3⟩,by omega⟩,by omega⟩,by omega⟩
  have c5 := c4.erase (x:=a4) ⟨⟨⟨⟨⟨by omega,b4⟩,by omega⟩,by omega⟩,by omega⟩,by omega⟩
  obtain ⟨f,h⟩ := c5
  obtain ⟨j,hj,_⟩ := h a5 ⟨⟨⟨⟨⟨⟨by omega,b5⟩,by omega⟩,by omega⟩,by omega⟩,by omega⟩,by omega⟩
  omega


def Quint13 (i j k l : Nat) : Prop :=
  ∀P : OddDesk 17 13 12 5, (∀a,a<13 → P.b a (step 13 a)) →
    P.b 13 0 → P.b 13 i → P.b 13 j → P.b 13 k → P.b 13 l → False

#print axioms Table.assign_odd
end WildCycles.Table
