import WMCore

/- Joining simple red paths and alternating two disjoint vertex classes.
   All indices are naturals, and are only used inside their specified ranges. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace WildCycles
namespace Split
variable {n m k s t L p q a b x y z w i j : Nat} {G : Game n} {P Q W : Nat → Prop}

def Sep (P Q : Nat → Prop) : Prop := ∀ u, P u → Q u → False
theorem Sep.flip (h : Sep P Q) : Sep Q P := fun u a b => h u b a
theorem Sep.ne (h : Sep P Q) (hx : P x) (hy : Q y) : x ≠ y :=
  fun eq => h y (eq ▸ hx) hy

/-- A list of l distinct vertices in P. -/
structure Row (P : Nat → Prop) (l : Nat) (f : Nat → Nat) : Prop where
  mem : ∀ i, i < l → P (f i)
  inj : ∀ i j, i < l → j < l → f i = f j → i = j

theorem Row.first {f : Nat → Nat} (h : Row P L f) (le : k ≤ L) : Row P k f :=
  ⟨fun i hi => h.mem i (by omega),fun i j hi hj => h.inj i j (by omega) (by omega)⟩

theorem Row.mapPred {f : Nat → Nat} (h : Row P L f)
    (pq : ∀ u, P u → Q u) : Row Q L f :=
  ⟨fun i hi => pq _ (h.mem i hi),h.inj⟩

def Arc (G : Game n) (P : Nat → Prop) (l a b : Nat) : Prop :=
  0 < l ∧ ∃ f : Nat → Nat, Row P l f ∧ (∀ i, i < l → f i < n) ∧
    f 0 = a ∧ f (l-1) = b ∧ ∀ i, i+1 < l → G.red (f i) (f (i+1))

theorem Arc.one (ha : a < n) (pa : P a) : Arc G P 1 a a :=
  ⟨by decide,fun _ => a,⟨fun _ _ => pa,by intro i j hi hj _; omega⟩,
    fun _ _ => ha,rfl,rfl,by intro i hi; omega⟩

theorem Arc.two (ha : a < n) (hb : b < n) (ne : a ≠ b) (pa : P a) (pb : P b)
    (e : G.red a b) : Arc G P 2 a b := by
  refine ⟨by decide,fun i => if i=0 then a else b,⟨?_,?_⟩,?_,rfl,rfl,?_⟩
  · intro i _; split <;> assumption
  · intro i j hi hj eq
    split at eq <;> split at eq <;> first | omega | exact False.elim (ne eq) | exact False.elim (ne eq.symm)
  · intro i _; dsimp only; split <;> assumption
  · intro i hi; rw [show i=0 by omega]; exact e

theorem Arc.join (f : Arc G P k a x) (g : Arc G Q m y b) (sep : Sep P Q)
    (link : G.red x y) : Arc G (fun u => P u ∨ Q u) (k+m) a b := by
  obtain ⟨hk,f,rf,bf,fa,fx,ef⟩ := f
  obtain ⟨hm,g,rg,bg,gy,gb,eg⟩ := g
  let v := fun i => if i < k then f i else g (i-k)
  refine ⟨by omega,v,⟨?_,?_⟩,?_,?_,?_,?_⟩
  · intro i hi; unfold v
    split
    · exact Or.inl (rf.mem _ (by omega))
    · exact Or.inr (rg.mem _ (by omega))
  · intro i j hi hj eq
    unfold v at eq
    split at eq <;> split at eq
    · exact rf.inj i j (by omega) (by omega) eq
    · exact False.elim (sep.ne (rf.mem _ (by omega)) (rg.mem _ (by omega)) eq)
    · exact False.elim (sep.ne (rf.mem _ (by omega)) (rg.mem _ (by omega)) eq.symm)
    · have h := rg.inj (i-k) (j-k) (by omega) (by omega) eq; omega
  · intro i hi; unfold v
    split
    · exact bf _ (by omega)
    · exact bg _ (by omega)
  · unfold v; rw [if_pos hk,fa]
  · unfold v; rw [if_neg (by omega),show k+m-1-k=m-1 by omega,gb]
  · intro i hi; unfold v
    by_cases h : i+1 < k
    · rw [if_pos (show i < k by omega),if_pos h]; exact ef i h
    rw [if_neg h]
    split
    · rw [show i=k-1 by omega,fx,show k-1+1-k=0 by omega,gy]; exact link
    · rw [show i+1-k=i-k+1 by omega]; exact eg _ (by omega)

theorem Arc.close (f : Arc G P s a b) (hs : 3 ≤ s) (link : G.red b a) :
    Has n s G.red := by
  obtain ⟨_,v,r,bv,fst,last,adj⟩ := f
  refine ⟨⟨v,hs,bv,r.inj,?_⟩⟩
  intro i hi
  unfold step
  split
  · exact adj i (by omega)
  · rw [show i=s-1 by omega,last,fst]; exact link

def alt (p : Nat) (f g : Nat → Nat) (i : Nat) :=
  if i < 2*p then (if i%2=0 then f (i/2) else g (i/2)) else f (i-p)

/-- Use p gaps of a sequence of L vertices. Afterwards take its unused
tail directly. No adjacency between f vertices is assumed in the prefix. -/
theorem weave (f g : Nat → Nat) (len : p < L) (rf : Row P L f) (rg : Row Q p g)
    (bd : ∀ u, P u → u < n) (bd' : ∀ u, Q u → u < n) (sep : Sep P Q)
    (gaps : ∀ i, i < p → G.red (f i) (g i) ∧ G.red (g i) (f (i+1)))
    (tail : ∀ i, p ≤ i → i+1 < L → G.red (f i) (f (i+1))) :
    Arc G (fun u => P u ∨ Q u) (L+p) (f 0) (f (L-1)) := by
  have typ : ∀ i, i < L+p → P (alt p f g i) ∨ Q (alt p f g i) := by
    intro i hi
    unfold alt; split
    · split
      · exact Or.inl (rf.mem _ (by omega))
      · exact Or.inr (rg.mem _ (by omega))
    · exact Or.inl (rf.mem _ (by omega))
  refine ⟨by omega,alt p f g,⟨typ,?_⟩,?_,?_,?_,?_⟩
  · intro i j hi hj eq
    unfold alt at eq
    split at eq <;> (try split at eq) <;> (try split at eq) <;> (try split at eq)
    all_goals first
      | (have e := rf.inj _ _ (by omega) (by omega) eq; omega)
      | (have e := rg.inj _ _ (by omega) (by omega) eq; omega)
      | exact False.elim (sep.ne (rf.mem _ (by omega)) (rg.mem _ (by omega)) eq)
      | exact False.elim (sep.ne (rf.mem _ (by omega)) (rg.mem _ (by omega)) eq.symm)
  · intro i hi
    exact (typ i hi).elim (bd _) (bd' _)
  · unfold alt; split <;> simp
  · unfold alt; rw [if_neg (by omega),show L+p-1-p=L-1 by omega]
  · intro i hi
    unfold alt
    by_cases sm : i < 2*p
    · rw [if_pos sm]
      obtain ⟨hl,hr⟩ := gaps (i/2) (by omega)
      by_cases even : i%2=0
      · rw [if_pos even,if_pos (by omega),if_neg (by omega),show (i+1)/2=i/2 by omega]; exact hl
      rw [if_neg even]
      split
      · rw [if_pos (by omega),show (i+1)/2=i/2+1 by omega]; exact hr
      · rw [show i+1-p=i/2+1 by omega]; exact hr
    rw [if_neg sm,if_neg (by omega),show i+1-p=i-p+1 by omega]
    exact tail _ (by omega) (by omega)

end Split
end WildCycles
