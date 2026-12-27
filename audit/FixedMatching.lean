import FiniteXVII
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace FixedMatching
open WildCycles.FiniteBoard
variable {n : Nat}

/-- A prescribed undirected maximum matching, chosen before the coloring. -/
structure Maximum (M : Edges n) : Prop where
  irr : ∀ i j, M i j → i ≠ j
  sym : ∀ i j, M i j → M j i
  unique : ∀ i j k, M i j → M i k → j = k
  covers : ∀ i j, i ≠ j → (∃ z, M i z) ∨ ∃ z, M j z

def pair (i j : Fin n) := i.val / 2 = j.val / 2 ∧ i ≠ j

structure Perm (n : Nat) where
  f : Fin n → Fin n
  g : Fin n → Fin n
  left : ∀ i, g (f i) = i
  right : ∀ i, f (g i) = i

theorem Perm.inj (p : Perm n) {i j : Fin n} (e : p.f i = p.f j) : i = j :=
  (p.left i).symm.trans ((congrArg p.g e).trans (p.left j))

def tr (i j t : Fin n) : Fin n := if t=i then j else if t=j then i else t

theorem invol (i j t : Fin n) : tr i j (tr i j t) = t := by
  by_cases a : t = i
  · subst t
    by_cases h : j=i <;> simp [tr,h]
  by_cases b : t = j
  · subst t
    simp [tr,a]
  simp [tr,a,b]

def exchange (p : Perm n) (i j : Fin n) : Perm n where
  f t := p.f (tr i j t)
  g t := tr i j (p.g t)
  left t := by rw [p.left,invol]
  right t := by rw [invol,p.right]

def Aligned (M : Edges n) (k : Nat) (p : Perm n) :=
  ∀ i j : Fin n, i.val/2 < k → pair i j → M (p.f i) (p.f j)

variable {M : Edges n} {k : Nat} {p : Perm n}

private theorem other (i : Fin n) (h : i.val/2 < n/2) : ∃ j, pair i j := by
  by_cases e : i.val%2=0
  · exact ⟨⟨i.val+1,by omega⟩,by
      constructor
      · change i.val/2 = (i.val+1)/2
        omega
      intro eq
      have u := congrArg Fin.val eq
      change i.val = i.val+1 at u
      omega⟩
  exact ⟨⟨i.val-1,by omega⟩,by
      constructor
      · change i.val/2 = (i.val-1)/2
        omega
      intro eq
      have u := congrArg Fin.val eq
      change i.val = i.val-1 at u
      omega⟩

private theorem extend (H : Maximum M) (hp : Aligned M k p) (_hk : k<n/2)
    (a b : Fin n) (ha : a.val/2=k) (hab : pair a b) (h : ∃ z, M (p.f a) z) :
    ∃ q, Aligned M (k+1) q := by
  obtain ⟨z,hz⟩ := h
  let c := p.g z
  have hc : M (p.f a) (p.f c) := by simpa [c,p.right] using hz
  have bc : b.val/2=k := hab.1.symm.trans ha
  have ca : c ≠ a := fun e => H.irr _ _ hc (congrArg p.f e.symm)
  have late : k ≤ c.val/2 := by
    apply Classical.byContradiction
    intro lt
    obtain ⟨j,hj⟩ := other c (by omega)
    have eq := p.inj (H.unique _ _ _ (H.sym _ _ hc) (hp c j (by omega) hj))
    have := hj.1
    omega
  let q := exchange p b c
  have fix : ∀ i : Fin n, i.val/2<k → q.f i = p.f i := by
    intro i hi
    change p.f (tr b c i) = p.f i
    rw [tr,if_neg (by omega : i≠b),if_neg (by omega : i≠c)]
  refine ⟨q,?_⟩
  intro i j hi hij
  by_cases old : i.val/2<k
  · rw [fix i old,fix j (by have := hij.1;omega)]
    exact hp i j old hij
  have ab : M (q.f a) (q.f b) := by
    change M (p.f (tr b c a)) (p.f (tr b c b))
    simpa [tr,hab.2,Ne.symm ca] using hc
  have alt : (i=a ∧ j=b) ∨ (i=b ∧ j=a) := by
    have := hij.1
    have := hij.2
    have := hab.2
    omega
  rcases alt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ab
  exact H.sym _ _ ab

theorem normal (H : Maximum M) : ∃ q : Perm n, ∀ i j, M (q.f i) (q.f j) ↔ pair i j := by
  have build : ∀ k, k ≤ n/2 → ∃ p, Aligned M k p := by
    intro k hk
    induction k with
    | zero => exact ⟨⟨id,id,fun _ => rfl,fun _ => rfl⟩,by intro i j h;omega⟩
    | succ k ih =>
      obtain ⟨q,hq⟩ := ih (by omega)
      let a : Fin n := ⟨2*k,by omega⟩
      let b : Fin n := ⟨2*k+1,by omega⟩
      have ha : a.val/2=k := by change 2*k/2=k;omega
      have hb : b.val/2=k := by change (2*k+1)/2=k;omega
      have ne : a≠b := by simp [a,b]
      rcases H.covers (q.f a) (q.f b) (fun e => ne (q.inj e)) with h|h
      · exact extend H hq hk a b ha ⟨ha.trans hb.symm,ne⟩ h
      exact extend H hq hk b a hb ⟨hb.trans ha.symm,ne.symm⟩ h
  obtain ⟨q,hq⟩ := build (n/2) (Nat.le_refl _)
  refine ⟨q,fun i j => ⟨?_,?_⟩⟩
  · intro h
    have ne : i≠j := fun e => H.irr _ _ h (congrArg q.f e)
    by_cases small : i.val/2<n/2
    · obtain ⟨z,hz⟩ := other i small
      rw [q.inj (H.unique _ _ _ h (hq i z small hz))]
      exact hz
    obtain ⟨z,hz⟩ := other j (by omega)
    have eq := q.inj (H.unique _ _ _ (H.sym _ _ h) (hq j z (by omega) hz))
    exact ⟨by rw [eq];exact hz.1.symm,ne⟩
  · intro h
    exact hq i j (by unfold pair at h;omega) h

private theorem toMaximum {R B : Edges n} (L : Colouring R B) :
    Maximum (fun x y => R x y ∧ B x y) :=
  ⟨fun x _ h e => (L.loopless x).1 (e.symm ▸ h.1),
   fun x y h => ⟨L.redSymm x y h.1,L.blueSymm x y h.2⟩,
   fun x y z h k => L.matching x y z h.1 h.2 k.1 k.2,L.maximum⟩

private theorem push {m : Nat} {R : Edges n} {f : Fin n → Fin n}
    (inj : ∀ i j, f i = f j → i=j) (h : Cycle m (fun x y => R (f x) (f y))) :
    Cycle m R := by
  obtain ⟨hm,v,iv,ed⟩ := h
  exact ⟨hm,fun i => f (v i),fun i j e => iv i j (inj _ _ e),ed⟩

/-- Strengthen the lower bound. First choose any smaller order and any
    maximum matching M. There is an avoiding coloring with exactly that M. -/
theorem prescribed {s t N : Nat} (h : Sharp s t N) (hn : n < N) (H : Maximum M) :
    ∃ R B : Edges n, Colouring R B ∧ (∀ x y, (R x y ∧ B x y) ↔ M x y) ∧
        ¬ Cycle s R ∧ ¬ Cycle t B := by
  obtain ⟨R,B,L,nr,nb⟩ := h.2 n hn
  obtain ⟨q,hq⟩ := normal H
  obtain ⟨r,hr⟩ := normal (toMaximum L)
  let f := fun i => r.f (q.g i)
  have inj : ∀ i j, f i = f j → i=j := by
    intro i j e
    simpa [q.right] using congrArg q.f (r.inj e)
  have same : ∀ i j, (R (f i) (f j) ∧ B (f i) (f j)) ↔ M i j := by
    intro i j
    have z := (hr (q.g i) (q.g j)).trans (hq _ _).symm
    rw [q.right,q.right] at z
    exact z
  refine ⟨fun i j => R (f i) (f j),fun i j => B (f i) (f j),?_,same,
    fun c => nr (push inj c),fun c => nb (push inj c)⟩
  refine ⟨fun x => L.loopless (f x),fun _ _ => L.redSymm _ _,fun _ _ => L.blueSymm _ _,
    fun x y ne => L.cover _ _ (fun h => ne (inj x y h)),
    fun x y z a b c d => H.unique _ _ _ ((same _ _).mp ⟨a,b⟩) ((same _ _).mp ⟨c,d⟩),?_⟩
  intro i j ne
  exact (H.covers i j ne).imp
    (fun ⟨z,e⟩ => ⟨z,(same _ _).mpr e⟩)
    (fun ⟨z,e⟩ => ⟨z,(same _ _).mpr e⟩)

#print axioms prescribed
end FixedMatching
