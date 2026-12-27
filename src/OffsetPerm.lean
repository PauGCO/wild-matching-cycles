import TagCycle
set_option autoImplicit false
namespace WildCycles.Offset

/-- A relabeling of matched pairs, possibly reversing individual pairs.
The inverse table witnesses injectivity. -/
structure PairMap (n : Nat) where
  p : Nat → Nat
  bound : ∀ i, i < n → p i < n
  inj : ∀ i j, i < n → j < n → p i = p j → i = j
  blocks : ∀ i j, i < n → j < n → (p i / 2 = p j / 2 ↔ i / 2 = j / 2)

/-- A compact certificate for the relabeling. Hexadecimal digit i (counting
    from the right, starting at zero) records the image of vertex i. The
    second number represents the inverse. For example, 0x1032 sends 0 to 2,
    1 to 3, 2 to 0 and 3 to 1. Every use checks the finite tables in Lean. -/
def renFor (n a b : Nat)
    (ok : ∀ i : Fin n, tagAt a i < n ∧ tagAt b (tagAt a i) = i.val ∧
      tagAt a i / 2 = tagAt a (i.val / 2 * 2) / 2 ∧
      tagAt b (tagAt a i / 2 * 2) / 2 = i.val / 2) : PairMap n where
  p := tagAt a
  bound i hi := (ok ⟨i,hi⟩).1
  inj i j hi hj e := (ok ⟨i,hi⟩).2.1.symm.trans ((congrArg (tagAt b) e).trans (ok ⟨j,hj⟩).2.1)
  blocks i j hi hj := by
    constructor
    · intro e
      exact (ok ⟨i,hi⟩).2.2.2.symm.trans
        ((congrArg (fun z => tagAt b (z*2) / 2) e).trans (ok ⟨j,hj⟩).2.2.2)
    · intro e
      exact (ok ⟨i,hi⟩).2.2.1.trans
        ((congrArg (fun z => tagAt a (z*2) / 2) e).trans (ok ⟨j,hj⟩).2.2.1.symm)

variable {n : Nat}

def PairMap.game (u : PairMap n) (G : Game n) : Game n where
  red i j := G.red (u.p i) (u.p j)
  blue i j := G.blue (u.p i) (u.p j)
  rsymm _ _ := G.rsymm _ _
  bsymm _ _ := G.bsymm _ _
  cover i j hi hj h := G.cover _ _ (u.bound i hi) (u.bound j hj) (fun e => h (u.inj i j hi hj e))
  both i j hi hj h := by
    have ne := fun e => h (u.inj i j hi hj e)
    rw [G.both _ _ (u.bound i hi) (u.bound j hj) ne]
    exact ⟨fun h1 => ⟨(u.blocks i j hi hj).mp h1.1, h⟩, fun h2 => ⟨(u.blocks i j hi hj).mpr h2.1, ne⟩⟩

theorem PairMap.mapCycle (u : PairMap n) {E : Adj} {m : Nat}
    (h : Has n m (fun i j => E (u.p i) (u.p j))) : Has n m E := by
  obtain ⟨c⟩ := h
  exact ⟨⟨fun i => u.p (c.v i), c.long, fun i hi => u.bound _ (c.bound i hi),
    fun i j hi hj e => c.simple _ _ hi hj (u.inj _ _ (c.bound _ hi) (c.bound _ hj) e), c.link⟩⟩

theorem PairMap.pull {s t : Nat} (u : PairMap n) (G : Game n)
    (h : Has n s (u.game G).red ∨ Has n t (u.game G).blue) :
    Has n s G.red ∨ Has n t G.blue :=
  h.imp (u.mapCycle (E := G.red)) (u.mapCycle (E := G.blue))

abbrev Ren := PairMap 12
abbrev ren := renFor 12

end WildCycles.Offset
