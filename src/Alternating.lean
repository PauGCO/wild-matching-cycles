import Assembly
import Turn
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace WildCycles.Split
variable {n j k a b i l x y v w M r : Nat} {G : Game n} {P Q X U : Nat → Prop} {f g : Nat → Nat}

def Avoid (G : Game n) (U : Nat → Prop) (x v : Nat) := U v ∧ ¬G.red x v
def Fresh (G : Game n) (U : Nat → Prop) (g : Nat → Nat) (j x v : Nat) :=
  U v ∧ G.red x v ∧ ¬ Used g j v

theorem fresh_supply (size : Picks M U) (cap : Covered r (Avoid G U x)) (le : r+j ≤ M)
    (g : Nat → Nat) : Picks (M-r-j) (Fresh G U g j x) := by
  apply picks_mono (drop_set (p:=M-r-j) size (cap.add (used_cov g j)) (by omega)) (Nat.le_refl _)
  rintro v ⟨hv,free⟩
  exact ⟨hv,Classical.byContradiction (fun h => free (.inl ⟨hv,h⟩)),fun h => free (.inr h)⟩

theorem overlap (size : Picks M U) (ax : Covered r (Avoid G U x)) (ay : Covered r (Avoid G U y))
    (big : 2*r+k ≤ M) : Common G U k x y := by
  apply picks_mono (drop_set (p:=k) size (ax.add ay) (by omega)) (Nat.le_refl _)
  rintro u ⟨hu,h⟩
  exact ⟨hu,Classical.byContradiction (fun e => h (.inl ⟨hu,e⟩)),
    Classical.byContradiction (fun e => h (.inr ⟨hu,e⟩))⟩

/-- If insertion fails, all fresh left neighbours at a contact miss a.
Distinct contacts have disjoint fresh left neighbourhoods. -/
theorem incompatible (rf : Row X (j+1) f) (rg : Row U j g) (edges : Links G j f g)
    (ha : X a) (free : ¬ Used f (j+1) a)
    (bad : ¬ AP G X U (j+1) (f 0) (f j))
    (hi : i<j) (ci : G.red a (g i)) (h : Fresh G U g j (f i) v) :
    ¬G.red a v ∧ ∀ l,l<j → G.red a (g l) → G.red (f l) v → i=l := by
  constructor
  · intro yes
    exact bad (insert_turn rf rg edges (Nat.le_refl _) hi ha free h.1 h.2.2 h.2.1 ci ci
      (by rw [if_pos rfl];exact yes))
  intro l hl cl red
  by_cases same : i=l
  · exact same
  by_cases lt : i<l
  · exact False.elim (bad (insert_turn rf rg edges (by omega) hl ha free h.1 h.2.2 h.2.1 ci cl
      (by rw [if_neg same];exact red)))
  · exact False.elim (bad (insert_turn rf rg edges (by omega) hi ha free h.1 h.2.2 red cl ci
      (by rw [if_neg (Ne.symm same)];exact h.2.1)))

end WildCycles.Split
