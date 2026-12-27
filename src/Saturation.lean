import WMCore
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace WildCycles.Critical

variable {n m k s t i a b : Nat} {G : Game n} {E : Adj}

def Adds (E : Adj) (a b : Nat) : Adj := fun u v =>
  E u v ∨ (u=a ∧ v=b) ∨ (u=b ∧ v=a)

/-- Saturated with respect to the red target. -/
def Saturated (n s : Nat) (E : Adj) : Prop :=
  ∀a b,a<n → b<n → a≠b → ¬E a b → Has n s (Adds E a b)

def paint (G : Game n) (a b : Nat) (_ha : a<n) (_hb : b<n) (_ne : a≠b) (miss : ¬G.red a b) :
    Game n where
  red := Adds G.red a b
  blue := fun i j => G.blue i j ∧ ¬((i=a ∧ j=b) ∨ (i=b ∧ j=a))
  rsymm i j e := by
    rcases e with e|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl (G.rsymm _ _ e)
    · exact .inr (.inr ⟨rfl,rfl⟩)
    exact .inr (.inl ⟨rfl,rfl⟩)
  bsymm i j e := ⟨G.bsymm _ _ e.1,fun h => e.2 (h.elim (fun q => .inr q.symm) (fun q => .inl q.symm))⟩
  cover i j hi hj ij := by
    by_cases h : (i=a ∧ j=b) ∨ (i=b ∧ j=a)
    · exact .inl (.inr h)
    exact (G.cover i j hi hj ij).imp (fun r => .inl r) (fun x => ⟨x,h⟩)
  both i j hi hj ij := by
    refine ⟨fun ⟨r,u,h⟩ => (G.both _ _ hi hj ij).mp ⟨r.resolve_right h,u⟩,?_⟩
    intro w
    have old := (G.both _ _ hi hj ij).mpr w
    refine ⟨.inl old.1,old.2,?_⟩
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact miss old.1
    exact miss (G.rsymm _ _ old.1)

theorem paint_safe (G : Game n) (a b : Nat) (ha : a<n) (hb : b<n) (ne : a≠b)
    (miss : ¬G.red a b) (nb : ¬Has n t G.blue) :
    ¬Has n t (paint G a b ha hb ne miss).blue := by
  rintro ⟨c⟩
  exact nb ⟨⟨c.v,c.long,c.bound,c.simple,fun i hi => (c.link i hi).1⟩⟩

noncomputable def mark (p : Prop) : Nat := @ite Nat p (Classical.propDecidable p) 1 0
noncomputable def weight (n : Nat) (E : Adj) := total n (fun i => total n (fun j => mark (E i j)))

theorem strict_sum {f g : Nat → Nat} (le : ∀j,j<m → f j≤g j)
    (lt : f i<g i) (hi : i<m) : total m f < total m g := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [total,total]
    have w := le m (by omega)
    have all := total_le (m:=m) (f:=f) (g:=g) (fun j hj => le j (by omega))
    by_cases eq : i=m
    · subst i;omega
    have less := ih (fun j hj => le j (by omega)) (by omega)
    omega

theorem limit (n : Nat) (E : Adj) : weight n E ≤ total n (fun _ => n) := by
  apply total_le;intro i _
  have v : total n (fun j => mark (E i j)) ≤ total n (fun _ => 1) := by
    apply total_le;intro j _
    unfold mark;split <;> omega
  rwa [total_one] at v

theorem rises (ha : a<n) (hb : b<n) (miss : ¬E a b) :
    weight n E < weight n (Adds E a b) := by
  have le : ∀i j,mark (E i j)≤mark (Adds E a b i j) := by
    intro i j
    unfold Adds mark
    split <;> split <;> first | omega | contradiction | simp_all
  apply strict_sum (i:=a) (fun i _ => total_le (fun j _ => le i j)) _ ha
  apply strict_sum (i:=b) (fun j _ => le a j) _ hb
  simp [Adds,mark,miss]

theorem maximize (G : Game n) (nr : ¬Has n s G.red) (nb : ¬Has n t G.blue) :
    ∃J : Game n, (¬Has n s J.red) ∧ (¬Has n t J.blue) ∧ Saturated n s J.red := by
  suffices go : ∀l,∀K : Game n, (¬Has n s K.red) → (¬Has n t K.blue) →
      total n (fun _ => n) ≤ weight n K.red+l →
      ∃J : Game n, (¬Has n s J.red) ∧ (¬Has n t J.blue) ∧ Saturated n s J.red from
    go (total n (fun _ => n)) G nr nb (by omega)
  intro l
  induction l with
  | zero =>
    intro K r b h
    refine ⟨K,r,b,?_⟩
    intro i j hi hj _ missing
    have inc := rises hi hj missing
    have endpt := limit n (Adds K.red i j)
    omega
  | succ l ih =>
    intro K r b h
    apply Classical.byContradiction;intro no
    apply no
    refine ⟨K,r,b,?_⟩
    intro i j hi hj ij missing
    apply Classical.byContradiction;intro dead
    apply no
    apply ih (paint K i j hi hj ij missing) dead (paint_safe K i j hi hj ij missing b)
    change _≤weight n (Adds K.red i j)+l
    have inc := rises hi hj missing
    omega
end WildCycles.Critical
