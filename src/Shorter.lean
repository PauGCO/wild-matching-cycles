import Saturation
import WMSmall
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace WildCycles.Critical
variable {n m k s t i a b : Nat} {G : Game n} {E : Adj} {f : Nat → Nat}

structure Placement (n m : Nat) (f : Nat → Nat) : Prop where
  bound : ∀ i,i<m → f i<n
  inj : ∀ i j,i<m → j<m → f i=f j → i=j
  pairs : ∀ i j,i<m → j<m → (Wild (f i) (f j) ↔ Wild i j)

theorem initial (le : m≤n) : Placement n m id :=
  ⟨fun _ h => Nat.lt_of_lt_of_le h le, fun _ _ _ _ h => h, fun _ _ _ _ => Iff.rfl⟩

def restrict (G : Game n) (p : Placement n m f) : Game m where
  red := fun i j => G.red (f i) (f j)
  blue := fun i j => G.blue (f i) (f j)
  rsymm _ _ := G.rsymm _ _
  bsymm _ _ := G.bsymm _ _
  cover i j hi hj ij := G.cover _ _ (p.bound _ hi) (p.bound _ hj) (fun e => ij (p.inj i j hi hj e))
  both i j hi hj ij :=
    (G.both _ _ (p.bound _ hi) (p.bound _ hj) (fun e => ij (p.inj i j hi hj e))).trans (p.pairs i j hi hj)

theorem lift (p : Placement n m f) (h : Has m k (fun i j => E (f i) (f j))) : Has n k E := by
  obtain ⟨c⟩ := h
  exact ⟨⟨fun i => f (c.v i),c.long,fun i hi => p.bound _ (c.bound _ hi),fun i j hi hj e =>
    c.simple _ _ hi hj (p.inj _ _ (c.bound _ hi) (c.bound _ hj) e),c.link⟩⟩

def cost (s t : Nat) := if s≤t then answer s t else answer t s

def Below (n s t : Nat) (E : Adj) : Prop :=
  ∀a, 3≤a → a<s → ∀m, cost a t≤m → m≤n → ∀f : Nat → Nat, Placement n m f →
    Has m a (fun i j => E (f i) (f j))

def Earlier (l : Nat) : Prop := ∀a b, 3≤a → a≤b → a+b<l → Exact a b (answer a b)

theorem inherited (known : Earlier (s+t)) (big : 3≤t) (no : ¬ Has n t G.blue) :
    Below n s t G.red := by
  intro a ha lt m small _ f placement
  have force : Forces (cost a t) a t := by
    unfold cost;split
    · exact (known a t ha (by omega) (by omega)).1
    exact (known t a big (by omega) (by omega)).1.flip
  rcases force.mono small (restrict G placement) with r|b
  · exact r
  exact False.elim (no (lift placement b))

theorem red_cost (hs : 10≤s) (ht : s≤t) (ha : 3≤a) (lt : a<s) :
    cost a t≤target s t := by
  unfold cost answer target thirds
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem blue_cost (hs : 10≤s) (ht : s≤t) (ha : 3≤a) (lt : a<t) :
    cost a s≤target s t := by
  unfold cost answer target thirds
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem blue_near (hs : 10≤s) (ht : s≤t) : cost (t-1) s≤evenPart (target s t) := by
  by_cases diag : s=t
  · subst t
    unfold cost answer target thirds evenPart
    split <;> (try split) <;> (try split) <;> (try split) <;> omega
  by_cases eq : s=t-1
  · rw [show cost (t-1) s=target s (t-1) by
        unfold cost answer;split <;> (try split) <;> (try rw [eq]) <;> first | rfl | omega]
    exact previous_off (by omega) (by omega)
  rw [show cost (t-1) s=target s (t-1) by unfold cost answer;split <;> (try split) <;> omega]
  exact previous_off (by omega) (by omega)

theorem prefix_cycle (below : Below n s t E) (ha : 3≤a) (lt : a<s)
    (price : cost a t≤m) (le : m≤n) : Has m a E :=
  below a ha lt m price le id (initial le)
end WildCycles.Critical
