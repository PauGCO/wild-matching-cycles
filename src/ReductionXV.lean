import WMCore
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Finish

/-- Parameters of the local extension lemma. All sizes here are natural. -/
structure Window (n m k d D g w u : Nat) : Prop where
  board : n = m+k
  length : m=k+2*d+u
  shift : D=d+g
  split : m=2*D+w
  big : 4≤k
  offset : d≤k ∧ k≤d+2
  short : 3≤d
  unit : u≤1
  positive : 1≤g
  reserve : g<k
  room : k≤D
  margin : w+2≤D
  cutoff : m/3≤d+u

variable {n m k d D g w u s t x y i j : Nat}

/-- The remaining local extension in the short-ring branch of Direct.extend. -/
def LocalExtension : Prop :=
  ∀ n m k d D g w u, Window n m k d D g w u →
  ∀ G : Game n, ∀ c : Tour n m G.blue, PairedRing (G:=G) c →
    (∀ y,c.Out y → Covered D (Mask G c y)) →
    (∃ x,c.Out x ∧ Picks D (Mask G c x)) →
    ¬Has n (m+1) G.blue → Has n (2*k+d) G.red

theorem balances (W : Window n m k d D g w u) :
    w+2*g=k+u ∧ k-g<D ∧ (n+1)/2=k+d+u ∧
    (g=1 → m/3=d) ∧ (D≤m/3+1 → u≤1 ∧ g≤2) := by
  cases W
  omega

end WildCycles.Finish
