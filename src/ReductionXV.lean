import ConclusionXIV
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Finish
open Split Critical Degree Track

/-- Parameters of the local extension lemma. All sizes here are natural. -/
structure Window (n m k d D g w u : Nat) : Prop where
  board : n = m+k
  length : m=k+2*d+u
  shift : D=d+g
  split : m=2*D+w
  big : 5≤k
  offset : d≤k ∧ k≤d+2
  short : 3≤d
  unit : u≤1
  positive : 1≤g
  reserve : g<k
  room : k≤D
  margin : w+2≤D
  cutoff : m/3≤d+u

variable {n m k d D g w u s t x y i j : Nat}

theorem parameters (hs : 15≤s) (ht : s≤t) (f : Five s t)
    (lo : doubles s t<D) (hi : t-1≤2*D+doubles s t)
    (half : 2*D≤t-1) (ex : ¬Excluded s t D) :
    ∃ k d g w u, Window (target s t) (t-1) k d D g w u ∧ s=2*k+d := by
  let k := thirds s
  have num : target s t=t-1+k ∧ 5≤k ∧ 2*k+3≤s ∧ s≤3*k ∧
        (s=3*k ∧ (t=s+1 ∨ t=s+2) ∨ s=3*k-1 ∧ (t=s ∨ t=s+1) ∨ s=3*k-2 ∧ t=s) := by
    unfold Five Tie at f
    unfold target k thirds
    split <;> omega
  have bk : bases s t=k := by unfold bases;omega
  let d := s-2*k
  have dk : doubles s t=d := by unfold doubles;rw [bk]
  rw [dk] at lo hi
  unfold Excluded at ex
  rw [bk] at ex
  refine ⟨k,d,D-d,t-1-2*D,t-1-(k+2*d),?_,by unfold d;omega⟩
  unfold d at *
  constructor <;> omega

/-- The sole local graph statement in the manuscript. This is a definition, not an axiom. -/
def LocalExtension : Prop :=
  ∀ n m k d D g w u, Window n m k d D g w u →
  ∀ G : Game n, ∀ c : Tour n m G.blue, PairedRing (G:=G) c →
    (∀ y,c.Out y → Covered D (Mask G c y)) →
    (∃ x,c.Out x ∧ Picks D (Mask G c x)) →
    ¬Has n (m+1) G.blue → Has n (2*k+d) G.red

theorem sufficient (localProof : LocalExtension) : FullFormula := by
  apply last_window.mpr
  intro s t D hs ht five lo hi _ ex G bad peak _
  obtain ⟨c,H,x,hx,p⟩ := peak.att
  obtain ⟨k,d,g,w,u,nums,eq⟩ := parameters hs ht five lo hi peak.range.2.2.1 ex
  have nb : ¬Has (target s t) (t-1+1) G.blue := by
    rw [show t-1+1=t by omega];exact bad.nb
  have z := localProof _ _ _ _ _ _ _ _ nums G c H (peak.top c H) ⟨x,hx,p⟩ nb
  rw [←eq] at z
  exact bad.nr z

theorem balances (W : Window n m k d D g w u) :
    w+2*g=k+u ∧ k-g<D ∧ (n+1)/2=k+d+u ∧
    (g=1 → m/3=d) ∧ (D≤m/3+1 → u≤1 ∧ g≤2) := by
  cases W
  omega

theorem available (W : Window n m k d D g w u) {q R z : Nat}
    (eq : R+(q-1)=k-g) (less : z<R) : m<3*(D+w-z) := by
  cases W
  omega

#check sufficient
#print axioms Finish.parameters
#print axioms Finish.sufficient
#print axioms Finish.balances
#print axioms Finish.available
end WildCycles.Finish
