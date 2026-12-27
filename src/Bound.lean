import Closing
import Origin
import Flex
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace WildCycles
open Split
variable {n m k s t r q : Nat} {G : Game n}

/-- Cap in terms of the number q of available outsiders. -/
def adaptive (s q : Nat) := max (s-q-1) (halfCap s)

theorem adaptive_mask (hs : 7 ≤ s) (no : ¬ Has n s G.red)
    (c : Tour n m G.blue) (room : m+q ≤ n) (nb : ¬ Has n (m+1) G.blue) :
    ∀ y, c.Out y → Covered (adaptive s q) (Mask G c y) := by
  have stuck : Stuck G c := fun ⟨d,_⟩ => nb ⟨d⟩
  obtain ⟨D,sml,bnd,w⟩ := largest c (fun _ hz => mask_bound (by omega) no c stuck hz)
  have le : D ≤ adaptive s q := by
    unfold adaptive halfCap
    apply Nat.le_of_not_gt
    intro l
    obtain ⟨x,hx,p⟩ := w.resolve_left (by omega)
    have red := high_cycle c stuck hx p bnd (r:=s-D) (by omega) (by omega) (by omega) (.inl nb)
    rw [show D+(s-D)=s by omega] at red
    exact no red
  exact fun y hy => (bnd y hy).weaken le

/-- Whole matched pairs at the start of a row. -/
def needPairs (s : Nat) := max (chainLen s + thirds s) (halfCap s+2*thirds s)
def boundVIII (s : Nat) := 2*needPairs s + 1 - thirds s

theorem growth (hs : 7 ≤ s) (sz : needPairs s ≤ n/2) (even : n%2=0)
    (no : ¬ Has n s G.red) (c : Tour n m G.blue) (lo : startLen s ≤ m)
    (room : m+thirds s ≤ n) : Has n (m+1) G.blue := by
  apply Classical.byContradiction
  intro nb
  unfold needPairs at sz
  have enough : halfCap s+2*thirds s≤n/2 := by omega
  have total : 3*s ≤ n+2*thirds s := by unfold halfCap thirds at *;omega
  have cap := uniform_mask hs no c room total nb
  let q := n-m
  by_cases small : q+halfCap s ≤ n/2
  · have H : PairedRing (G:=G) c := by
      intro i hi
      have := c.bound i hi
      unfold mate;split <;> omega
    let k := min q (s/2)
    let d := s-2*k
    have size : n=m+q := by unfold q;omega
    have left : 2≤k ∧ d≤k ∧ k≤q ∧ 2*k+d=s := by
      unfold thirds at room;unfold d k q;omega
    have pairs : halfCap s+halfCap s+q+2*d ≤ m+3 := by
      unfold halfCap thirds at enough
      unfold thirds at room
      unfold halfCap at small
      unfold d k halfCap
      omega
    have singles : halfCap s+halfCap s+k+d ≤ m := by
      unfold halfCap thirds at enough
      unfold thirds at room
      unfold halfCap at small
      unfold d k halfCap
      omega
    have red := sparse_subset c H size left.2.2.1 left.1 left.2.1 cap pairs (fun _ => singles)
    rw [left.2.2.2] at red
    exact no red
  have more : m+s/2+1 ≤ n ∧ 6≤n-m ∧ m<4*(n-m) := by
    unfold q at small
    unfold halfCap thirds at enough
    unfold halfCap at small
    omega
  exact no (exterior_cycle hs c nb even lo more.1 (fun _ => .inl more.2) cap)

theorem grow_to (hs : 7 ≤ s) (sz : needPairs s ≤ n/2) (even : n%2=0)
    (no : ¬ Has n s G.red) (seed : Has n m G.blue) (lo : startLen s ≤ m) (mt : m≤t)
    (space : t-1+thirds s ≤ n) : Has n t G.blue := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases hit : m=t
    · subst t;exact seed
    obtain ⟨c⟩ := ih (t-1) (by omega) (by omega) (by omega)
    have d := growth hs sz even no c (by omega) space
    rwa [show t-1+1=t by omega] at d

theorem start_row (hs : 7≤s) :
    Forces (target s (boundVIII s)) s (boundVIII s) := by
  have hk : 2 ≤ thirds s := by unfold thirds;omega
  have st : s<boundVIII s := by unfold boundVIII needPairs chainLen halfCap thirds;omega
  have eq : target s (boundVIII s)=2*needPairs s := by
    unfold target
    rw [if_neg (by omega : ¬(s=boundVIII s ∧ s%3=0))]
    unfold boundVIII needPairs halfCap thirds
    omega
  rw [eq]
  intro G
  by_cases nr : Has (2*needPairs s) s G.red
  · exact .inl nr
  obtain ⟨m,lo,hi,seed⟩ := window_seed hs nr (by unfold needPairs;omega)
    (by unfold needPairs;omega)
  exact .inr (grow_to hs (by omega) (by omega) nr seed lo
    (by unfold boundVIII needPairs;omega) (by unfold boundVIII needPairs halfCap thirds;omega))

/-- Once a (t-1)-cycle is available the following threshold suffices. -/
def nextCut (s : Nat) :=
  max (3*s+1-3*thirds s) (2*halfCap s+s+1-thirds s)

theorem next_allowance (hs : 7 ≤ s) (ht : s ≤ t) (cut : nextCut s ≤ t) :
    halfCap s ≤ allowance s t := by
  unfold nextCut halfCap thirds at cut
  unfold allowance doubles bases target halfCap thirds
  split <;> omega

theorem next_step (hs : 7 ≤ s) (ht : s ≤ t) (cut : nextCut s ≤ t) :
    Extension s t := by
  apply dense_reduction hs ht
  intro _ G c H no _
  apply Classical.byContradiction
  intro nr
  have nb : ¬ Has (target s t) (t-1+1) G.blue := by rwa [show t-1+1=t by omega]
  have room : t-1+thirds s ≤ target s t := by unfold target;split <;> omega
  have total : 3*s≤target s t+2*thirds s := by
    unfold nextCut at cut
    unfold target
    split <;> omega
  have cap := uniform_mask hs nr c room total nb
  exact nr (sparse_at hs ht (next_allowance hs ht cut) G c H cap)

theorem bound_sizes (hs : 7≤s) :
    s < boundVIII s ∧ nextCut s ≤ boundVIII s := by
  unfold boundVIII needPairs nextCut halfCap chainLen thirds
  omega

theorem rowVIII (hs : 7 ≤ s) (ht : boundVIII s ≤ t) :
    Exact s t (t+thirds s-1) := by
  obtain ⟨st,cut⟩ := bound_sizes hs
  have tar : target s t = t+thirds s-1 := by unfold target;split <;> omega
  rw [←tar]
  clear tar
  apply exact_of_upper (by omega) (by omega)
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases eq : t=boundVIII s
    · subst t;exact start_row hs
    exact lift_off (by omega) (by omega) (ih (t-1) (by omega) (by omega))
      (next_step hs (by omega) (by omega))

theorem twice_plus_six (hs : 7≤s) (ht : 2*s+6 ≤ t) :
    Exact s t (t+thirds s-1) := by
  apply rowVIII hs
  by_cases large : 14≤s
  · unfold boundVIII needPairs halfCap chainLen thirds
    omega
  have sm : s=7 ∨ s=8 ∨ s=9 ∨ s=10 ∨ s=11 ∨ s=12 ∨ s=13 := by omega
  rcases sm with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [boundVIII, needPairs, halfCap, chainLen, thirds] <;> omega

theorem cut_simplified (hs : 8≤s) : nextCut s=3*s+1-3*thirds s := by
  unfold nextCut halfCap thirds
  omega

end WildCycles
