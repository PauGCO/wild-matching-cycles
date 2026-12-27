import Middle
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace WildCycles
open Split
variable {n m k s t D q : Nat} {G : Game n}

/-- Cover the whole degree range at once. The middle case saves d extra positions
in a single gap. The large case is already excluded by adaptive_mask. -/
theorem moderate (hs : 9≤s) (sz : n=m+q) (lo : thirds s≤q) (hi : q≤s/2+1)
    (room : 2*s+6≤n) (no : ¬ Has n s G.red) (c : Tour n m G.blue)
    (H : PairedRing (G:=G) c) (nb : ¬Has n (m+1) G.blue) : False := by
  let k := min q ((s-1)/2)
  let d := s-2*k
  have num : 2≤k ∧ k≤q ∧ 1≤d ∧ d≤k ∧ 2*k+d=s := by
    unfold thirds at lo;unfold d k;omega
  have cap := adaptive_mask (by omega) no c (q:=q) (by omega) nb
  obtain ⟨D,sml,bnd,w⟩ := largest c cap
  apply no
  rw [←num.2.2.2.2]
  by_cases low : D≤d
  · apply sparse_subset c H sz num.2.1 num.1 num.2.2.2.1 bnd
    · unfold thirds at lo;unfold d k at *;omega
    · unfold thirds at lo;unfold d k at *;omega
  obtain ⟨x,hx,p⟩ := w.resolve_left (by omega)
  have stop : Stuck G c := fun ⟨u,_⟩ => nb ⟨u⟩
  apply middle_cycle c H stop hx (by omega) num.1 num.2.2.1 (by omega) p bnd
  · unfold thirds at lo;unfold adaptive halfCap at sml;unfold d k at *;omega
  · unfold thirds at lo;unfold adaptive halfCap at sml;unfold d k at *;omega

/-- At the final step the number of outsiders is fixed. -/
def cutIX (s : Nat) := max (2*s + 2 - thirds s) (2*halfCap s+(s-2*thirds s)+4)

theorem final_growth (hs : 9≤s) (ht : s≤t) (cut : cutIX s ≤ t) :
    Extension s t := by
  apply dense_reduction (by omega) ht
  intro _ G c H no _
  apply Classical.byContradiction
  intro nr
  have nb : ¬Has (target s t) (t-1+1) G.blue := by rwa [show t-1+1=t by omega]
  have st : s<t := by unfold cutIX halfCap thirds at cut;omega
  have space : target s t=t-1+thirds s := by unfold target thirds;split <;> omega
  obtain ⟨D,sml,bnd,w⟩ := largest c (adaptive_mask (by omega) nr c (q:=thirds s) (by omega) nb)
  let k := thirds s
  let d := s-2*k
  have num : 2≤k ∧ 1≤d ∧ d≤k ∧ 2*k+d=s := by unfold d k thirds;omega
  apply nr
  have red : Has (target s t) (2*k+d) G.red := by
    by_cases low : D≤d
    · apply sparse_subset c H space (Nat.le_refl _) num.1 num.2.2.1 bnd
      · unfold cutIX halfCap at cut;unfold d k thirds at *;omega
      · unfold cutIX halfCap at cut;unfold d k thirds at *;omega
    obtain ⟨x,hx,p⟩ := w.resolve_left (by omega)
    have stop : Stuck G c := fun ⟨u,_⟩ => nb ⟨u⟩
    apply middle_cycle c H stop hx (by omega) num.1 num.2.1 (by omega) p bnd
    · unfold adaptive halfCap at sml;unfold cutIX halfCap at cut;unfold d k thirds at *;omega
    · unfold adaptive halfCap at sml;unfold cutIX halfCap at cut;unfold d k thirds at *;omega
  rwa [num.2.2.2] at red

theorem growthIX (hs : 9≤s) (sz : n=2*s+6) (no : ¬ Has n s G.red)
    (c : Tour n m G.blue) (lo : startLen s ≤ m) (room : m+thirds s ≤ n) :
    Has n (m+1) G.blue := by
  apply Classical.byContradiction;intro nb
  have even : n%2=0 := by omega
  by_cases h : n-m ≤ s/2+1
  · have H : PairedRing (G:=G) c := by
      intro i hi;have := c.bound i hi;unfold mate;split <;> omega
    exact moderate hs (by omega) (by omega) h (by omega) no c H nb
  have cap := adaptive_mask (by omega) no c (q:=n-m) (by omega) nb
  rw [show adaptive s (n-m) = halfCap s by unfold adaptive halfCap;omega] at cap
  exact no (exterior_cycle (by omega) c nb even lo (by omega)
    (fun _ => .inl ⟨by omega,by omega⟩) cap)

end WildCycles
