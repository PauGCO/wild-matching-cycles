import SpliceFinish
import PackSelect
import Range
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace WildCycles
open Split
variable {n m k d s t D q : Nat} {G : Game n}

/-- Extension in a ring with k unused vertices, at all possible mask sizes. -/
theorem all_degrees (hs : 9≤s) (form : 2*k+d=s) (hd : 1≤d) (top : d≤k)
    (sz : n=m+k) (space : 2*k+2*d+6≤m)
    (no : ¬ Has n s G.red) (c : Tour n m G.blue) (H : PairedRing (G:=G) c)
    (nb : ¬ Has n (m+1) G.blue) : False := by
  have stop : Stuck G c := fun ⟨u,_⟩ => nb ⟨u⟩
  have hk : 3≤k := by omega
  obtain ⟨D,sml,bnd,w⟩ := largest c (adaptive_mask (by omega) no c (q:=k) (by omega) nb)
  unfold adaptive halfCap at sml
  by_cases tiny : D≤1
  · have red := sparse_subset c H sz (Nat.le_refl k) (by omega) top bnd (by omega) (by omega)
    rw [form] at red;exact no red
  obtain ⟨x,hx,p⟩ := w.resolve_left (by omega)
  by_cases small : D≤d
  · have red := Bridge.splice_cycle c H stop hx sz (by omega) top (by omega) small p bnd (by omega) (by omega)
    rw [form] at red;exact no red
  by_cases mid : 2*D+d+3≤m
  · have red := middle_cycle c H stop hx (k:=k) (by omega) (by omega) hd
      (by omega) p bnd mid (by omega)
    rw [form] at red;exact no red
  have red := packed_ring c nb hx p bnd (r:=s-D) (h:=5) (by omega) sz
    (by omega) (by omega) (by omega) (by omega)
  rw [show D+(s-D)=s by omega] at red;exact no red

def stepIX (s : Nat) := s+(s-2*thirds s)+7

theorem extendIX (hs : 9≤s) (ht : s≤t) (threshold : stepIX s≤t) : Extension s t := by
  apply dense_reduction (by omega) ht
  intro _ G c H no _
  apply Classical.byContradiction
  intro nr
  have nb : ¬Has (target s t) (t-1+1) G.blue := by rwa [show t-1+1=t by omega]
  have st : s<t := by unfold stepIX thirds at threshold;omega
  have space : target s t=t-1+thirds s := by unfold target thirds;split <;> omega
  exact all_degrees (d:=s-2*thirds s) hs (by unfold thirds;omega)
    (by unfold thirds;omega) (by unfold thirds;omega) space
    (by unfold stepIX thirds at threshold;unfold thirds;omega) nr c H nb

theorem improved_extension (hs : 9≤s) : stepIX s≤nextCut s := by
  rw [cut_simplified (by omega)]
  unfold stepIX thirds
  omega
end WildCycles
