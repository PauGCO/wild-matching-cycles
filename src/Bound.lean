import High
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace WildCycles
open Split
variable {n m k s t r q D x : Nat} {G : Game n}

def halfCap (s : Nat) := (s+3)/2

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

/-- No two consecutive positions can be blue neighbours of the same outsider. -/
theorem half_ring (c : Tour n m G.blue) (hx : c.Out x) (stop : Stuck G c)
    (many : Picks D (Mask G c x)) : 2*D≤m := by
  obtain ⟨f,hf,inj⟩ := many
  have one : Picks D (Mask G c x) := ⟨f,hf,inj⟩
  let Q := fun i => ∃ j,Mask G c x j ∧ step m j=i
  have two : Picks D Q :=
    ⟨fun i => step m (f i),fun i hi => ⟨f i,hf i hi,rfl⟩,
      fun i j hi hj e => inj i j hi hj (step_inj (hf _ hi).1 (hf _ hj).1 e)⟩
  have sep : Sep (Mask G c x) Q := by
    rintro _ a ⟨i,h,rfl⟩
    exact no_next c stop hx h a.2
  have more := picks_join (W:=fun i => i<m) one two sep (fun _ h => h.1)
    (by rintro _ ⟨i,h,rfl⟩;exact step_lt h.1)
  have cov : Covered m (fun i => i<m) := ⟨id,fun i hi => ⟨i,hi,rfl⟩⟩
  apply Nat.le_of_not_gt;intro bad
  obtain ⟨i,h,nh⟩ := has_extra more cov (by omega)
  exact nh h

end WildCycles
