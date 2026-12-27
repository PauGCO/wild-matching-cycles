import Zigzag
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace WildCycles.Split
variable {n m k l i j q x y r : Nat} {G : Game n} {P Q : Nat → Prop} {f g : Nat → Nat}

/-- A sequence of distinct vertices with prescribed first and last vertex. -/
theorem ends_row (hp : Picks k P) (hk : 2 ≤ k) (hx : P x) (hy : P y) (xy : x≠y) :
    ∃f,Row P k f ∧ f 0=x ∧ f (k-1)=y := by
  obtain ⟨g,hg,inj⟩ := drop_set (p:=k-2) hp ((one_cover x).add (one_cover y)) (by omega)
  let f := fun i => if i=0 then x else if i=k-1 then y else g (i-1)
  have nx : ∀ i, i < k-2 → g i ≠ x := fun i hi e => (hg i hi).2 (.inl e)
  have ny : ∀ i, i < k-2 → g i ≠ y := fun i hi e => (hg i hi).2 (.inr e)
  refine ⟨f,⟨?_,?_⟩,by unfold f;rw [if_pos rfl],by unfold f;rw [if_neg (by omega),if_pos rfl]⟩
  · intro i hi
    unfold f;split
    · exact hx
    · split
      · exact hy
      · exact (hg _ (by omega)).1
  intro i j hi hj e
  unfold f at e
  split at e <;> (try split at e) <;> (try split at e) <;> (try split at e)
  all_goals first
    | omega
    | exact False.elim (xy e)
    | exact False.elim (xy e.symm)
    | exact False.elim (nx _ (by omega) e)
    | exact False.elim (ny _ (by omega) e)
    | exact False.elim (nx _ (by omega) e.symm)
    | exact False.elim (ny _ (by omega) e.symm)
    | (have := inj _ _ (by omega) (by omega) e;omega)

/-- Replace the open forward interval from i to j by j-i new vertices. -/
theorem detour (c : Tour n m G.blue) (hx : c.Out x) (hy : c.Out y) (xy : x≠y)
    (lo : i+2 ≤ j) (hi : j<m) (meet : G.blue (c.v i) x) (exitEdge : G.blue y (c.v j))
    (room : m+(j-i) ≤ n) (clique : ∀ a b, c.Out a → c.Out b → a≠b → G.blue a b) :
    Has n (m+1) G.blue := by
  obtain ⟨f,hf,ex,ey⟩ := ends_row (c.outsiders (by omega) room) (by omega) hx hy xy
  have B : Arc G.swap c.Out (j-i) x y := by
    refine ⟨by omega,f,hf,fun u hu => (hf.mem u hu).1,ex,ey,?_⟩
    intro u hu
    exact clique _ _ (hf.mem _ (by omega)) (hf.mem _ hu)
      (fun e => by have := hf.inj u (u+1) (by omega) hu e;omega)
  let C := c.shift hi
  let L := m+1-(j-i)
  have A : Arc G.swap (InTour c) L (c.v j) (c.v i) := by
    have le : L ≤ m := by unfold L;omega
    refine ⟨by unfold L;omega,C.v,⟨fun u hu => ⟨_,rot_lt hi (by omega : u<m),rfl⟩,
      fun u v hu hv => C.simple u v (by omega) (by omega)⟩,fun u hu => C.bound u (by omega),?_,?_,?_⟩
    · change c.v (rotateAt m j 0) = c.v j
      rw [show rotateAt m j 0 = j by unfold rotateAt;split <;> omega]
    · change c.v (rotateAt m j (L-1)) = c.v i
      rw [show rotateAt m j (L-1) = i by unfold rotateAt L;split <;> omega]
    · intro u hu
      have e := C.link u (by omega)
      rw [show step m u=u+1 from if_pos (by omega)] at e
      exact e
  have full := A.join B (fun u a b => b.ne a rfl) meet
  have done := full.close (by unfold L;omega) exitEdge
  rw [show L+(j-i)=m+1 by unfold L;omega] at done
  exact done

end WildCycles.Split
