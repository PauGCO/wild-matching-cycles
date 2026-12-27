import ClosePair
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace WildCycles.Degree
open Split Critical
variable {n m k i j x y z u v s t a b d r p q : Nat} {J : Game n} {P Q W : Nat → Prop} {f : Nat → Nat}

variable {U : Tour n m J.blue}

theorem separated_blue (no : ¬ Has n (m+1) J.blue) (hx : U.Out x) (hy : U.Out y)
    (w : Wild x y) (hi : Mask J U x i) (other : Mask J U y i)
    (near : j=step m i ∨ j=step m (step m i)) :
    ¬J.blue x (U.v j) ∧ ¬J.blue y (U.v j) := by
  have stop : Stuck J U := fun ⟨V,_⟩ => no ⟨V⟩
  have edge := (J.pair hx.1 hy.1 w).2
  rcases near with rfl|rfl
  · exact ⟨no_next U stop hx hi,no_next U stop hy other⟩
  exact ⟨fun h => no (jump_pair hy hx w.2.symm (J.bsymm _ _ edge) hi.1 other.2 h),
    fun h => no (jump_pair hx hy w.2 edge hi.1 hi.2 h)⟩

theorem common_cap (no : ¬ Has n (m+1) J.blue) (hx : U.Out x) (hy : U.Out y)
    (w : Wild x y) : Covered (m/3) (fun i => Mask J U x i ∧ Mask J U y i) := by
  rcases pick_or_cover (m/3) (fun i => Mask J U x i ∧ Mask J U y i) with many|few
  · obtain ⟨i,⟨a,b⟩,h⟩ := close_positions many (fun _ z => z.1.1) (by omega)
    rcases h with p|p
    · exact False.elim ((separated_blue no hx hy w a b (.inl rfl)).1 p.1.2)
    exact False.elim ((separated_blue no hx hy w a b (.inr rfl)).1 p.1.2)
  exact few

def Shifted (m : Nat) (P : Nat → Prop) (j : Nat) : Prop := ∃i,P i ∧ step m i=j

theorem shifts_free (no : ¬ Has n (m+1) J.blue) (hz : U.Out z) (hi : i<m) :
    ¬Shifted m (Mask J U z) (step m i) ∨
    ¬Shifted m (Mask J U z) (step m (step m i)) := by
  have stop : Stuck J U := fun ⟨V,_⟩ => no ⟨V⟩
  by_cases a : Mask J U z i
  · right
    rintro ⟨j,hj,e⟩
    have := step_inj hj.1 (step_lt hi) e
    subst j
    exact no_next U stop hz a hj.2
  left
  rintro ⟨j,hj,e⟩
  exact a ((step_inj hj.1 hi e) ▸ hj)

theorem compact (no : ¬ Has n (m+1) J.blue) (hx : U.Out x) (hy : U.Out y)
    (hz : U.Out z) (w : Wild x y)
    (clean : Sep (Mask J U x) (Shifted m (Mask J U z)))
    (many : Picks p (Mask J U x)) :
    Picks p (fun i => i<m ∧ ¬Mask J U y i ∧ ¬Shifted m (Mask J U z) i) := by
  classical
  let f := fun i => if Mask J U y i then
      if Shifted m (Mask J U z) (step m i) then step m (step m i) else step m i
    else i
  have moves : ∀j,Mask J U y j → f j=step m j ∨ f j=step m (step m j) := by
    intro j h;unfold f;rw [if_pos h];split
    · exact .inr rfl
    exact .inl rfl
  have stationary : ∀i,¬ Mask J U y i → f i=i := by intro i h;unfold f;rw [if_neg h]
  have ok : ∀i,Mask J U x i → f i<m ∧ ¬Mask J U y (f i) ∧ ¬Shifted m (Mask J U z) (f i) := by
    intro i hi
    by_cases h : Mask J U y i
    · have off := separated_blue no hx hy w hi h (moves i h)
      have free := shifts_free no hz hi.1
      refine ⟨?_,fun a => off.2 a.2,?_⟩
      · rcases moves i h with e|e
        · rw [e];exact step_lt hi.1
        rw [e];exact step_lt (step_lt hi.1)
      unfold f;rw [if_pos h];split
      · exact free.resolve_left (fun h => h (by assumption))
      exact (by assumption)
    rw [stationary _ h];exact ⟨hi.1,h,clean i hi⟩
  have inj : ∀i j,Mask J U x i → Mask J U x j → f i=f j → i=j := by
    intro i j hi hj e
    have stop : Stuck J U := fun ⟨V,_⟩ => no ⟨V⟩
    by_cases h : Mask J U y i
    · by_cases g : Mask J U y j
      · rcases moves i h with a|a <;> rcases moves j g with b|b <;> rw [a,b] at e
        · exact step_inj hi.1 hj.1 e
        · have rev := step_inj hi.1 (step_lt hj.1) e
          exact False.elim (no_next U stop hx hj (by rw [←rev];exact hi.2))
        · have rev := step_inj (step_lt hi.1) hj.1 e
          exact False.elim (no_next U stop hx hi (by rw [rev];exact hj.2))
        exact step_inj hi.1 hj.1 (step_inj (step_lt hi.1) (step_lt hj.1) e)
      rw [stationary j g] at e
      exact False.elim ((separated_blue no hx hy w hi h (moves i h)).1 (by rw [e];exact hj.2))
    rw [stationary i h] at e
    by_cases g : Mask J U y j
    · exact False.elim ((separated_blue no hx hy w hj g (moves j g)).1 (by rw [←e];exact hi.2))
    rwa [stationary j g] at e
  obtain ⟨g,good,gi⟩ := many
  exact ⟨fun j => f (g j),fun j hj => ok _ (good j hj),fun i j a b e =>
    gi i j a b (inj _ _ (good i a) (good j b) e)⟩

theorem pair_capacity (no : ¬ Has n (m+1) J.blue) (hx : U.Out x) (hy : U.Out y)
    (hz : U.Out z) (w : Wild x y)
    (cx : Sep (Mask J U x) (Shifted m (Mask J U z)))
    (cy : Sep (Mask J U y) (Shifted m (Mask J U z)))
    (px : Picks p (Mask J U x)) (py : Picks q (Mask J U y))
    (pz : Picks d (Mask J U z)) : p+q+d≤m := by
  obtain ⟨f,hf,inj⟩ := pz
  have picks : Picks d (Shifted m (Mask J U z)) :=
    ⟨fun i => step m (f i),fun i hi => ⟨_,hf i hi,rfl⟩,
      fun i j a b e => inj i j a b (step_inj (hf _ a).1 (hf _ b).1 e)⟩
  have two := picks_join (W:=fun i => i<m ∧ ¬Shifted m (Mask J U z) i)
    (compact no hx hy hz w cx px) py (fun _ h => h.2.1)
    (fun _ h => ⟨h.1,h.2.2⟩) (fun i h => ⟨h.1,cy i h⟩)
  have all := picks_join (W:=fun i => i<m) two picks (fun _ h => h.2)
    (fun _ h => h.1) (by rintro _ ⟨i,h,rfl⟩;exact step_lt h.1)
  apply Nat.le_of_not_gt;intro lt
  have cap : Covered m (fun u => u<m) := ⟨id,fun i hi => ⟨i,hi,rfl⟩⟩
  obtain ⟨_,yes,absent⟩ := has_extra all cap lt
  exact absent yes

#print axioms Degree.separated_blue
#print axioms Degree.common_cap
#print axioms Degree.compact
#print axioms Degree.pair_capacity
end WildCycles.Degree
