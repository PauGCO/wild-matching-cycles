import FirstTwoXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem choose_ready (k d : Nat) (P : Nat → Nat → Prop)
    (fresh : ∀ i, i < k → ∀ g : Nat → Nat, (∀j,j<i → P j (g j)) → ∃ a, P i a ∧ ∀ j, j < i → GapApart d i a j (g j)) :
    ∃ g : Nat → Nat, (∀ i, i < k → P i (g i)) ∧
      ∀ i j, i < k → j < k → i ≠ j → GapApart d i (g i) j (g j) := by
  induction k with
  | zero => exact ⟨fun _ => 0,by intro i hi; omega,by intro i j hi; omega⟩
  | succ k ih =>
    obtain ⟨g,hg,inj⟩ := ih (fun i hi => fresh i (by omega))
    obtain ⟨a,pa,ne⟩ := fresh k (by omega) g hg
    let f := fun i => if i < k then g i else a
    refine ⟨f,?_,?_⟩
    · intro i hi
      unfold f
      split
      · exact hg i (by omega)
      · rw [show i = k by omega]; exact pa
    · intro i j hi hj diff
      unfold f
      split <;> split
      · exact inj i j (by omega) (by omega) diff
      · rw [show j = k by omega]
        exact (ne i (by omega)).flip
      · rw [show i = k by omega]
        exact ne j (by omega)
      · omega


theorem unique_end (f : Nat → Nat) (G : Game n)
    (out : ∀i,i<4 → f i<n) (inj : ∀i j,i<4 → j<4 → f i=f j → i=j)
    (sep : ∀i,i<4 → ∀v,U v → f i≠v)
    (univ : Picks 10 U) (bd : ∀v,U v → v<n) (intern : ∀v,U v → U (mate v))
    (cap : ∀i,i<4 → Covered 2 (Avoid G U (f i)))
    (has : Picks 2 (Avoid G U (f 3)))
    (apart : ∀i j,i<4 → j<4 → i≠j → Sep (Avoid G U (f i)) (Avoid G U (f j))) :
    Has n 11 G.red := by
  let Q := fun i y => U y ∧ G.red (f i) y ∧
    (3≤i → G.red y (f (step 4 i))) ∧ (i<3 → G.red (mate y) (f (step 4 i))) ∧
    (i=0 → ¬G.red (f 3) y ∨ ¬G.red (f 3) (mate y))
  have work : ∀i,i<4 → ∀g : Nat → Nat,(∀j,j<i → Q j (g j)) →
      ∃a,Q i a ∧ ∀j,j<i → GapApart 3 i a j (g j) := by
    intro i hi g h
    by_cases zero : i=0
    · subst i
      obtain ⟨v,hv⟩ := first_at has (by decide)
      have good : ∀j,j<2 → G.red (f j) v := by
        intro j hj;exact Classical.byContradiction (fun u =>
          apart 3 j (by decide) (by omega) (by omega) v hv ⟨hv.1,u⟩)
      by_cases endp : G.red (f 1) (mate v)
      · exact ⟨v,⟨hv.1,good 0 (by decide),by intro i;omega,fun _ => G.rsymm _ _ endp,fun _ => .inl hv.2⟩,
          by intro i hi;omega⟩
      have start : G.red (f 0) (mate v) := Classical.byContradiction (fun u =>
        apart 0 1 (by decide) (by decide) (by decide) _ ⟨intern _ hv.1,u⟩ ⟨intern _ hv.1,endp⟩)
      refine ⟨mate v,⟨intern _ hv.1,start,by intro i;omega,?_,?_⟩,by intro i hi;omega⟩
      · intro _;rw [mate_back];exact G.rsymm _ _ (good 1 (by decide))
      intro _;rw [mate_back];exact .inr hv.2
    by_cases mid : i<3
    · have old := used_cov g i
      obtain ⟨v,hv,free⟩ := has_extra univ
        (((cap _ hi).add ((cap _ (step_lt hi)).map mate)).add (old.add (old.map mate))) (by omega)
      have l : G.red (f i) v := Classical.byContradiction (fun t => free (.inl (.inl ⟨hv,t⟩)))
      have r : G.red (f (step 4 i)) (mate v) := Classical.byContradiction (fun t =>
        free (.inl (.inr ⟨_,⟨intern _ hv,t⟩,mate_back v⟩)))
      refine ⟨v,⟨hv,l,by intro i;omega,fun _ => G.rsymm _ _ r,fun e => False.elim (zero e)⟩,?_⟩
      intro j hj
      have off : v≠mate (g j) := fun e => free (.inr (.inr ⟨_,⟨j,hj,rfl⟩,e.symm⟩))
      exact ⟨fun e => free (.inr (.inl ⟨j,hj,e.symm⟩)),fun _ => off,
        fun _ e => off (by rw [e,mate_back])⟩
    have eq : i=3 := by omega
    subst i
    have stock := overlap (k:=6) univ (cap 3 (by decide)) (cap 0 (by decide)) (by decide)
    have old := (one_cover (g 1)).add (one_cover (g 2))
    have banned := old.add (old.map mate)
    have existsOne : ∃u,∀v,G.red (f 3) v → v≠u → v≠g 0 ∧ v≠mate (g 0) := by
      rcases (h 0 (by decide)).2.2.2.2 rfl with no|no
      · exact ⟨mate (g 0),fun v red ne => ⟨fun e => no (e ▸ red),ne⟩⟩
      exact ⟨g 0,fun v red ne => ⟨ne,fun e => no (e ▸ red)⟩⟩
    obtain ⟨u,pr⟩ := existsOne
    obtain ⟨v,⟨hv,h3,h0⟩,free⟩ := has_extra stock (banned.add (one_cover u)) (by decide)
    refine ⟨v,⟨hv,h3,fun _ => G.rsymm _ _ h0,by intro e;omega,by intro e;omega⟩,?_⟩
    intro j hj
    by_cases first : j=0
    · subst j
      obtain ⟨a,b⟩ := pr v h3 (fun e => free (.inr e))
      exact ⟨a,fun _ => b,by intro e;omega⟩
    have used : g j=g 1 ∨ g j=g 2 := by rcases (by omega : j=1 ∨ j=2) with rfl|rfl <;> simp
    exact ⟨fun e => free (.inl (.inl (e.symm ▸ used))),fun _ e => free (.inl (.inr ⟨_,used,e.symm⟩)),
      by intro e;omega⟩
  obtain ⟨y,hy,yi⟩ := choose_ready 4 3 Q work
  refine mixed_blocks (d:=3) (k:=4) (by decide) (by decide) f y out inj ?_ yi ?_ ?_
  · exact fun i hi => ⟨bd _ (hy _ hi).1,fun _ => bd _ (intern _ (hy _ hi).1)⟩
  · exact fun i j hi hj => ⟨sep _ hi _ (hy _ hj).1,fun _ => sep _ hi _ (intern _ (hy _ hj).1)⟩
  exact fun i hi => ⟨(hy _ hi).2.1,(hy _ hi).2.2.1,(hy _ hi).2.2.2.1⟩

#print axioms Track.unique_end
end WildCycles.Track
