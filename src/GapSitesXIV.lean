import GapStartXIV
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

def tip (c : Tour n m G.blue) (f : Nat → Nat) (i : Nat) := c.v (step m (step m (f i)))
def spot (c : Tour n m G.blue) (f : Nat → Nat) (i v : Nat) :=
  v=c.v (f i) ∨ v=tip c f i
def blockedSide (c : Tour n m G.blue) (f : Nat → Nat) (r : Nat) (V : Nat → Prop) (i : Nat) :=
  i<r ∧ ∀v,spot c f i v → V (mate v)

theorem side_mem (h : GapRow G c x r f) (hi : i<r) (z : spot c f i v) :
    InTour c v ∧ G.blue x v := by
  obtain ⟨l,r⟩ := h.row.mem i hi
  rcases z with rfl|rfl
  · exact ⟨⟨_,l.1,rfl⟩,l.2⟩
  exact ⟨⟨_,r.1,rfl⟩,r.2⟩

theorem side_equal (h : GapRow G c x r f) (hi : i<r) (hj : j<r)
    (a : spot c f i v) (b : spot c f j v) : i=j := by
  obtain ⟨l,r'⟩ := h.row.mem i hi
  obtain ⟨u,v'⟩ := h.row.mem j hj
  rcases a with rfl|rfl <;> rcases b with b|b
  · exact h.row.inj i j hi hj (c.simple _ _ l.1 u.1 b)
  · exact False.elim (h.apart i j hi hj (c.simple _ _ l.1 v'.1 b))
  · exact False.elim (h.apart j i hj hi (c.simple _ _ u.1 r'.1 b.symm))
  have eq := c.simple _ _ r'.1 v'.1 b
  exact h.row.inj i j hi hj (step_inj l.1 u.1 (step_inj (step_lt l.1) (step_lt u.1) eq))

theorem blocked_size (h : GapRow G c x r f)
    (mem : ∀v,InTour c v ∧ G.blue x v → V v)
    (pc : Picks j (blockedSide c f r V)) :
    Picks (2*j) (fun v => V v ∧ V (mate v)) := by
  obtain ⟨g,good,inj⟩ := pc
  let L := fun v => ∃i,blockedSide c f r V i ∧ v=c.v (f i)
  let T := fun v => ∃i,blockedSide c f r V i ∧ v=tip c f i
  have two : Picks j L := ⟨fun i => c.v (f (g i)),fun i hi => ⟨_,good _ hi,rfl⟩,by
    intro i j hi hj e
    exact inj _ _ hi hj (side_equal h (good i hi).1 (good j hj).1 (.inl rfl) (.inl e))⟩
  have other : Picks j T := ⟨fun i => tip c f (g i),fun i hi => ⟨_,good _ hi,rfl⟩,by
    intro i j hi hj e
    exact inj _ _ hi hj (side_equal h (good i hi).1 (good j hj).1 (.inr rfl) (.inr e))⟩
  rw [show 2*j=j+j by omega]
  apply picks_join two other
  · rintro v ⟨i,hi,rfl⟩ ⟨j,hj,e⟩
    exact h.apart i j hi.1 hj.1 (c.simple _ _ (h.row.mem _ hi.1).1.1 (h.row.mem _ hj.1).2.1 e)
  · rintro v ⟨i,hi,e⟩
    exact ⟨mem _ (side_mem h hi.1 (.inl e)),hi.2 _ (.inl e)⟩
  rintro v ⟨i,hi,e⟩
  exact ⟨mem _ (side_mem h hi.1 (.inr e)),hi.2 _ (.inr e)⟩

theorem half_reps (pc : Picks (2*j) P) :
    ∃Q,Picks j Q ∧ (∀u,Q u → P u) ∧ (∀u,Q u → ¬Q (mate u)) := by
  induction j generalizing P with
  | zero =>
    exact ⟨fun _ => False,⟨id,by intro i h;omega,by intro i j h;omega⟩,
      by intro _ f;contradiction,by intro _ f;contradiction⟩
  | succ j ih =>
    obtain ⟨a,ha⟩ := first_at pc (by omega)
    obtain ⟨Q,hq,sub,good⟩ := ih (drop_set (p:=2*j) pc ((one_cover a).add (one_cover (mate a))) (by omega))
    refine ⟨fun x => Q x ∨ x=a,picks_join hq (Count.single a).1
      (fun _ z e => (sub _ z).2 (.inl e)) (fun _ h => .inl h) (fun _ h => .inr h),?_,?_⟩
    · rintro u (h|rfl)
      · exact (sub _ h).1
      exact ha
    rintro u (h|rfl) (z|z)
    · exact good _ h z
    · exact (sub _ h).2 (.inr (by rw [←z,mate_back]))
    · exact (sub _ z).2 (.inr rfl)
    exact (has_mate _).2 z.symm

#print axioms Track.half_reps
end WildCycles.Track
