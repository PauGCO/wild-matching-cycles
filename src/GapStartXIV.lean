import NoContainmentXIV
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

def CloseStart (G : Game n) (c : Tour n m G.blue) (x i : Nat) :=
  Mask G c x i ∧ Mask G c x (step m (step m i))

theorem close_count (hx : c.Out x) (no : ¬ Has n (m+1) G.blue) (many : Picks D (Mask G c x))
    (top : Covered D (Mask G c x)) (lim : m+j≤3*D) :
    Picks j (CloseStart G c x) := by
  let M := Mask G c x
  let H := CloseStart G c x
  have stop : Stuck G c := fun ⟨r,_⟩ => no ⟨r⟩
  have cap : Covered D H := restrict_cov top (fun _ z => z.1)
  obtain ⟨a,ha,ac⟩ := measure cap
  have rem := (show Count (a+(D-a)) M by rw [show a+(D-a)=D by omega];exact ⟨many,top⟩).split ac
      (fun _ h => h.1)
  let N := fun i => i<m ∧ ¬M i
  have left : Picks D (Shifted m M) := by
    obtain ⟨f,mem,inj⟩ := many
    exact ⟨fun i => step m (f i),fun _ h => ⟨_,mem _ h,rfl⟩,
      fun i j hi hj e => inj i j hi hj (step_inj (mem _ hi).1 (mem _ hj).1 e)⟩
  have right : Picks (D-a) (fun u => N u ∧ ¬ Shifted m M u) := by
    obtain ⟨f,mem,inj⟩ := rem.1
    refine ⟨fun i => step m (step m (f i)),?_,?_⟩
    · intro i hi;have t := mem i hi
      refine ⟨⟨step_lt (step_lt t.1.1),fun u => t.2 ⟨t.1,u⟩⟩,?_⟩
      rintro ⟨v,hv,eq⟩
      have l := step_inj hv.1 (step_lt t.1.1) eq
      exact no_next c stop hx t.1 (l ▸ hv.2)
    intro i j hi hj e
    have l := (mem i hi).1.1
    have r := (mem j hj).1.1
    exact inj _ _ hi hj (step_inj l r (step_inj (step_lt l) (step_lt r) e))
  have ln : ∀u,Shifted m M u → N u := by
    rintro u ⟨v,hv,rfl⟩;exact ⟨step_lt hv.1,fun h => no_next c stop hx hv h.2⟩
  have both := picks_join (W:=N) left right (fun _ z t => t.2 z) ln (fun _ t => t.1)
  have size := count_le (picks_join (W:=fun i => i<m) many both (fun _ z t => t.2 z)
    (fun _ t => t.1) (fun _ t => t.1)) (range m).2
  exact picks_mono ac.1 (by omega) (fun _ h => h)

structure GapRow (G : Game n) (c : Tour n m G.blue) (x r : Nat) (f : Nat → Nat) : Prop where
  row : Row (CloseStart G c x) r f
  apart : ∀i j,i<r → j<r → f i≠step m (step m (f j))

theorem gap_choice_aux (sub : ∀i,P i → CloseStart G c x i)
    (hp : Picks j P) (size : 3*r≤j+2) :
    ∃f,GapRow G c x r f ∧ ∀i,i<r → P (f i) := by
  induction r generalizing P j with
  | zero => exact ⟨id,⟨⟨by intro i h;omega,by intro i u h;omega⟩,by intro i u h;omega⟩,by intro i h;omega⟩
  | succ r ih =>
    obtain ⟨i,hi⟩ := first_at hp (by omega)
    have h := sub i hi
    obtain ⟨a,ha,ea⟩ := step_onto h.1.1
    obtain ⟨b,hb,eb⟩ := step_onto ha
    let T := fun z => z=i ∨ z=step m (step m i) ∨ z=b
    have rem : Picks (j-3) (fun z => P z ∧ ¬T z) := by
      by_cases small : j<3
      · exact ⟨id,by intro i hi;omega,by intro i u hi;omega⟩
      exact drop_set hp ((one_cover i).add ((one_cover _).add (one_cover b))) (by omega)
    obtain ⟨g,Gg,subg⟩ := ih (fun _ z => sub _ z.1) rem (by omega)
    let f := fun u => if u<r then g u else i
    have mem : ∀u,u<r+1 → P (f u) := by
      intro u hu;unfold f;split
      · exact (subg _ (by assumption)).1
      exact hi
    refine ⟨f,⟨⟨fun _ t => sub _ (mem _ t),?_⟩,?_⟩,mem⟩
    · intro u v hu hv eq;unfold f at eq;split at eq <;> split at eq
      · exact Gg.row.inj _ _ (by assumption) (by assumption) eq
      · exact False.elim ((subg u (by assumption)).2 (.inl eq))
      · exact False.elim ((subg v (by assumption)).2 (.inl eq.symm))
      omega
    intro u v hu hv eq;unfold f at eq;split at eq <;> split at eq
    · exact Gg.apart _ _ (by assumption) (by assumption) eq
    · exact (subg u (by assumption)).2 (.inr (.inl eq))
    · have l := (Gg.row.mem v (by assumption)).1.1
      have rev := step_inj ha (step_lt l) (ea.trans eq)
      exact (subg v (by assumption)).2 (.inr (.inr (step_inj hb l (eb.trans rev)).symm))
    exact step_twice_ne c.long h.1.1 eq.symm

#print axioms Track.gap_choice_aux
end WildCycles.Track
