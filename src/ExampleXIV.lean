import FiveOutXIV
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

namespace Check
def spoke (h u v : Nat) : Prop :=
  (u=6*h+1 ∧ v≤4*h) ∨ (u=6*h+3 ∧ v=4*h+2)

def edge (h a b : Nat) :=
  a%2≠b%2 ∧ (a/2=b/2 ∨ (a<6*h ∧ b<6*h) ∨ spoke h a b ∨ spoke h b a)

theorem reflect_edge {h a b : Nat} (e : edge h a b) : edge h b a := by
  refine ⟨Ne.symm e.1,?_⟩
  rcases e.2 with t|t|t|t
  · exact .inl t.symm
  · exact .inr (.inl t.symm)
  · exact .inr (.inr (.inr t))
  exact .inr (.inr (.inl t))

def board (h : Nat) : Game (8*h) where
  blue := edge h
  red := fun a b => ¬edge h a b ∨ Wild a b
  bsymm := fun _ _ => reflect_edge
  rsymm := fun _ _ t => t.imp (fun a z => a (reflect_edge z)) (fun w => w.symm)
  cover := by intro a b _ _ _;exact (Classical.em (edge h a b)).elim Or.inr (fun t => .inl (.inl t))
  both := by
    intro a b _ _ _
    constructor
    · exact fun t => t.1.resolve_left (fun f => f t.2)
    intro w
    exact ⟨.inr w,by refine ⟨?_,.inl w.1⟩;unfold Wild at w;omega⟩

def ring (H : 3≤h) : Tour (8*h) (6*h) (board h).blue where
  v := id
  long := by omega
  simple := by intro i j _ _ e;exact e
  bound := by intro i hi;change i<8*h;omega
  link := by
    intro i hi
    change edge h i (step (6*h) i)
    unfold edge step;split <;> omega

theorem no_odd (_H : 3≤h) : ¬ Has (8*h) (6*h+1) (board h).blue := by
  rintro ⟨C⟩
  have col : ∀i,i<6*h+1 → (C.v i)%2≠(C.v (step (6*h+1) i))%2 :=
    fun i hi => (C.link i hi).1
  have alt : ∀i,i<6*h+1 → ((C.v i)%2=(C.v 0)%2 ↔ i%2=0) := by
    intro i;induction i with
    | zero => intro _;simp
    | succ i ih =>
      intro hi
      have ne := col i (by omega)
      rw [show step (6*h+1) i=i+1 from if_pos hi] at ne
      have := ih (by omega)
      omega
  have ne := col (6*h) (by omega)
  rw [show step (6*h+1) (6*h)=0 by unfold step;split <;> omega] at ne
  exact ne ((alt _ (by omega)).mpr (by omega))

theorem red_cycle (H : 3≤h) : Has (8*h) (6*h) (board h).red := by
  let a := fun i => if i<3*h then 2*i else 2*(6*h-1-i)+1
  refine ⟨⟨a,by omega,?_,?_,?_⟩⟩
  · intro i hi;unfold a;split <;> omega
  · intro i j hi hj e;unfold a at e;split at e <;> split at e <;> omega
  intro i hi
  suffices (a i)%2=(a (step (6*h) i))%2 ∨ Wild (a i) (a (step (6*h) i)) from
    this.imp_left fun e t => t.1 e
  unfold a Wild step;split <;> split <;> split <;> omega

theorem contacts (H : 3≤h) :
    (ring H).Out (6*h+1) ∧
    Count (2*h+1) (Mask (board h) (ring H) (6*h+1)) ∧
    (∀y,(ring H).Out y → Covered (2*h+1) (Mask (board h) (ring H) y)) ∧
    Count (2*h+2) (UnionMask (board h) (ring H)) := by
  have ax : (ring H).Out (6*h+1) := ⟨by omega,fun i hi => by change 6*h+1≠i;omega⟩
  have ay : (ring H).Out (6*h+3) := ⟨by omega,fun i hi => by change 6*h+3≠i;omega⟩
  have upper : ∀y,(ring H).Out y → ∀i,Mask (board h) (ring H) y i →
      i%2=0 ∧ ((y=6*h+1 ∧ i≤4*h) ∨ (y=6*h+3 ∧ i=4*h+2)) := by
    intro y hy i hi
    have lb : 6*h≤y := Nat.le_of_not_gt (fun z => hy.2 y z rfl)
    change i<6*h ∧ edge h y i at hi
    unfold edge spoke at hi;omega
  have good : ∀i,i<2*h+1 → Mask (board h) (ring H) (6*h+1) (2*i) := by
    intro i hi
    change 2*i<6*h ∧ edge h (6*h+1) (2*i)
    unfold edge spoke;omega
  have cap : ∀y,(ring H).Out y → Covered (2*h+1) (Mask (board h) (ring H) y) := by
    intro y hy
    refine ⟨fun i => if y=6*h+3 then 4*h+2 else 2*i,?_⟩
    intro i hi
    obtain ⟨eq,a⟩ := upper _ hy _ hi
    by_cases sm : y=6*h+3
    · exact ⟨0,by omega,by simp only [if_pos sm];omega⟩
    exact ⟨i/2,by omega,by simp only [if_neg sm];omega⟩
  refine ⟨ax,⟨⟨fun i => 2*i,good,by intro i j _ _ e;change 2*i=2*j at e;omega⟩,cap _ ax⟩,cap,
    ⟨⟨fun i => 2*i,?_,by intro i j _ _ e;change 2*i=2*j at e;omega⟩,fun i => 2*i,?_⟩⟩
  · intro i hi
    by_cases sm : i<2*h+1
    · exact ⟨_,ax,good _ sm⟩
    refine ⟨_,ay,?_⟩
    change 2*i<6*h ∧ edge h (6*h+3) (2*i)
    unfold edge spoke;omega
  rintro i ⟨y,hy,b⟩
  have := upper _ hy _ b
  exact ⟨i/2,by omega,by change 2*(i/2)=i;omega⟩

end Check

theorem sharp_example (H : 3≤h) :
    ∃J : Game (8*h), ¬Has (8*h) (6*h+1) J.blue ∧ Has (8*h) (6*h) J.red ∧
    ∃C : Tour (8*h) (6*h) J.blue, PairedRing (G:=J) C ∧
    (∃x,C.Out x ∧ Count (2*h+1) (Mask J C x)) ∧
    (∀y,C.Out y → Covered (2*h+1) (Mask J C y)) ∧ Count (2*h+2) (UnionMask J C) := by
  obtain ⟨hx,cnt,cap,all⟩ := Check.contacts H
  refine ⟨Check.board h,Check.no_odd H,Check.red_cycle H,Check.ring H,?_,⟨_,hx,cnt⟩,cap,all⟩
  intro i hi;change mate i<8*h;unfold mate;split <;> omega

#check sharp_example
#print axioms Track.sharp_example
end WildCycles.Track
