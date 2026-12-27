import ThirdXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem rotate_first (H : Frame G A P V F L j f e g)
    (start : A (f 0)) (hi : i+1<L) (op : ¬Used e j i)
    (fresh : ¬Used g j z) : Fit G A P (fun v => V v ∧ v≠z) F L j (f i) (f (L-1)) := by
  let r := reverseV f 0 (i+1)
  let s := fun l => if e l<i then i-1-e l else e l
  have old : ∀u,u<j → e u≠i ∧ e u+1<L :=
    fun _ h => ⟨fun t => op ⟨_,h,t⟩,H.S.gaps.mem _ h⟩
  have row : Row (fun t => t+1<L) j s := by
    constructor
    · intro u hu;have := old _ hu;unfold s;split <;> omega
    intro u v hu hv eq
    have left := old _ hu;have right := old _ hv
    apply H.S.gaps.inj _ _ hu hv
    unfold s at eq;split at eq <;> split at eq <;> omega
  have revh : ∀l,l<j → (r (s l)=f (e l) ∧ r (s l+1)=f (e l+1)) ∨
      (r (s l)=f (e l+1) ∧ r (s l+1)=f (e l)) := by
    intro l hl
    have := old _ hl
    unfold r s reverseV
    by_cases h : e l<i
    · right
      rw [if_pos h,if_pos (by omega),if_pos (by omega),
        show 0+(i+1)-1-(i-1-e l)=e l+1 by omega,show 0+(i+1)-1-(i-1-e l+1)=e l by omega]
      exact ⟨rfl,rfl⟩
    left;rw [if_neg h,if_neg (by omega),if_neg (by omega)];exact ⟨rfl,rfl⟩
  have ends : Ends r L (f i) (f (L-1)) := by
    left;unfold r reverseV
    rw [if_pos (by omega),if_neg (by omega),show 0+(i+1)-1-0=i by omega];exact ⟨rfl,rfl⟩
  refine ⟨r,s,g,⟨⟨H.S.row.reversal (by omega),row,
    ⟨fun l hl => ⟨H.S.ways.mem _ hl,fun t => fresh ⟨_,hl,t⟩⟩,H.S.ways.inj⟩,?_⟩,?_,?_⟩,ends⟩
  · intro l hl;rcases revh _ hl with ⟨u,v⟩|⟨u,v⟩
    · rw [u,v];exact H.S.edge _ hl
    rw [u,v];exact (H.S.edge _ hl).symm
  · intro l hl free
    by_cases same : l=i
    · subst l;left;unfold r reverseV;rw [if_pos (by omega),show 0+(i+1)-1-i=0 by omega];exact start
    by_cases lt : l<i
    · have unused : ¬Used e j (i-1-l) := by
        rintro ⟨u,hu,t⟩;apply free;refine ⟨_,hu,?_⟩
        unfold s;rw [t,if_pos (by omega)];omega
      have bare := (H.bare _ (by omega) unused).symm
      unfold r reverseV
      rw [if_pos (by omega),if_pos (by omega),show 0+(i+1)-1-l=i-1-l+1 by omega,
        show 0+(i+1)-1-(l+1)=i-1-l by omega];exact bare
    have unused : ¬Used e j l := by
      rintro ⟨u,hu,t⟩;apply free;refine ⟨_,hu,?_⟩;unfold s;rw [t,if_neg lt]
    unfold r reverseV;rw [if_neg (by omega),if_neg (by omega)];exact H.bare _ hl unused
  intro l hl;rcases revh _ hl with ⟨u,v⟩|⟨u,v⟩
  · rw [u,v];exact H.paid _ hl
  rw [u,v];exact (H.paid _ hl).flip

def Opened (G : Game n) (A P V F : Nat → Prop) (L j b y : Nat) :=
  ∃u z, (A u ∨ P u) ∧ V z ∧ G.red y z ∧ G.red u z ∧
     Fit G A P (fun v => V v ∧ v≠z) F L j u b

#print axioms Track.rotate_first
end WildCycles.Track
