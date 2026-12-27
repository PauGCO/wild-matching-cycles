import NewHeightXIII
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem large_fifteen : RingTest 15 16 7 := by
  intro J c H no ⟨x,hx,p⟩ top
  have work : ∀q,q+2≤5 → (q+0≤2+1 ∨ (2+0≤2 ∧ q+0=2+2)) → Paths 5 2 7 1 0 q := by
    intro q le _
    rcases (by omega : q=0 ∨ q=1 ∨ q=2 ∨ q=3) with rfl|rfl|rfl|rfl
    · exact .inr (by unfold CanProtect;decide)
    · exact .inl ⟨2,1,1,by decide⟩
    · exact .inl ⟨2,2,0,by decide⟩
    exact .inr (by unfold CanProtect;decide)
  exact five_paths (k:=5) (r:=2) (u:=0) H hx no p top
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) work (by decide)

theorem final_height (hs : 15≤s) (ht : s≤t) (f : Five s t)
    (J : Game (target s t)) (nr : ¬ Has (target s t) s J.red)
    (nb : ¬ Has (target s t) t J.blue) (C : Tour (target s t) (t-1) J.blue)
    (H : PairedRing (G:=J) C) (hx : C.Out x) (p : Picks D (Mask J C x))
    (top : ∀y,C.Out y → Covered D (Mask J C y)) :
    5*D + (if 4≤t-1-2*D then 1 else 0) + (if 5≤t-1-2*D then 1 else 0) ≤
      t-1 + 2*(s-thirds s) ∧ (s=15 → t=16 → D≤6) := by
  have cap := count_le p (upper_five hs ht f J nr nb C H _ hx)
  unfold lastDegree at cap
  constructor
  · let k := thirds s
    let d := s-2*k
    let U := t-1-(k+2*d)
    have size : target s t=t-1+k := by
      unfold Five Tie at f;unfold k target;split <;> omega
    have num : s=2*k+d ∧ k+2*d+U=t-1 ∧ U≤1 ∧ 5≤k ∧ d≤k ∧ k≤d+U+1 ∧ k≤d+2 := by
      unfold Five Tie at f;unfold U d k thirds;omega
    have no : ¬ Has (target s t) (t-1+1) J.blue := by rw [show t-1+1=t by omega];exact nb
    have half := half_ring C hx (fun ⟨v,_⟩ => no ⟨v⟩) p
    apply Nat.le_of_not_gt; intro bad
    have st : thirds s=k := rfl
    have ge : 4≤t-1-2*D ∧ d+3≤D ∧ D-d<k := by split at bad <;> split at bad <;> omega
    have height : ForcedSize k D (t-1-2*D) U := by
      unfold ForcedSize;split at bad <;> split at bad <;> omega
    have red := five_height (r:=D-d) (k:=k) (u:=U) H hx no p top
       (by omega) (by omega) (by omega) size half num.2.2.1 (by omega)
       (by omega) (by omega) height ge.2.2
    rw [show D+(2*k-(D-d))=s by omega] at red
    exact nr red
  intro eq et
  subst s;subst t
  change D≤7 at cap
  by_cases sm : D≤6
  · exact sm
  have eq : D=7 := by omega
  subst D
  exact False.elim (nr (large_fifteen J C H nb ⟨x,hx,p⟩ top))

#check large_fifteen
#check final_height
#print axioms Track.large_fifteen
#print axioms Track.final_height
end WildCycles.Track
