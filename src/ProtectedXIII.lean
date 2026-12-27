import PlusLocalXII
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem all_protected (C : Board G A P V (fun _ => False) L p 0 h a b)
    (ha : A a) (hb : A b) (base : Fit G A P V (fun _ => False) L 0 a b)
    (size : j≤2*p) (room : j≤h) : Fit G A P V (fun _ => False) L j a b := by
  induction j with
  | zero => exact base
  | succ j ih =>
    obtain ⟨f,e,g,H,ends⟩ := ih (by omega) (by omega)
    apply Classical.byContradiction;intro bad
    obtain ⟨u,lim,q⟩ := measure (restrict_cov (range j).2 (Q:=Cost A f e j) (fun _ t => t.1))
    have rest := (show Count (u+(j-u)) (fun i => i<j) from by
      rw [show u+(j-u)=j by omega];exact range _).split q (fun _ t => t.1)
    have cv : Covered (j-u) (Cost A (fun i => f (L-1-i)) (fun l => L-2-e l) j) := by
      apply restrict_cov rest.2
      rintro i ⟨hi,off⟩
      have t : e i+1<L := H.S.gaps.mem _ hi
      dsimp only at off
      rw [show L-1-(L-2-e i)=e i+1 by omega] at off
      exact ⟨hi,fun left => (H.paid i hi).2.2.mpr ⟨left.2,off⟩⟩
    have flip : Ends (fun i => f (L-1-i)) L a b := by
      unfold Ends;dsimp only;rw [Nat.sub_zero,Nat.sub_self]
      exact ends.symm.imp And.symm And.symm
    have empty : Picks 0 (fun i => i<j ∧ False) := ⟨id,by intro i hi;omega,by intro i l hi;omega⟩
    have vl := one_direction C H ends ha hb bad q.2 empty
    have vr := one_direction C (rev H) flip ha hb bad cv empty
    have lm := Nat.mul_le_mul_left (p-u) (show 1≤h-j by omega)
    have rm := Nat.mul_le_mul_left (p-(j-u)) (show 1≤h-j by omega)
    rw [Nat.mul_one] at lm rm
    omega

#print axioms Track.all_protected
end WildCycles.Track
