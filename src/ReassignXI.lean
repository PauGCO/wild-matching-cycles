import FlexibleXI
set_option autoImplicit false
set_option maxHeartbeats 6200000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}

variable {F : Nat → Prop} {e : Nat → Nat}



theorem reassign (H : Frame G A P V F L j f e g)
    (ab : a<b) (bp : b+1<L) (zi : z<j)
    (one : (e z=a ∧ ¬Used e j b) ∨ (e z=b ∧ ¬Used e j a))
    (ok : A (f (a+1)) ∨ A (f (b+1)))
    (link : G.red (f a) (g z) ∧ G.red (f b) (g z))
    (adm : Allowed A F (f a) (g z) (f b)) :
    ∃r s, Frame G A P V F L j r s g ∧ r 0=f 0 ∧ r (L-1)=f (L-1) ∧
        ¬Used s j b ∧ r b=f (a+1) ∧ r (b+1)=f (b+1) := by
  let r := reverseV f (a+1) (b+1)
  let s := fun i => if i=z then a else shiftGap a b (e i)
  have old : ∀i,i<j → i≠z → e i≠a ∧ e i≠b ∧ e i+1<L := by
    intro i hi ne
    have neq : e i≠e z := fun eq => ne (H.S.gaps.inj _ _ hi zi eq)
    refine ⟨?_,?_,H.S.gaps.mem _ hi⟩
    · rcases one with ⟨eq,_⟩|⟨_,op⟩
      · omega
      exact fun t => op ⟨_,hi,t⟩
    rcases one with ⟨_,op⟩|⟨eq,_⟩
    · exact fun t => op ⟨_,hi,t⟩
    omega
  have move : Row (fun t => t+1<L) j s := by
    constructor
    · intro i hi
      have := H.S.gaps.mem _ hi
      unfold s shiftGap;split <;> (try split) <;> omega
    intro i l hi hl h
    by_cases q : i=z
    · by_cases t : l=z
      · omega
      have := old _ hl t
      unfold s at h;rw [if_pos q,if_neg t] at h;unfold shiftGap at h;split at h <;> omega
    have := old _ hi q
    by_cases t : l=z
    · unfold s at h;rw [if_neg q,if_pos t] at h;unfold shiftGap at h;split at h <;> omega
    apply H.S.gaps.inj _ _ hi hl
    have two := old _ hl t
    unfold s at h;rw [if_neg q,if_neg t] at h;unfold shiftGap at h
    split at h <;> split at h <;> omega
  have avail : ¬Used s j b := by
    rintro ⟨i,hi,h⟩
    by_cases eq : i=z
    · unfold s at h;rw [if_pos eq] at h;omega
    have := old _ hi eq
    unfold s at h;rw [if_neg eq] at h;unfold shiftGap at h;split at h <;> omega
  have keeps : ∀i,i<j → i≠z → (r (s i)=f (e i) ∧ r (s i+1)=f (e i+1)) ∨
          (r (s i)=f (e i+1) ∧ r (s i+1)=f (e i)) := by
      intro i lt ne
      have oldi := old _ lt ne
      by_cases inner : a<e i ∧ e i<b
      · have h1 : r (s i)=f (e i+1) := by
          simp only [s,if_neg ne];unfold r shiftGap reverseV
          rw [if_pos inner,if_pos (by omega),show a+1+(b+1)-1-(a+b-e i)=e i+1 by omega]
        have h2 : r (s i+1)=f (e i) := by
          simp only [s,if_neg ne];unfold r shiftGap reverseV
          rw [if_pos inner,if_pos (by omega),show a+1+(b+1)-1-(a+b-e i+1)=e i by omega]
        exact .inr ⟨h1,h2⟩
      have h1 : r (s i)=f (e i) := by
        simp only [s,if_neg ne];unfold r shiftGap reverseV;rw [if_neg inner,if_neg (by omega)]
      have h2 : r (s i+1)=f (e i+1) := by
        simp only [s,if_neg ne];unfold r shiftGap reverseV;rw [if_neg inner,if_neg (by omega)]
      exact .inl ⟨h1,h2⟩
  have lifted : ∀i,i<j → (G.red (r (s i)) (g i) ∧ G.red (r (s i+1)) (g i)) ∧
      Allowed A F (r (s i)) (g i) (r (s i+1)) := by
    intro i hi
    by_cases eq : i=z
    · subst i;rw [show s z=a by simp [s]]
      unfold r reverseV
      rw [if_neg (by omega : ¬(a+1≤a ∧ a<b+1)),if_pos (by omega),
        show a+1+(b+1)-1-(a+1)=b by omega]
      exact ⟨link,adm⟩
    rcases keeps i hi eq with ⟨h1,h2⟩|⟨h1,h2⟩
    · rw [h1,h2];exact ⟨H.S.edge i hi,H.paid i hi⟩
    rw [h1,h2];exact ⟨(H.S.edge i hi).symm,(H.paid i hi).flip⟩
  have eq1 : r b=f (a+1) := by unfold r reverseV;rw [if_pos (by omega),show a+1+(b+1)-1-b=a+1 by omega]
  have eq2 : r (b+1)=f (b+1) := by unfold r reverseV;rw [if_neg (by omega)]
  refine ⟨r,s,⟨⟨H.S.row.reversal (by omega),move,H.S.ways,fun i h => (lifted i h).1⟩,?_,fun i h => (lifted i h).2⟩,
      by unfold r reverseV;rw [if_neg (by omega)],by unfold r reverseV;rw [if_neg (by omega)],
      avail,eq1,eq2⟩
  intro i hi op
  have ne : i≠a := by rintro rfl;exact op ⟨z,zi,by simp [s]⟩
  by_cases right : i=b
  · subst i;rw [eq1,eq2];exact ok
  have clear : ¬Used e j (shiftGap a b i) := by
    rintro ⟨l,hl,h⟩
    apply op;refine ⟨l,hl,?_⟩
    have neq : l≠z := by
      rintro rfl;unfold shiftGap at h;rcases one with t|t <;> split at h <;> omega
    unfold s;rw [if_neg neq,h];unfold shiftGap;split <;> (try split) <;> omega
  by_cases mid : a<i ∧ i<b
  · rw [shiftGap,if_pos mid] at clear
    have old := H.bare _ (by omega) clear
    unfold r reverseV
    rw [if_pos (by omega),if_pos (by omega),show a+1+(b+1)-1-i=a+b-i+1 by omega,
      show a+1+(b+1)-1-(i+1)=a+b-i by omega]
    exact old.symm
  rw [shiftGap,if_neg mid] at clear
  unfold r reverseV;rw [if_neg (by omega),if_neg (by omega)]
  exact H.bare _ hi clear


#print axioms Track.reassign
end WildCycles.Track
