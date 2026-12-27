import FourLowXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}


theorem to_end (rf : Row X (j+1) f) (rg : Row U j g) (edges : Links G j f g)
    (il : i<j) (ha : X a) (newA : ¬ Used f (j+1) a)
    (hv : U v) (fv : ¬ Used g j v) (left : G.red (f i) v)
    (first : G.red a (g i)) (right : G.red (f j) v) :
    AP G X U (j+1) (f 0) a := by
  let F := insertV (reverseV f (i+1) (j+1)) (j+1) a
  let T := insertV (reverseV g i j) i v
  have F0 : ∀ t,t≤i → F t=f t := by
    intro t ht;unfold F insertV reverseV
    rw [if_pos (by omega),if_neg (by omega)]
  have F1 : ∀ t,i<t → t≤j → F t=f (i+j+1-t) := by
    intro t ht hu;unfold F insertV reverseV
    rw [if_pos (by omega),if_pos (by omega),show i+1+(j+1)-1-t=i+j+1-t by omega]
  have F2 : F (j+1)=a := by unfold F insertV;rw [if_neg (by omega),if_pos rfl]
  have F3 : ∀ t,j+1<t → F t=f (t-1) := by
    intro t ht;unfold F insertV reverseV;rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  have T0 : ∀ t,t<i → T t=g t := by
    intro t ht;unfold T insertV reverseV;rw [if_pos ht,if_neg (by omega)]
  have Ti : T i=v := by unfold T insertV;rw [if_neg (by omega),if_pos rfl]
  have T1 : ∀ t,i<t → t≤j → T t=g (i+j-t) := by
    intro t ht hu;unfold T insertV reverseV
    rw [if_neg (by omega),if_neg (by omega),if_pos (by omega),show i+j-1-(t-1)=i+j-t by omega]
  refine ⟨F,T,(rf.reversal (by omega)).insertV (by omega) ha (reverse_free newA (by omega)),
    (rg.reversal (by omega)).insertV (by omega) hv (reverse_free fv (by omega)),
    F0 _ (by omega),F2,?_⟩
  intro t ht
  by_cases before : t<i
  · rw [F0 _ (by omega),T0 _ before,F0 _ (by omega)]
    exact edges t (by omega)
  by_cases start : t=i
  · subst t
    rw [F0 _ (by omega),Ti]
    refine ⟨left,G.rsymm _ _ ?_⟩
    rw [F1 _ (by omega) (by omega),show i+j+1-(i+1)=j by omega];exact right
  by_cases mid : t<j
  · rw [F1 _ (by omega) (by omega),T1 _ (by omega) (by omega),F1 _ (by omega) (by omega)]
    obtain ⟨r,s⟩ := edges (i+j-t) (by omega)
    rw [show i+j+1-t=i+j-t+1 by omega,show i+j+1-(t+1)=i+j-t by omega]
    exact ⟨G.rsymm _ _ s,G.rsymm _ _ r⟩
  have atEnd : t=j := by omega
  subst t
  rw [F1 _ (by omega) (by omega),T1 _ (by omega) (by omega),F2,
      show i+j+1-j=i+1 by omega,show i+j-j=i by omega]
  exact ⟨G.rsymm _ _ (edges i (by omega)).2,G.rsymm _ _ first⟩

theorem direct_end (rf : Row X (j+1) f) (rg : Row U j g) (edges : Links G j f g)
    (ha : X a) (newA : ¬ Used f (j+1) a)
    (hv : U v) (fv : ¬ Used g j v) (left : G.red (f j) v) (right : G.red a v) :
    AP G X U (j+1) (f 0) a := by
  refine ⟨_,_,rf.insertV (i:=j+1) (by omega) ha newA,rg.insertV (i:=j) (by omega) hv fv,
    by simp [insertV],by simp [insertV],?_⟩
  intro t ht
  by_cases eq : t=j
  · subst t;simp [insertV,left,G.rsymm _ _ right]
  simp only [insertV,if_pos (show t<j+1 by omega),if_pos (show t<j by omega),
    if_pos (show t+1<j+1 by omega)]
  exact edges _ (by omega)

#print axioms Track.to_end
end WildCycles.Track
