import Zigzag
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace WildCycles.Split
variable {n j k a b i l x y v w : Nat} {G : Game n} {P Q X U : Nat → Prop} {f g : Nat → Nat}

def Used (g : Nat → Nat) (k v : Nat) := ∃i,i<k ∧ g i=v
theorem used_cov (g : Nat → Nat) (k : Nat) : Covered k (Used g k) :=
  ⟨g,fun _ e => e⟩

def insertV (f : Nat → Nat) (p a t : Nat) :=
  if t < p then f t else if t=p then a else f (t-1)

theorem Row.insertV (h : Row P k f) (pos : i ≤ k) (p : P a) (free : ¬ Used f k a) :
    Row P (k+1) (insertV f i a) := by
  constructor
  · intro t ht
    unfold WildCycles.Split.insertV
    split
    · exact h.mem _ (by omega)
    split
    · exact p
    · exact h.mem _ (by omega)
  intro t u ht hu e
  unfold WildCycles.Split.insertV at e
  split at e <;> (try split at e) <;> (try split at e) <;> (try split at e)
  all_goals first
    | omega
    | exact False.elim (free ⟨_,by omega,e⟩)
    | exact False.elim (free ⟨_,by omega,e.symm⟩)
    | (have := h.inj _ _ (by omega) (by omega) e;omega)

/-- Reverse [i,l), leaving both exterior intervals unchanged. -/
def reverseV (f : Nat → Nat) (i l t : Nat) :=
  if i ≤ t ∧ t < l then f (i+l-1-t) else f t

theorem Row.reversal (h : Row P k f) (le : l≤k) :
    Row P k (reverseV f i l) := by
  constructor
  · intro t ht
    unfold reverseV
    split <;> exact h.mem _ (by omega)
  intro t u ht hu e
  unfold reverseV at e
  split at e <;> split at e <;> have := h.inj _ _ (by omega) (by omega) e <;> omega

theorem reverse_free (free : ¬ Used f k a) (le : l≤k) : ¬Used (reverseV f i l) k a := by
  rintro ⟨t,ht,e⟩
  unfold reverseV at e
  split at e <;> exact free ⟨_,by omega,e⟩

def Links (G : Game n) (j : Nat) (f g : Nat → Nat) :=
  ∀i,i<j → G.red (f i) (g i) ∧ G.red (g i) (f (i+1))

def AP (G : Game n) (X U : Nat → Prop) (j x y : Nat) :=
  ∃f g, Row X (j+1) f ∧ Row U j g ∧ f 0=x ∧ f j=y ∧ Links G j f g

/-- Two fresh connectors replace the first old connector. -/
theorem insert_front (rf : Row X (j+1) f) (rg : Row U j g) (edges : Links G j f g)
    (hj : 0<j) (ha : X a) (newA : ¬ Used f (j+1) a)
    (hv : U v) (hw : U w) (fv : ¬ Used g j v) (fw : ¬ Used g j w) (vw : v ≠ w)
    (left : G.red (f 0) v) (va : G.red v a) (aw : G.red a w) (right : G.red w (f 1)) :
    AP G X U (j+1) (f 0) (f j) := by
  let h := fun t => if t=0 then w else g t
  have rh : Row U j h := by
    constructor
    · intro t ht;unfold h;split
      · exact hw
      · exact rg.mem t ht
    intro t u ht hu e
    unfold h at e
    split at e <;> split at e
    · omega
    · exact False.elim (fw ⟨u,hu,e.symm⟩)
    · exact False.elim (fw ⟨t,ht,e⟩)
    · exact rg.inj _ _ ht hu e
  have newV : ¬ Used h j v := by
    rintro ⟨t,ht,e⟩
    unfold h at e;split at e
    · exact vw e.symm
    · exact fv ⟨t,ht,e⟩
  refine ⟨_,_,rf.insertV (i:=1) (by omega) ha newA,rh.insertV (i:=0) (by omega) hv newV,rfl,?_,?_⟩
  · unfold insertV;rw [if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel]
  intro t ht
  by_cases zero : t=0
  · subst t;exact ⟨left,va⟩
  by_cases one : t=1
  · subst t;exact ⟨aw,right⟩
  have e := edges (t-1) (by omega)
  rw [show t-1+1=t by omega] at e
  simp only [insertV,h,if_neg (show ¬t<1 by omega),if_neg one,if_neg (show ¬t<0 by omega),
    if_neg zero,if_neg (show t-1≠0 by omega),if_neg (show ¬t+1<1 by omega),
    if_neg (show t+1≠1 by omega),Nat.add_sub_cancel]
  exact e

/-- The case i=l inserts using one old and one fresh connector.
For i<l reverse the intervening arc and keep both old contacts. -/
theorem insert_turn (rf : Row X (j+1) f) (rg : Row U j g) (edges : Links G j f g)
    (il : i≤l) (lj : l<j) (ha : X a) (newA : ¬ Used f (j+1) a)
    (hv : U v) (fv : ¬ Used g j v) (left : G.red (f i) v)
    (first : G.red a (g i)) (last : G.red a (g l))
    (right : if i=l then G.red a v else G.red (f l) v) :
    AP G X U (j+1) (f 0) (f j) := by
  let F := insertV (reverseV f (i+1) (l+1)) (l+1) a
  let T := insertV (reverseV g i l) i v
  have F0 : ∀ t,t≤i → F t=f t := by
    intro t ht;unfold F insertV reverseV
    rw [if_pos (by omega),if_neg (by omega)]
  have F1 : ∀ t,i<t → t≤l → F t=f (i+l+1-t) := by
    intro t ht hu;unfold F insertV reverseV
    rw [if_pos (by omega),if_pos (by omega),show i+1+(l+1)-1-t=i+l+1-t by omega]
  have F2 : F (l+1)=a := by unfold F insertV;rw [if_neg (by omega),if_pos rfl]
  have F3 : ∀ t,l+1<t → F t=f (t-1) := by
    intro t ht;unfold F insertV reverseV;rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  have T0 : ∀ t,t<i → T t=g t := by
    intro t ht;unfold T insertV reverseV;rw [if_pos ht,if_neg (by omega)]
  have Ti : T i=v := by unfold T insertV;rw [if_neg (by omega),if_pos rfl]
  have T1 : ∀ t,i<t → t≤l → T t=g (i+l-t) := by
    intro t ht hu;unfold T insertV reverseV
    rw [if_neg (by omega),if_neg (by omega),if_pos (by omega),show i+l-1-(t-1)=i+l-t by omega]
  have T2 : ∀ t,l<t → T t=g (t-1) := by
    intro t ht;unfold T insertV reverseV;rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  refine ⟨F,T,(rf.reversal (by omega)).insertV (by omega) ha (reverse_free newA (by omega)),
    (rg.reversal (by omega)).insertV (by omega) hv (reverse_free fv (by omega)),
    F0 _ (by omega),by rw [F3 _ (by omega),Nat.add_sub_cancel],?_⟩
  intro t ht
  by_cases before : t<i
  · rw [F0 _ (by omega),T0 _ before,F0 _ (by omega)]
    exact edges t (by omega)
  by_cases start : t=i
  · subst t
    rw [F0 _ (by omega),Ti]
    refine ⟨left,G.rsymm _ _ ?_⟩
    split at right
    · rename_i e; rw [e,F2];exact right
    · rw [F1 _ (by omega) (by omega),show i+l+1-(i+1)=l by omega];exact right
  by_cases mid : t<l
  · rw [F1 _ (by omega) (by omega),T1 _ (by omega) (by omega),F1 _ (by omega) (by omega)]
    obtain ⟨r,s⟩ := edges (i+l-t) (by omega)
    rw [show i+l+1-t=i+l-t+1 by omega,show i+l+1-(t+1)=i+l-t by omega]
    exact ⟨G.rsymm _ _ s,G.rsymm _ _ r⟩
  by_cases atEnd : t=l
  · subst t
    rw [F1 _ (by omega) (by omega),T1 _ (by omega) (by omega),F2,
      show i+l+1-l=i+1 by omega,show i+l-l=i by omega]
    exact ⟨G.rsymm _ _ (edges i (by omega)).2,G.rsymm _ _ first⟩
  by_cases next : t=l+1
  · subst t
    rw [F2,T2 _ (by omega),F3 _ (by omega),Nat.add_sub_cancel,Nat.add_sub_cancel]
    exact ⟨last,(edges l lj).2⟩
  rw [F3 _ (by omega),T2 _ (by omega),F3 _ (by omega),Nat.add_sub_cancel]
  have e := edges (t-1) (by omega)
  rw [show t-1+1=t by omega] at e
  exact e

end WildCycles.Split
