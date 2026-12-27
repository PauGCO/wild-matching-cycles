import SmallXI
set_option autoImplicit false
set_option maxHeartbeats 6200000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}

variable {F : Nat → Prop} {e : Nat → Nat}

def Allowed (A F : Nat → Prop) (x v y : Nat) :=
  (A x → mate v=x) ∧ (A y → mate v=y) ∧ (F v ↔ ¬A x ∧ ¬A y)

theorem Allowed.flip (h : Allowed A F x v y) : Allowed A F y v x :=
  ⟨h.2.1,h.1,h.2.2.trans and_comm⟩

structure Frame (G : Game n) (A P V F : Nat → Prop) (L j : Nat) (f e g : Nat → Nat) : Prop where
  S : Pack G (fun u => A u ∨ P u) V L j f e g
  bare : ∀i,i+1<L → ¬Used e j i → A (f i) ∨ A (f (i+1))
  paid : ∀i,i<j → Allowed A F (f (e i)) (g i) (f (e i+1))

def Ready (A : Nat → Prop) (f e : Nat → Nat) (L j i : Nat) :=
  i+1<L ∧ ¬Used e j i ∧ ¬A (f i)

theorem pivot (H : Frame G A P V F L j f e g)
    (ab : a<b) (bp : b+1<L) (openA : ¬Used e j a) (openB : ¬Used e j b)
    (hz : V z) (free : ¬Used g j z) (az : G.red (f a) z) (bz : G.red (f b) z)
    (adm : Allowed A F (f a) z (f b)) (fresh : ¬A (f a) ∨ ¬A (f b)) :
    ∃r s t,Frame G A P V F L (j+1) r s t ∧ r 0=f 0 ∧ r (L-1)=f (L-1) ∧
        ∀i,i<j → (r (s i)=f (e i) ∧ r (s i+1)=f (e i+1)) ∨
          (r (s i)=f (e i+1) ∧ r (s i+1)=f (e i)) := by
  let r := reverseV f (a+1) (b+1)
  let s := fun i => shiftGap a b (e i)
  have old : ∀i,i<j → e i≠a ∧ e i≠b ∧ e i+1<L :=
    fun i hi => ⟨fun h => openA ⟨_,hi,h⟩,fun h => openB ⟨_,hi,h⟩,H.S.gaps.mem _ hi⟩
  have move : Row (fun t => t+1<L) j s := by
    constructor
    · intro i hi;have := old i hi
      unfold s shiftGap;split <;> omega
    intro i l hi hl h
    have one := old i hi;have two := old l hl
    apply H.S.gaps.inj _ _ hi hl
    unfold s shiftGap at h
    split at h <;> split at h <;> omega
  have avail : ¬Used s j a := by
    rintro ⟨i,hi,h⟩
    have := old i hi;unfold s shiftGap at h;split at h <;> omega
  let u := insertV s j a
  let v := insertV g j z
  have keeps : ∀i,i<j → (r (s i)=f (e i) ∧ r (s i+1)=f (e i+1)) ∨
          (r (s i)=f (e i+1) ∧ r (s i+1)=f (e i)) := by
      intro i lt
      have oldi := old _ lt
      by_cases inner : a<e i ∧ e i<b
      · have h1 : r (s i)=f (e i+1) := by
          unfold r s shiftGap reverseV
          rw [if_pos inner,if_pos (by omega),show a+1+(b+1)-1-(a+b-e i)=e i+1 by omega]
        have h2 : r (s i+1)=f (e i) := by
          unfold r s shiftGap reverseV
          rw [if_pos inner,if_pos (by omega),show a+1+(b+1)-1-(a+b-e i+1)=e i by omega]
        exact .inr ⟨h1,h2⟩
      have h1 : r (s i)=f (e i) := by
        unfold r s shiftGap reverseV;rw [if_neg inner,if_neg (by omega)]
      have h2 : r (s i+1)=f (e i+1) := by
        unfold r s shiftGap reverseV;rw [if_neg inner,if_neg (by omega)]
      exact .inl ⟨h1,h2⟩
  have lifted : ∀i,i<j+1 → (G.red (r (u i)) (v i) ∧ G.red (r (u i+1)) (v i)) ∧
      Allowed A F (r (u i)) (v i) (r (u i+1)) := by
    intro i hi
    by_cases lt : i<j
    · rw [show u i=s i by unfold u insertV;rw [if_pos lt],
        show v i=g i by unfold v insertV;rw [if_pos lt]]
      rcases keeps i lt with ⟨h1,h2⟩|⟨h1,h2⟩
      · rw [h1,h2];exact ⟨H.S.edge i lt,H.paid i lt⟩
      rw [h1,h2];exact ⟨(H.S.edge i lt).symm,(H.paid i lt).flip⟩
    rw [show i=j by omega,show u j=a by simp [u,insertV],show v j=z by simp [v,insertV]]
    unfold r reverseV
    rw [if_neg (by omega : ¬(a+1≤a ∧ a<b+1)),if_pos (by omega),
      show a+1+(b+1)-1-(a+1)=b by omega]
    exact ⟨⟨az,bz⟩,adm⟩
  refine ⟨r,u,v,⟨⟨H.S.row.reversal (by omega),move.insertV (by omega) (by omega) avail,
      H.S.ways.insertV (by omega) hz free,fun i h => (lifted i h).1⟩,?_,fun i h => (lifted i h).2⟩,
      by unfold r reverseV;rw [if_neg (by omega)],by unfold r reverseV;rw [if_neg (by omega)],
      by intro i hi;rw [show u i=s i by unfold u insertV;rw [if_pos hi]];exact keeps i hi⟩
  intro i hi op
  have ne : i≠a := by rintro rfl;exact op ⟨j,by omega,by simp [u,insertV]⟩
  have clear : ¬Used e j (shiftGap a b i) := by
    rintro ⟨l,hl,h⟩
    apply op;refine ⟨l,by omega,?_⟩
    rw [show u l=s l by unfold u insertV;rw [if_pos hl]]
    unfold s;rw [h];unfold shiftGap;split <;> (try split) <;> omega
  by_cases right : i=b
  · subst i
    have eq1 : r b=f (a+1) := by unfold r reverseV;rw [if_pos (by omega),show a+1+(b+1)-1-b=a+1 by omega]
    have eq2 : r (b+1)=f (b+1) := by unfold r reverseV;rw [if_neg (by omega)]
    rw [eq1,eq2]
    exact fresh.imp (fun h => (H.bare _ (by omega) openA).resolve_left h)
      (fun h => (H.bare _ bp openB).resolve_left h)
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

theorem rev (H : Frame G A P V F L j f e g) :
    Frame G A P V F L j (fun i => f (L-1-i)) (fun l => L-2-e l) g := by
  have bound : ∀i,i<j → e i+1<L := H.S.gaps.mem
  have eq := fun i (h : i<j) => And.intro
    (show L-1-(L-2-e i)=e i+1 by have := bound i h;omega)
    (show L-1-(L-2-e i+1)=e i by have := bound i h;omega)
  refine ⟨⟨⟨fun i h => H.S.row.mem _ (by omega),?_⟩,⟨?_,?_⟩,H.S.ways,?_⟩,?_,?_⟩
  · intro i l hi hl z;have := H.S.row.inj _ _ (by omega) (by omega) z;omega
  · intro i h;have := bound i h;omega
  · intro i l hi hl z
    have v := bound i hi;have w := bound l hl
    have := H.S.gaps.inj i l hi hl (by omega);omega
  · intro i h;dsimp only;rw [(eq i h).1,(eq i h).2];exact (H.S.edge _ h).symm
  · intro i hi op
    have orig : ¬Used e j (L-2-i) := by
      rintro ⟨l,h,t⟩;exact op ⟨l,h,by dsimp only;omega⟩
    rw [show L-1-i=L-2-i+1 by omega,show L-1-(i+1)=L-2-i by omega]
    exact (H.bare _ (by omega) orig).symm
  intro i h;dsimp only;rw [(eq i h).1,(eq i h).2];exact (H.paid _ h).flip

#print axioms Track.pivot
end WildCycles.Track
