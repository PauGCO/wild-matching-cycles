import Order
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace WildCycles.Split
variable {n l r L h k d p u i j m s B C : Nat} {G : Game n} {a x f : Nat → Nat}

/-- A saved tip has only one interval of possible exceptions on the current stack. -/
def Window (G : Game n) (l B : Nat) (a : Nat → Nat) (u p : Nat) :=
  p≤l ∧ ∀i,i<l → (i<p ∨ p+B≤i) → touches G u (a i/2)
def History (G : Game n) (l r B : Nat) (a x : Nat → Nat) :=
  ∀j,j<r → ∃p, Window G l B a (x j) p

theorem window_push (S : Search G l r a x) (old : History G l r B a x)
    {z : Nat} (free : FreePair n l r a x (z/2)) :
    History G (l+1) r B (snocAt a l z) x := by
  intro j hj
  obtain ⟨p,le,w⟩ := old j hj
  refine ⟨p,by omega,?_⟩
  intro i hi h
  unfold snocAt;split
  · exact w _ (by omega) h
  intro u e
  apply S.dead j hj
  rwa [e]

theorem window_pop (S : Search G (l+1) r a x) (old : History G (l+1) r B a x)
    (short : l+1≤L) (no : ¬Seed G m L) (len : 3≤m) (width : m ≤ 2*B+3) :
    History G l (r+1) B a (snocAt x r (mate (a l))) := by
  intro j hj
  unfold snocAt
  split
  · obtain ⟨p,le,w⟩ := old j (by omega)
    exact ⟨min p l,by omega,fun i hi h => w i (by omega) (by omega)⟩
  refine ⟨l-B,by omega,?_⟩
  intro i hi h
  exact clear_front S.path short no len hi (by omega)

theorem window_gaps (S : Search G l k a x) (hk : 2≤k)
    (reserve : l+k+2≤n/2) (space : B+2*k≤n/2)
    (rf : Row (Used x k) k f) (z : Nat → Nat)
    (w : ∀i,i<k → Window G l B a (f i) (z i))
    (mon : ∀i j,i<j → j<k → z i≤z j) :
    ∃y,Row (fun _ => True) k y ∧
       ∀i,i<k → Available n k x (y i) ∧ touches G (f i) (y i) ∧
         touches G (f (step k i)) (y i) := by
  let R := fun i b => Available n k x b ∧ touches G (f i) b ∧ touches G (f (step k i)) b
  let E := fun i => i+1=k ∨ (i+1<k ∧ z i<z (i+1))
  obtain ⟨u,v,hu,hv,ne⟩ := two_points (free_select a x (by decide : 1≤2) reserve) (by decide)
  have every : ∀i,i<k → ∀b,FreePair n l k a x b → touches G (f i) b := by
    intro i hi b hb t e
    obtain ⟨j,hj,h⟩ := rf.mem i hi
    rw [← h]
    apply S.dead j hj;rwa [e]
  have ok : ∀i,i<k → ∀b,FreePair n l k a x b → R i b := fun i hi b hb =>
    ⟨⟨hb.1,hb.2.2⟩,every _ hi _ hb,every _ (step_lt hi) _ hb⟩
  let lab := fun i => if i+1=k then u else if z i=0 then v else a (z i-1)/2
  have good : ∀i,i<k → E i → R i (lab i) := by
    intro i hi h
    unfold lab
    split
    · exact ok i hi u hu
    split
    · exact ok i hi v hv
    have le := (w i hi).1
    have lt : z i-1<l := by omega
    obtain ⟨g,e⟩ := Or.resolve_left h (by assumption)
    refine ⟨⟨S.path.bd _ lt,fun j hj => Ne.symm (S.sep _ _ lt hj)⟩,
      (w i hi).2 _ lt (by omega),?_⟩
    rw [show step k i=i+1 by unfold step;rw [if_pos g]]
    exact (w _ g).2 _ lt (by omega)
  have strict : ∀i j,i<j → j<k → E i → lab i≠lab j := by
    intro i j ij hj e
    obtain ⟨lt,less⟩ := Or.resolve_left e (by omega)
    have inc : z i<z j := by
      by_cases eq : i+1=j
      · rw [←eq];exact less
      have := mon (i+1) j (by omega) hj
      omega
    have left := (w i (by omega)).1
    have right := (w j hj).1
    have small : z j-1<l := by omega
    unfold lab
    rw [if_neg (by omega : ¬i+1=k)]
    by_cases zero : z i=0
    · rw [if_pos zero]
      split
      · exact Ne.symm ne
      rw [if_neg (by omega : ¬z j=0)]
      exact Ne.symm (hv.2.1 _ small)
    rw [if_neg zero]
    split
    · exact hu.2.1 _ (by omega)
    rw [if_neg (by omega : ¬z j=0)]
    intro eq
    have := S.path.inj _ _ (by omega) small eq
    omega
  apply finish_gaps R E lab good
  · intro i j hi hj ei ej eq
    by_cases lt : i<j
    · exact False.elim (strict i j lt hj ei eq)
    by_cases gt : j<i
    · exact False.elim (strict j i gt hi ej eq.symm)
    omega
  intro i hi ne'
  have same : z i=z (step k i) := by
    unfold E at ne'
    have lt : i+1<k := by omega
    have := mon i (i+1) (by omega) lt
    unfold step;rw [if_pos lt];omega
  let b := fun j => a (z i+j)
  have see : ∀j,j<k → z j=z i → ∀t, FreePair n B k b x t → touches G (f j) t := by
    intro j hj eq t ht
    by_cases inStack : ∃o,o<l ∧ a o/2=t
    · obtain ⟨o,ho,rfl⟩ := inStack
      apply (w j hj).2 _ ho
      apply Classical.byContradiction
      intro bad
      apply ht.2.1 (o-z i) (by omega)
      unfold b
      rw [show z i+(o-z i)=o by omega]
    exact every j hj t ⟨ht.1,fun o ho e => inStack ⟨o,ho,e⟩,ht.2.2⟩
  apply picks_mono (free_select (n:=n) (l:=B) (r:=k) (k:=k) b x (by omega) (by omega)) (Nat.le_refl _)
  exact fun t ht => ⟨⟨ht.1,ht.2.2⟩,see i hi rfl _ ht,see _ (step_lt hi) same.symm _ ht⟩
end WildCycles.Split
