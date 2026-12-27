import Assembly

/- A formulation with arbitrary locations for the double-coloured edges.
   All graph assumptions below are restricted to actual edges. -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace WildCycles.Labels
open Split

def Joint (n : Nat) (R B : Adj) (a b : Nat) :=
  a < n ∧ b < n ∧ a ≠ b ∧ R a b ∧ B a b

def NearPerfect (P : Nat → Prop) (E : Adj) : Prop :=
  ∀ a b, P a → P b → a ≠ b →
    (∃ x, P x ∧ E a x) ∨ ∃ x, P x ∧ E b x

/-- On K_n a matching is maximum exactly when at most one vertex is unmatched. -/
structure Legal (n : Nat) (R B : Adj) : Prop where
  redSymm : ∀ a b, a < n → b < n → a ≠ b → R a b → R b a
  blueSymm : ∀ a b, a < n → b < n → a ≠ b → B a b → B b a
  cover : ∀ a b, a < n → b < n → a ≠ b → R a b ∨ B a b
  matching : ∀ a b c, Joint n R B a b → Joint n R B a c → b = c
  maximum : NearPerfect (fun i => i < n) (Joint n R B)

def Forced (n s t : Nat) : Prop :=
  ∀ R B, Legal n R B → Has n s R ∨ Has n t B

def Least (s t n : Nat) : Prop :=
  Forced n s t ∧ ∀ l, l < n → ¬Forced l s t

variable {n k m s t a b : Nat} {R B E : Adj} {P : Nat → Prop}

structure Numbering (k : Nat) (P : Nat → Prop) (E : Adj) (f : Nat → Nat) : Prop where
  bound : ∀ i, i < k → P (f i)
  inj : ∀ i j, i < k → j < k → f i = f j → i = j
  pairing : ∀ i j, i < k → j < k → Wild i j → E (f i) (f j)

private theorem pairStep (sym : ∀ x y, E x y → E y x) (pa : P a) (pb : P b)
    (ab : E a b) (ne : a ≠ b) {g : Nat → Nat}
    (h : Numbering k (fun x => P x ∧ ¬(x = a ∨ x = b)) E g) :
    ∃ f, Numbering (k+2) P E f := by
  let f := fun i : Nat => if i = 0 then a else if i = 1 then b else g (i-2)
  have tail : ∀ i, 2 ≤ i → f i = g (i-2) := by
    intro i hi
    simp [f, show i ≠ 0 by omega, show i ≠ 1 by omega]
  have sep : ∀ i, 2 ≤ i → i < k+2 → f i ≠ a ∧ f i ≠ b := by
    intro i hi hk
    rw [tail i hi]
    have z := (h.bound (i-2) (by omega)).2
    exact ⟨fun e => z (.inl e), fun e => z (.inr e)⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with rfl|rfl|l
    · exact pa
    · exact pb
    · rw [tail i l]
      exact (h.bound _ (by omega)).1
  · intro i j hi hj eq
    rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with rfl|rfl|l <;>
      rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with rfl|rfl|r
    · rfl
    · exact (ne eq).elim
    · exact ((sep _ r hj).1 eq.symm).elim
    · exact (ne eq.symm).elim
    · rfl
    · exact ((sep _ r hj).2 eq.symm).elim
    · exact ((sep _ l hi).1 eq).elim
    · exact ((sep _ l hi).2 eq).elim
    · rw [tail i l, tail j r] at eq
      have := h.inj _ _ (by omega) (by omega) eq
      omega
  · intro i j hi hj wild
    unfold Wild at wild
    rcases (show (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (2 ≤ i ∧ 2 ≤ j) by omega)
      with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨l,r⟩
    · exact ab
    · exact sym _ _ ab
    · rw [tail i l, tail j r]
      exact h.pairing _ _ (by omega) (by omega) (by unfold Wild; omega)

private theorem number (sym : ∀ x y, E x y → E y x) (irr : ∀ x y, E x y → x ≠ y)
    (uniq : ∀ x y z, E x y → E x z → y = z) (pick : Picks k P)
    (near : NearPerfect P E) : ∃ f, Numbering k P E f := by
  induction k using Nat.strongRecOn generalizing P with
  | ind k ih =>
    by_cases small : k < 2
    · obtain ⟨f,h,u⟩ := pick
      exact ⟨f,h,u,by intro i j hi hj w; unfold Wild at w; omega⟩
    have pair : ∃ a b, P a ∧ P b ∧ E a b := by
      obtain ⟨f,h,u⟩ := pick
      have l := h 0 (by omega)
      have r := h 1 (by omega)
      rcases near _ _ l r (fun e => by have := u 0 1 (by omega) (by omega) e; omega)
        with ⟨x,p,e⟩|⟨x,p,e⟩
      · exact ⟨_,_,l,p,e⟩
      · exact ⟨_,_,r,p,e⟩
    obtain ⟨a,b,pa,pb,ab⟩ := pair
    let T := fun x => P x ∧ ¬(x = a ∨ x = b)
    have rest : Picks (k-2) T :=
      drop_set pick ((one_cover a).add (one_cover b)) (by omega)
    have keep : ∀ x y, T x → P y → E x y → T y := by
      intro x y tx py xy
      refine ⟨py,fun e => tx.2 ?_⟩
      rcases e with rfl|rfl
      · exact .inr (uniq _ _ _ (sym _ _ xy) ab)
      · exact .inl (uniq _ _ _ (sym _ _ xy) (sym _ _ ab))
    have rem : NearPerfect T E := by
      intro x y tx ty ne
      rcases near _ _ tx.1 ty.1 ne with ⟨z,p,e⟩|⟨z,p,e⟩
      · exact .inl ⟨z,keep _ _ tx p e,e⟩
      · exact .inr ⟨z,keep _ _ ty p e,e⟩
    obtain ⟨g,hg⟩ := ih (k-2) (by omega) rest rem
    have out := pairStep sym pa pb ab (irr _ _ ab) hg
    rwa [show k-2+2=k by omega] at out

private theorem incident (ha : a < n) (hb : b < n) (ne : a ≠ b) :
    mate a < n ∨ mate b < n := by
  unfold mate
  split <;> split <;> omega

theorem standard (G : Game n) : Legal n G.red G.blue := by
  refine ⟨fun a b _ _ _ => G.rsymm a b, fun a b _ _ _ => G.bsymm a b, G.cover, ?_, ?_⟩
  · intro a b c h j
    exact mate_unique ((G.both _ _ h.1 h.2.1 h.2.2.1).mp h.2.2.2)
      ((G.both _ _ j.1 j.2.1 j.2.2.1).mp j.2.2.2)
  · intro a b ha hb ne
    have help : ∀ i, i < n → mate i < n →
        ∃ x, x < n ∧ Joint n G.red G.blue i x := by
      intro i hi hm
      exact ⟨_,hm,hi,hm,(has_mate i).2,(G.both _ _ hi hm (has_mate i).2).mpr (has_mate i)⟩
    exact (incident ha hb ne).imp (help a ha) (help b hb)

private def pull (n : Nat) (f : Nat → Nat) (R : Adj) : Adj :=
  fun i j => i < n ∧ j < n ∧ i ≠ j ∧ R (f i) (f j)

private theorem push {f : Nat → Nat} (hf : ∀ i, i < n → f i < n)
    (u : ∀ i j, i < n → j < n → f i = f j → i = j)
    (h : Has n m (pull n f E)) : Has n m E := by
  obtain ⟨c⟩ := h
  exact ⟨⟨fun i => f (c.v i), c.long, fun i hi => hf _ (c.bound i hi),
    fun i j hi hj e => c.simple i j hi hj (u _ _ (c.bound _ hi) (c.bound _ hj) e),
    fun i hi => (c.link i hi).2.2.2⟩⟩

theorem equivalence : Forced n s t ↔ Forces n s t := by
  constructor
  · intro h G
    exact h G.red G.blue (standard G)
  intro h R B L
  have sym : ∀ x y, Joint n R B x y → Joint n R B y x := by
    rintro x y ⟨hx,hy,ne,r,b⟩
    exact ⟨hy,hx,ne.symm,L.redSymm _ _ hx hy ne r,L.blueSymm _ _ hx hy ne b⟩
  have picks : Picks n (fun i => i < n) := ⟨id,fun _ e => e,fun _ _ _ _ e => e⟩
  obtain ⟨f,lab⟩ := number sym (fun _ _ e => e.2.2.1) L.matching picks L.maximum
  have diff : ∀ i j, i < n → j < n → i ≠ j → f i ≠ f j :=
    fun i j hi hj ne e => ne (lab.inj _ _ hi hj e)
  have both : ∀ i j, i < n → j < n → i ≠ j →
      (pull n f R i j ∧ pull n f B i j ↔ Wild i j) := by
    intro i j hi hj ne
    constructor
    · intro u
      have e : Joint n R B (f i) (f j) :=
        ⟨lab.bound _ hi,lab.bound _ hj,diff _ _ hi hj ne,u.1.2.2.2,u.2.2.2.2⟩
      rcases incident hi hj ne with l|r
      · have z := lab.pairing _ _ hi l (has_mate i)
        have eq := lab.inj _ _ hj l (L.matching _ _ _ e z)
        rw [eq]
        exact has_mate i
      · have z := lab.pairing _ _ hj r (has_mate j)
        have eq := lab.inj _ _ hi r (L.matching _ _ _ (sym _ _ e) z)
        rw [eq]
        exact (has_mate j).symm
    · intro w
      obtain ⟨r,b⟩ := (lab.pairing _ _ hi hj w).2.2.2
      exact ⟨⟨hi,hj,ne,r⟩,hi,hj,ne,b⟩
  let G : Game n := {
    red := pull n f R
    blue := pull n f B
    rsymm := by
      rintro i j ⟨hi,hj,ne,r⟩
      exact ⟨hj,hi,ne.symm,L.redSymm _ _ (lab.bound _ hi) (lab.bound _ hj) (diff _ _ hi hj ne) r⟩
    bsymm := by
      rintro i j ⟨hi,hj,ne,b⟩
      exact ⟨hj,hi,ne.symm,L.blueSymm _ _ (lab.bound _ hi) (lab.bound _ hj) (diff _ _ hi hj ne) b⟩
    cover := by
      intro i j hi hj ne
      exact (L.cover _ _ (lab.bound _ hi) (lab.bound _ hj) (diff _ _ hi hj ne)).imp
        (fun r => ⟨hi,hj,ne,r⟩) (fun b => ⟨hi,hj,ne,b⟩)
    both := both }
  exact (h G).imp (push lab.bound lab.inj) (push lab.bound lab.inj)

theorem least_iff : Least s t n ↔ Exact s t n := by
  simp only [Least, Exact, equivalence]

#print axioms Labels.least_iff
end WildCycles.Labels
