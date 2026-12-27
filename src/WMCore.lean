/-
  Wild-matching Ramsey numbers for cycles.
  Lean 4, using only the standard distribution.

  Vertices are the natural numbers strictly below n. Wild pairs have labels
  (0,1), (2,3), ... . Relabeling puts any maximum matching in this form.
  No condition is imposed outside the vertex range or on loops. Cycles use
  distinct in-range vertices, so those entries cannot affect the statements.
-/
import Init

set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace WildCycles

def step (m i : Nat) : Nat := if i + 1 < m then i + 1 else 0

theorem step_lt {m i : Nat} (hi : i < m) : step m i < m := by
  unfold step
  split <;> omega

theorem step_ne {m i : Nat} (hm : 3 ≤ m) (hi : i < m) : step m i ≠ i := by
  unfold step
  split <;> omega

theorem step_twice_ne {m i : Nat} (hm : 3 ≤ m) (hi : i < m) :
    step m (step m i) ≠ i := by
  unfold step
  split <;> split <;> omega

theorem step_onto {m j : Nat} (hj : j < m) :
    ∃ i, i < m ∧ step m i = j := by
  by_cases hh : j = 0
  · exact ⟨m - 1, by omega, by unfold step; split <;> omega⟩
  · exact ⟨j - 1, by omega, by unfold step; split <;> omega⟩

abbrev Adj := Nat → Nat → Prop
def Wild (a b : Nat) : Prop := a / 2 = b / 2 ∧ a ≠ b

theorem mate_unique {a b c : Nat} (hab : Wild a b) (hac : Wild a c) :
    b = c := by
  unfold Wild at *
  omega

structure Game (n : Nat) where
  red : Adj
  blue : Adj
  rsymm : ∀ a b, red a b → red b a
  bsymm : ∀ a b, blue a b → blue b a
  cover : ∀ a b, a < n → b < n → a ≠ b → red a b ∨ blue a b
  both : ∀ a b, a < n → b < n → a ≠ b → (red a b ∧ blue a b ↔ Wild a b)

/-- A rooted oriented listing of a simple cycle. Chords are allowed. -/
structure Tour (n m : Nat) (E : Adj) where
  v : Nat → Nat
  long : 3 ≤ m
  bound : ∀ i, i < m → v i < n
  simple : ∀ i j, i < m → j < m → v i = v j → i = j
  link : ∀ i, i < m → E (v i) (v (step m i))

def Has (n m : Nat) (E : Adj) : Prop := Nonempty (Tour n m E)

def Forces (n s t : Nat) : Prop :=
  ∀ G : Game n, Has n s G.red ∨ Has n t G.blue

/-- Least forcing order, expressed without invoking an existence axiom. -/
def Exact (s t n : Nat) : Prop :=
  Forces n s t ∧ ∀ l, l < n → ¬ Forces l s t

def thirds (s : Nat) := (s + 2) / 3

def target (s t : Nat) :=
  t + thirds s - 1 + (if s = t ∧ s % 3 = 0 then 1 else 0)

def MainClaim : Prop :=
  ∀ s t : Nat, 4 ≤ s → s ≤ t → Exact s t (target s t)

variable {n m k s t : Nat} {E : Adj}

def Game.swap (G : Game n) : Game n where
  red := G.blue
  blue := G.red
  rsymm := G.bsymm
  bsymm := G.rsymm
  cover a b ha hb h := (G.cover a b ha hb h).symm
  both a b ha hb h := by rw [and_comm]; exact G.both a b ha hb h

def Game.cut (G : Game n) (le : k ≤ n) : Game k where
  red := G.red
  blue := G.blue
  rsymm := G.rsymm
  bsymm := G.bsymm
  cover a b ha hb h := G.cover a b (by omega) (by omega) h
  both a b ha hb h := G.both a b (by omega) (by omega) h

theorem Has.enlarge (h : Has k m E) (le : k ≤ n) : Has n m E := by
  obtain ⟨c⟩ := h
  exact ⟨⟨c.v, c.long, fun i hi => Nat.lt_of_lt_of_le (c.bound i hi) le,
    c.simple, c.link⟩⟩

theorem Forces.mono (h : Forces k s t) (le : k ≤ n) : Forces n s t := by
  intro G
  rcases h (G.cut le) with red | blue
  · exact Or.inl (red.enlarge le)
  · exact Or.inr (blue.enlarge le)

theorem Forces.flip (h : Forces n s t) : Forces n t s := by
  intro G
  exact (h G.swap).symm

theorem Tour.different (c : Tour n m E) {i : Nat} (hi : i < m) :
    c.v i ≠ c.v (step m i) :=
  fun h => step_ne c.long hi (c.simple i _ hi (step_lt hi) h).symm

theorem Tour.twoApart (c : Tour n m E) {i : Nat} (hi : i < m) :
    c.v i ≠ c.v (step m (step m i)) :=
  fun h => step_twice_ne c.long hi (c.simple i _ hi (step_lt (step_lt hi)) h).symm

/-- A sum over the indices [0,m). -/
def total : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | l+1, f => total l f + f l

theorem total_le {f g : Nat → Nat} (h : ∀ i, i < m → f i ≤ g i) :
    total m f ≤ total m g := by
  induction m with
  | zero => simp [total]
  | succ m ih =>
    rw [total, total]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h m (by omega))

theorem total_add (m : Nat) (f g : Nat → Nat) :
    total m (fun i => f i + g i) = total m f + total m g := by
  induction m with
  | zero => simp [total]
  | succ m ih => simp only [total, ih]; omega

theorem total_one (m : Nat) : total m (fun _ => 1) = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [total, ih]

theorem total_zero (f : Nat → Nat) (h : ∀ i, i < m → f i = 0) : total m f = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [total, ih (fun i hi => h i (by omega)), h m (by omega)]

theorem total_eq {f g : Nat → Nat} (h : ∀ i, i < m → f i = g i) :
    total m f = total m g :=
  Nat.le_antisymm (total_le fun i hi => Nat.le_of_eq (h i hi))
    (total_le fun i hi => Nat.le_of_eq (h i hi).symm)

theorem shift_total (m : Nat) (f : Nat → Nat) :
    total m (fun i => f (step m i)) = total m f := by
  have move : ∀ a, total a (fun i => f (i+1)) + f 0 = total a f + f a := by
    intro a
    induction a with
    | zero => simp [total]
    | succ a ih => simp only [total]; omega
  cases m with
  | zero => rfl
  | succ m =>
    have aux : total m (fun i => f (step (m+1) i)) = total m (fun i => f (i+1)) := by
      apply total_eq
      intro i hi
      simp only [step, if_pos (show i + 1 < m + 1 by omega)]
    rw [total, total, aux]
    have eq : step (m+1) m = 0 := by simp [step]
    rw [eq, move]

theorem single_unit (w : Nat → Nat) (hw : ∀ i, i < m → w i ≤ 1)
    (hu : ∀ i j, i < m → j < m → 0 < w i → 0 < w j → i = j) :
    total m w ≤ 1 := by
  induction m with
  | zero => simp [total]
  | succ m ih =>
    rw [total]
    by_cases last : w m = 0
    · rw [last, Nat.add_zero]
      exact ih (fun i hi => hw i (by omega)) (fun i j hi hj => hu i j (by omega) (by omega))
    · have h0 : total m w = 0 := by
        apply total_zero
        intro i hi
        by_cases pos : 0 < w i
        · have := hu i m (by omega) (by omega) pos (by omega)
          omega
        · omega
      rw [h0, Nat.zero_add]
      exact hw m (by omega)

/-- Each charged index uses a different label below k. -/
theorem capacity (w label : Nat → Nat) (hw : ∀ i, i < m → w i ≤ 1)
    (hb : ∀ i, i < m → 0 < w i → label i < k)
    (hi : ∀ i j, i < m → j < m → 0 < w i → 0 < w j → label i = label j → i = j) :
    total m w ≤ k := by
  induction k generalizing w with
  | zero =>
    have hz : total m w = 0 := by
      apply total_zero
      intro i h
      by_cases pos : 0 < w i
      · have := hb i h pos
        omega
      · omega
    omega
  | succ k ih =>
    let a := fun i => if label i = k then 0 else w i
    let b := fun i => if label i = k then w i else 0
    have ha : ∀ i, 0 < a i → 0 < w i ∧ label i ≠ k := by
      intro i; unfold a; split <;> omega
    have hb' : ∀ i, 0 < b i → 0 < w i ∧ label i = k := by
      intro i; unfold b; split <;> omega
    have lo : total m a ≤ k := by
      apply ih a
      · intro i h; have := hw i h; unfold a; split <;> omega
      · intro i h pos
        obtain ⟨pos', ne⟩ := ha i pos
        have := hb i h pos'
        omega
      · intro i j h h' pi pj eq
        exact hi i j h h' (ha i pi).1 (ha j pj).1 eq
    have up : total m b ≤ 1 := by
      apply single_unit
      · intro i h; have := hw i h; unfold b; split <;> omega
      · intro i j h h' pi pj
        exact hi i j h h' (hb' i pi).1 (hb' j pj).1 ((hb' i pi).2.trans (hb' j pj).2.symm)
    have decomp : total m w = total m a + total m b := by
      rw [← total_add]
      apply total_eq
      intro i _
      unfold a b
      split <;> omega
    omega

end WildCycles

set_option maxHeartbeats 2400000
namespace WildCycles
variable {n m k s t : Nat} {P : Nat → Prop} {E : Adj}

theorem Wild.symm {a b : Nat} (h : Wild a b) : Wild b a := ⟨h.1.symm, Ne.symm h.2⟩

/-- All ordinary edges incident with P are red. All others are blue. -/
def splitGame (n : Nat) (P : Nat → Prop) : Game n where
  red a b := P a ∨ P b ∨ Wild a b
  blue a b := (¬P a ∧ ¬P b) ∨ Wild a b
  rsymm a b h := by
    rcases h with ha|hb|w
    · exact Or.inr (Or.inl ha)
    · exact Or.inl hb
    · exact Or.inr (Or.inr w.symm)
  bsymm a b h := by
    rcases h with h|w
    · exact Or.inl h.symm
    · exact Or.inr w.symm
  cover a b _ _ _ := by
    by_cases ha : P a
    · exact Or.inl (Or.inl ha)
    by_cases hb : P b
    · exact Or.inl (Or.inr (Or.inl hb))
    exact Or.inr (Or.inl ⟨ha,hb⟩)
  both a b _ _ _ := by
    constructor
    · rintro ⟨r,h|w⟩
      · rcases r with ha|hb|w
        · exact False.elim (h.1 ha)
        · exact False.elim (h.2 hb)
        · exact w
      · exact w
    · exact fun w => ⟨Or.inr (Or.inr w), Or.inr w⟩

/-- A blue tour has no vertex in P. It would have two wild neighbours. -/
theorem blue_avoids (c : Tour n m (splitGame n P).blue) (i : Nat) (hi : i < m) :
    ¬ P (c.v i) := by
  intro hp
  obtain ⟨j,hj,rfl⟩ := step_onto hi
  rcases c.link j hj with h|w
  · exact h.2 hp
  rcases c.link _ hi with h'|w'
  · exact h'.1 hp
  exact c.twoApart hj (mate_unique w.symm w')

/-- Bound the length of a tour whose vertices have distinct bounded labels. -/
theorem labelled (c : Tour n m E) (lab : Nat → Nat)
    (bnd : ∀ i, i < m → lab (c.v i) < k)
    (inj : ∀ i j, i < m → j < m → lab (c.v i) = lab (c.v j) → c.v i = c.v j) :
    m ≤ k := by
  rw [← total_one m]
  exact capacity (fun _ => 1) (fun i => lab (c.v i)) (fun _ _ => Nat.le_refl _)
    (fun i h _ => bnd i h) (fun i j hi hj _ _ eq => c.simple i j hi hj (inj i j hi hj eq))

/-- Charge a red edge either to an endpoint in P or to its wild pair.
    The latter charges have distinct labels, and each is followed by P. -/
theorem red_count (c : Tour n m (splitGame n P).red)
    (lab : Nat → Nat)
    (bnd : ∀ a, a < n → P a → lab a < k)
    (inj : ∀ a b, a < n → b < n → P a → P b → lab a = lab b → a = b) :
    m ≤ 3*k ∧
    ∀ q : Nat, ∀ e : Nat → Nat,
      (∀ a b, a < n → b < n → ¬P a → ¬P b → Wild a b → e a < q) →
      (∀ a b, a < n → b < n → ¬P a → ¬P b → e a = e b → a / 2 = b / 2) →
      m ≤ 2*k+q := by
  classical
  let w := fun i => if P (c.v i) then 1 else 0
  let f := fun i => 1 - (w i + w (step m i))
  have small : total m w ≤ k := by
    have pos : ∀ i, 0 < w i → P (c.v i) := by
      intro i h
      by_cases hp : P (c.v i)
      · exact hp
      · simp [w,hp] at h
    apply capacity w (fun i => lab (c.v i))
    · intro i _; unfold w; split <;> omega
    · exact fun i hi h => bnd _ (c.bound i hi) (pos i h)
    · intro i j hi hj a b l
      exact c.simple i j hi hj (inj _ _ (c.bound i hi) (c.bound j hj) (pos i a) (pos j b) l)
  have length : m ≤ 2*total m w + total m f := by
    have le : total m (fun _ => 1) ≤ total m (fun i => (w i + w (step m i)) + f i) := by
      apply total_le
      intro i _; unfold f; omega
    rw [total_one, total_add, total_add, shift_total] at le
    omega
  have pair : ∀ i, i < m → 0 < f i →
      ¬P (c.v i) ∧ ¬P (c.v (step m i)) ∧ Wild (c.v i) (c.v (step m i)) := by
    intro i hi h
    unfold f at h
    have a : ¬P (c.v i) := by
      intro p
      have : w i = 1 := if_pos p
      omega
    have b : ¬P (c.v (step m i)) := by
      intro p
      have : w (step m i) = 1 := if_pos p
      omega
    exact ⟨a,b,((c.link i hi).resolve_left a).resolve_left b⟩
  have next : ∀ i, i < m → 0 < f i → P (c.v (step m (step m i))) := by
    intro i hi h
    obtain ⟨_,b,wild⟩ := pair i hi h
    rcases (c.link _ (step_lt hi)).resolve_left b with p|r
    · exact p
    · exact False.elim (c.twoApart hi (mate_unique wild.symm r))
  constructor
  · have le : total m f ≤ total m (fun i => w (step m (step m i))) := by
      apply total_le
      intro i hi
      by_cases h : 0 < f i
      · have : w (step m (step m i)) = 1 := if_pos (next i hi h)
        rw [this]; unfold f; omega
      · omega
    rw [shift_total m (fun i => w (step m i)), shift_total] at le
    omega
  · intro q e eb ei
    have le : total m f ≤ q := by
      apply capacity f (fun i => e (c.v i))
      · intro i _; unfold f; omega
      · intro i hi h
        obtain ⟨a,b,wild⟩ := pair i hi h
        exact eb _ _ (c.bound i hi) (c.bound _ (step_lt hi)) a b wild
      · intro i j hi hj pi pj eq
        obtain ⟨ai,_,wi⟩ := pair i hi pi
        obtain ⟨aj,bj,wj⟩ := pair j hj pj
        by_cases same : c.v i = c.v j
        · exact c.simple i j hi hj same
        have ww : Wild (c.v i) (c.v j) :=
          ⟨ei _ _ (c.bound i hi) (c.bound j hj) ai aj eq, same⟩
        have je := c.simple _ _ hj (step_lt hi) (mate_unique ww wi)
        subst j
        exact False.elim (bj (next i hi pi))
    omega

end WildCycles

set_option maxHeartbeats 2400000
namespace WildCycles
variable {n m k s t : Nat} {P : Nat → Prop} {E : Adj}

/-- The larger part is the initial interval of t - 1 vertices. -/
theorem ordinary_lower (hs : 3 ≤ s) (ht : s ≤ t) :
    ¬ Forces (t + thirds s - 2) s t := by
  let P := fun a => t - 1 ≤ a
  intro H
  rcases H (splitGame _ P) with yes|yes <;> obtain ⟨c⟩ := yes
  · have le := (red_count (k := thirds s - 1) c (fun a => a - (t-1))
      (by intro a ha p; unfold P at p; change a - (t-1) < thirds s - 1; unfold thirds at *; omega)
      (by intro a b _ _ p q eq; unfold P at p q; change a - (t-1) = b - (t-1) at eq; omega)).1
    unfold thirds at le
    omega
  · have le : t ≤ t-1 := by
      apply labelled c (fun a => a)
      · intro i hi
        have h := blue_avoids c i hi
        unfold P at h
        omega
      · exact fun _ _ _ _ h => h
    omega

/-- Split the first h pairs, leaving h - 1 full pairs in the large part. -/
theorem diagonal_lower (h : Nat) (hh : 1 ≤ h) :
    ¬ Forces (4*h - 1) (3*h) (3*h) := by
  let P := fun a => a < 2*h ∧ a%2 = 0
  intro H
  rcases H (splitGame _ P) with yes|yes <;> obtain ⟨c⟩ := yes
  · have le := (red_count (k := h) c (fun a => a/2)
      (by intro a _ ha; unfold P at ha; change a/2 < h; omega)
      (by intro a b _ _ ha hb eq; unfold P at ha hb; change a/2 = b/2 at eq; omega)).2
    have short := le (h-1) (fun a => if a < 2*h then a/2+h else a/2-h)
      (by intro a b ha hb na nb w; unfold P at na nb; unfold Wild at w; dsimp only; split <;> omega)
      (by
        intro a b ha hb na nb eq
        unfold P at na nb
        dsimp only at eq
        split at eq <;> split at eq <;> omega)
    omega
  · have le : 3*h ≤ 3*h-1 := by
      apply labelled c (fun a => if a < 2*h then a/2 else a-h)
      · intro i hi
        have := c.bound i hi
        split <;> omega
      · intro i j hi hj eq
        have ai := blue_avoids c i hi
        have aj := blue_avoids c j hj
        unfold P at ai aj
        split at eq <;> split at eq <;> omega
    omega

theorem lower (hs : 3 ≤ s) (ht : s ≤ t) (l : Nat) (hl : l < target s t) :
    ¬ Forces l s t := by
  intro H
  unfold target at hl
  split at hl
  · rename_i h
    have hs' : s = 3*(s/3) := by omega
    have h' : Forces (4*(s/3)-1) (3*(s/3)) (3*(s/3)) := by
      rw [← hs']
      have eq := h.1
      subst t
      apply H.mono
      unfold thirds at hl
      omega
    exact diagonal_lower (s/3) (by omega) h'
  · exact ordinary_lower hs ht (H.mono (by omega))

theorem exact_of_upper (hs : 3 ≤ s) (ht : s ≤ t) (up : Forces (target s t) s t) :
    Exact s t (target s t) := ⟨up,lower hs ht⟩

end WildCycles

namespace WildCycles
variable {n m k s t : Nat} {E : Adj}

/-- A tour with a wild closing edge, used to add one new pair. -/
def Rooted (n m : Nat) (E : Adj) : Prop :=
  ∃ c : Tour n m E, Wild (c.v (m-1)) (c.v 0)

noncomputable def legal (n m : Nat) (v : Nat → Nat) : Bool :=
  (List.range m).all fun i => decide (v i < n) &&
    (List.range m).all fun j => decide (v i = v j → i = j)

def shortTour (v : Nat → Nat) (h : legal n m v = true)
    (len : 3 ≤ m) (edges : ∀ i, i < m → E (v i) (v (step m i))) :
    Tour n m E := by
  simp only [legal, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq] at h
  exact ⟨v,len,fun i hi => (h i hi).1,fun i j hi hj => (h i hi).2 j hj,edges⟩

theorem Game.pair (G : Game n) {a b : Nat} (ha : a < n) (hb : b < n) (w : Wild a b) :
    G.red a b ∧ G.blue a b := (G.both a b ha hb w.2).mpr w

def v3 (a b c : Nat) (i : Nat) : Nat :=
  if i = 0 then a else if i = 1 then b else c
theorem cyc3 (a b c : Nat) (ok : legal n 3 (v3 a b c) = true)
    (h0 : E a b) (h1 : E b c) (h2 : E c a) :
    Has n 3 E := by
  refine ⟨shortTour (v3 a b c) ok (by decide) ?_⟩
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases cases with rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2

def v4 (a b c d : Nat) (i : Nat) : Nat :=
  if i = 0 then a else if i = 1 then b else if i = 2 then c else d
theorem cyc4 (a b c d : Nat) (ok : legal n 4 (v4 a b c d) = true)
    (h0 : E a b) (h1 : E b c) (h2 : E c d) (h3 : E d a) :
    Has n 4 E := by
  refine ⟨shortTour (v4 a b c d) ok (by decide) ?_⟩
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem root4 (a b c d : Nat) (ok : legal n 4 (v4 a b c d) = true)
    (endpoints : Wild d a)
    (h0 : E a b) (h1 : E b c) (h2 : E c d) (h3 : E d a) :
    Rooted n 4 E := by
  refine ⟨shortTour (v4 a b c d) ok (by decide) ?_, endpoints⟩
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3

def v5 (a b c d e : Nat) (i : Nat) : Nat :=
  if i = 0 then a else if i = 1 then b else if i = 2 then c else if i = 3 then d else e
theorem cyc5 (a b c d e : Nat) (ok : legal n 5 (v5 a b c d e) = true)
    (h0 : E a b) (h1 : E b c) (h2 : E c d) (h3 : E d e) (h4 : E e a) :
    Has n 5 E := by
  refine ⟨shortTour (v5 a b c d e) ok (by decide) ?_⟩
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

theorem root5 (a b c d e : Nat) (ok : legal n 5 (v5 a b c d e) = true)
    (endpoints : Wild e a)
    (h0 : E a b) (h1 : E b c) (h2 : E c d) (h3 : E d e) (h4 : E e a) :
    Rooted n 5 E := by
  refine ⟨shortTour (v5 a b c d e) ok (by decide) ?_, endpoints⟩
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

def v6 (a b c d e f : Nat) (i : Nat) : Nat :=
  if i = 0 then a else if i = 1 then b else if i = 2 then c else if i = 3 then d else if i = 4 then e else f
theorem cyc6 (a b c d e f : Nat) (ok : legal n 6 (v6 a b c d e f) = true)
    (h0 : E a b) (h1 : E b c) (h2 : E c d) (h3 : E d e) (h4 : E e f) (h5 : E f a) :
    Has n 6 E := by
  refine ⟨shortTour (v6 a b c d e f) ok (by decide) ?_⟩
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

end WildCycles

namespace WildCycles
variable {n m k s t a b : Nat} {G : Game n}

def mate (a : Nat) := if a%2 = 0 then a+1 else a-1

theorem has_mate (a : Nat) : Wild a (mate a) := by
  unfold Wild mate
  split <;> omega

theorem mate_back (a : Nat) : mate (mate a) = a :=
  mate_unique (has_mate (mate a)) (has_mate a).symm

theorem Game.otherwise (G : Game n) (ha : a < n) (hb : b < n) (ne : a ≠ b)
    (miss : ¬ G.blue a b) : G.red a b :=
  (G.cover _ _ ha hb ne).resolve_right miss
end WildCycles

namespace WildCycles
variable {n m k s t : Nat} {E : Adj} {G : Game n} {x i j : Nat}

def Tour.Out (c : Tour n m E) (x : Nat) : Prop :=
  x < n ∧ ∀ i, i < m → x ≠ c.v i

/-- Cut at i and j, put x after i, then traverse j,...,i+1 in reverse.
    The case i = j just inserts x into the original cycle. -/
def cutIndex (i j r : Nat) :=
  if r ≤ i then r else if r ≤ j+1 then i+j+2-r else r-1

theorem cut_lt {r : Nat} (ij : i ≤ j) (hj : j < m) (hr : r < m+1) (ne : r ≠ i+1) :
    cutIndex i j r < m := by
  unfold cutIndex
  split
  · omega
  · split <;> omega

theorem cut_inj {a b : Nat} (ij : i ≤ j) (ha : a ≠ i+1) (hb : b ≠ i+1)
    (eq : cutIndex i j a = cutIndex i j b) : a = b := by
  have rule : ∀ r, r ≠ i+1 →
      (r ≤ i ∧ cutIndex i j r = r) ∨
      (i+2 ≤ r ∧ r ≤ j+1 ∧ cutIndex i j r = i+j+2-r) ∨
      (j+1 < r ∧ cutIndex i j r = r-1) := by
    intro r hr
    unfold cutIndex
    split
    · omega
    · split <;> omega
  have := rule a ha
  have := rule b hb
  omega

theorem splice (c : Tour n m G.blue) (hx : c.Out x) (ij : i ≤ j) (hj : j < m)
    (left : G.blue (c.v i) x) (right : G.blue x (c.v j))
    (join : (i = j → G.blue x (c.v (step m j))) ∧
            (i < j → G.blue (c.v (step m i)) (c.v (step m j)))) :
    ∃ d : Tour n (m+1) G.blue, ∀ b, b < m → ∃ r, r < m+1 ∧ d.v r = c.v b := by
  let v := fun r => if r = i+1 then x else c.v (cutIndex i j r)
  have old : ∀ r, r ≠ i+1 → v r = c.v (cutIndex i j r) :=
    fun r hr => if_neg hr
  have first : ∀ r, r ≤ i → v r = c.v r := by
    intro r hr
    rw [old r (by omega)]
    simp only [cutIndex, if_pos hr]
  have middle : ∀ r, i+2 ≤ r → r ≤ j+1 → v r = c.v (i+j+2-r) := by
    intro r hr hr'
    rw [old r (by omega)]
    simp only [cutIndex, if_neg (show ¬r ≤ i by omega), if_pos hr']
  have last : ∀ r, j+1 < r → v r = c.v (r-1) := by
    intro r hr
    rw [old r (by omega)]
    simp only [cutIndex, if_neg (show ¬r ≤ i by omega), if_neg (show ¬r ≤ j+1 by omega)]
  have nxt : ∀ r, j+1 ≤ r → r < m+1 →
      v (step (m+1) r) = c.v (step m (r-1)) := by
    intro r rlo rhi
    by_cases h : r < m
    · rw [show step (m+1) r = r+1 by unfold step; split <;> omega,
        last (r+1) (by omega)]
      congr 1; unfold step; split <;> omega
    · rw [show step (m+1) r = 0 by unfold step; split <;> omega, first 0 (by omega)]
      congr 1; unfold step; split <;> omega
  have atX : v (i+1) = x := if_pos rfl
  have simple : ∀ a b, a < m+1 → b < m+1 → v a = v b → a = b := by
    intro a b ha hb eq
    by_cases aa : a = i+1
    · by_cases bb : b = i+1
      · omega
      rw [aa,atX,old b bb] at eq
      exact False.elim (hx.2 _ (cut_lt ij hj hb bb) eq)
    rw [old a aa] at eq
    by_cases bb : b = i+1
    · rw [bb,atX] at eq
      exact False.elim (hx.2 _ (cut_lt ij hj ha aa) eq.symm)
    rw [old b bb] at eq
    exact cut_inj ij aa bb (c.simple _ _ (cut_lt ij hj ha aa) (cut_lt ij hj hb bb) eq)
  have link : ∀ r, r < m+1 → G.blue (v r) (v (step (m+1) r)) := by
    intro r hr
    by_cases h : r < i
    · rw [show step (m+1) r = r+1 by unfold step; split <;> omega,
        first r (by omega), first (r+1) (by omega)]
      have e := c.link r (by omega)
      rw [show step m r = r+1 by unfold step; split <;> omega] at e
      exact e
    by_cases eq : r = i
    · rw [eq,show step (m+1) i = i+1 by unfold step; split <;> omega, first i (by omega), atX]
      exact left
    by_cases e : r = i+1
    · rw [e,atX]
      by_cases same : i = j
      · rw [nxt (i+1) (by omega) (by omega),show i+1-1 = j by omega]
        exact join.1 same
      · rw [show step (m+1) (i+1) = i+2 by unfold step; split <;> omega,
          middle (i+2) (by omega) (by omega), show i+j+2-(i+2) = j by omega]
        exact right
    by_cases mid : r < j+1
    · rw [show step (m+1) r = r+1 by unfold step; split <;> omega,
        middle r (by omega) (by omega),middle (r+1) (by omega) (by omega)]
      have f := c.link (i+j+2-(r+1)) (by omega)
      rw [show step m (i+j+2-(r+1)) = i+j+2-r by unfold step; split <;> omega] at f
      exact G.bsymm _ _ f
    rw [nxt r (by omega) hr]
    by_cases z : r = j+1
    · rw [middle r (by omega) (by omega),show i+j+2-r = step m i by unfold step; split <;> omega,
        show r-1 = j by omega]
      exact join.2 (by omega)
    rw [last r (by omega)]
    exact c.link _ (by omega)
  have bound : ∀ r, r < m+1 → v r < n := by
    intro r hr
    by_cases e : r = i+1
    · rw [e,atX]; exact hx.1
    · rw [old r e]; exact c.bound _ (cut_lt ij hj hr e)
  refine ⟨⟨v,Nat.le.step c.long,bound,simple,link⟩,?_⟩
  intro b hb
  change ∃ r, r < m+1 ∧ v r = c.v b
  by_cases a : b ≤ i
  · exact ⟨b,by omega,first _ a⟩
  by_cases b' : b ≤ j
  · refine ⟨i+j+2-b,by omega,?_⟩
    rw [middle _ (by omega) (by omega),show i+j+2-(i+j+2-b) = b by omega]
  · exact ⟨b+1,by omega,last _ (by omega)⟩

end WildCycles

namespace WildCycles
variable {n m k s t : Nat} {P Q : Nat → Prop} {E : Adj}

/-- A list of k distinct choices, or a list of k places covering a set. -/
def Picks (k : Nat) (P : Nat → Prop) : Prop :=
  ∃ f : Nat → Nat, (∀ i, i < k → P (f i)) ∧
    ∀ i j, i < k → j < k → f i = f j → i = j

def Covered (k : Nat) (P : Nat → Prop) : Prop :=
  ∃ f : Nat → Nat, ∀ x, P x → ∃ i, i < k ∧ f i = x

theorem pick_or_cover (k : Nat) (P : Nat → Prop) : Picks (k+1) P ∨ Covered k P := by
  induction k with
  | zero =>
    by_cases h : ∃ a, P a
    · obtain ⟨a,ha⟩ := h
      exact Or.inl ⟨fun _ => a,fun _ _ => ha,by intro i j hi hj _; omega⟩
    · exact Or.inr ⟨fun _ => 0,fun x hx => False.elim (h ⟨x,hx⟩)⟩
  | succ k ih =>
    rcases ih with a|b
    · obtain ⟨f,hf,inj⟩ := a
      by_cases existsNew : ∃ x, P x ∧ ∀ i, i < k+1 → f i ≠ x
      · obtain ⟨x,hx,new⟩ := existsNew
        let g := fun i => if i < k+1 then f i else x
        left
        refine ⟨g,?_,?_⟩
        · intro i hi
          unfold g
          split
          · exact hf i (by omega)
          · exact hx
        · intro i j hi hj eq
          unfold g at eq
          split at eq <;> split at eq
          · exact inj i j (by omega) (by omega) eq
          · exact False.elim (new i (by omega) eq)
          · exact False.elim (new j (by omega) eq.symm)
          · omega
      · right
        refine ⟨f,?_⟩
        intro x hx
        apply Classical.byContradiction
        exact fun h => existsNew ⟨x,hx,fun i hi eq => h ⟨i,hi,eq⟩⟩
    · obtain ⟨f,hf⟩ := b
      right
      refine ⟨f,?_⟩
      intro x hx
      obtain ⟨i,hi,eq⟩ := hf x hx
      exact ⟨i,by omega,eq⟩

theorem Covered.add (a : Covered m P) (b : Covered k Q) :
    Covered (m+k) (fun x => P x ∨ Q x) := by
  obtain ⟨f,hf⟩ := a
  obtain ⟨g,hg⟩ := b
  refine ⟨fun i => if i < m then f i else g (i-m),?_⟩
  intro x hx
  rcases hx with p|q
  · obtain ⟨i,hi,eq⟩ := hf x p
    exact ⟨i,by omega,(if_pos hi).trans eq⟩
  · obtain ⟨j,hj,eq⟩ := hg x q
    refine ⟨j+m,by omega,?_⟩
    dsimp only
    rw [if_neg (show ¬ j+m < m by omega),Nat.add_sub_cancel,eq]

theorem Covered.map (a : Covered m P) (f : Nat → Nat) :
    Covered m (fun x => ∃ j, P j ∧ f j = x) := by
  obtain ⟨g,hg⟩ := a
  refine ⟨fun i => f (g i),?_⟩
  rintro x ⟨j,hj,rfl⟩
  obtain ⟨i,hi,eq⟩ := hg j hj
  exact ⟨i,hi,congrArg f eq⟩

theorem Covered.miss (a : Covered m P) (h : m < n) :
    ∃ x, x < n ∧ ¬ P x := by
  obtain ⟨f,hf⟩ := a
  apply Classical.byContradiction
  intro none
  have hits : ∀ x, x < n → ∃ i, i < m ∧ f i = x := by
    intro x hx
    apply hf
    exact Classical.byContradiction (fun no => none ⟨x,hx,no⟩)
  let g := fun x => if hx : x < n then Classical.choose (hits x hx) else 0
  have spec : ∀ x, x < n → g x < m ∧ f (g x) = x := by
    intro x hx
    unfold g
    rw [dif_pos hx]
    exact Classical.choose_spec (hits x hx)
  have impossible : n ≤ m := by
    rw [← total_one n]
    apply capacity (fun _ => 1) g
    · intro _ _; omega
    · exact fun i hi _ => (spec i hi).1
    · intro i j hi hj _ _ eq
      exact (spec i hi).2.symm.trans ((congrArg f eq).trans (spec j hj).2)
  omega

theorem Tour.outsiders (c : Tour n m E) (hk : 1 ≤ k) (sz : m+k ≤ n) :
    Picks k c.Out := by
  have cv : Covered m (fun x => ∃ i, i < m ∧ c.v i = x) :=
    ⟨c.v,fun _ e => e⟩
  have alt := pick_or_cover (k-1) c.Out
  rw [show k-1+1 = k by omega] at alt
  rcases alt with a|b
  · exact a
  · obtain ⟨x,hx,miss⟩ := (cv.add b).miss (n:=n) (by omega)
    exact False.elim (miss (Or.inr ⟨hx,fun i hi eq => miss (Or.inl ⟨i,hi,eq.symm⟩)⟩))

theorem Tour.outside_cover (c : Tour n m E) (size : n ≤ m+k) : Covered k c.Out := by
  rcases pick_or_cover k c.Out with many|few
  · obtain ⟨f,hf,inj⟩ := many
    let a := fun i => if i < m then c.v i else f (i-m)
    have impossible : m+k+1 ≤ n := by
      rw [← total_one (m+k+1)]
      apply capacity (fun _ => 1) a
      · intro _ _; omega
      · intro i hi _
        unfold a
        split
        · exact c.bound i (by omega)
        · exact (hf (i-m) (by omega)).1
      · intro i j hi hj _ _ eq
        unfold a at eq
        split at eq <;> split at eq
        · exact c.simple i j (by omega) (by omega) eq
        · exact False.elim ((hf (j-m) (by omega)).2 i (by omega) eq.symm)
        · exact False.elim ((hf (i-m) (by omega)).2 j (by omega) eq)
        · have := inj (i-m) (j-m) (by omega) (by omega) eq
          omega
    omega
  · exact few

end WildCycles

namespace WildCycles
variable {n m k s t x i j : Nat} {G : Game n} {E : Adj}

/-- A blue cycle that admits no extension by one retaining its old vertices. -/
def Stuck (G : Game n) (c : Tour n m G.blue) : Prop :=
  ¬ ∃ d : Tour n (m+1) G.blue, ∀ b, b < m → ∃ r, r < m+1 ∧ d.v r = c.v b

def Mask (G : Game n) (c : Tour n m G.blue) (x i : Nat) : Prop :=
  i < m ∧ G.blue x (c.v i)

theorem step_inj (hi : i < m) (hj : j < m) (eq : step m i = step m j) : i = j := by
  unfold step at eq
  split at eq <;> split at eq <;> omega

theorem no_next (c : Tour n m G.blue) (stop : Stuck G c) (hx : c.Out x)
    (hi : Mask G c x i) : ¬ G.blue x (c.v (step m i)) := by
  intro b
  exact stop (splice c hx (Nat.le_refl i) hi.1 (G.bsymm _ _ hi.2) hi.2
    ⟨fun _ => b,fun h => False.elim (Nat.lt_irrefl _ h)⟩)

theorem no_bridge (c : Tour n m G.blue) (stop : Stuck G c) (hx : c.Out x)
    (hi : Mask G c x i) (hj : Mask G c x j) (ne : i ≠ j) :
    ¬ G.blue (c.v (step m i)) (c.v (step m j)) := by
  intro b
  by_cases a : i < j
  · exact stop (splice c hx (Nat.le_of_lt a) hj.1 (G.bsymm _ _ hi.2) hj.2
      ⟨fun e => False.elim (ne e),fun _ => b⟩)
  · exact stop (splice c hx (by omega : j ≤ i) hi.1 (G.bsymm _ _ hj.2) hi.2
      ⟨fun e => False.elim (ne e.symm),fun _ => G.bsymm _ _ b⟩)

theorem red_clique (hs : 3 ≤ s) (f : Nat → Nat)
    (hf : ∀ i, i < s → f i < n)
    (inj : ∀ i j, i < s → j < s → f i = f j → i = j)
    (adj : ∀ i j, i < s → j < s → i ≠ j → E (f i) (f j)) : Has n s E := by
  exact ⟨⟨f,hs,hf,inj,fun i hi => adj i _ hi (step_lt hi) (Ne.symm (step_ne hs hi))⟩⟩

theorem mask_bound (hs : 3 ≤ s) (no : ¬ Has n s G.red)
    (c : Tour n m G.blue) (stop : Stuck G c) (hx : c.Out x) :
    Covered (s-2) (Mask G c x) := by
  rcases pick_or_cover (s-2) (Mask G c x) with many|few
  · obtain ⟨f,hf,inj⟩ := many
    let a := fun i => c.v (step m (f i))
    have index : ∀ i, i < s-1 → f i < m := fun i hi => (hf i (by omega)).1
    have bd : ∀ i, i < s-1 → a i < n := fun i hi => c.bound _ (step_lt (index i hi))
    have fresh : ∀ i, i < s-1 → x ≠ a i := fun i hi => hx.2 _ (step_lt (index i hi))
    have unique : ∀ i j, i < s-1 → j < s-1 → a i = a j → i = j := by
      intro i j hi hj eq
      exact inj i j (by omega) (by omega) (step_inj (index i hi) (index j hj)
        (c.simple _ _ (step_lt (index i hi)) (step_lt (index j hj)) eq))
    have base : ∀ i, i < s-1 → G.red x (a i) := by
      intro i hi
      exact (G.cover _ _ hx.1 (bd i hi) (fresh i hi)).resolve_right
        (no_next c stop hx (hf i (by omega)))
    let v := fun i => if i < s-1 then a i else x
    exfalso
    apply no
    apply red_clique hs v
    · intro i hi
      unfold v; split
      · exact bd i (by omega)
      · exact hx.1
    · intro i j hi hj eq
      unfold v at eq
      split at eq <;> split at eq
      · exact unique i j (by omega) (by omega) eq
      · exact False.elim (fresh i (by omega) eq.symm)
      · exact False.elim (fresh j (by omega) eq)
      · omega
    · intro i j hi hj ne
      unfold v
      split <;> split
      · have diff : f i ≠ f j := fun eq => ne (inj i j (by omega) (by omega) eq)
        exact (G.cover _ _ (bd i (by omega)) (bd j (by omega))
          (fun eq => ne (unique i j (by omega) (by omega) eq))).resolve_right
          (no_bridge c stop hx (hf i (by omega)) (hf j (by omega)) diff)
      · exact G.rsymm _ _ (base i (by omega))
      · exact base j (by omega)
      · omega
  · exact few
end WildCycles

namespace WildCycles
variable {n m k d s t p : Nat} {G : Game n} {P : Nat → Prop}

/-- k bases. Use a whole matched pair after each of the first d bases
    and a single vertex after each remaining base. -/
def startAt (d i : Nat) := if i < d then 3*i else 2*i+d
def blockAt (d r : Nat) := if r < 3*d then r/3 else (r-d)/2

theorem block_index (hd : d ≤ k) (r : Nat) (hr : r < 2*k+d) :
    ∃ i, i < k ∧ blockAt d r = i ∧
      (r = startAt d i ∨ r = startAt d i+1 ∨ (i < d ∧ r = startAt d i+2)) := by
  by_cases a : r < 3*d
  · refine ⟨r/3,by omega,if_pos a,?_⟩
    rw [startAt,if_pos (show r/3 < d by omega)]
    omega
  · refine ⟨(r-d)/2,by omega,if_neg a,?_⟩
    rw [startAt,if_neg (show ¬(r-d)/2 < d by omega)]
    omega

theorem block_cycle (hd : d ≤ k) (hk : 2 ≤ k) (x y : Nat → Nat)
    (xb : ∀ i, i < k → x i < n)
    (xi : ∀ i j, i < k → j < k → x i = x j → i = j)
    (yb : ∀ i, i < k → 2*y i+1 < n)
    (yi : ∀ i j, i < k → j < k → y i = y j → i = j)
    (apart : ∀ i j, i < k → j < k → x i ≠ 2*y j ∧ x i ≠ 2*y j+1)
    (adj : ∀ i, i < k →
      G.red (x i) (2*y i) ∧ G.red (2*y i) (x (step k i)) ∧ G.red (2*y i+1) (x (step k i))) :
    Has n (2*k+d) G.red := by
  let v := fun r =>
    let i := blockAt d r
    if r = startAt d i then x i else if r = startAt d i+1 then 2*y i else 2*y i+1
  have v0 : ∀ i, i < k → v (startAt d i) = x i := by
    intro i hi
    have bi : blockAt d (startAt d i) = i := by
      unfold blockAt startAt
      by_cases a : i < d
      · rw [if_pos a,if_pos (by omega)]; omega
      · rw [if_neg a,if_neg (by omega)]; omega
    dsimp only [v]
    rw [bi,if_pos rfl]
  have v1 : ∀ i, i < k → v (startAt d i+1) = 2*y i := by
    intro i hi
    have bi : blockAt d (startAt d i+1) = i := by
      unfold blockAt startAt
      by_cases a : i < d
      · rw [if_pos a,if_pos (by omega)]; omega
      · rw [if_neg a,if_neg (by omega)]; omega
    dsimp only [v]
    rw [bi,if_neg (by omega),if_pos rfl]
  have v2 : ∀ i, i < d → v (startAt d i+2) = 2*y i+1 := by
    intro i hi
    have bi : blockAt d (startAt d i+2) = i := by
      unfold blockAt startAt
      rw [if_pos hi,if_pos (by omega)]; omega
    dsimp only [v]
    rw [bi,if_neg (by omega),if_neg (by omega)]
  have nxt : ∀ i, i < k → step (2*k+d) (startAt d i + (if i < d then 2 else 1)) =
      startAt d (step k i) := by
    intro i hi
    by_cases more : i+1 < k
    · rw [show step k i = i+1 by exact if_pos more]
      unfold startAt step
      by_cases r : i < d
      · rw [if_pos r,if_pos r,if_pos (by omega)]
        split <;> omega
      · rw [if_neg r,if_neg r,if_pos (by omega),if_neg (by omega)]
        omega
    · rw [show step k i = 0 by exact if_neg more]
      unfold startAt step
      by_cases r : i < d
      · rw [if_pos r,if_pos r,if_neg (by omega)]
        split <;> omega
      · rw [if_neg r,if_neg r,if_neg (by omega)]
        split <;> omega
  have bd : ∀ r, r < 2*k+d → v r < n := by
    intro r hr
    obtain ⟨i,hi,_,h⟩ := block_index hd r hr
    have := yb i hi
    rcases h with e|e|⟨a,e⟩
    · rw [e,v0 i hi]; exact xb i hi
    · rw [e,v1 i hi]; omega
    · rw [e,v2 i a]; omega
  have inj : ∀ r t, r < 2*k+d → t < 2*k+d → v r = v t → r = t := by
    intro r t hr ht eq
    obtain ⟨i,hi,_,a⟩ := block_index hd r hr
    obtain ⟨j,hj,_,b⟩ := block_index hd t ht
    have aij := apart i j hi hj
    have aji := apart j i hj hi
    rcases a with a|a|⟨ai,a⟩
    · rw [a,v0 i hi] at eq
      rcases b with b|b|⟨bj,b⟩
      · rw [b,v0 j hj] at eq
        rw [a,b,xi i j hi hj eq]
      · rw [b,v1 j hj] at eq; omega
      · rw [b,v2 j bj] at eq; omega
    · rw [a,v1 i hi] at eq
      rcases b with b|b|⟨bj,b⟩
      · rw [b,v0 j hj] at eq; omega
      · rw [b,v1 j hj] at eq
        rw [a,b,yi i j hi hj (by omega)]
      · rw [b,v2 j bj] at eq; omega
    · rw [a,v2 i ai] at eq
      rcases b with b|b|⟨bj,b⟩
      · rw [b,v0 j hj] at eq; omega
      · rw [b,v1 j hj] at eq; omega
      · rw [b,v2 j bj] at eq
        rw [a,b,yi i j hi hj (by omega)]
  refine ⟨⟨v,by omega,bd,inj,?_⟩⟩
  intro r hr
  obtain ⟨i,hi,_,a⟩ := block_index hd r hr
  obtain ⟨l,u,w⟩ := adj i hi
  have z := nxt i hi
  rcases a with a|a|⟨ai,a⟩
  · have one : startAt d i+1 < 2*k+d := by unfold startAt; split <;> omega
    rw [a,show step (2*k+d) (startAt d i) = startAt d i+1 from if_pos one,v0 i hi,v1 i hi]
    exact l
  · by_cases ai : i < d
    · have two : startAt d i+1+1 < 2*k+d := by unfold startAt; split <;> omega
      rw [a,show step (2*k+d) (startAt d i+1) = startAt d i+2 from if_pos two,v1 i hi,v2 i ai]
      have := yb i hi
      exact (G.pair (by omega) this (show Wild (2*y i) (2*y i+1) by unfold Wild; omega)).1
    · rw [if_neg ai] at z
      rw [a,z,v1 i hi,v0 _ (step_lt hi)]
      exact u
  · rw [if_pos ai] at z
    rw [a,z,v2 i ai,v0 _ (step_lt hi)]
    exact w

end WildCycles

namespace WildCycles
variable {n m k d s t p : Nat} {G : Game n} {P : Nat → Prop} {E : Adj}

/-- A subset of a list of m values misses at least one of p distinct objects. -/
theorem Covered.escape (a : Covered m P) (h : m < p) (f : Nat → Nat)
    (inj : ∀ i j, i < p → j < p → f i = f j → i = j) :
    ∃ i, i < p ∧ ¬ P (f i) := by
  obtain ⟨g,hg⟩ := a
  apply Classical.byContradiction
  intro none
  have hits : ∀ i, i < p → ∃ j, j < m ∧ g j = f i := fun i hi =>
    hg _ (Classical.byContradiction (fun no => none ⟨i,hi,no⟩))
  let l := fun i => if hi : i < p then Classical.choose (hits i hi) else 0
  have spec : ∀ i, i < p → l i < m ∧ g (l i) = f i := by
    intro i hi
    unfold l
    rw [dif_pos hi]
    exact Classical.choose_spec (hits i hi)
  have impossible : p ≤ m := by
    rw [← total_one p]
    apply capacity (fun _ => 1) l
    · intro _ _; omega
    · exact fun i hi _ => (spec i hi).1
    · intro i j hi hj _ _ eq
      exact inj i j hi hj ((spec i hi).2.symm.trans ((congrArg g eq).trans (spec j hj).2))
  omega

def InTour (c : Tour n m E) (x : Nat) : Prop :=
  ∃ i, i < m ∧ c.v i = x

def PairPool (p : Nat) (c : Tour n m E) : Prop :=
  Picks p (fun y => InTour c (2*y) ∧ InTour c (2*y+1))

theorem InTour.bd {c : Tour n m E} {x : Nat} (h : InTour c x) : x < n := by
  obtain ⟨i,hi,rfl⟩ := h
  exact c.bound i hi

theorem Tour.Out.ne {c : Tour n m E} {x y : Nat} (o : c.Out x) (h : InTour c y) : x ≠ y := by
  obtain ⟨i,hi,rfl⟩ := h
  exact o.2 i hi

theorem PairPool.grow {c : Tour n m E} {c' : Tour n (m+1) E} (pool : PairPool p c)
    (sub : ∀ i, i < m → ∃ j, j < m+1 ∧ c'.v j = c.v i) : PairPool p c' := by
  have lift : ∀ x, InTour c x → InTour c' x := by
    rintro x ⟨i,hi,rfl⟩
    exact sub i hi
  obtain ⟨f,hf,inj⟩ := pool
  exact ⟨f,fun i hi => ⟨lift _ (hf i hi).1,lift _ (hf i hi).2⟩,inj⟩

theorem greedy (k : Nat) (P : Nat → Nat → Prop)
    (fresh : ∀ i, i < k → ∀ g : Nat → Nat, ∃ a, P i a ∧ ∀ j, j < i → a ≠ g j) :
    ∃ g : Nat → Nat, (∀ i, i < k → P i (g i)) ∧
      ∀ i j, i < k → j < k → g i = g j → i = j := by
  induction k with
  | zero => exact ⟨fun _ => 0,by intro i hi; omega,by intro i j hi; omega⟩
  | succ k ih =>
    obtain ⟨g,hg,inj⟩ := ih (fun i hi => fresh i (by omega))
    obtain ⟨a,pa,ne⟩ := fresh k (by omega) g
    let f := fun i => if i < k then g i else a
    refine ⟨f,?_,?_⟩
    · intro i hi
      unfold f
      split
      · exact hg i (by omega)
      · rw [show i = k by omega]; exact pa
    · intro i j hi hj eq
      unfold f at eq
      split at eq <;> split at eq
      · exact inj i j (by omega) (by omega) eq
      · exact False.elim (ne i (by omega) eq.symm)
      · exact False.elim (ne j (by omega) eq)
      · omega

/-- A sufficient local condition, independent of how the starting ring was found. -/
theorem pool_cycle (c : Tour n m G.blue) (pool : PairPool p c)
    (hk : 2 ≤ k) (hd : d ≤ k) (space : m+k ≤ n)
    (r : Nat) (room : r+r+k ≤ p)
    (masks : ∀ x, c.Out x → Covered r (Mask G c x)) : Has n (2*k+d) G.red := by
  obtain ⟨x,hx,xi⟩ := c.outsiders (k:=k) (by omega) space
  obtain ⟨f,hf,inj⟩ := pool
  let Q := fun i y => InTour c (2*y) ∧ InTour c (2*y+1) ∧
    G.red (x i) (2*y) ∧ G.red (2*y) (x (step k i)) ∧ G.red (2*y+1) (x (step k i))
  have choices : ∀ i, i < k → ∀ g : Nat → Nat, ∃ a, Q i a ∧ ∀ j, j < i → a ≠ g j := by
    intro i hi g
    let pair := fun j => c.v j / 2
    have old : Covered i (fun b => ∃ j, j < i ∧ g j = b) := ⟨g,fun _ e => e⟩
    have left := (masks _ (hx i hi)).map pair
    have right := (masks _ (hx _ (step_lt hi))).map pair
    obtain ⟨l,hl,miss⟩ := ((left.add right).add old).escape (p:=p) (by omega) f inj
    obtain ⟨a,b⟩ := hf l hl
    have safe : ∀ u, (u = i ∨ u = step k i) → ∀ z, InTour c z → z / 2 = f l → G.red (x u) z := by
      intro u hu z hz half
      have hs := step_lt hi
      have out := hx u (by omega)
      apply (G.cover _ _ out.1 hz.bd (out.ne hz)).resolve_right
      intro blue
      obtain ⟨v,hv,rfl⟩ := hz
      apply miss
      left
      rcases hu with h|h
      · subst u; exact Or.inl ⟨v,⟨hv,blue⟩,half⟩
      · subst u; exact Or.inr ⟨v,⟨hv,blue⟩,half⟩
    refine ⟨f l,⟨a,b,safe _ (Or.inl rfl) _ a (by omega),
      G.rsymm _ _ (safe _ (Or.inr rfl) _ a (by omega)),
      G.rsymm _ _ (safe _ (Or.inr rfl) _ b (by omega))⟩,?_⟩
    exact fun j hj eq => miss (Or.inr ⟨j,hj,eq.symm⟩)
  obtain ⟨y,hy,yi⟩ := greedy k Q choices
  exact block_cycle (G:=G) hd hk x y (fun i hi => (hx i hi).1) xi
    (fun i hi => (hy i hi).2.1.bd) yi
    (fun i j hi hj => ⟨(hx i hi).ne (hy j hj).1,(hx i hi).ne (hy j hj).2.1⟩)
    (fun i hi => (hy i hi).2.2)

end WildCycles

namespace WildCycles
variable {n m k d s t p : Nat} {G : Game n} {P : Nat → Prop}


def GapApart (d i a j b : Nat) : Prop :=
  a ≠ b ∧ (j < d → a ≠ mate b) ∧ (i < d → b ≠ mate a)

theorem GapApart.flip {i a j b : Nat} (h : GapApart d i a j b) : GapApart d j b i a :=
  ⟨Ne.symm h.1,h.2.2,h.2.1⟩

theorem choose_mixed (k d : Nat) (P : Nat → Nat → Prop)
    (fresh : ∀ i, i < k → ∀ g : Nat → Nat, ∃ a, P i a ∧ ∀ j, j < i → GapApart d i a j (g j)) :
    ∃ g : Nat → Nat, (∀ i, i < k → P i (g i)) ∧
      ∀ i j, i < k → j < k → i ≠ j → GapApart d i (g i) j (g j) := by
  induction k with
  | zero => exact ⟨fun _ => 0,by intro i hi; omega,by intro i j hi; omega⟩
  | succ k ih =>
    obtain ⟨g,hg,inj⟩ := ih (fun i hi => fresh i (by omega))
    obtain ⟨a,pa,ne⟩ := fresh k (by omega) g
    let f := fun i => if i < k then g i else a
    refine ⟨f,?_,?_⟩
    · intro i hi
      unfold f
      split
      · exact hg i (by omega)
      · rw [show i = k by omega]; exact pa
    · intro i j hi hj diff
      unfold f
      split <;> split
      · exact inj i j (by omega) (by omega) diff
      · rw [show j = k by omega]
        exact (ne i (by omega)).flip
      · rw [show i = k by omega]
        exact ne j (by omega)
      · omega

/-- Singletons need no reservation of their unused mates. -/
theorem mixed_blocks (hd : d ≤ k) (hk : 2 ≤ k) (x y : Nat → Nat)
    (xb : ∀ i, i < k → x i < n)
    (xi : ∀ i j, i < k → j < k → x i = x j → i = j)
    (yb : ∀ i, i < k → y i < n ∧ (i < d → mate (y i) < n))
    (yi : ∀ i j, i < k → j < k → i ≠ j → GapApart d i (y i) j (y j))
    (apart : ∀ i j, i < k → j < k → x i ≠ y j ∧ (j < d → x i ≠ mate (y j)))
    (adj : ∀ i, i < k →
      G.red (x i) (y i) ∧ (d ≤ i → G.red (y i) (x (step k i))) ∧ (i < d → G.red (mate (y i)) (x (step k i)))) :
    Has n (2*k+d) G.red := by
  let v := fun r =>
    let i := blockAt d r
    if r = startAt d i then x i else if r = startAt d i+1 then y i else mate (y i)
  have v0 : ∀ i, i < k → v (startAt d i) = x i := by
    intro i hi
    have bi : blockAt d (startAt d i) = i := by
      unfold blockAt startAt
      by_cases a : i < d
      · rw [if_pos a,if_pos (by omega)]; omega
      · rw [if_neg a,if_neg (by omega)]; omega
    dsimp only [v]
    rw [bi,if_pos rfl]
  have v1 : ∀ i, i < k → v (startAt d i+1) = y i := by
    intro i hi
    have bi : blockAt d (startAt d i+1) = i := by
      unfold blockAt startAt
      by_cases a : i < d
      · rw [if_pos a,if_pos (by omega)]; omega
      · rw [if_neg a,if_neg (by omega)]; omega
    dsimp only [v]
    rw [bi,if_neg (by omega),if_pos rfl]
  have v2 : ∀ i, i < d → v (startAt d i+2) = mate (y i) := by
    intro i hi
    have bi : blockAt d (startAt d i+2) = i := by
      unfold blockAt startAt
      rw [if_pos hi,if_pos (by omega)]; omega
    dsimp only [v]
    rw [bi,if_neg (by omega),if_neg (by omega)]
  have nxt : ∀ i, i < k → step (2*k+d) (startAt d i + (if i < d then 2 else 1)) =
      startAt d (step k i) := by
    intro i hi
    by_cases more : i+1 < k
    · rw [show step k i = i+1 by exact if_pos more]
      unfold startAt step
      by_cases r : i < d
      · rw [if_pos r,if_pos r,if_pos (by omega)]
        split <;> omega
      · rw [if_neg r,if_neg r,if_pos (by omega),if_neg (by omega)]
        omega
    · rw [show step k i = 0 by exact if_neg more]
      unfold startAt step
      by_cases r : i < d
      · rw [if_pos r,if_pos r,if_neg (by omega)]
        split <;> omega
      · rw [if_neg r,if_neg r,if_neg (by omega)]
        split <;> omega
  have bd : ∀ r, r < 2*k+d → v r < n := by
    intro r hr
    obtain ⟨i,hi,_,h⟩ := block_index hd r hr
    have := yb i hi
    have lab := (has_mate (y i)).1
    rcases h with e|e|⟨a,e⟩
    · rw [e,v0 i hi]; exact xb i hi
    · rw [e,v1 i hi]; exact (yb i hi).1
    · rw [e,v2 i a]; exact (yb i hi).2 a
  have inj : ∀ r t, r < 2*k+d → t < 2*k+d → v r = v t → r = t := by
    intro r t hr ht eq
    obtain ⟨i,hi,_,a⟩ := block_index hd r hr
    obtain ⟨j,hj,_,b⟩ := block_index hd t ht
    have uniq : y i = y j → i = j := by
      intro e
      exact Classical.byContradiction (fun h => (yi i j hi hj h).1 e)
    have ne1 : j < d → y i ≠ mate (y j) := by
      intro h
      by_cases same : i = j
      · rw [same]; exact (has_mate (y j)).2
      · exact (yi i j hi hj same).2.1 h
    have ne2 : i < d → mate (y i) ≠ y j := by
      intro h
      by_cases same : i = j
      · rw [same]; exact Ne.symm (has_mate (y j)).2
      · exact Ne.symm ((yi i j hi hj same).2.2 h)
    have aij := apart i j hi hj
    have aji := apart j i hj hi
    rcases a with a|a|⟨ai,a⟩
    · rw [a,v0 i hi] at eq
      rcases b with b|b|⟨bj,b⟩
      · rw [b,v0 j hj] at eq
        rw [a,b,xi i j hi hj eq]
      · rw [b,v1 j hj] at eq; omega
      · rw [b,v2 j bj] at eq; exact False.elim (aij.2 bj eq)
    · rw [a,v1 i hi] at eq
      rcases b with b|b|⟨bj,b⟩
      · rw [b,v0 j hj] at eq; omega
      · rw [b,v1 j hj] at eq
        rw [a,b,uniq eq]
      · rw [b,v2 j bj] at eq; exact False.elim (ne1 bj eq)
    · rw [a,v2 i ai] at eq
      rcases b with b|b|⟨bj,b⟩
      · rw [b,v0 j hj] at eq; exact False.elim (aji.2 ai eq.symm)
      · rw [b,v1 j hj] at eq; exact False.elim (ne2 ai eq)
      · rw [b,v2 j bj] at eq
        have same := congrArg mate eq
        rw [mate_back,mate_back] at same
        rw [a,b,uniq same]
  refine ⟨⟨v,by omega,bd,inj,?_⟩⟩
  intro r hr
  obtain ⟨i,hi,_,a⟩ := block_index hd r hr
  obtain ⟨l,u,w⟩ := adj i hi
  have z := nxt i hi
  rcases a with a|a|⟨ai,a⟩
  · have one : startAt d i+1 < 2*k+d := by unfold startAt; split <;> omega
    rw [a,show step (2*k+d) (startAt d i) = startAt d i+1 from if_pos one,v0 i hi,v1 i hi]
    exact l
  · by_cases ai : i < d
    · have two : startAt d i+1+1 < 2*k+d := by unfold startAt; split <;> omega
      rw [a,show step (2*k+d) (startAt d i+1) = startAt d i+2 from if_pos two,v1 i hi,v2 i ai]
      have := yb i hi
      have lab := (has_mate (y i)).1
      exact (G.pair (yb i hi).1 ((yb i hi).2 ai) (has_mate (y i))).1
    · rw [if_neg ai] at z
      rw [a,z,v1 i hi,v0 _ (step_lt hi)]
      exact u (by omega)
  · rw [if_pos ai] at z
    rw [a,z,v2 i ai,v0 _ (step_lt hi)]
    exact w ai

end WildCycles

namespace WildCycles
variable {n m k d s t r i x y : Nat} {G : Game n} {P : Nat → Prop}

theorem Covered.erase (C : Covered k P) (hx : P x) :
    Covered (k-1) (fun z => P z ∧ z ≠ x) := by
  obtain ⟨f,hf⟩ := C
  obtain ⟨j,hj,e⟩ := hf x hx
  refine ⟨fun i => if i < j then f i else f (i+1),?_⟩
  rintro z ⟨h,ne⟩
  obtain ⟨i,hi,eq⟩ := hf z h
  by_cases a : i < j
  · exact ⟨i,by omega,(if_pos a).trans eq⟩
  have b : i ≠ j := by intro h'; subst i; exact ne (eq.symm.trans e)
  refine ⟨i-1,by omega,?_⟩
  dsimp only
  rw [if_neg (by omega),show i-1+1=i by omega,eq]

def PairedRing (c : Tour n m G.blue) : Prop := ∀ j, j < m → mate (c.v j) < n

/-- A forbidden start for the last attachment. A wild spoke from y to w
    charges w itself, because a segment cannot finish at the outside base y. -/
def rightVeto (y w : Nat) : Nat := if mate w = y then w else mate w

theorem choose_pair (c : Tour n m G.blue) (H : PairedRing (G:=G) c)
    (size : n ≤ m+k) (hk : 2 ≤ k) (hx : c.Out x) (hy : c.Out y) (xy : x ≠ y)
    (left : Covered r (Mask G c x)) (right : Covered r (Mask G c y))
    (room : r+r+(k-2)+(i+i) < m) (g : Nat → Nat) :
    ∃ a, InTour c a ∧ InTour c (mate a) ∧ G.red x a ∧ G.red (mate a) y ∧
      ∀ j, j < i → a ≠ g j ∧ a ≠ mate (g j) ∧ g j ≠ mate a := by
  have rest := ((c.outside_cover size).erase hx).erase (x:=y) ⟨hy,Ne.symm xy⟩
  have used : Covered i (fun b => ∃ j, j < i ∧ g j = b) := ⟨g,fun _ e => e⟩
  have ban := (((left.map c.v).add (right.map (fun j => rightVeto y (c.v j)))).add
    (rest.map mate)).add (used.add (used.map mate))
  obtain ⟨l,hl,miss⟩ := ban.escape (p:=m) (by omega) c.v c.simple
  have a : InTour c (c.v l) := ⟨l,hl,rfl⟩
  have edge : ¬ G.blue x (c.v l) := fun blue =>
    miss (Or.inl (Or.inl (Or.inl ⟨l,⟨hl,blue⟩,rfl⟩)))
  have veto : ∀ j, Mask G c y j → rightVeto y (c.v j) ≠ c.v l :=
    fun j hj eq => miss (Or.inl (Or.inl (Or.inr ⟨j,hj,eq⟩)))
  have valid := H l hl
  have both := (G.pair a.bd valid (has_mate (c.v l))).2
  have notX : mate (c.v l) ≠ x := by
    intro e
    rw [e] at both
    exact edge (G.bsymm _ _ both)
  have notY : mate (c.v l) ≠ y := by
    intro e
    rw [e] at both
    exact veto l ⟨hl,G.bsymm _ _ both⟩ (if_pos e)
  have b : InTour c (mate (c.v l)) := by
    apply Classical.byContradiction
    intro no
    have away : c.Out (mate (c.v l)) := ⟨valid,fun j hj eq => no ⟨j,hj,eq.symm⟩⟩
    exact miss (Or.inl (Or.inr ⟨mate (c.v l),⟨⟨away,notX⟩,notY⟩,mate_back _⟩))
  refine ⟨c.v l,a,b,G.otherwise hx.1 a.bd (hx.ne a) edge,?_,?_⟩
  · apply G.rsymm
    apply G.otherwise hy.1 valid (Ne.symm notY)
    intro blue
    obtain ⟨j,hj,e⟩ := b
    apply veto j ⟨hj,by rw [e]; exact blue⟩
    rw [rightVeto,e,mate_back,if_neg (Ne.symm (hy.ne a))]
  · intro j hj
    have old : c.v l ≠ mate (g j) :=
      fun e => miss (Or.inr (Or.inr ⟨g j,⟨j,hj,rfl⟩,e.symm⟩))
    refine ⟨fun e => miss (Or.inr (Or.inl ⟨j,hj,e.symm⟩)),old,?_⟩
    intro e
    apply old
    rw [e,mate_back]

theorem choose_single (c : Tour n m G.blue) (hx : c.Out x) (hy : c.Out y)
    (left : Covered r (Mask G c x)) (right : Covered r (Mask G c y))
    (room : r+r+i+d < m) (g : Nat → Nat) :
    ∃ a, InTour c a ∧ G.red x a ∧ G.red a y ∧
      ∀ j, j < i → a ≠ g j ∧ (j < d → a ≠ mate (g j)) := by
  have used : Covered i (fun b => ∃ j, j < i ∧ g j = b) := ⟨g,fun _ e => e⟩
  have mates : Covered d (fun b => ∃ j, j < d ∧ mate (g j) = b) :=
    ⟨fun j => mate (g j),fun _ e => e⟩
  have ban := (((left.map c.v).add (right.map c.v)).add used).add mates
  obtain ⟨l,hl,miss⟩ := ban.escape room c.v c.simple
  have a : InTour c (c.v l) := ⟨l,hl,rfl⟩
  refine ⟨c.v l,a,G.otherwise hx.1 a.bd (hx.ne a) ?_,
    G.rsymm _ _ (G.otherwise hy.1 a.bd (hy.ne a) ?_),?_⟩
  · exact fun blue => miss (Or.inl (Or.inl (Or.inl ⟨l,⟨hl,blue⟩,rfl⟩)))
  · exact fun blue => miss (Or.inl (Or.inl (Or.inr ⟨l,⟨hl,blue⟩,rfl⟩)))
  · intro j hj
    exact ⟨fun e => miss (Or.inl (Or.inr ⟨j,hj,e.symm⟩)),
      fun h e => miss (Or.inr ⟨j,h,e.symm⟩)⟩

/-- A sufficient condition for any specified order of the outside bases. -/
theorem sparse_subset {q : Nat} (c : Tour n m G.blue) (H : PairedRing (G:=G) c)
    (size : n = m+q) (take : k≤q) (hk : 2 ≤ k) (hd : d ≤ k)
    (masks : ∀ z, c.Out z → Covered r (Mask G c z))
    (pairs : r+r+q+2*d ≤ m+3) (singles : d < k → r+r+k+d ≤ m) :
    Has n (2*k+d) G.red := by
  obtain ⟨x,hx,xi⟩ := c.outsiders (k:=k) (by omega) (by omega)
  let Q := fun i y => InTour c y ∧ (i < d → InTour c (mate y)) ∧ G.red (x i) y ∧
    (d ≤ i → G.red y (x (step k i))) ∧ (i < d → G.red (mate y) (x (step k i)))
  have fresh : ∀ i, i < k → ∀ g : Nat → Nat, ∃ a, Q i a ∧ ∀ j, j < i → GapApart d i a j (g j) := by
    intro i hi g
    have il := hx i hi
    have ih := step_lt hi
    have ir := hx _ ih
    have diff : x i ≠ x (step k i) := by
      intro eq
      have u := xi i _ hi ih eq
      unfold step at u
      split at u <;> omega
    by_cases dbl : i < d
    · obtain ⟨a,la,lb,e,f,sep⟩ := choose_pair (i:=i) (k:=q) c H (by omega : n ≤ m+q) (by omega) il ir diff
        (masks _ il) (masks _ ir) (by omega) g
      refine ⟨a,⟨la,fun _ => lb,e,fun h => False.elim (by omega),fun _ => f⟩,?_⟩
      intro j hj
      obtain ⟨q,w,v⟩ := sep j hj
      exact ⟨q,fun _ => w,fun _ => v⟩
    · have enough := singles (by omega)
      obtain ⟨a,la,e,f,sep⟩ := choose_single (i:=i) (d:=d) c il ir
        (masks _ il) (masks _ ir) (by omega) g
      refine ⟨a,⟨la,fun h => False.elim (dbl h),e,fun _ => f,fun h => False.elim (dbl h)⟩,?_⟩
      intro j hj
      exact ⟨(sep j hj).1,(sep j hj).2,fun h => False.elim (dbl h)⟩
  obtain ⟨y,hy,yi⟩ := choose_mixed k d Q fresh
  refine mixed_blocks hd hk x y (fun i hi => (hx i hi).1) xi ?_ yi ?_ (fun i hi => (hy i hi).2.2)
  · intro i hi
    exact ⟨(hy i hi).1.bd,fun e => ((hy i hi).2.1 e).bd⟩
  · intro i j hi hj
    exact ⟨(hx i hi).ne (hy j hj).1,fun e => (hx i hi).ne ((hy j hj).2.1 e)⟩

/-- A sufficient condition for any specified order of the outside bases. -/
theorem sparse_ring (c : Tour n m G.blue) (H : PairedRing (G:=G) c)
    (size : n = m+k) (hk : 2 ≤ k) (hd : d ≤ k)
    (masks : ∀ z, c.Out z → Covered r (Mask G c z))
    (pairs : r+r+k+2*d ≤ m+3) (singles : d < k → r+r+k+d ≤ m) :
    Has n (2*k+d) G.red := by
  exact sparse_subset c H size (Nat.le_refl _) hk hd masks pairs singles

end WildCycles

namespace WildCycles
variable {n m k a b c d x y z u v w : Nat} {G : Game n} {P : Nat → Prop} {C : Tour n m G.blue}

theorem sixOK {a b c d e f : Nat}
    (lima : a < n) (limb : b < n) (limc : c < n) (limd : d < n) (lime : e < n) (limf : f < n)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e) (af : a ≠ f)
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e) (bf : b ≠ f) (cd : c ≠ d)
    (ce : c ≠ e) (cf : c ≠ f) (de : d ≠ e) (df : d ≠ f) (ef : e ≠ f) :
    legal n 6 (v6 a b c d e f) = true := by
  have cases : ∀ i : Nat, i < 6 → i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by
    intro i hi; omega
  simp only [legal,List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
  intro i hi
  constructor
  · rcases cases i hi with rfl|rfl|rfl|rfl|rfl|rfl
    · exact lima
    · exact limb
    · exact limc
    · exact limd
    · exact lime
    · exact limf
  · intro j hj eq
    rcases cases i hi with rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases cases j hj with rfl|rfl|rfl|rfl|rfl|rfl
    · rfl
    · exact False.elim (ab eq)
    · exact False.elim (ac eq)
    · exact False.elim (ad eq)
    · exact False.elim (ae eq)
    · exact False.elim (af eq)
    · exact False.elim (ab eq.symm)
    · rfl
    · exact False.elim (bc eq)
    · exact False.elim (bd eq)
    · exact False.elim (be eq)
    · exact False.elim (bf eq)
    · exact False.elim (ac eq.symm)
    · exact False.elim (bc eq.symm)
    · rfl
    · exact False.elim (cd eq)
    · exact False.elim (ce eq)
    · exact False.elim (cf eq)
    · exact False.elim (ad eq.symm)
    · exact False.elim (bd eq.symm)
    · exact False.elim (cd eq.symm)
    · rfl
    · exact False.elim (de eq)
    · exact False.elim (df eq)
    · exact False.elim (ae eq.symm)
    · exact False.elim (be eq.symm)
    · exact False.elim (ce eq.symm)
    · exact False.elim (de eq.symm)
    · rfl
    · exact False.elim (ef eq)
    · exact False.elim (af eq.symm)
    · exact False.elim (bf eq.symm)
    · exact False.elim (cf eq.symm)
    · exact False.elim (df eq.symm)
    · exact False.elim (ef eq.symm)
    · rfl

/-- Four distinct arguments cannot all occur on a list of length three. -/
theorem Covered.exhaust3 (q : Covered 3 P) (pa : P a) (pb : P b) (pc : P c)
    (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) (pd : P d) : d = a ∨ d = b ∨ d = c := by
  obtain ⟨f,h⟩ := ((q.erase pa).erase (x:=b) ⟨pb,Ne.symm ab⟩).erase
    (x:=c) ⟨⟨pc,Ne.symm ac⟩,Ne.symm bc⟩
  apply Classical.byContradiction
  intro no
  obtain ⟨i,hi,_⟩ := h d ⟨⟨⟨pd,by omega⟩,by omega⟩,by omega⟩
  omega

theorem Covered.spare (q : Covered 4 P) (pa : P a) (pb : P b) (pc : P c)
    (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) (pu : P u) (pv : P v)
    (ua : u ≠ a) (ub : u ≠ b) (uc : u ≠ c) (va : v ≠ a) (vb : v ≠ b) (vc : v ≠ c) : u = v := by
  obtain ⟨f,h⟩ := ((q.erase pa).erase (x:=b) ⟨pb,Ne.symm ab⟩).erase
    (x:=c) ⟨⟨pc,Ne.symm ac⟩,Ne.symm bc⟩
  obtain ⟨i,hi,e⟩ := h u ⟨⟨⟨pu,ua⟩,ub⟩,uc⟩
  obtain ⟨j,hj,g⟩ := h v ⟨⟨⟨pv,va⟩,vb⟩,vc⟩
  exact e.symm.trans ((congrArg f (show i = j by omega)).trans g)

def Spoke (G : Game n) (C : Tour n m G.blue) (x v : Nat) := InTour C v ∧ G.blue x v

theorem spokes_cov (C : Tour n m G.blue) (mask : Covered k (Mask G C x)) :
    Covered k (Spoke G C x) := by
  obtain ⟨f,h⟩ := mask.map C.v
  refine ⟨f,?_⟩
  rintro v ⟨⟨i,hi,rfl⟩,blue⟩
  exact h _ ⟨i,⟨hi,blue⟩,rfl⟩

/-- A red-only clique of successors, with x as one extra clique vertex. -/
structure Fan (G : Game n) (C : Tour n m G.blue) (x y : Nat) (P : Nat → Prop) : Prop where
  size : n = m+2
  hx : C.Out x
  hy : C.Out y
  diff : x ≠ y
  paired : PairedRing (G:=G) C
  inC : ∀ a, P a → InTour C a
  base : ∀ a, P a → ¬ G.blue x a
  edge : ∀ a b, P a → P b → a ≠ b → ¬ G.blue a b
  no : ¬ Has n 6 G.red

theorem make_fan (size : n = m+2) (H : PairedRing (G:=G) C) (stop : Stuck G C)
    (no : ¬ Has n 6 G.red) (hx : C.Out x) (many : Picks k (Mask G C x)) :
    ∃ y P, Fan G C x y P ∧ Picks k P := by
  obtain ⟨p,hp,ip⟩ := C.outsiders (k:=2) (by omega) (by omega)
  have ex : ∃ y, C.Out y ∧ x ≠ y := by
    by_cases h : x = p 0
    · exact ⟨p 1,hp 1 (by omega),fun e => by
        have := ip 0 1 (by omega) (by omega) (h.symm.trans e); omega⟩
    · exact ⟨p 0,hp 0 (by omega),h⟩
  obtain ⟨y,hy,xy⟩ := ex
  obtain ⟨f,hf,inj⟩ := many
  let g := fun i => C.v (step m (f i))
  have hg : ∀ i, i < k → step m (f i) < m := fun i hi => step_lt (hf i hi).1
  let A := fun a => ∃ i, i < k ∧ g i = a
  refine ⟨y,A,⟨size,hx,hy,xy,H,?_,?_,?_,no⟩,g,fun i hi => ⟨i,hi,rfl⟩,?_⟩
  · rintro a ⟨i,hi,rfl⟩
    exact ⟨_,hg i hi,rfl⟩
  · rintro a ⟨i,hi,rfl⟩
    exact no_next C stop hx (hf i hi)
  · rintro a b ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩ ne
    exact no_bridge C stop hx (hf i hi) (hf j hj)
      (fun e => ne (congrArg (fun q => C.v (step m q)) e))
  · intro i j hi hj eq
    exact inj i j hi hj (step_inj (hf i hi).1 (hf j hj).1 (C.simple _ _ (hg i hi) (hg j hj) eq))

namespace Fan
variable (F : Fan G C x y P)
include F

theorem root (ha : P a) : G.red x a := G.otherwise F.hx.1 (F.inC a ha).bd
  (F.hx.ne (F.inC a ha)) (F.base a ha)

theorem chord (ha : P a) (hb : P b) (ab : a ≠ b) : G.red a b :=
  G.otherwise (F.inC a ha).bd (F.inC b hb).bd ab (F.edge a b ha hb ab)

theorem label (ha : P a) (hb : P b) (ab : a ≠ b) : a/2 ≠ b/2 := by
  intro eq
  exact F.edge a b ha hb ab (G.pair (F.inC a ha).bd (F.inC b hb).bd ⟨eq,ab⟩).2

theorem wild (ha : P a) : mate a < n ∧ G.red a (mate a) ∧ G.blue a (mate a) := by
  have hm : mate a < n := by
    obtain ⟨j,hj,rfl⟩ := F.inC _ ha
    exact F.paired j hj
  exact ⟨hm,G.pair (F.inC a ha).bd hm (has_mate a)⟩

theorem away (ha : P a) (hb : P b) : mate a ≠ b := by
  by_cases e : a = b
  · rw [e]; exact Ne.symm (has_mate b).2
  · have := F.label ha hb e
    have := (has_mate a).1
    omega

theorem on_ring (ha : P a) (ne : mate a ≠ y) : InTour C (mate a) := by
  have mx : mate a ≠ x := fun e => F.base a ha (by rw [← e]; exact G.bsymm _ _ (F.wild ha).2.2)
  apply Classical.byContradiction
  intro out
  have hm : C.Out (mate a) := ⟨(F.wild ha).1,fun j hj eq => out ⟨j,hj,eq.symm⟩⟩
  obtain ⟨f,hf⟩ := ((C.outside_cover (k:=2) (by have := F.size; omega)).erase F.hx).erase
    (x:=y) ⟨F.hy,Ne.symm F.diff⟩
  obtain ⟨l,hl,_⟩ := hf _ ⟨⟨hm,mx⟩,ne⟩
  omega

theorem eitherY (ha : P a) : G.red y a ∨ Spoke G C y a := by
  have ia := F.inC _ ha
  exact (G.cover _ _ F.hy.1 ia.bd (F.hy.ne ia)).imp_right (fun b => ⟨ia,b⟩)

theorem lost (ha : P a) (no : ¬ G.red y a) : Spoke G C y a ∧ InTour C (mate a) := by
  refine ⟨(F.eitherY ha).resolve_left no,F.on_ring ha ?_⟩
  intro eq
  exact no (by rw [← eq]; exact G.rsymm _ _ (F.wild ha).2.1)

theorem double_arm (ha : P a) (hb : P b) (ab : a ≠ b)
    (ma : InTour C (mate a)) (mb : InTour C (mate b))
    (ya : G.red y (mate a)) (yb : G.red y (mate b)) : False := by
  have ra := F.inC a ha
  have rb := F.inC b hb
  have diff : mate a ≠ mate b := by
    intro e
    have := congrArg mate e
    rw [mate_back,mate_back] at this
    exact ab this
  have ok := sixOK F.hx.1 ra.bd ma.bd F.hy.1 mb.bd rb.bd
    (F.hx.ne ra) (F.hx.ne ma) F.diff (F.hx.ne mb) (F.hx.ne rb)
    (has_mate a).2 (Ne.symm (F.hy.ne ra)) (Ne.symm (F.away hb ha)) ab
    (Ne.symm (F.hy.ne ma)) diff (F.away ha hb)
    (F.hy.ne mb) (F.hy.ne rb) (F.away hb hb)
  apply F.no
  exact cyc6 x a (mate a) y (mate b) b ok
    (F.root ha) (F.wild ha).2.1 (G.rsymm _ _ ya) yb
    (G.rsymm _ _ (F.wild hb).2.1) (G.rsymm _ _ (F.root hb))

end Fan
end WildCycles

namespace WildCycles
variable {n m k a b c d x y z u v w : Nat} {G : Game n} {P : Nat → Prop} {C : Tour n m G.blue}
namespace Fan
variable (F : Fan G C x y P)
include F

theorem armY (ha : P a) (hb : P b) (hc : P c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (rz : InTour C z) (za : z ≠ a) (zb0 : z ≠ b) (zc : z ≠ c)
    (ya : G.red y a) (yz : G.red y z) (zb : G.red z b) : False := by
  have ra := F.inC a ha
  have rb := F.inC b hb
  have rc := F.inC c hc
  have xy := F.diff
  have bx := F.hx.1
  have byy := F.hy.1
  have lima := ra.bd
  have awayXa := F.hx.ne ra
  have awayYa := F.hy.ne ra
  have limb := rb.bd
  have awayXb := F.hx.ne rb
  have awayYb := F.hy.ne rb
  have limc := rc.bd
  have awayXc := F.hx.ne rc
  have awayYc := F.hy.ne rc
  have limz := rz.bd
  have awayXz := F.hx.ne rz
  have awayYz := F.hy.ne rz
  apply F.no
  exact cyc6 x a y z b c (by apply sixOK <;> first | assumption | exact Ne.symm (by assumption))
    (F.root ha) (G.rsymm _ _ ya) yz zb (F.chord hb hc bc) (G.rsymm _ _ (F.root hc))

theorem armX (ha : P a) (hb : P b) (hc : P c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (rz : InTour C z) (za : z ≠ a) (zb0 : z ≠ b) (zc : z ≠ c)
    (ya : G.red y a) (yc : G.red y c) (xz : G.red x z) (zb : G.red z b) : False := by
  have ra := F.inC a ha
  have rb := F.inC b hb
  have rc := F.inC c hc
  have xy := F.diff
  have bx := F.hx.1
  have byy := F.hy.1
  have lima := ra.bd
  have awayXa := F.hx.ne ra
  have awayYa := F.hy.ne ra
  have limb := rb.bd
  have awayXb := F.hx.ne rb
  have awayYb := F.hy.ne rb
  have limc := rc.bd
  have awayXc := F.hx.ne rc
  have awayYc := F.hy.ne rc
  have limz := rz.bd
  have awayXz := F.hx.ne rz
  have awayYz := F.hy.ne rz
  apply F.no
  exact cyc6 x z b a y c (by apply sixOK <;> first | assumption | exact Ne.symm (by assumption))
    xz zb (F.chord hb ha (Ne.symm ab)) (G.rsymm _ _ ya) yc (G.rsymm _ _ (F.root hc))

theorem common (ha : P a) (hb : P b) (hc : P c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (rz : InTour C z) (za : z ≠ a) (zb0 : z ≠ b) (zc : z ≠ c)
    (ya : G.red y a) (xz : G.red x z) (yz : G.red y z) : False := by
  have ra := F.inC a ha
  have rb := F.inC b hb
  have rc := F.inC c hc
  have xy := F.diff
  have bx := F.hx.1
  have byy := F.hy.1
  have lima := ra.bd
  have awayXa := F.hx.ne ra
  have awayYa := F.hy.ne ra
  have limb := rb.bd
  have awayXb := F.hx.ne rb
  have awayYb := F.hy.ne rb
  have limc := rc.bd
  have awayXc := F.hx.ne rc
  have awayYc := F.hy.ne rc
  have limz := rz.bd
  have awayXz := F.hx.ne rz
  have awayYz := F.hy.ne rz
  apply F.no
  exact cyc6 x z y a b c (by apply sixOK <;> first | assumption | exact Ne.symm (by assumption))
    xz (G.rsymm _ _ yz) ya (F.chord ha hb ab) (F.chord hb hc bc) (G.rsymm _ _ (F.root hc))

theorem insertY (ha : P a) (hb : P b) (hc : P c) (hd : P d)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (ya : G.red y a) (yb : G.red y b) : False := by
  have ra := F.inC a ha
  have rb := F.inC b hb
  have rc := F.inC c hc
  have rd := F.inC d hd
  have xy := F.diff
  have bx := F.hx.1
  have byy := F.hy.1
  have lima := ra.bd
  have awayXa := F.hx.ne ra
  have awayYa := F.hy.ne ra
  have limb := rb.bd
  have awayXb := F.hx.ne rb
  have awayYb := F.hy.ne rb
  have limc := rc.bd
  have awayXc := F.hx.ne rc
  have awayYc := F.hy.ne rc
  have limd := rd.bd
  have awayXd := F.hx.ne rd
  have awayYd := F.hy.ne rd
  apply F.no
  exact cyc6 x a y b c d (by apply sixOK <;> first | assumption | exact Ne.symm (by assumption))
    (F.root ha) (G.rsymm _ _ ya) yb (F.chord hb hc bc) (F.chord hc hd cd) (G.rsymm _ _ (F.root hd))

end Fan
end WildCycles

namespace WildCycles
variable {n m k a b c d x y z u v w : Nat} {G : Game n} {P : Nat → Prop} {C : Tour n m G.blue}

namespace Fan
variable (F : Fan G C x y P)
include F

/-- Missing three direct red attachments forces two red attachments to their mates. -/
theorem three_missed (cap : Covered 4 (Spoke G C y))
    (ha : P a) (hb : P b) (hc : P c) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (na : ¬ G.red y a) (nb : ¬ G.red y b) (nc : ¬ G.red y c) : False := by
  obtain ⟨sa,ra⟩ := F.lost ha na
  obtain ⟨sb,rb⟩ := F.lost hb nb
  obtain ⟨sc,rc⟩ := F.lost hc nc
  have pair : ∀ u v, P u → P v → u ≠ v → InTour C (mate u) → InTour C (mate v) →
      ¬ G.red y (mate u) → G.red y (mate v) := by
    intro u v hu hv uv ru rv no
    have blue := (G.cover _ _ F.hy.1 ru.bd (F.hy.ne ru)).resolve_left no
    apply G.otherwise F.hy.1 rv.bd (F.hy.ne rv)
    intro blue'
    have h := cap.spare sa sb sc ab bc ac (u:=mate u) (v:=mate v) ⟨ru,blue⟩ ⟨rv,blue'⟩
      (F.away hu ha) (F.away hu hb) (F.away hu hc) (F.away hv ha) (F.away hv hb) (F.away hv hc)
    have same := congrArg mate h
    rw [mate_back,mate_back] at same
    exact uv same
  by_cases ea : G.red y (mate a)
  · by_cases eb : G.red y (mate b)
    · exact F.double_arm ha hb ab ra rb ea eb
    · exact F.double_arm ha hc ac ra rc ea (pair _ _ hb hc bc rb rc eb)
  · exact F.double_arm hb hc bc rb rc (pair _ _ ha hb ab ra rb ea) (pair _ _ ha hc ac ra rc ea)

theorem four_fan (cap : Covered 4 (Spoke G C y)) (many : Picks 4 P) : False := by
  obtain ⟨f,hf,inj⟩ := many
  have aa := hf 0 (by omega)
  have bb := hf 1 (by omega)
  have cc := hf 2 (by omega)
  have dd := hf 3 (by omega)
  have ab : f 0 ≠ f 1 := fun e => by have := inj 0 1 (by omega) (by omega) e; omega
  have ac : f 0 ≠ f 2 := fun e => by have := inj 0 2 (by omega) (by omega) e; omega
  have ad : f 0 ≠ f 3 := fun e => by have := inj 0 3 (by omega) (by omega) e; omega
  have bc : f 1 ≠ f 2 := fun e => by have := inj 1 2 (by omega) (by omega) e; omega
  have bd : f 1 ≠ f 3 := fun e => by have := inj 1 3 (by omega) (by omega) e; omega
  have cd : f 2 ≠ f 3 := fun e => by have := inj 2 3 (by omega) (by omega) e; omega
  by_cases a0 : G.red y (f 0)
  · exact F.three_missed cap bb cc dd bc bd cd
      (F.insertY aa bb cc dd ab ac ad bc bd cd a0)
      (F.insertY aa cc bb dd ac ab ad (Ne.symm bc) cd bd a0)
      (F.insertY aa dd bb cc ad ab ac (Ne.symm bd) (Ne.symm cd) bc a0)
  by_cases a1 : G.red y (f 1)
  · exact F.three_missed cap aa cc dd ac ad cd a0
      (F.insertY bb cc aa dd bc (Ne.symm ab) bd (Ne.symm ac) cd ad a1)
      (F.insertY bb dd aa cc bd (Ne.symm ab) bc (Ne.symm ad) (Ne.symm cd) ac a1)
  by_cases a2 : G.red y (f 2)
  · exact F.three_missed cap aa bb dd ab ad bd a0 a1
      (F.insertY cc dd aa bb cd (Ne.symm ac) (Ne.symm bc) (Ne.symm ad) (Ne.symm bd) ab a2)
  exact F.three_missed cap aa bb cc ab ac bc a0 a1 a2

end Fan

def charge (y v : Nat) := if mate v = y then v else mate v

theorem charge_label (y v : Nat) : charge y v/2 = v/2 := by
  unfold charge
  split
  · rfl
  · exact (has_mate v).1.symm

namespace Fan
variable (F : Fan G C x y P)
include F

theorem separate (ha : P a) (hb : P b) (ab : a ≠ b) : charge y a ≠ charge y b := by
  have := F.label ha hb ab
  have := charge_label y a
  have := charge_label y b
  omega

theorem cross (ha : P a) (hb : P b) (ab : a ≠ b) : a ≠ charge y b := by
  have := F.label ha hb ab
  have := charge_label y b
  omega

theorem charged (ha : P a) (hb : P b) (hc : P c) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ya : G.red y a) : Spoke G C y (charge y b) := by
  unfold charge
  split
  · rename_i e
    exact ⟨F.inC _ hb,by rw [← e]; exact G.bsymm _ _ (F.wild hb).2.2⟩
  · rename_i e
    have rb := F.on_ring hb e
    refine ⟨rb,(G.cover _ _ F.hy.1 rb.bd (F.hy.ne rb)).resolve_left ?_⟩
    intro edge
    exact F.armY ha hb hc ab ac bc rb (F.away hb ha) (F.away hb hb) (F.away hb hc)
      ya edge (G.rsymm _ _ (F.wild hb).2.1)

/-- One direct contact forces all three. Otherwise the three charges and
    a missed contact would exceed the available blue spokes. -/
theorem other_direct (cap : Covered 3 (Spoke G C y))
    (ha : P a) (hb : P b) (hc : P c) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ya : G.red y a) : G.red y b := by
  have sb := F.charged ha hb hc ab ac bc ya
  have sc := F.charged ha hc hb ac ab (Ne.symm bc) ya
  apply Classical.byContradiction
  intro no
  obtain ⟨blue,rb⟩ := F.lost hb no
  have missB : b ≠ charge y b := by
    rw [charge,if_neg (Ne.symm (F.hy.ne rb))]
    exact (has_mate b).2
  have missC := F.cross hb hc bc
  have ex := fun (z : Nat) (sz : Spoke G C y z) =>
    cap.exhaust3 sb sc blue (F.separate hb hc bc) (Ne.symm missC) (Ne.symm missB) sz
  have yc : G.red y c := by
    apply Classical.byContradiction
    intro noC
    obtain ⟨blueC,rc⟩ := F.lost hc noC
    have disj := ex c blueC
    have := F.cross hc hb (Ne.symm bc)
    have miss : c ≠ charge y c := by
      rw [charge,if_neg (Ne.symm (F.hy.ne rc))]
      exact (has_mate c).2
    omega
  have sa := F.charged hc ha hb (Ne.symm ac) (Ne.symm bc) ab yc
  have disj := ex _ sa
  have := F.separate ha hb ab
  have := F.separate ha hc ac
  have := F.cross hb ha (Ne.symm ab)
  omega

end Fan
end WildCycles

namespace WildCycles
variable {n m k s t : Nat}
def evenPart (n : Nat) := n - n % 2

/-- All vertices kept in this prefix really are matched. -/
theorem prefix_matched (a : Nat) (ha : a < evenPart n) :
    ∃ b, b < evenPart n ∧ Wild a b := by
  by_cases e : a%2 = 0
  · exact ⟨a+1,by unfold evenPart at *; omega,by unfold Wild; omega⟩
  · exact ⟨a-1,by omega,by unfold Wild; omega⟩

theorem previous_off (hs : 4 ≤ s) (ht : s < t) :
    target s (t-1) ≤ evenPart (target s t) := by
  unfold evenPart target thirds
  rw [if_neg (show ¬(s = t ∧ s%3 = 0) by omega)]
  split <;> omega

theorem previous_diag (hs : 5 ≤ s) :
    target (s-1) (s-1) ≤ evenPart (target s s) := by
  unfold evenPart target thirds
  split <;> split <;> omega

/-- The extension obligation in the paper. All quantifiers refer to
    actual colourings and cycles. The following induction does not
    discharge this obligation. -/
def Extension (s t : Nat) : Prop :=
  ∀ G : Game (target s t),
    Has (evenPart (target s t)) (t-1) G.blue →
    ¬ Has (target s t) t G.blue → Has (target s t) s G.red

theorem lift_off (hs : 4 ≤ s) (ht : s < t) (prev : Forces (target s (t-1)) s (t-1))
    (ext : Extension s t) : Forces (target s t) s t := by
  intro G
  by_cases b : Has (target s t) t G.blue
  · exact Or.inr b
  have le : evenPart (target s t) ≤ target s t := Nat.sub_le _ _
  rcases prev.mono (previous_off hs ht) (G.cut le) with red|blue
  · exact Or.inl (red.enlarge le)
  · exact Or.inl (ext G blue b)

theorem lift_diag_at (prev : Forces (evenPart (target s s)) (s-1) (s-1))
    (ext : Extension s s) : Forces (target s s) s s := by
  intro G
  by_cases b : Has (target s s) s G.blue
  · exact Or.inr b
  by_cases r : Has (target s s) s G.red
  · exact Or.inl r
  have le : evenPart (target s s) ≤ target s s := Nat.sub_le _ _
  rcases prev (G.cut le) with red|blue
  · exact Or.inr (ext G.swap red r)
  · exact Or.inl (ext G blue b)

theorem upper_from (base : Nat) (hb : 4 ≤ base)
    (initial : Forces (target base base) base base)
    (steps : ∀ a b, base ≤ a → a ≤ b → base < b → Extension a b)
    (hs : base ≤ s) (ht : s ≤ t) : Forces (target s t) s t := by
  induction t using Nat.strongRecOn generalizing s with
  | ind t ih =>
    by_cases start : t = base
    · have eq : s = base := by omega
      subst s; subst t; exact initial
    have step := steps s t hs ht (by omega)
    by_cases diag : s = t
    · subst t
      exact lift_diag_at ((ih (s-1) (by omega) (s:=s-1) (by omega) (by omega)).mono (previous_diag (by omega))) step
    · exact lift_off (by omega) (by omega) (ih (t-1) (by omega) (s:=s) hs (by omega)) step

end WildCycles

namespace WildCycles
variable {n m k a b c d x y z u v w : Nat} {G : Game n} {P : Nat → Prop} {C : Tour n m G.blue}

namespace Fan
variable (F : Fan G C x y P)
include F

theorem forceX (ha : P a) (hb : P b) (hc : P c) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ya : G.red y a) (yc : G.red y c) (red : G.red x z) (rz : InTour C z)
    (za : z ≠ a) (zb : z ≠ b) (zc : z ≠ c) : z ≠ charge y b := by
  intro e
  unfold charge at e
  split at e
  · exact zb e
  · have edge : G.red z b := by rw [e]; exact G.rsymm _ _ (F.wild hb).2.1
    exact F.armX ha hb hc ab ac bc rz za zb zc ya yc red edge

theorem one_direct (cap : Covered 3 (Spoke G C y))
    (ha : P a) (hb : P b) (hc : P c) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ya : G.red y a) (rz : InTour C z) (red : G.red x z)
    (za : z ≠ a) (zb : z ≠ b) (zc : z ≠ c) : False := by
  have yb := F.other_direct cap ha hb hc ab ac bc ya
  have yc := F.other_direct cap ha hc hb ac ab (Ne.symm bc) ya
  have sa := F.charged hb ha hc (Ne.symm ab) bc ac yb
  have sb := F.charged ha hb hc ab ac bc ya
  have sc := F.charged ha hc hb ac ab (Ne.symm bc) ya
  have redY : G.red y z := by
    apply G.otherwise F.hy.1 rz.bd (F.hy.ne rz)
    intro blue
    have e := cap.exhaust3 sa sb sc (F.separate ha hb ab) (F.separate hb hc bc)
      (F.separate ha hc ac) (d:=z) ⟨rz,blue⟩
    have := F.forceX hb ha hc (Ne.symm ab) bc ac yb yc red rz zb za zc
    have := F.forceX ha hb hc ab ac bc ya yc red rz za zb zc
    have := F.forceX ha hc hb ac ab (Ne.symm bc) ya yb red rz za zc zb
    omega
  exact F.common ha hb hc ab ac bc rz za zb zc ya red redY

theorem three_fan (len : 7 ≤ m) (left : Covered 3 (Spoke G C x))
    (right : Covered 3 (Spoke G C y)) (many : Picks 3 P) : False := by
  obtain ⟨f,hf,inj⟩ := many
  have aa := hf 0 (by omega)
  have bb := hf 1 (by omega)
  have cc := hf 2 (by omega)
  have ab : f 0 ≠ f 1 := fun e => by have := inj 0 1 (by omega) (by omega) e; omega
  have ac : f 0 ≠ f 2 := fun e => by have := inj 0 2 (by omega) (by omega) e; omega
  have bc : f 1 ≠ f 2 := fun e => by have := inj 1 2 (by omega) (by omega) e; omega
  have old : Covered 3 (fun b => ∃ j, j < 3 ∧ f j = b) := ⟨f,fun _ e => e⟩
  obtain ⟨l,hl,e⟩ := (left.add old).escape (p:=m) (by omega) C.v C.simple
  have rz : InTour C (C.v l) := ⟨l,hl,rfl⟩
  have red := G.otherwise F.hx.1 rz.bd (F.hx.ne rz) (fun blue => e (Or.inl ⟨rz,blue⟩))
  have miss : ∀ i, i < 3 → C.v l ≠ f i := fun i hi eq => e (Or.inr ⟨i,hi,eq.symm⟩)
  have za := miss 0 (by omega)
  have zb := miss 1 (by omega)
  have zc := miss 2 (by omega)
  have lim : Covered 4 (Spoke G C y) := by
    obtain ⟨g,hg⟩ := right
    refine ⟨g,?_⟩
    intro w hw
    obtain ⟨j,hj,h⟩ := hg w hw
    exact ⟨j,by omega,h⟩
  exact F.three_missed lim aa bb cc ab ac bc
    (fun h => F.one_direct right aa bb cc ab ac bc h rz red za zb zc)
    (fun h => F.one_direct right bb aa cc (Ne.symm ab) bc ac h rz red zb za zc)
    (fun h => F.one_direct right cc aa bb (Ne.symm ac) (Ne.symm bc) ab h rz red zc za zb)

end Fan

theorem six_ring (size : n = m+2) (len : 7 ≤ m) (H : PairedRing (G:=G) C)
    (stop : Stuck G C) : Has n 6 G.red := by
  apply Classical.byContradiction
  intro no
  have four : ∀ x, C.Out x → Covered 4 (Mask G C x) :=
    fun x hx => mask_bound (s:=6) (by omega) no C stop hx
  have three : ∀ x, C.Out x → Covered 3 (Mask G C x) := by
    intro x hx
    rcases pick_or_cover 3 (Mask G C x) with many|few
    · obtain ⟨y,A,F,sel⟩ := make_fan size H stop no hx many
      exact False.elim (F.four_fan (spokes_cov C (four y F.hy)) sel)
    · exact few
  have two : ∀ x, C.Out x → Covered 2 (Mask G C x) := by
    intro x hx
    rcases pick_or_cover 2 (Mask G C x) with many|few
    · obtain ⟨y,A,F,sel⟩ := make_fan size H stop no hx many
      exact False.elim (F.three_fan len (spokes_cov C (three x hx)) (spokes_cov C (three y F.hy)) sel)
    · exact few
  exact no (sparse_ring C H size (by omega) (d:=2) (by omega) two (by omega) (by omega))

theorem six_step (ht : 8 ≤ k) : Extension 6 k := by
  intro J h no
  obtain ⟨C⟩ := h
  have le : evenPart (target 6 k) ≤ target 6 k := Nat.sub_le _ _
  let T : Tour (target 6 k) (k-1) J.blue :=
    ⟨C.v,C.long,fun i hi => Nat.lt_of_lt_of_le (C.bound i hi) le,C.simple,C.link⟩
  have H : PairedRing (G:=J) T := by
    intro i hi
    obtain ⟨v,hv,pair⟩ := prefix_matched _ (C.bound i hi)
    change mate (C.v i) < _
    rw [mate_unique (has_mate _) pair]
    omega
  have stop : Stuck J T := by
    rintro ⟨U,_⟩
    have yes : Has (target 6 k) (k-1+1) J.blue := ⟨U⟩
    rw [show k-1+1 = k by omega] at yes
    exact no yes
  exact six_ring (by unfold target thirds; split <;> omega) (by omega) H stop

end WildCycles

namespace WildCycles
variable {n m k s t : Nat} {G : Game n}

def bases (s t : Nat) := target s t - (t-1)
def doubles (s t : Nat) := s - 2*bases s t
def allowance (s t : Nat) :=
  min ((t-1+3-bases s t-2*doubles s t)/2) ((t-1-bases s t-doubles s t)/2)

def SparseAt (s t r : Nat) : Prop :=
  ∀ (J : Game (target s t)) (C : Tour (target s t) (t-1) J.blue),
    PairedRing (G:=J) C → (∀ z, C.Out z → Covered r (Mask J C z)) → Has (target s t) s J.red

theorem standard_sizes (hs : 7 ≤ s) (ht : s ≤ t) :
    target s t = t-1 + bases s t ∧ 2 ≤ bases s t ∧ doubles s t ≤ bases s t ∧
    2*bases s t+doubles s t = s ∧ bases s t+2*doubles s t ≤ t-1 := by
  unfold doubles bases target thirds
  split <;> omega

theorem sparse_at (hs : 7 ≤ s) (ht : s ≤ t) {r : Nat} (hr : r ≤ allowance s t) :
    SparseAt s t r := by
  intro J C H cap
  obtain ⟨eq,hk,hd,es,len⟩ := standard_sizes hs ht
  unfold allowance at hr
  have yes := sparse_ring C H eq hk hd cap (by omega) (by omega)
  rwa [es] at yes

theorem five_families (h : Nat) (hh : 5 ≤ h) :
    SparseAt (3*h) (3*h+1) 1 ∧ SparseAt (3*h) (3*h+2) 2 ∧
    SparseAt (3*h-1) (3*h-1) 1 ∧ SparseAt (3*h-1) (3*h) 2 ∧
    SparseAt (3*h-2) (3*h-2) 2 := by
  refine ⟨sparse_at (by omega) (by omega) ?_,sparse_at (by omega) (by omega) ?_,
    sparse_at (by omega) (by omega) ?_,sparse_at (by omega) (by omega) ?_,
    sparse_at (by omega) (by omega) ?_⟩
  all_goals unfold allowance doubles bases target thirds
  all_goals split <;> omega

def stepCut (s : Nat) := max (4*s-3*thirds s-6) (3*s-thirds s-3)

theorem allowance_large (hs : 7 ≤ s) (ht : s ≤ t) (hw : stepCut s ≤ t) :
    s-2 ≤ allowance s t := by
  unfold stepCut at hw
  unfold allowance doubles bases target thirds
  unfold thirds at hw
  split <;> omega

/-- Only graphs with a large blue neighbourhood require more work. -/
def DenseCase (s t : Nat) : Prop :=
  ∀ (J : Game (target s t)) (C : Tour (target s t) (t-1) J.blue),
    PairedRing (G:=J) C → ¬ Has (target s t) t J.blue →
    (∃ z, C.Out z ∧ Picks (allowance s t+1) (Mask J C z)) → Has (target s t) s J.red

theorem dense_reduction (hs : 7 ≤ s) (ht : s ≤ t)
    (work : t < stepCut s → DenseCase s t) : Extension s t := by
  intro J h no
  obtain ⟨C⟩ := h
  have le : evenPart (target s t) ≤ target s t := Nat.sub_le _ _
  let T : Tour (target s t) (t-1) J.blue :=
    ⟨C.v,C.long,fun i hi => Nat.lt_of_lt_of_le (C.bound i hi) le,C.simple,C.link⟩
  have H : PairedRing (G:=J) T := by
    intro i hi
    obtain ⟨v,hv,pair⟩ := prefix_matched _ (C.bound i hi)
    change mate (C.v i) < _
    rw [mate_unique (has_mate _) pair]
    omega
  by_cases wide : stepCut s ≤ t
  · have stop : Stuck J T := by
      rintro ⟨U,_⟩
      have yes : Has (target s t) (t-1+1) J.blue := ⟨U⟩
      rw [show t-1+1 = t by omega] at yes
      exact no yes
    apply Classical.byContradiction
    intro nr
    exact nr (sparse_at hs ht (allowance_large hs ht wide) J T H
      (fun z hz => mask_bound (by omega) nr T stop hz))
  by_cases big : ∃ z, T.Out z ∧ Picks (allowance s t+1) (Mask J T z)
  · exact work (by omega) J T H no big
  apply sparse_at hs ht (Nat.le_refl _) J T H
  intro z hz
  exact (pick_or_cover _ _).resolve_left (fun large => big ⟨z,hz,large⟩)

theorem sharper_step (hs : 7 ≤ s) (ht : s ≤ t) (hw : stepCut s ≤ t) :
    Extension s t := dense_reduction hs ht (by intro h; omega)

def DenseRemaining : Prop :=
  ∀ s t, 7 ≤ s → s ≤ t → t < stepCut s → DenseCase s t

end WildCycles
namespace WildCycles
variable {n : Nat} {E : Adj}

set_option maxHeartbeats 200000000
set_option maxRecDepth 8192

def v7 (a b c d e f g : Nat) (i : Nat) : Nat :=
  if i = 0 then a else if i = 1 then b else if i = 2 then c else if i = 3 then d else if i = 4 then e else if i = 5 then f else g
theorem cyc7 (a b c d e f g : Nat) (ok : legal n 7 (v7 a b c d e f g) = true)
    (h0 : E a b) (h1 : E b c) (h2 : E c d) (h3 : E d e) (h4 : E e f) (h5 : E f g) (h6 : E g a) :
    Has n 7 E := by
  refine ⟨shortTour (v7 a b c d e f g) ok (by decide) ?_⟩
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6

/-- An explicit finite certificate on eight vertices. This proof has 158 leaves. -/
theorem seed66 (G : Game 8) : Has 8 6 G.red ∨ Has 8 6 G.blue := by
  have w0 := G.pair (a := 0) (b := 1) (by decide) (by decide) ⟨rfl,by decide⟩
  have w2 := G.pair (a := 2) (b := 3) (by decide) (by decide) ⟨rfl,by decide⟩
  have w4 := G.pair (a := 4) (b := 5) (by decide) (by decide) ⟨rfl,by decide⟩
  have w6 := G.pair (a := 6) (b := 7) (by decide) (by decide) ⟨rfl,by decide⟩
  rcases G.cover 0 2 (by decide) (by decide) (by decide) with r02|b02
  · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
    · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
      · exact Or.inl (cyc6 0 1 4 5 3 2 (by decide) w0.1 r14 w4.1 (G.rsymm _ _ r35) (G.rsymm _ _ w2.1) (G.rsymm _ _ r02))
      · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
        · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
          · exact Or.inl (cyc6 0 1 4 7 6 2 (by decide) w0.1 r14 r47 (G.rsymm _ _ w6.1) (G.rsymm _ _ r26) (G.rsymm _ _ r02))
          · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
            · exact Or.inl (cyc6 0 1 4 5 6 2 (by decide) w0.1 r14 w4.1 r56 (G.rsymm _ _ r26) (G.rsymm _ _ r02))
            · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
              · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
                · exact Or.inl (cyc6 0 1 4 2 6 7 (by decide) w0.1 r14 (G.rsymm _ _ r24) r26 w6.1 (G.rsymm _ _ r07))
                · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                  · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
                    · exact Or.inl (cyc6 0 1 3 7 6 2 (by decide) w0.1 r13 r37 (G.rsymm _ _ w6.1) (G.rsymm _ _ r26) (G.rsymm _ _ r02))
                    · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                      · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                        · exact Or.inl (cyc6 0 1 3 2 4 5 (by decide) w0.1 r13 (G.rsymm _ _ w2.1) r24 w4.1 (G.rsymm _ _ r05))
                        · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                          · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                            · exact Or.inl (cyc6 0 1 6 3 2 4 (by decide) w0.1 r16 (G.rsymm _ _ r36) (G.rsymm _ _ w2.1) r24 (G.rsymm _ _ r04))
                            · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                              · exact Or.inl (cyc6 0 4 1 3 2 6 (by decide) r04 (G.rsymm _ _ r14) r13 (G.rsymm _ _ w2.1) r26 (G.rsymm _ _ r06))
                              · exact Or.inr (cyc6 0 5 4 7 3 6 (by decide) b05 (G.bsymm _ _ w4.2) b47 (G.bsymm _ _ b37) b36 (G.bsymm _ _ b06))
                          · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                            · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
                              · exact Or.inl (cyc6 0 1 4 3 6 2 (by decide) w0.1 r14 (G.rsymm _ _ r34) r36 (G.rsymm _ _ r26) (G.rsymm _ _ r02))
                              · exact Or.inr (cyc6 0 4 3 5 6 7 (by decide) b04 (G.bsymm _ _ b34) b35 b56 w6.2 (G.bsymm _ _ b07))
                            · exact Or.inr (cyc6 0 4 5 3 6 7 (by decide) b04 w4.2 (G.bsymm _ _ b35) b36 w6.2 (G.bsymm _ _ b07))
                      · exact Or.inr (cyc6 0 1 6 5 4 7 (by decide) w0.2 b16 (G.bsymm _ _ b56) (G.bsymm _ _ w4.2) b47 (G.bsymm _ _ b07))
                  · exact Or.inr (cyc6 0 1 3 5 4 7 (by decide) w0.2 b13 b35 (G.bsymm _ _ w4.2) b47 (G.bsymm _ _ b07))
              · exact Or.inr (cyc6 2 3 5 6 7 4 (by decide) w2.2 b35 b56 w6.2 (G.bsymm _ _ b47) (G.bsymm _ _ b24))
        · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
          · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
            · exact Or.inl (cyc6 0 1 4 7 3 2 (by decide) w0.1 r14 r47 (G.rsymm _ _ r37) (G.rsymm _ _ w2.1) (G.rsymm _ _ r02))
            · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
              · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                · exact Or.inl (cyc6 0 1 6 7 4 2 (by decide) w0.1 r16 w6.1 (G.rsymm _ _ r47) (G.rsymm _ _ r24) (G.rsymm _ _ r02))
                · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                  · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                    · exact Or.inl (cyc6 0 1 4 7 6 5 (by decide) w0.1 r14 r47 (G.rsymm _ _ w6.1) (G.rsymm _ _ r56) (G.rsymm _ _ r05))
                    · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
                      · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                        · exact Or.inl (cyc6 0 1 3 2 4 5 (by decide) w0.1 r13 (G.rsymm _ _ w2.1) r24 w4.1 (G.rsymm _ _ r05))
                        · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                          · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                            · exact Or.inl (cyc6 0 1 2 4 5 7 (by decide) w0.1 r12 r24 w4.1 r57 (G.rsymm _ _ r07))
                            · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
                              · exact Or.inl (cyc6 0 2 1 7 4 5 (by decide) r02 (G.rsymm _ _ r12) r17 (G.rsymm _ _ r47) w4.1 (G.rsymm _ _ r05))
                              · exact Or.inr (cyc6 1 3 2 6 5 7 (by decide) b13 (G.bsymm _ _ w2.2) b26 (G.bsymm _ _ b56) b57 (G.bsymm _ _ b17))
                          · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                            · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                              · exact Or.inl (cyc6 0 1 4 2 5 7 (by decide) w0.1 r14 (G.rsymm _ _ r24) r25 r57 (G.rsymm _ _ r07))
                              · exact Or.inr (cyc6 1 2 5 3 7 6 (by decide) b12 b25 (G.bsymm _ _ b35) b37 (G.bsymm _ _ w6.2) (G.bsymm _ _ b16))
                            · exact Or.inr (cyc6 1 2 3 5 7 6 (by decide) b12 w2.2 b35 b57 (G.bsymm _ _ w6.2) (G.bsymm _ _ b16))
                      · exact Or.inr (cyc6 0 1 6 2 3 7 (by decide) w0.2 b16 (G.bsymm _ _ b26) w2.2 b37 (G.bsymm _ _ b07))
                  · exact Or.inr (cyc6 0 1 6 2 3 5 (by decide) w0.2 b16 (G.bsymm _ _ b26) w2.2 b35 (G.bsymm _ _ b05))
              · exact Or.inr (cyc6 2 4 5 3 7 6 (by decide) b24 w4.2 (G.bsymm _ _ b35) b37 (G.bsymm _ _ w6.2) (G.bsymm _ _ b26))
          · exact Or.inr (cyc6 2 3 5 4 7 6 (by decide) w2.2 b35 (G.bsymm _ _ w4.2) b47 (G.bsymm _ _ w6.2) (G.bsymm _ _ b26))
    · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
      · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
        · exact Or.inl (cyc6 0 1 7 6 3 2 (by decide) w0.1 r17 (G.rsymm _ _ w6.1) (G.rsymm _ _ r36) (G.rsymm _ _ w2.1) (G.rsymm _ _ r02))
        · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
          · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
            · exact Or.inl (cyc6 2 3 6 7 4 5 (by decide) w2.1 r36 w6.1 (G.rsymm _ _ r47) w4.1 (G.rsymm _ _ r25))
            · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
              · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                · exact Or.inl (cyc6 0 1 6 3 2 5 (by decide) w0.1 r16 (G.rsymm _ _ r36) (G.rsymm _ _ w2.1) r25 (G.rsymm _ _ r05))
                · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
                  · exact Or.inl (cyc6 0 2 3 6 4 5 (by decide) r02 w2.1 r36 (G.rsymm _ _ r46) w4.1 (G.rsymm _ _ r05))
                  · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
                    · exact Or.inl (cyc6 0 5 2 3 6 7 (by decide) r05 (G.rsymm _ _ r25) w2.1 r36 w6.1 (G.rsymm _ _ r07))
                    · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                      · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                        · exact Or.inl (cyc6 0 2 3 6 7 5 (by decide) r02 w2.1 r36 w6.1 (G.rsymm _ _ r57) (G.rsymm _ _ r05))
                        · exact Or.inr (cyc6 0 1 6 4 5 7 (by decide) w0.2 b16 (G.bsymm _ _ b46) w4.2 b57 (G.bsymm _ _ b07))
                      · exact Or.inr (cyc6 0 1 4 5 6 7 (by decide) w0.2 b14 w4.2 b56 w6.2 (G.bsymm _ _ b07))
              · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
                  · exact Or.inl (cyc6 0 2 5 4 3 6 (by decide) r02 r25 (G.rsymm _ _ w4.1) (G.rsymm _ _ r34) r36 (G.rsymm _ _ r06))
                  · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                    · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
                      · exact Or.inl (cyc6 0 2 3 5 4 6 (by decide) r02 w2.1 r35 (G.rsymm _ _ w4.1) r46 (G.rsymm _ _ r06))
                      · exact Or.inr (cyc6 0 1 7 6 4 5 (by decide) w0.2 b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b05))
                    · exact Or.inr (cyc6 0 1 7 4 3 5 (by decide) w0.2 b17 (G.bsymm _ _ b47) (G.bsymm _ _ b34) b35 (G.bsymm _ _ b05))
                · exact Or.inr (cyc6 0 5 4 1 7 6 (by decide) b05 (G.bsymm _ _ w4.2) (G.bsymm _ _ b14) b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
          · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
            · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
              · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                · exact Or.inl (cyc6 0 1 3 7 6 2 (by decide) w0.1 r13 r37 (G.rsymm _ _ w6.1) (G.rsymm _ _ r26) (G.rsymm _ _ r02))
                · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                  · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                    · exact Or.inl (cyc6 0 2 3 6 5 4 (by decide) r02 w2.1 r36 (G.rsymm _ _ r56) (G.rsymm _ _ w4.1) (G.rsymm _ _ r04))
                    · exact Or.inr (cyc6 0 1 3 2 5 4 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b25 (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
                  · exact Or.inr (cyc6 1 3 2 5 6 7 (by decide) b13 (G.bsymm _ _ w2.2) b25 b56 w6.2 (G.bsymm _ _ b17))
              · exact Or.inr (cyc6 1 4 5 2 3 7 (by decide) b14 w4.2 (G.bsymm _ _ b25) w2.2 b37 (G.bsymm _ _ b17))
            · exact Or.inr (cyc6 1 4 5 2 6 7 (by decide) b14 w4.2 (G.bsymm _ _ b25) b26 w6.2 (G.bsymm _ _ b17))
      · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
        · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
          · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
            · exact Or.inl (cyc6 0 2 3 4 7 6 (by decide) r02 w2.1 r34 r47 (G.rsymm _ _ w6.1) (G.rsymm _ _ r06))
            · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
              · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                · exact Or.inl (cyc6 0 2 5 4 7 6 (by decide) r02 r25 (G.rsymm _ _ w4.1) r47 (G.rsymm _ _ w6.1) (G.rsymm _ _ r06))
                · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                  · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r15|b15
                    · exact Or.inl (cyc6 0 1 5 4 7 6 (by decide) w0.1 r15 (G.rsymm _ _ w4.1) r47 (G.rsymm _ _ w6.1) (G.rsymm _ _ r06))
                    · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
                      · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                        · exact Or.inl (cyc6 0 1 6 7 4 5 (by decide) w0.1 r16 w6.1 (G.rsymm _ _ r47) w4.1 (G.rsymm _ _ r05))
                        · exact Or.inr (cyc6 0 1 4 3 2 5 (by decide) w0.2 b14 (G.bsymm _ _ b34) (G.bsymm _ _ w2.2) b25 (G.bsymm _ _ b05))
                      · exact Or.inr (cyc6 1 5 2 3 6 7 (by decide) b15 (G.bsymm _ _ b25) w2.2 b36 w6.2 (G.bsymm _ _ b17))
                  · exact Or.inr (cyc6 1 4 5 2 3 6 (by decide) b14 w4.2 (G.bsymm _ _ b25) w2.2 b36 (G.bsymm _ _ b16))
              · exact Or.inr (cyc6 0 1 4 3 6 7 (by decide) w0.2 b14 (G.bsymm _ _ b34) b36 w6.2 (G.bsymm _ _ b07))
          · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
            · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
              · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
                · exact Or.inl (cyc6 0 1 2 3 7 6 (by decide) w0.1 r12 w2.1 r37 (G.rsymm _ _ w6.1) (G.rsymm _ _ r06))
                · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                  · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                    · exact Or.inl (cyc6 0 1 2 5 7 6 (by decide) w0.1 r12 r25 r57 (G.rsymm _ _ w6.1) (G.rsymm _ _ r06))
                    · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
                      · exact Or.inl (cyc6 0 1 2 5 4 6 (by decide) w0.1 r12 r25 (G.rsymm _ _ w4.1) r46 (G.rsymm _ _ r06))
                      · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                        · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                          · exact Or.inl (cyc6 0 1 3 2 7 6 (by decide) w0.1 r13 (G.rsymm _ _ w2.1) r27 (G.rsymm _ _ w6.1) (G.rsymm _ _ r06))
                          · exact Or.inr (cyc6 2 3 6 4 5 7 (by decide) w2.2 b36 (G.bsymm _ _ b46) w4.2 b57 (G.bsymm _ _ b27))
                        · exact Or.inr (cyc6 1 3 6 7 5 4 (by decide) b13 b36 w6.2 (G.bsymm _ _ b57) (G.bsymm _ _ w4.2) (G.bsymm _ _ b14))
                  · exact Or.inr (cyc6 2 3 6 7 4 5 (by decide) w2.2 b36 w6.2 (G.bsymm _ _ b47) w4.2 (G.bsymm _ _ b25))
              · exact Or.inr (cyc6 1 2 3 6 7 4 (by decide) b12 w2.2 b36 w6.2 (G.bsymm _ _ b47) (G.bsymm _ _ b14))
            · exact Or.inr (cyc6 0 1 4 7 6 3 (by decide) w0.2 b14 b47 (G.bsymm _ _ w6.2) (G.bsymm _ _ b36) (G.bsymm _ _ b03))
        · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
          · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
            · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
              · exact Or.inl (cyc6 0 1 7 5 4 2 (by decide) w0.1 r17 (G.rsymm _ _ r57) (G.rsymm _ _ w4.1) (G.rsymm _ _ r24) (G.rsymm _ _ r02))
              · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                  · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
                    · exact Or.inl (cyc6 2 3 5 7 6 4 (by decide) w2.1 r35 r57 (G.rsymm _ _ w6.1) (G.rsymm _ _ r46) (G.rsymm _ _ r24))
                    · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                      · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                        · exact Or.inl (cyc6 0 1 3 2 4 5 (by decide) w0.1 r13 (G.rsymm _ _ w2.1) r24 w4.1 (G.rsymm _ _ r05))
                        · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                          · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                            · exact Or.inl (cyc6 0 3 2 7 4 5 (by decide) r03 (G.rsymm _ _ w2.1) r27 (G.rsymm _ _ r47) w4.1 (G.rsymm _ _ r05))
                            · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
                              · exact Or.inl (cyc6 0 2 4 5 7 3 (by decide) r02 r24 w4.1 r57 (G.rsymm _ _ r37) (G.rsymm _ _ r03))
                              · exact Or.inr (cyc6 0 1 3 7 4 6 (by decide) w0.2 b13 b37 (G.bsymm _ _ b47) b46 (G.bsymm _ _ b06))
                          · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                            · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                              · exact Or.inl (cyc6 0 2 3 5 7 4 (by decide) r02 w2.1 r35 r57 (G.rsymm _ _ r47) (G.rsymm _ _ r04))
                              · exact Or.inr (cyc6 0 3 1 7 6 4 (by decide) b03 (G.bsymm _ _ b13) b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b46) (G.bsymm _ _ b04))
                            · exact Or.inr (cyc6 0 1 4 7 6 3 (by decide) w0.2 b14 b47 (G.bsymm _ _ w6.2) (G.bsymm _ _ b36) (G.bsymm _ _ b03))
                      · exact Or.inr (cyc6 0 1 7 2 3 6 (by decide) w0.2 b17 (G.bsymm _ _ b27) w2.2 b36 (G.bsymm _ _ b06))
                  · exact Or.inr (cyc6 0 5 4 1 7 6 (by decide) b05 (G.bsymm _ _ w4.2) (G.bsymm _ _ b14) b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                · exact Or.inr (cyc6 0 1 4 5 3 6 (by decide) w0.2 b14 w4.2 (G.bsymm _ _ b35) b36 (G.bsymm _ _ b06))
            · exact Or.inr (cyc6 0 1 4 5 7 6 (by decide) w0.2 b14 w4.2 b57 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
          · exact Or.inr (cyc6 0 1 4 2 3 6 (by decide) w0.2 b14 (G.bsymm _ _ b24) w2.2 b36 (G.bsymm _ _ b06))
  · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
    · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
      · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
        · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
          · exact Or.inl (cyc6 0 1 4 2 3 6 (by decide) w0.1 r14 (G.rsymm _ _ r24) w2.1 r36 (G.rsymm _ _ r06))
          · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
            · exact Or.inl (cyc6 0 1 4 5 7 6 (by decide) w0.1 r14 w4.1 r57 (G.rsymm _ _ w6.1) (G.rsymm _ _ r06))
            · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
              · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                · exact Or.inl (cyc6 0 1 4 5 3 6 (by decide) w0.1 r14 w4.1 (G.rsymm _ _ r35) r36 (G.rsymm _ _ r06))
                · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                  · exact Or.inl (cyc6 0 5 4 1 7 6 (by decide) r05 (G.rsymm _ _ w4.1) (G.rsymm _ _ r14) r17 (G.rsymm _ _ w6.1) (G.rsymm _ _ r06))
                  · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
                    · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                      · exact Or.inl (cyc6 0 1 7 2 3 6 (by decide) w0.1 r17 (G.rsymm _ _ r27) w2.1 r36 (G.rsymm _ _ r06))
                      · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                        · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                          · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                            · exact Or.inl (cyc6 0 1 4 7 6 3 (by decide) w0.1 r14 r47 (G.rsymm _ _ w6.1) (G.rsymm _ _ r36) (G.rsymm _ _ r03))
                            · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                              · exact Or.inl (cyc6 0 3 1 7 6 4 (by decide) r03 (G.rsymm _ _ r13) r17 (G.rsymm _ _ w6.1) (G.rsymm _ _ r46) (G.rsymm _ _ r04))
                              · exact Or.inr (cyc6 0 2 3 5 7 4 (by decide) b02 w2.2 b35 b57 (G.bsymm _ _ b47) (G.bsymm _ _ b04))
                          · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                            · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
                              · exact Or.inl (cyc6 0 1 3 7 4 6 (by decide) w0.1 r13 r37 (G.rsymm _ _ r47) r46 (G.rsymm _ _ r06))
                              · exact Or.inr (cyc6 0 2 4 5 7 3 (by decide) b02 b24 w4.2 b57 (G.bsymm _ _ b37) (G.bsymm _ _ b03))
                            · exact Or.inr (cyc6 0 3 2 7 4 5 (by decide) b03 (G.bsymm _ _ w2.2) b27 (G.bsymm _ _ b47) w4.2 (G.bsymm _ _ b05))
                        · exact Or.inr (cyc6 0 1 3 2 4 5 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b24 w4.2 (G.bsymm _ _ b05))
                    · exact Or.inr (cyc6 2 3 5 7 6 4 (by decide) w2.2 b35 b57 (G.bsymm _ _ w6.2) (G.bsymm _ _ b46) (G.bsymm _ _ b24))
              · exact Or.inr (cyc6 0 1 7 5 4 2 (by decide) w0.2 b17 (G.bsymm _ _ b57) (G.bsymm _ _ w4.2) (G.bsymm _ _ b24) (G.bsymm _ _ b02))
        · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
          · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
            · exact Or.inl (cyc6 0 1 4 7 6 3 (by decide) w0.1 r14 r47 (G.rsymm _ _ w6.1) (G.rsymm _ _ r36) (G.rsymm _ _ r03))
            · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
              · exact Or.inl (cyc6 1 2 3 6 7 4 (by decide) r12 w2.1 r36 w6.1 (G.rsymm _ _ r47) (G.rsymm _ _ r14))
              · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
                · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                  · exact Or.inl (cyc6 2 3 6 7 4 5 (by decide) w2.1 r36 w6.1 (G.rsymm _ _ r47) w4.1 (G.rsymm _ _ r25))
                  · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                    · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
                      · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                        · exact Or.inl (cyc6 1 3 6 7 5 4 (by decide) r13 r36 w6.1 (G.rsymm _ _ r57) (G.rsymm _ _ w4.1) (G.rsymm _ _ r14))
                        · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                          · exact Or.inl (cyc6 2 3 6 4 5 7 (by decide) w2.1 r36 (G.rsymm _ _ r46) w4.1 r57 (G.rsymm _ _ r27))
                          · exact Or.inr (cyc6 0 1 3 2 7 6 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b27 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                      · exact Or.inr (cyc6 0 1 2 5 4 6 (by decide) w0.2 b12 b25 (G.bsymm _ _ w4.2) b46 (G.bsymm _ _ b06))
                    · exact Or.inr (cyc6 0 1 2 5 7 6 (by decide) w0.2 b12 b25 b57 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                · exact Or.inr (cyc6 0 1 2 3 7 6 (by decide) w0.2 b12 w2.2 b37 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
          · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
            · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
              · exact Or.inl (cyc6 0 1 4 3 6 7 (by decide) w0.1 r14 (G.rsymm _ _ r34) r36 w6.1 (G.rsymm _ _ r07))
              · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                  · exact Or.inl (cyc6 1 4 5 2 3 6 (by decide) r14 w4.1 (G.rsymm _ _ r25) w2.1 r36 (G.rsymm _ _ r16))
                  · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r15|b15
                    · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
                      · exact Or.inl (cyc6 1 5 2 3 6 7 (by decide) r15 (G.rsymm _ _ r25) w2.1 r36 w6.1 (G.rsymm _ _ r17))
                      · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                        · exact Or.inl (cyc6 0 1 4 3 2 5 (by decide) w0.1 r14 (G.rsymm _ _ r34) (G.rsymm _ _ w2.1) r25 (G.rsymm _ _ r05))
                        · exact Or.inr (cyc6 0 1 6 7 4 5 (by decide) w0.2 b16 w6.2 (G.bsymm _ _ b47) w4.2 (G.bsymm _ _ b05))
                    · exact Or.inr (cyc6 0 1 5 4 7 6 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) b47 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                · exact Or.inr (cyc6 0 2 5 4 7 6 (by decide) b02 b25 (G.bsymm _ _ w4.2) b47 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
            · exact Or.inr (cyc6 0 2 3 4 7 6 (by decide) b02 w2.2 b34 b47 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
      · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
        · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
          · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
            · exact Or.inl (cyc6 1 4 5 2 6 7 (by decide) r14 w4.1 (G.rsymm _ _ r25) r26 w6.1 (G.rsymm _ _ r17))
            · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
              · exact Or.inl (cyc6 1 4 5 2 3 7 (by decide) r14 w4.1 (G.rsymm _ _ r25) w2.1 r37 (G.rsymm _ _ r17))
              · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                  · exact Or.inl (cyc6 1 3 2 5 6 7 (by decide) r13 (G.rsymm _ _ w2.1) r25 r56 w6.1 (G.rsymm _ _ r17))
                  · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                    · exact Or.inl (cyc6 0 1 3 2 5 4 (by decide) w0.1 r13 (G.rsymm _ _ w2.1) r25 (G.rsymm _ _ w4.1) (G.rsymm _ _ r04))
                    · exact Or.inr (cyc6 0 2 3 6 5 4 (by decide) b02 w2.2 b36 (G.bsymm _ _ b56) (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
                · exact Or.inr (cyc6 0 1 3 7 6 2 (by decide) w0.2 b13 b37 (G.bsymm _ _ w6.2) (G.bsymm _ _ b26) (G.bsymm _ _ b02))
          · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
            · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
              · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                · exact Or.inl (cyc6 0 5 4 1 7 6 (by decide) r05 (G.rsymm _ _ w4.1) (G.rsymm _ _ r14) r17 (G.rsymm _ _ w6.1) (G.rsymm _ _ r06))
                · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
                  · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                    · exact Or.inl (cyc6 0 1 7 4 3 5 (by decide) w0.1 r17 (G.rsymm _ _ r47) (G.rsymm _ _ r34) r35 (G.rsymm _ _ r05))
                    · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
                      · exact Or.inl (cyc6 0 1 7 6 4 5 (by decide) w0.1 r17 (G.rsymm _ _ w6.1) (G.rsymm _ _ r46) w4.1 (G.rsymm _ _ r05))
                      · exact Or.inr (cyc6 0 2 3 5 4 6 (by decide) b02 w2.2 b35 (G.bsymm _ _ w4.2) b46 (G.bsymm _ _ b06))
                  · exact Or.inr (cyc6 0 2 5 4 3 6 (by decide) b02 b25 (G.bsymm _ _ w4.2) (G.bsymm _ _ b34) b36 (G.bsymm _ _ b06))
              · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
                  · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
                    · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                      · exact Or.inl (cyc6 0 1 4 5 6 7 (by decide) w0.1 r14 w4.1 r56 w6.1 (G.rsymm _ _ r07))
                      · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                        · exact Or.inl (cyc6 0 1 6 4 5 7 (by decide) w0.1 r16 (G.rsymm _ _ r46) w4.1 r57 (G.rsymm _ _ r07))
                        · exact Or.inr (cyc6 0 2 3 6 7 5 (by decide) b02 w2.2 b36 w6.2 (G.bsymm _ _ b57) (G.bsymm _ _ b05))
                    · exact Or.inr (cyc6 0 5 2 3 6 7 (by decide) b05 (G.bsymm _ _ b25) w2.2 b36 w6.2 (G.bsymm _ _ b07))
                  · exact Or.inr (cyc6 0 2 3 6 4 5 (by decide) b02 w2.2 b36 (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b05))
                · exact Or.inr (cyc6 0 1 6 3 2 5 (by decide) w0.2 b16 (G.bsymm _ _ b36) (G.bsymm _ _ w2.2) b25 (G.bsymm _ _ b05))
            · exact Or.inr (cyc6 2 3 6 7 4 5 (by decide) w2.2 b36 w6.2 (G.bsymm _ _ b47) w4.2 (G.bsymm _ _ b25))
        · exact Or.inr (cyc6 0 1 7 6 3 2 (by decide) w0.2 b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b36) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
    · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
      · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
        · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
          · exact Or.inl (cyc6 2 3 5 4 7 6 (by decide) w2.1 r35 (G.rsymm _ _ w4.1) r47 (G.rsymm _ _ w6.1) (G.rsymm _ _ r26))
          · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
            · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
              · exact Or.inl (cyc6 2 4 5 3 7 6 (by decide) r24 w4.1 (G.rsymm _ _ r35) r37 (G.rsymm _ _ w6.1) (G.rsymm _ _ r26))
              · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                  · exact Or.inl (cyc6 0 1 6 2 3 5 (by decide) w0.1 r16 (G.rsymm _ _ r26) w2.1 r35 (G.rsymm _ _ r05))
                  · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                    · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
                      · exact Or.inl (cyc6 0 1 6 2 3 7 (by decide) w0.1 r16 (G.rsymm _ _ r26) w2.1 r37 (G.rsymm _ _ r07))
                      · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                        · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                          · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                            · exact Or.inl (cyc6 1 2 3 5 7 6 (by decide) r12 w2.1 r35 r57 (G.rsymm _ _ w6.1) (G.rsymm _ _ r16))
                            · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                              · exact Or.inl (cyc6 1 2 5 3 7 6 (by decide) r12 r25 (G.rsymm _ _ r35) r37 (G.rsymm _ _ w6.1) (G.rsymm _ _ r16))
                              · exact Or.inr (cyc6 0 1 4 2 5 7 (by decide) w0.2 b14 (G.bsymm _ _ b24) b25 b57 (G.bsymm _ _ b07))
                          · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                            · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
                              · exact Or.inl (cyc6 1 3 2 6 5 7 (by decide) r13 (G.rsymm _ _ w2.1) r26 (G.rsymm _ _ r56) r57 (G.rsymm _ _ r17))
                              · exact Or.inr (cyc6 0 2 1 7 4 5 (by decide) b02 (G.bsymm _ _ b12) b17 (G.bsymm _ _ b47) w4.2 (G.bsymm _ _ b05))
                            · exact Or.inr (cyc6 0 1 2 4 5 7 (by decide) w0.2 b12 b24 w4.2 b57 (G.bsymm _ _ b07))
                        · exact Or.inr (cyc6 0 1 3 2 4 5 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b24 w4.2 (G.bsymm _ _ b05))
                    · exact Or.inr (cyc6 0 1 4 7 6 5 (by decide) w0.2 b14 b47 (G.bsymm _ _ w6.2) (G.bsymm _ _ b56) (G.bsymm _ _ b05))
                · exact Or.inr (cyc6 0 1 6 7 4 2 (by decide) w0.2 b16 w6.2 (G.bsymm _ _ b47) (G.bsymm _ _ b24) (G.bsymm _ _ b02))
            · exact Or.inr (cyc6 0 1 4 7 3 2 (by decide) w0.2 b14 b47 (G.bsymm _ _ b37) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
        · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
          · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
            · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
              · exact Or.inl (cyc6 2 3 5 6 7 4 (by decide) w2.1 r35 r56 w6.1 (G.rsymm _ _ r47) (G.rsymm _ _ r24))
              · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
                · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                  · exact Or.inl (cyc6 0 1 3 5 4 7 (by decide) w0.1 r13 r35 (G.rsymm _ _ w4.1) r47 (G.rsymm _ _ r07))
                  · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
                    · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                      · exact Or.inl (cyc6 0 1 6 5 4 7 (by decide) w0.1 r16 (G.rsymm _ _ r56) (G.rsymm _ _ w4.1) r47 (G.rsymm _ _ r07))
                      · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                        · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                          · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                            · exact Or.inl (cyc6 0 4 5 3 6 7 (by decide) r04 w4.1 (G.rsymm _ _ r35) r36 w6.1 (G.rsymm _ _ r07))
                            · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
                              · exact Or.inl (cyc6 0 4 3 5 6 7 (by decide) r04 (G.rsymm _ _ r34) r35 r56 w6.1 (G.rsymm _ _ r07))
                              · exact Or.inr (cyc6 0 1 4 3 6 2 (by decide) w0.2 b14 (G.bsymm _ _ b34) b36 (G.bsymm _ _ b26) (G.bsymm _ _ b02))
                          · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                            · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                              · exact Or.inl (cyc6 0 5 4 7 3 6 (by decide) r05 (G.rsymm _ _ w4.1) r47 (G.rsymm _ _ r37) r36 (G.rsymm _ _ r06))
                              · exact Or.inr (cyc6 0 4 1 3 2 6 (by decide) b04 (G.bsymm _ _ b14) b13 (G.bsymm _ _ w2.2) b26 (G.bsymm _ _ b06))
                            · exact Or.inr (cyc6 0 1 6 3 2 4 (by decide) w0.2 b16 (G.bsymm _ _ b36) (G.bsymm _ _ w2.2) b24 (G.bsymm _ _ b04))
                        · exact Or.inr (cyc6 0 1 3 2 4 5 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b24 w4.2 (G.bsymm _ _ b05))
                    · exact Or.inr (cyc6 0 1 3 7 6 2 (by decide) w0.2 b13 b37 (G.bsymm _ _ w6.2) (G.bsymm _ _ b26) (G.bsymm _ _ b02))
                · exact Or.inr (cyc6 0 1 4 2 6 7 (by decide) w0.2 b14 (G.bsymm _ _ b24) b26 w6.2 (G.bsymm _ _ b07))
            · exact Or.inr (cyc6 0 1 4 5 6 2 (by decide) w0.2 b14 w4.2 b56 (G.bsymm _ _ b26) (G.bsymm _ _ b02))
          · exact Or.inr (cyc6 0 1 4 7 6 2 (by decide) w0.2 b14 b47 (G.bsymm _ _ w6.2) (G.bsymm _ _ b26) (G.bsymm _ _ b02))
      · exact Or.inr (cyc6 0 1 4 5 3 2 (by decide) w0.2 b14 w4.2 (G.bsymm _ _ b35) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))

/-- An explicit finite certificate on eight vertices. This proof has 541 leaves. -/
theorem seed67 (G : Game 8) : Has 8 6 G.red ∨ Has 8 7 G.blue := by
  have w0 := G.pair (a := 0) (b := 1) (by decide) (by decide) ⟨rfl,by decide⟩
  have w2 := G.pair (a := 2) (b := 3) (by decide) (by decide) ⟨rfl,by decide⟩
  have w4 := G.pair (a := 4) (b := 5) (by decide) (by decide) ⟨rfl,by decide⟩
  have w6 := G.pair (a := 6) (b := 7) (by decide) (by decide) ⟨rfl,by decide⟩
  rcases G.cover 0 2 (by decide) (by decide) (by decide) with r02|b02
  · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
    · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
      · exact Or.inl (cyc6 0 1 4 5 3 2 (by decide) w0.1 r14 w4.1 (G.rsymm _ _ r35) (G.rsymm _ _ w2.1) (G.rsymm _ _ r02))
      · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
        · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
          · exact Or.inl (cyc6 0 1 4 7 6 2 (by decide) w0.1 r14 r47 (G.rsymm _ _ w6.1) (G.rsymm _ _ r26) (G.rsymm _ _ r02))
          · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
            · exact Or.inl (cyc6 0 1 4 5 6 2 (by decide) w0.1 r14 w4.1 r56 (G.rsymm _ _ r26) (G.rsymm _ _ r02))
            · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
              · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
                · exact Or.inl (cyc6 2 3 4 5 7 6 (by decide) w2.1 r34 w4.1 r57 (G.rsymm _ _ w6.1) (G.rsymm _ _ r26))
                · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                  · exact Or.inl (cyc6 1 2 6 7 5 4 (by decide) r12 r26 w6.1 (G.rsymm _ _ r57) (G.rsymm _ _ w4.1) (G.rsymm _ _ r14))
                  · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                    · exact Or.inl (cyc6 0 1 4 5 7 6 (by decide) w0.1 r14 w4.1 r57 (G.rsymm _ _ w6.1) (G.rsymm _ _ r06))
                    · exact Or.inr (cyc7 0 1 2 3 4 5 6 (by decide) w0.2 b12 w2.2 b34 w4.2 b56 (G.bsymm _ _ b06))
              · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
                  · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                    · exact Or.inl (cyc6 0 1 2 6 4 5 (by decide) w0.1 r12 r26 (G.rsymm _ _ r46) w4.1 (G.rsymm _ _ r05))
                    · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
                      · exact Or.inl (cyc6 0 2 1 4 6 7 (by decide) r02 (G.rsymm _ _ r12) r14 r46 w6.1 (G.rsymm _ _ r07))
                      · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                        · exact Or.inl (cyc6 0 1 4 6 2 3 (by decide) w0.1 r14 r46 (G.rsymm _ _ r26) w2.1 (G.rsymm _ _ r03))
                        · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
                          · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
                            · exact Or.inl (cyc6 0 1 7 6 4 2 (by decide) w0.1 r17 (G.rsymm _ _ w6.1) (G.rsymm _ _ r46) (G.rsymm _ _ r24) (G.rsymm _ _ r02))
                            · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                              · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                                · exact Or.inl (cyc6 0 1 2 5 4 6 (by decide) w0.1 r12 r25 (G.rsymm _ _ w4.1) r46 (G.rsymm _ _ r06))
                                · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                                  · exact Or.inl (cyc6 0 1 6 4 5 2 (by decide) w0.1 r16 (G.rsymm _ _ r46) w4.1 (G.rsymm _ _ r25) (G.rsymm _ _ r02))
                                  · exact Or.inr (cyc7 0 1 6 7 4 5 3 (by decide) w0.2 b16 w6.2 (G.bsymm _ _ b47) w4.2 (G.bsymm _ _ b35) (G.bsymm _ _ b03))
                              · exact Or.inr (cyc7 0 1 7 4 5 2 3 (by decide) w0.2 b17 (G.bsymm _ _ b47) w4.2 (G.bsymm _ _ b25) w2.2 (G.bsymm _ _ b03))
                          · exact Or.inr (cyc7 0 3 2 4 5 6 7 (by decide) b03 (G.bsymm _ _ w2.2) b24 w4.2 b56 w6.2 (G.bsymm _ _ b07))
                  · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                    · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
                      · exact Or.inl (cyc6 0 1 3 2 6 7 (by decide) w0.1 r13 (G.rsymm _ _ w2.1) r26 w6.1 (G.rsymm _ _ r07))
                      · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                        · exact Or.inl (cyc6 0 2 3 1 4 5 (by decide) r02 w2.1 (G.rsymm _ _ r13) r14 w4.1 (G.rsymm _ _ r05))
                        · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
                          · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
                            · exact Or.inl (cyc6 0 1 3 7 6 2 (by decide) w0.1 r13 r37 (G.rsymm _ _ w6.1) (G.rsymm _ _ r26) (G.rsymm _ _ r02))
                            · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                              · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                                · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                                  · exact Or.inl (cyc6 0 1 6 3 2 4 (by decide) w0.1 r16 (G.rsymm _ _ r36) (G.rsymm _ _ w2.1) r24 (G.rsymm _ _ r04))
                                  · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r15|b15
                                    · exact Or.inl (cyc6 0 2 3 1 5 4 (by decide) r02 w2.1 (G.rsymm _ _ r13) r15 (G.rsymm _ _ w4.1) (G.rsymm _ _ r04))
                                    · exact Or.inr (cyc7 0 1 5 4 6 3 7 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) b46 (G.bsymm _ _ b36) b37 (G.bsymm _ _ b07))
                                · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                                  · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                                    · exact Or.inl (cyc6 1 4 5 2 7 6 (by decide) r14 w4.1 (G.rsymm _ _ r25) r27 (G.rsymm _ _ w6.1) (G.rsymm _ _ r16))
                                    · exact Or.inr (cyc7 0 4 6 7 3 2 5 (by decide) b04 b46 w6.2 (G.bsymm _ _ b37) (G.bsymm _ _ w2.2) b25 (G.bsymm _ _ b05))
                                  · exact Or.inr (cyc7 0 4 6 7 2 3 5 (by decide) b04 b46 w6.2 (G.bsymm _ _ b27) w2.2 b35 (G.bsymm _ _ b05))
                              · exact Or.inr (cyc7 0 1 6 4 5 3 7 (by decide) w0.2 b16 (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b35) b37 (G.bsymm _ _ b07))
                          · exact Or.inr (cyc7 0 5 3 2 4 6 7 (by decide) b05 (G.bsymm _ _ b35) (G.bsymm _ _ w2.2) b24 b46 w6.2 (G.bsymm _ _ b07))
                    · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                      · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                        · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
                          · exact Or.inl (cyc6 0 4 1 2 6 7 (by decide) r04 (G.rsymm _ _ r14) r12 r26 w6.1 (G.rsymm _ _ r07))
                          · exact Or.inr (cyc7 0 1 3 5 4 6 7 (by decide) w0.2 b13 b35 (G.bsymm _ _ w4.2) b46 w6.2 (G.bsymm _ _ b07))
                        · exact Or.inr (cyc7 0 1 3 5 6 7 4 (by decide) w0.2 b13 b35 b56 w6.2 (G.bsymm _ _ b47) (G.bsymm _ _ b04))
                      · exact Or.inr (cyc7 0 1 3 5 4 7 6 (by decide) w0.2 b13 b35 (G.bsymm _ _ w4.2) b47 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
                  · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                    · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
                      · exact Or.inl (cyc6 0 1 4 3 2 6 (by decide) w0.1 r14 (G.rsymm _ _ r34) (G.rsymm _ _ w2.1) r26 (G.rsymm _ _ r06))
                      · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                        · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                          · exact Or.inl (cyc6 0 5 4 1 6 7 (by decide) r05 (G.rsymm _ _ w4.1) (G.rsymm _ _ r14) r16 w6.1 (G.rsymm _ _ r07))
                          · exact Or.inr (cyc7 0 1 2 3 4 7 5 (by decide) w0.2 b12 w2.2 b34 b47 (G.bsymm _ _ b57) (G.bsymm _ _ b05))
                        · exact Or.inr (cyc7 1 2 3 4 5 7 6 (by decide) b12 w2.2 b34 w4.2 b57 (G.bsymm _ _ w6.2) (G.bsymm _ _ b16))
                    · exact Or.inr (cyc7 0 1 2 3 5 7 6 (by decide) w0.2 b12 w2.2 b35 b57 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                  · exact Or.inr (cyc7 0 1 2 3 5 4 7 (by decide) w0.2 b12 w2.2 b35 (G.bsymm _ _ w4.2) b47 (G.bsymm _ _ b07))
        · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
          · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
            · exact Or.inl (cyc6 0 1 4 5 6 7 (by decide) w0.1 r14 w4.1 r56 w6.1 (G.rsymm _ _ r07))
            · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
              · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
                · exact Or.inl (cyc6 0 2 3 4 6 7 (by decide) r02 w2.1 r34 r46 w6.1 (G.rsymm _ _ r07))
                · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                  · exact Or.inl (cyc6 0 1 4 3 2 7 (by decide) w0.1 r14 (G.rsymm _ _ r34) (G.rsymm _ _ w2.1) r27 (G.rsymm _ _ r07))
                  · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
                    · exact Or.inl (cyc6 0 2 3 4 1 7 (by decide) r02 w2.1 r34 (G.rsymm _ _ r14) r17 (G.rsymm _ _ r07))
                    · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                      · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                        · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                          · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                            · exact Or.inl (cyc6 0 5 4 1 6 7 (by decide) r05 (G.rsymm _ _ w4.1) (G.rsymm _ _ r14) r16 w6.1 (G.rsymm _ _ r07))
                            · exact Or.inr (cyc7 1 6 4 5 3 2 7 (by decide) b16 (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b35) (G.bsymm _ _ w2.2) b27 (G.bsymm _ _ b17))
                          · exact Or.inr (cyc7 0 1 7 6 2 3 5 (by decide) w0.2 b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b26) w2.2 b35 (G.bsymm _ _ b05))
                        · exact Or.inr (cyc7 0 1 7 6 4 5 3 (by decide) w0.2 b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b35) (G.bsymm _ _ b03))
                      · exact Or.inr (cyc7 0 1 7 2 3 5 4 (by decide) w0.2 b17 (G.bsymm _ _ b27) w2.2 b35 (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
              · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
                · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                  · exact Or.inl (cyc6 0 2 5 4 1 7 (by decide) r02 r25 (G.rsymm _ _ w4.1) (G.rsymm _ _ r14) r17 (G.rsymm _ _ r07))
                  · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                    · exact Or.inl (cyc6 0 1 7 6 3 2 (by decide) w0.1 r17 (G.rsymm _ _ w6.1) (G.rsymm _ _ r36) (G.rsymm _ _ w2.1) (G.rsymm _ _ r02))
                    · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                      · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
                        · exact Or.inl (cyc6 0 2 3 7 1 4 (by decide) r02 w2.1 r37 (G.rsymm _ _ r17) r14 (G.rsymm _ _ r04))
                        · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                          · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
                            · exact Or.inl (cyc6 0 2 1 4 6 7 (by decide) r02 (G.rsymm _ _ r12) r14 r46 w6.1 (G.rsymm _ _ r07))
                            · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                              · exact Or.inl (cyc6 0 2 1 4 5 7 (by decide) r02 (G.rsymm _ _ r12) r14 w4.1 r57 (G.rsymm _ _ r07))
                              · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                                · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                                  · exact Or.inl (cyc6 0 3 2 1 4 7 (by decide) r03 (G.rsymm _ _ w2.1) (G.rsymm _ _ r12) r14 r47 (G.rsymm _ _ r07))
                                  · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                                    · exact Or.inl (cyc6 0 3 2 1 4 5 (by decide) r03 (G.rsymm _ _ w2.1) (G.rsymm _ _ r12) r14 w4.1 (G.rsymm _ _ r05))
                                    · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                                      · exact Or.inl (cyc6 0 3 2 1 6 7 (by decide) r03 (G.rsymm _ _ w2.1) (G.rsymm _ _ r12) r16 w6.1 (G.rsymm _ _ r07))
                                      · exact Or.inr (cyc7 0 1 6 2 3 4 5 (by decide) w0.2 b16 (G.bsymm _ _ b26) w2.2 b34 w4.2 (G.bsymm _ _ b05))
                                · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r15|b15
                                  · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                                    · exact Or.inl (cyc6 0 4 5 1 6 7 (by decide) r04 w4.1 (G.rsymm _ _ r15) r16 w6.1 (G.rsymm _ _ r07))
                                    · exact Or.inr (cyc7 0 1 6 4 5 2 3 (by decide) w0.2 b16 (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b25) w2.2 (G.bsymm _ _ b03))
                                  · exact Or.inr (cyc7 0 1 5 4 6 2 3 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) b46 (G.bsymm _ _ b26) w2.2 (G.bsymm _ _ b03))
                          · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                            · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                              · exact Or.inl (cyc6 0 5 4 1 7 6 (by decide) r05 (G.rsymm _ _ w4.1) (G.rsymm _ _ r14) r17 (G.rsymm _ _ w6.1) (G.rsymm _ _ r06))
                              · exact Or.inr (cyc7 0 1 2 3 4 5 6 (by decide) w0.2 b12 w2.2 b34 w4.2 b56 (G.bsymm _ _ b06))
                            · exact Or.inr (cyc7 0 1 2 3 7 6 5 (by decide) w0.2 b12 w2.2 b37 (G.bsymm _ _ w6.2) (G.bsymm _ _ b56) (G.bsymm _ _ b05))
                      · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                        · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                          · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                            · exact Or.inl (cyc6 0 2 3 1 6 7 (by decide) r02 w2.1 (G.rsymm _ _ r13) r16 w6.1 (G.rsymm _ _ r07))
                            · exact Or.inr (cyc7 0 1 3 2 6 5 4 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b26 (G.bsymm _ _ b56) (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
                          · exact Or.inr (cyc7 0 1 6 2 3 5 4 (by decide) w0.2 b16 (G.bsymm _ _ b26) w2.2 b35 (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
                        · exact Or.inr (cyc7 0 1 2 3 6 5 4 (by decide) w0.2 b12 w2.2 b36 (G.bsymm _ _ b56) (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
                · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                  · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                    · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
                      · exact Or.inl (cyc6 0 4 1 2 3 7 (by decide) r04 (G.rsymm _ _ r14) r12 w2.1 r37 (G.rsymm _ _ r07))
                      · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                        · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                          · exact Or.inl (cyc6 0 3 2 1 4 5 (by decide) r03 (G.rsymm _ _ w2.1) (G.rsymm _ _ r12) r14 w4.1 (G.rsymm _ _ r05))
                          · exact Or.inr (cyc7 0 1 7 6 5 4 3 (by decide) w0.2 b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b56) (G.bsymm _ _ w4.2) (G.bsymm _ _ b34) (G.bsymm _ _ b03))
                        · exact Or.inr (cyc7 0 1 7 6 2 3 5 (by decide) w0.2 b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b26) w2.2 b35 (G.bsymm _ _ b05))
                    · exact Or.inr (cyc7 1 2 3 4 5 6 7 (by decide) b12 w2.2 b34 w4.2 b56 w6.2 (G.bsymm _ _ b17))
                  · exact Or.inr (cyc7 0 1 7 6 2 3 4 (by decide) w0.2 b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b26) w2.2 b34 (G.bsymm _ _ b04))
          · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r15|b15
            · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
              · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                · exact Or.inl (cyc6 0 2 3 1 5 4 (by decide) r02 w2.1 (G.rsymm _ _ r13) r15 (G.rsymm _ _ w4.1) (G.rsymm _ _ r04))
                · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
                  · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                    · exact Or.inl (cyc6 0 1 4 6 7 2 (by decide) w0.1 r14 r46 w6.1 (G.rsymm _ _ r27) (G.rsymm _ _ r02))
                    · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                      · exact Or.inl (cyc6 0 1 4 6 3 2 (by decide) w0.1 r14 r46 (G.rsymm _ _ r36) (G.rsymm _ _ w2.1) (G.rsymm _ _ r02))
                      · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                        · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                          · exact Or.inl (cyc6 0 1 5 7 6 4 (by decide) w0.1 r15 r57 (G.rsymm _ _ w6.1) (G.rsymm _ _ r46) (G.rsymm _ _ r04))
                          · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                            · exact Or.inl (cyc6 0 1 6 4 5 2 (by decide) w0.1 r16 (G.rsymm _ _ r46) w4.1 (G.rsymm _ _ r25) (G.rsymm _ _ r02))
                            · exact Or.inr (cyc7 0 1 6 2 3 5 7 (by decide) w0.2 b16 (G.bsymm _ _ b26) w2.2 b35 b57 (G.bsymm _ _ b07))
                        · exact Or.inr (cyc7 0 1 3 5 2 6 7 (by decide) w0.2 b13 b35 (G.bsymm _ _ b25) b26 w6.2 (G.bsymm _ _ b07))
                  · exact Or.inr (cyc7 0 1 3 5 4 6 7 (by decide) w0.2 b13 b35 (G.bsymm _ _ w4.2) b46 w6.2 (G.bsymm _ _ b07))
              · exact Or.inr (cyc7 0 4 5 3 2 6 7 (by decide) b04 w4.2 (G.bsymm _ _ b35) (G.bsymm _ _ w2.2) b26 w6.2 (G.bsymm _ _ b07))
            · exact Or.inr (cyc7 0 1 5 3 2 6 7 (by decide) w0.2 b15 (G.bsymm _ _ b35) (G.bsymm _ _ w2.2) b26 w6.2 (G.bsymm _ _ b07))
    · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
      · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
        · exact Or.inl (cyc6 0 1 7 6 3 2 (by decide) w0.1 r17 (G.rsymm _ _ w6.1) (G.rsymm _ _ r36) (G.rsymm _ _ w2.1) (G.rsymm _ _ r02))
        · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
          · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
            · exact Or.inl (cyc6 0 2 3 6 4 5 (by decide) r02 w2.1 r36 (G.rsymm _ _ r46) w4.1 (G.rsymm _ _ r05))
            · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
              · exact Or.inl (cyc6 0 2 3 6 7 5 (by decide) r02 w2.1 r36 w6.1 (G.rsymm _ _ r57) (G.rsymm _ _ r05))
              · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                  · exact Or.inl (cyc6 0 3 6 7 4 5 (by decide) r03 r36 w6.1 (G.rsymm _ _ r47) w4.1 (G.rsymm _ _ r05))
                  · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                    · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                      · exact Or.inl (cyc6 0 3 2 7 6 5 (by decide) r03 (G.rsymm _ _ w2.1) r27 (G.rsymm _ _ w6.1) (G.rsymm _ _ r56) (G.rsymm _ _ r05))
                      · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
                        · exact Or.inl (cyc6 0 2 4 5 6 3 (by decide) r02 r24 w4.1 r56 (G.rsymm _ _ r36) (G.rsymm _ _ r03))
                        · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r15|b15
                          · exact Or.inl (cyc6 0 1 5 6 3 2 (by decide) w0.1 r15 r56 (G.rsymm _ _ r36) (G.rsymm _ _ w2.1) (G.rsymm _ _ r02))
                          · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                            · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                              · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                                · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                                  · exact Or.inl (cyc6 0 1 2 3 5 6 (by decide) w0.1 r12 w2.1 r35 r56 (G.rsymm _ _ r06))
                                  · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
                                    · exact Or.inl (cyc6 0 1 3 4 5 6 (by decide) w0.1 r13 r34 w4.1 r56 (G.rsymm _ _ r06))
                                    · exact Or.inr (cyc7 1 2 3 4 6 7 5 (by decide) b12 w2.2 b34 b46 w6.2 (G.bsymm _ _ b57) (G.bsymm _ _ b15))
                                · exact Or.inr (cyc7 1 3 2 7 6 4 5 (by decide) b13 (G.bsymm _ _ w2.2) b27 (G.bsymm _ _ w6.2) (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b15))
                              · exact Or.inr (cyc7 0 1 5 4 2 7 6 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) (G.bsymm _ _ b24) b27 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                            · exact Or.inr (cyc7 1 4 6 7 2 3 5 (by decide) b14 b46 w6.2 (G.bsymm _ _ b27) w2.2 b35 (G.bsymm _ _ b15))
                    · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                      · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
                        · exact Or.inl (cyc6 0 1 3 2 4 5 (by decide) w0.1 r13 (G.rsymm _ _ w2.1) r24 w4.1 (G.rsymm _ _ r05))
                        · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                          · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                            · exact Or.inl (cyc6 0 1 3 6 7 2 (by decide) w0.1 r13 r36 w6.1 (G.rsymm _ _ r27) (G.rsymm _ _ r02))
                            · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                              · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r15|b15
                                · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                                  · exact Or.inl (cyc6 0 1 5 3 2 6 (by decide) w0.1 r15 (G.rsymm _ _ r35) (G.rsymm _ _ w2.1) r26 (G.rsymm _ _ r06))
                                  · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                                    · exact Or.inl (cyc6 0 2 3 1 5 4 (by decide) r02 w2.1 (G.rsymm _ _ r13) r15 (G.rsymm _ _ w4.1) (G.rsymm _ _ r04))
                                    · exact Or.inr (cyc7 0 1 7 2 6 5 4 (by decide) w0.2 b17 (G.bsymm _ _ b27) b26 (G.bsymm _ _ b56) (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
                                · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
                                  · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
                                    · exact Or.inl (cyc6 0 5 4 3 7 6 (by decide) r05 (G.rsymm _ _ w4.1) (G.rsymm _ _ r34) r37 (G.rsymm _ _ w6.1) (G.rsymm _ _ r06))
                                    · exact Or.inr (cyc7 1 4 3 2 7 6 5 (by decide) b14 (G.bsymm _ _ b34) (G.bsymm _ _ w2.2) b27 (G.bsymm _ _ w6.2) (G.bsymm _ _ b56) (G.bsymm _ _ b15))
                                  · exact Or.inr (cyc7 1 4 2 3 7 6 5 (by decide) b14 (G.bsymm _ _ b24) w2.2 b37 (G.bsymm _ _ w6.2) (G.bsymm _ _ b56) (G.bsymm _ _ b15))
                              · exact Or.inr (cyc7 0 1 7 2 4 5 6 (by decide) w0.2 b17 (G.bsymm _ _ b27) b24 w4.2 b56 (G.bsymm _ _ b06))
                          · exact Or.inr (cyc7 1 4 2 3 5 6 7 (by decide) b14 (G.bsymm _ _ b24) w2.2 b35 b56 w6.2 (G.bsymm _ _ b17))
                      · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                        · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                          · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                            · exact Or.inl (cyc6 0 3 6 7 2 5 (by decide) r03 r36 w6.1 (G.rsymm _ _ r27) r25 (G.rsymm _ _ r05))
                            · exact Or.inr (cyc7 1 3 2 7 6 5 4 (by decide) b13 (G.bsymm _ _ w2.2) b27 (G.bsymm _ _ w6.2) (G.bsymm _ _ b56) (G.bsymm _ _ w4.2) (G.bsymm _ _ b14))
                          · exact Or.inr (cyc7 1 3 2 6 7 5 4 (by decide) b13 (G.bsymm _ _ w2.2) b26 w6.2 (G.bsymm _ _ b57) (G.bsymm _ _ w4.2) (G.bsymm _ _ b14))
                        · exact Or.inr (cyc7 1 3 2 5 4 6 7 (by decide) b13 (G.bsymm _ _ w2.2) b25 (G.bsymm _ _ w4.2) b46 w6.2 (G.bsymm _ _ b17))
                · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                  · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                    · exact Or.inl (cyc6 0 2 7 6 3 5 (by decide) r02 r27 (G.rsymm _ _ w6.1) (G.rsymm _ _ r36) r35 (G.rsymm _ _ r05))
                    · exact Or.inr (cyc7 0 1 4 5 7 2 3 (by decide) w0.2 b14 w4.2 b57 (G.bsymm _ _ b27) w2.2 (G.bsymm _ _ b03))
                  · exact Or.inr (cyc7 0 1 7 6 4 5 3 (by decide) w0.2 b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b35) (G.bsymm _ _ b03))
          · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
            · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r15|b15
              · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                · exact Or.inl (cyc6 0 1 5 7 6 2 (by decide) w0.1 r15 r57 (G.rsymm _ _ w6.1) (G.rsymm _ _ r26) (G.rsymm _ _ r02))
                · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                  · exact Or.inl (cyc6 0 1 5 3 6 2 (by decide) w0.1 r15 (G.rsymm _ _ r35) r36 (G.rsymm _ _ r26) (G.rsymm _ _ r02))
                  · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
                    · exact Or.inl (cyc6 0 1 5 4 6 2 (by decide) w0.1 r15 (G.rsymm _ _ w4.1) r46 (G.rsymm _ _ r26) (G.rsymm _ _ r02))
                    · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                      · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                        · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
                          · exact Or.inl (cyc6 0 1 5 4 3 2 (by decide) w0.1 r15 (G.rsymm _ _ w4.1) (G.rsymm _ _ r34) (G.rsymm _ _ w2.1) (G.rsymm _ _ r02))
                          · exact Or.inr (cyc7 0 1 7 6 4 3 5 (by decide) w0.2 b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b46) (G.bsymm _ _ b34) b35 (G.bsymm _ _ b05))
                        · exact Or.inr (cyc7 1 2 3 5 4 6 7 (by decide) b12 w2.2 b35 (G.bsymm _ _ w4.2) b46 w6.2 (G.bsymm _ _ b17))
                      · exact Or.inr (cyc7 0 1 7 6 4 5 3 (by decide) w0.2 b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b35) (G.bsymm _ _ b03))
              · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                  · exact Or.inl (cyc6 0 2 3 6 7 4 (by decide) r02 w2.1 r36 w6.1 (G.rsymm _ _ r47) (G.rsymm _ _ r04))
                  · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                    · exact Or.inl (cyc6 0 2 6 3 5 4 (by decide) r02 r26 (G.rsymm _ _ r36) r35 (G.rsymm _ _ w4.1) (G.rsymm _ _ r04))
                    · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                      · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                        · exact Or.inl (cyc6 0 2 3 6 5 4 (by decide) r02 w2.1 r36 (G.rsymm _ _ r56) (G.rsymm _ _ w4.1) (G.rsymm _ _ r04))
                        · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
                          · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                            · exact Or.inl (cyc6 2 3 6 7 5 4 (by decide) w2.1 r36 w6.1 (G.rsymm _ _ r57) (G.rsymm _ _ w4.1) (G.rsymm _ _ r24))
                            · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                              · exact Or.inl (cyc6 0 1 3 6 7 2 (by decide) w0.1 r13 r36 w6.1 (G.rsymm _ _ r27) (G.rsymm _ _ r02))
                              · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                                · exact Or.inl (cyc6 0 3 6 7 2 4 (by decide) r03 r36 w6.1 (G.rsymm _ _ r27) r24 (G.rsymm _ _ r04))
                                · exact Or.inr (cyc7 0 1 4 7 6 5 3 (by decide) w0.2 b14 b47 (G.bsymm _ _ w6.2) (G.bsymm _ _ b56) (G.bsymm _ _ b35) (G.bsymm _ _ b03))
                          · exact Or.inr (cyc7 0 1 7 4 2 3 5 (by decide) w0.2 b17 (G.bsymm _ _ b47) (G.bsymm _ _ b24) w2.2 b35 (G.bsymm _ _ b05))
                      · exact Or.inr (cyc7 0 1 4 7 2 3 5 (by decide) w0.2 b14 b47 (G.bsymm _ _ b27) w2.2 b35 (G.bsymm _ _ b05))
                · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                  · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                    · exact Or.inl (cyc6 0 1 3 6 7 2 (by decide) w0.1 r13 r36 w6.1 (G.rsymm _ _ r27) (G.rsymm _ _ r02))
                    · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
                      · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                        · exact Or.inl (cyc6 0 1 6 7 3 2 (by decide) w0.1 r16 w6.1 (G.rsymm _ _ r37) (G.rsymm _ _ w2.1) (G.rsymm _ _ r02))
                        · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
                          · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                            · exact Or.inl (cyc6 2 4 5 3 6 7 (by decide) r24 w4.1 (G.rsymm _ _ r35) r36 w6.1 (G.rsymm _ _ r27))
                            · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                              · exact Or.inl (cyc6 2 3 7 6 5 4 (by decide) w2.1 r37 (G.rsymm _ _ w6.1) (G.rsymm _ _ r56) (G.rsymm _ _ w4.1) (G.rsymm _ _ r24))
                              · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
                                · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                                  · exact Or.inl (cyc6 2 3 4 5 7 6 (by decide) w2.1 r34 w4.1 r57 (G.rsymm _ _ w6.1) (G.rsymm _ _ r26))
                                  · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                                    · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                                      · exact Or.inl (cyc6 0 2 4 3 7 6 (by decide) r02 r24 (G.rsymm _ _ r34) r37 (G.rsymm _ _ w6.1) (G.rsymm _ _ r06))
                                      · exact Or.inr (cyc7 0 4 5 3 1 7 6 (by decide) b04 w4.2 (G.bsymm _ _ b35) (G.bsymm _ _ b13) b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                                    · exact Or.inr (cyc7 0 3 1 6 7 5 4 (by decide) b03 (G.bsymm _ _ b13) b16 w6.2 (G.bsymm _ _ b57) (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
                                · exact Or.inr (cyc7 0 1 7 6 5 3 4 (by decide) w0.2 b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b56) (G.bsymm _ _ b35) b34 (G.bsymm _ _ b04))
                          · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                            · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                              · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
                                · exact Or.inl (cyc6 2 3 6 4 5 7 (by decide) w2.1 r36 (G.rsymm _ _ r46) w4.1 r57 (G.rsymm _ _ r27))
                                · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                                  · exact Or.inl (cyc6 0 2 3 5 7 6 (by decide) r02 w2.1 r35 r57 (G.rsymm _ _ w6.1) (G.rsymm _ _ r06))
                                  · exact Or.inr (cyc7 0 1 6 4 2 3 5 (by decide) w0.2 b16 (G.bsymm _ _ b46) (G.bsymm _ _ b24) w2.2 b35 (G.bsymm _ _ b05))
                              · exact Or.inr (cyc7 1 3 2 4 5 7 6 (by decide) b13 (G.bsymm _ _ w2.2) b24 w4.2 b57 (G.bsymm _ _ w6.2) (G.bsymm _ _ b16))
                            · exact Or.inr (cyc7 0 4 2 3 1 7 6 (by decide) b04 (G.bsymm _ _ b24) w2.2 (G.bsymm _ _ b13) b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                      · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
                        · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                          · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
                            · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                              · exact Or.inl (cyc6 2 3 5 4 6 7 (by decide) w2.1 r35 (G.rsymm _ _ w4.1) r46 w6.1 (G.rsymm _ _ r27))
                              · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                                · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                                  · exact Or.inl (cyc6 2 3 6 7 5 4 (by decide) w2.1 r36 w6.1 (G.rsymm _ _ r57) (G.rsymm _ _ w4.1) (G.rsymm _ _ r24))
                                  · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                                    · exact Or.inl (cyc6 0 1 2 5 4 6 (by decide) w0.1 r12 r25 (G.rsymm _ _ w4.1) r46 (G.rsymm _ _ r06))
                                    · exact Or.inr (cyc7 0 1 2 3 7 5 4 (by decide) w0.2 b12 w2.2 b37 (G.bsymm _ _ b57) (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
                                · exact Or.inr (cyc7 0 1 4 5 3 7 6 (by decide) w0.2 b14 w4.2 (G.bsymm _ _ b35) b37 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                            · exact Or.inr (cyc7 0 1 3 7 6 4 5 (by decide) w0.2 b13 b37 (G.bsymm _ _ w6.2) (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b05))
                          · exact Or.inr (cyc7 0 1 7 3 2 5 4 (by decide) w0.2 b17 (G.bsymm _ _ b37) (G.bsymm _ _ w2.2) b25 (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
                        · exact Or.inr (cyc7 0 1 7 3 2 4 5 (by decide) w0.2 b17 (G.bsymm _ _ b37) (G.bsymm _ _ w2.2) b24 w4.2 (G.bsymm _ _ b05))
                  · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
                    · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                      · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                        · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                          · exact Or.inl (cyc6 2 3 5 4 7 6 (by decide) w2.1 r35 (G.rsymm _ _ w4.1) r47 (G.rsymm _ _ w6.1) (G.rsymm _ _ r26))
                          · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                            · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                              · exact Or.inl (cyc6 0 1 3 5 6 2 (by decide) w0.1 r13 r35 r56 (G.rsymm _ _ r26) (G.rsymm _ _ r02))
                              · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
                                · exact Or.inl (cyc6 0 1 3 5 4 2 (by decide) w0.1 r13 r35 (G.rsymm _ _ w4.1) (G.rsymm _ _ r24) (G.rsymm _ _ r02))
                                · exact Or.inr (cyc7 0 1 4 2 7 6 5 (by decide) w0.2 b14 (G.bsymm _ _ b24) b27 (G.bsymm _ _ w6.2) (G.bsymm _ _ b56) (G.bsymm _ _ b05))
                            · exact Or.inr (cyc7 0 1 3 2 7 4 5 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b27 (G.bsymm _ _ b47) w4.2 (G.bsymm _ _ b05))
                        · exact Or.inr (cyc7 0 1 7 2 3 5 4 (by decide) w0.2 b17 (G.bsymm _ _ b27) w2.2 b35 (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
                      · exact Or.inr (cyc7 0 3 2 7 1 4 5 (by decide) b03 (G.bsymm _ _ w2.2) b27 (G.bsymm _ _ b17) b14 w4.2 (G.bsymm _ _ b05))
                    · exact Or.inr (cyc7 0 1 7 2 3 4 5 (by decide) w0.2 b17 (G.bsymm _ _ b27) w2.2 b34 w4.2 (G.bsymm _ _ b05))
            · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
              · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
                · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                  · exact Or.inl (cyc6 0 2 4 5 3 6 (by decide) r02 r24 w4.1 (G.rsymm _ _ r35) r36 (G.rsymm _ _ r06))
                  · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                    · exact Or.inl (cyc6 2 4 5 3 6 7 (by decide) r24 w4.1 (G.rsymm _ _ r35) r36 w6.1 (G.rsymm _ _ r27))
                    · exact Or.inr (cyc7 0 5 4 1 7 2 6 (by decide) b05 (G.bsymm _ _ w4.2) (G.bsymm _ _ b14) b17 (G.bsymm _ _ b27) b26 (G.bsymm _ _ b06))
                · exact Or.inr (cyc7 0 1 7 6 2 4 5 (by decide) w0.2 b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b26) b24 w4.2 (G.bsymm _ _ b05))
              · exact Or.inr (cyc7 0 1 7 6 2 3 5 (by decide) w0.2 b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b26) w2.2 b35 (G.bsymm _ _ b05))
      · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
        · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
          · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
            · exact Or.inl (cyc6 0 2 3 4 6 7 (by decide) r02 w2.1 r34 r46 w6.1 (G.rsymm _ _ r07))
            · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
              · exact Or.inl (cyc6 0 2 3 4 5 7 (by decide) r02 w2.1 r34 w4.1 r57 (G.rsymm _ _ r07))
              · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                  · exact Or.inl (cyc6 0 1 2 3 4 7 (by decide) w0.1 r12 w2.1 r34 r47 (G.rsymm _ _ r07))
                  · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                    · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r15|b15
                      · exact Or.inl (cyc6 0 1 5 4 3 2 (by decide) w0.1 r15 (G.rsymm _ _ w4.1) (G.rsymm _ _ r34) (G.rsymm _ _ w2.1) (G.rsymm _ _ r02))
                      · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                        · exact Or.inl (cyc6 0 1 2 5 4 3 (by decide) w0.1 r12 r25 (G.rsymm _ _ w4.1) (G.rsymm _ _ r34) (G.rsymm _ _ r03))
                        · exact Or.inr (cyc7 1 4 7 6 3 2 5 (by decide) b14 b47 (G.bsymm _ _ w6.2) (G.bsymm _ _ b36) (G.bsymm _ _ w2.2) b25 (G.bsymm _ _ b15))
                    · exact Or.inr (cyc7 0 1 4 5 7 6 3 (by decide) w0.2 b14 w4.2 b57 (G.bsymm _ _ w6.2) (G.bsymm _ _ b36) (G.bsymm _ _ b03))
                · exact Or.inr (cyc7 1 2 3 6 7 5 4 (by decide) b12 w2.2 b36 w6.2 (G.bsymm _ _ b57) (G.bsymm _ _ w4.2) (G.bsymm _ _ b14))
          · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
            · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
              · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
                · exact Or.inl (cyc6 0 1 7 5 4 2 (by decide) w0.1 r17 (G.rsymm _ _ r57) (G.rsymm _ _ w4.1) (G.rsymm _ _ r24) (G.rsymm _ _ r02))
                · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                  · exact Or.inl (cyc6 0 2 4 5 6 7 (by decide) r02 r24 w4.1 r56 w6.1 (G.rsymm _ _ r07))
                  · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                    · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                      · exact Or.inl (cyc6 0 3 2 4 5 7 (by decide) r03 (G.rsymm _ _ w2.1) r24 w4.1 r57 (G.rsymm _ _ r07))
                      · exact Or.inr (cyc7 0 1 7 6 5 4 3 (by decide) w0.2 b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b56) (G.bsymm _ _ w4.2) (G.bsymm _ _ b34) (G.bsymm _ _ b03))
                    · exact Or.inr (cyc7 1 4 5 2 3 6 7 (by decide) b14 w4.2 (G.bsymm _ _ b25) w2.2 b36 w6.2 (G.bsymm _ _ b17))
              · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                  · exact Or.inl (cyc6 0 1 6 7 5 2 (by decide) w0.1 r16 w6.1 (G.rsymm _ _ r57) (G.rsymm _ _ r25) (G.rsymm _ _ r02))
                  · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                    · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                      · exact Or.inl (cyc6 0 2 3 5 7 6 (by decide) r02 w2.1 r35 r57 (G.rsymm _ _ w6.1) (G.rsymm _ _ r06))
                      · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
                        · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                          · exact Or.inl (cyc6 0 1 6 7 5 4 (by decide) w0.1 r16 w6.1 (G.rsymm _ _ r57) (G.rsymm _ _ w4.1) (G.rsymm _ _ r04))
                          · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                            · exact Or.inl (cyc6 0 2 3 1 6 7 (by decide) r02 w2.1 (G.rsymm _ _ r13) r16 w6.1 (G.rsymm _ _ r07))
                            · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                              · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
                                · exact Or.inl (cyc6 0 1 6 4 5 7 (by decide) w0.1 r16 (G.rsymm _ _ r46) w4.1 r57 (G.rsymm _ _ r07))
                                · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                                  · exact Or.inl (cyc6 0 1 6 5 7 2 (by decide) w0.1 r16 (G.rsymm _ _ r56) r57 (G.rsymm _ _ r27) (G.rsymm _ _ r02))
                                  · exact Or.inr (cyc7 0 1 3 2 5 6 4 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b25 b56 (G.bsymm _ _ b46) (G.bsymm _ _ b04))
                              · exact Or.inr (cyc7 0 1 3 6 7 2 4 (by decide) w0.2 b13 b36 w6.2 (G.bsymm _ _ b27) b24 (G.bsymm _ _ b04))
                        · exact Or.inr (cyc7 1 4 5 2 3 6 7 (by decide) b14 w4.2 (G.bsymm _ _ b25) w2.2 b36 w6.2 (G.bsymm _ _ b17))
                    · exact Or.inr (cyc7 0 1 4 5 2 3 6 (by decide) w0.2 b14 w4.2 (G.bsymm _ _ b25) w2.2 b36 (G.bsymm _ _ b06))
                · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                  · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                    · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r15|b15
                      · exact Or.inl (cyc6 0 1 5 7 6 2 (by decide) w0.1 r15 r57 (G.rsymm _ _ w6.1) (G.rsymm _ _ r26) (G.rsymm _ _ r02))
                      · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                        · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
                          · exact Or.inl (cyc6 0 2 7 6 4 5 (by decide) r02 r27 (G.rsymm _ _ w6.1) (G.rsymm _ _ r46) w4.1 (G.rsymm _ _ r05))
                          · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                            · exact Or.inl (cyc6 0 1 3 2 6 7 (by decide) w0.1 r13 (G.rsymm _ _ w2.1) r26 w6.1 (G.rsymm _ _ r07))
                            · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
                              · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                                · exact Or.inl (cyc6 0 2 3 7 6 5 (by decide) r02 w2.1 r37 (G.rsymm _ _ w6.1) (G.rsymm _ _ r56) (G.rsymm _ _ r05))
                                · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                                  · exact Or.inl (cyc6 0 5 7 3 2 6 (by decide) r05 r57 (G.rsymm _ _ r37) (G.rsymm _ _ w2.1) r26 (G.rsymm _ _ r06))
                                  · exact Or.inr (cyc7 0 1 3 2 4 5 6 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b24 w4.2 b56 (G.bsymm _ _ b06))
                              · exact Or.inr (cyc7 1 5 4 2 3 7 6 (by decide) b15 (G.bsymm _ _ w4.2) (G.bsymm _ _ b24) w2.2 b37 (G.bsymm _ _ w6.2) (G.bsymm _ _ b16))
                        · exact Or.inr (cyc7 1 5 4 3 2 7 6 (by decide) b15 (G.bsymm _ _ w4.2) (G.bsymm _ _ b34) (G.bsymm _ _ w2.2) b27 (G.bsymm _ _ w6.2) (G.bsymm _ _ b16))
                    · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                      · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r15|b15
                        · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                          · exact Or.inl (cyc6 0 1 5 7 2 3 (by decide) w0.1 r15 r57 (G.rsymm _ _ r27) w2.1 (G.rsymm _ _ r03))
                          · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
                            · exact Or.inl (cyc6 0 1 5 7 3 2 (by decide) w0.1 r15 r57 (G.rsymm _ _ r37) (G.rsymm _ _ w2.1) (G.rsymm _ _ r02))
                            · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                              · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                                · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                                  · exact Or.inl (cyc6 0 3 2 1 5 4 (by decide) r03 (G.rsymm _ _ w2.1) (G.rsymm _ _ r12) r15 (G.rsymm _ _ w4.1) (G.rsymm _ _ r04))
                                  · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                                    · exact Or.inl (cyc6 0 2 3 5 7 6 (by decide) r02 w2.1 r35 r57 (G.rsymm _ _ w6.1) (G.rsymm _ _ r06))
                                    · exact Or.inr (cyc7 1 4 5 3 2 7 6 (by decide) b14 w4.2 (G.bsymm _ _ b35) (G.bsymm _ _ w2.2) b27 (G.bsymm _ _ w6.2) (G.bsymm _ _ b16))
                                · exact Or.inr (cyc7 0 1 4 2 3 7 6 (by decide) w0.2 b14 (G.bsymm _ _ b24) w2.2 b37 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                              · exact Or.inr (cyc7 0 1 6 7 2 3 4 (by decide) w0.2 b16 w6.2 (G.bsymm _ _ b27) w2.2 b34 (G.bsymm _ _ b04))
                        · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
                          · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                            · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                              · exact Or.inl (cyc6 0 1 7 5 2 3 (by decide) w0.1 r17 (G.rsymm _ _ r57) (G.rsymm _ _ r25) w2.1 (G.rsymm _ _ r03))
                              · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
                                · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                                  · exact Or.inl (cyc6 0 1 2 3 7 6 (by decide) w0.1 r12 w2.1 r37 (G.rsymm _ _ w6.1) (G.rsymm _ _ r06))
                                  · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
                                    · exact Or.inl (cyc6 0 1 7 6 4 5 (by decide) w0.1 r17 (G.rsymm _ _ w6.1) (G.rsymm _ _ r46) w4.1 (G.rsymm _ _ r05))
                                    · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                                      · exact Or.inl (cyc6 0 2 3 7 5 4 (by decide) r02 w2.1 r37 (G.rsymm _ _ r57) (G.rsymm _ _ w4.1) (G.rsymm _ _ r04))
                                      · exact Or.inr (cyc7 0 1 6 3 2 5 4 (by decide) w0.2 b16 (G.bsymm _ _ b36) (G.bsymm _ _ w2.2) b25 (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
                                · exact Or.inr (cyc7 1 4 5 2 3 7 6 (by decide) b14 w4.2 (G.bsymm _ _ b25) w2.2 b37 (G.bsymm _ _ w6.2) (G.bsymm _ _ b16))
                            · exact Or.inr (cyc7 0 1 5 4 2 3 6 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) (G.bsymm _ _ b24) w2.2 b36 (G.bsymm _ _ b06))
                          · exact Or.inr (cyc7 1 5 4 2 3 6 7 (by decide) b15 (G.bsymm _ _ w4.2) (G.bsymm _ _ b24) w2.2 b36 w6.2 (G.bsymm _ _ b17))
                      · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                        · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                          · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                            · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
                              · exact Or.inl (cyc6 0 2 3 7 4 5 (by decide) r02 w2.1 r37 (G.rsymm _ _ r47) w4.1 (G.rsymm _ _ r05))
                              · exact Or.inr (cyc7 0 1 4 2 6 7 3 (by decide) w0.2 b14 (G.bsymm _ _ b24) b26 w6.2 (G.bsymm _ _ b37) (G.bsymm _ _ b03))
                            · exact Or.inr (cyc7 0 1 4 5 6 2 3 (by decide) w0.2 b14 w4.2 b56 (G.bsymm _ _ b26) w2.2 (G.bsymm _ _ b03))
                          · exact Or.inr (cyc7 0 1 4 7 6 2 3 (by decide) w0.2 b14 b47 (G.bsymm _ _ w6.2) (G.bsymm _ _ b26) w2.2 (G.bsymm _ _ b03))
                        · exact Or.inr (cyc7 0 1 4 5 2 6 3 (by decide) w0.2 b14 w4.2 (G.bsymm _ _ b25) b26 (G.bsymm _ _ b36) (G.bsymm _ _ b03))
                  · exact Or.inr (cyc7 0 1 6 3 2 4 5 (by decide) w0.2 b16 (G.bsymm _ _ b36) (G.bsymm _ _ w2.2) b24 w4.2 (G.bsymm _ _ b05))
            · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
              · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                  · exact Or.inl (cyc6 0 3 2 1 6 7 (by decide) r03 (G.rsymm _ _ w2.1) (G.rsymm _ _ r12) r16 w6.1 (G.rsymm _ _ r07))
                  · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                    · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                      · exact Or.inl (cyc6 0 1 2 5 4 7 (by decide) w0.1 r12 r25 (G.rsymm _ _ w4.1) r47 (G.rsymm _ _ r07))
                      · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                        · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                          · exact Or.inl (cyc6 0 1 2 5 6 7 (by decide) w0.1 r12 r25 r56 w6.1 (G.rsymm _ _ r07))
                          · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                            · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
                              · exact Or.inl (cyc6 0 2 5 4 6 7 (by decide) r02 r25 (G.rsymm _ _ w4.1) r46 w6.1 (G.rsymm _ _ r07))
                              · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r15|b15
                                · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
                                  · exact Or.inl (cyc6 0 1 5 2 3 7 (by decide) w0.1 r15 (G.rsymm _ _ r25) w2.1 r37 (G.rsymm _ _ r07))
                                  · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                                    · exact Or.inl (cyc6 0 3 2 1 5 4 (by decide) r03 (G.rsymm _ _ w2.1) (G.rsymm _ _ r12) r15 (G.rsymm _ _ w4.1) (G.rsymm _ _ r04))
                                    · exact Or.inr (cyc7 0 1 6 3 7 5 4 (by decide) w0.2 b16 (G.bsymm _ _ b36) b37 (G.bsymm _ _ b57) (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
                                · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                                  · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
                                    · exact Or.inl (cyc6 0 5 4 2 6 7 (by decide) r05 (G.rsymm _ _ w4.1) (G.rsymm _ _ r24) r26 w6.1 (G.rsymm _ _ r07))
                                    · exact Or.inr (cyc7 1 4 2 3 6 7 5 (by decide) b14 (G.bsymm _ _ b24) w2.2 b36 w6.2 (G.bsymm _ _ b57) (G.bsymm _ _ b15))
                                  · exact Or.inr (cyc7 1 4 3 2 6 7 5 (by decide) b14 (G.bsymm _ _ b34) (G.bsymm _ _ w2.2) b26 w6.2 (G.bsymm _ _ b57) (G.bsymm _ _ b15))
                            · exact Or.inr (cyc7 1 4 5 7 2 3 6 (by decide) b14 w4.2 b57 (G.bsymm _ _ b27) w2.2 b36 (G.bsymm _ _ b16))
                        · exact Or.inr (cyc7 0 1 4 3 6 7 5 (by decide) w0.2 b14 (G.bsymm _ _ b34) b36 w6.2 (G.bsymm _ _ b57) (G.bsymm _ _ b05))
                    · exact Or.inr (cyc7 1 4 3 2 5 7 6 (by decide) b14 (G.bsymm _ _ b34) (G.bsymm _ _ w2.2) b25 b57 (G.bsymm _ _ w6.2) (G.bsymm _ _ b16))
                · exact Or.inr (cyc7 0 1 4 5 7 6 3 (by decide) w0.2 b14 w4.2 b57 (G.bsymm _ _ w6.2) (G.bsymm _ _ b36) (G.bsymm _ _ b03))
              · exact Or.inr (cyc7 1 2 3 6 7 5 4 (by decide) b12 w2.2 b36 w6.2 (G.bsymm _ _ b57) (G.bsymm _ _ w4.2) (G.bsymm _ _ b14))
        · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
          · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
            · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
              · exact Or.inl (cyc6 0 1 3 5 4 2 (by decide) w0.1 r13 r35 (G.rsymm _ _ w4.1) (G.rsymm _ _ r24) (G.rsymm _ _ r02))
              · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
                  · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                    · exact Or.inl (cyc6 0 2 3 7 4 5 (by decide) r02 w2.1 r37 (G.rsymm _ _ r47) w4.1 (G.rsymm _ _ r05))
                    · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                      · exact Or.inl (cyc6 2 3 7 6 5 4 (by decide) w2.1 r37 (G.rsymm _ _ w6.1) (G.rsymm _ _ r56) (G.rsymm _ _ w4.1) (G.rsymm _ _ r24))
                      · exact Or.inr (cyc7 0 1 3 6 5 4 7 (by decide) w0.2 b13 b36 (G.bsymm _ _ b56) (G.bsymm _ _ w4.2) b47 (G.bsymm _ _ b07))
                  · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                    · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                      · exact Or.inl (cyc6 2 3 5 6 7 4 (by decide) w2.1 r35 r56 w6.1 (G.rsymm _ _ r47) (G.rsymm _ _ r24))
                      · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                        · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                          · exact Or.inl (cyc6 0 1 6 5 3 2 (by decide) w0.1 r16 (G.rsymm _ _ r56) (G.rsymm _ _ r35) (G.rsymm _ _ w2.1) (G.rsymm _ _ r02))
                          · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
                            · exact Or.inl (cyc6 0 1 7 6 5 2 (by decide) w0.1 r17 (G.rsymm _ _ w6.1) (G.rsymm _ _ r56) (G.rsymm _ _ r25) (G.rsymm _ _ r02))
                            · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                              · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                                · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
                                  · exact Or.inl (cyc6 0 2 3 4 5 6 (by decide) r02 w2.1 r34 w4.1 r56 (G.rsymm _ _ r06))
                                  · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                                    · exact Or.inl (cyc6 0 2 3 5 7 6 (by decide) r02 w2.1 r35 r57 (G.rsymm _ _ w6.1) (G.rsymm _ _ r06))
                                    · exact Or.inr (cyc7 0 1 6 3 4 5 7 (by decide) w0.2 b16 (G.bsymm _ _ b36) b34 w4.2 b57 (G.bsymm _ _ b07))
                                · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r15|b15
                                  · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                                    · exact Or.inl (cyc6 0 1 5 7 6 2 (by decide) w0.1 r15 r57 (G.rsymm _ _ w6.1) (G.rsymm _ _ r26) (G.rsymm _ _ r02))
                                    · exact Or.inr (cyc7 0 1 4 5 7 3 6 (by decide) w0.2 b14 w4.2 b57 (G.bsymm _ _ b37) b36 (G.bsymm _ _ b06))
                                  · exact Or.inr (cyc7 0 1 5 4 7 3 6 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) b47 (G.bsymm _ _ b37) b36 (G.bsymm _ _ b06))
                              · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                                · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
                                  · exact Or.inl (cyc6 0 2 3 5 6 4 (by decide) r02 w2.1 r35 r56 (G.rsymm _ _ r46) (G.rsymm _ _ r04))
                                  · exact Or.inr (cyc7 0 1 3 2 6 4 7 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b26 (G.bsymm _ _ b46) b47 (G.bsymm _ _ b07))
                                · exact Or.inr (cyc7 0 1 3 2 6 7 4 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b26 w6.2 (G.bsymm _ _ b47) (G.bsymm _ _ b04))
                        · exact Or.inr (cyc7 0 1 3 2 5 4 7 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b25 (G.bsymm _ _ w4.2) b47 (G.bsymm _ _ b07))
                    · exact Or.inr (cyc7 0 1 4 5 6 3 7 (by decide) w0.2 b14 w4.2 b56 (G.bsymm _ _ b36) b37 (G.bsymm _ _ b07))
                · exact Or.inr (cyc7 0 5 4 1 3 6 7 (by decide) b05 (G.bsymm _ _ w4.2) (G.bsymm _ _ b14) b13 b36 w6.2 (G.bsymm _ _ b07))
            · exact Or.inr (cyc7 0 1 4 5 3 6 7 (by decide) w0.2 b14 w4.2 (G.bsymm _ _ b35) b36 w6.2 (G.bsymm _ _ b07))
          · exact Or.inr (cyc7 0 1 4 2 3 6 7 (by decide) w0.2 b14 (G.bsymm _ _ b24) w2.2 b36 w6.2 (G.bsymm _ _ b07))
  · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
    · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r15|b15
      · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
        · exact Or.inl (cyc6 0 1 5 4 6 7 (by decide) w0.1 r15 (G.rsymm _ _ w4.1) r46 w6.1 (G.rsymm _ _ r07))
        · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
          · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
            · exact Or.inl (cyc6 1 3 2 6 4 5 (by decide) r13 (G.rsymm _ _ w2.1) r26 (G.rsymm _ _ r46) w4.1 (G.rsymm _ _ r15))
            · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
              · exact Or.inl (cyc6 1 3 7 6 4 5 (by decide) r13 r37 (G.rsymm _ _ w6.1) (G.rsymm _ _ r46) w4.1 (G.rsymm _ _ r15))
              · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
                · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                  · exact Or.inl (cyc6 1 3 2 7 6 4 (by decide) r13 (G.rsymm _ _ w2.1) r27 (G.rsymm _ _ w6.1) (G.rsymm _ _ r46) (G.rsymm _ _ r14))
                  · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                    · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                      · exact Or.inl (cyc6 1 3 6 7 5 4 (by decide) r13 r36 w6.1 (G.rsymm _ _ r57) (G.rsymm _ _ w4.1) (G.rsymm _ _ r14))
                      · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                        · exact Or.inl (cyc6 1 4 6 3 2 5 (by decide) r14 r46 (G.rsymm _ _ r36) (G.rsymm _ _ w2.1) r25 (G.rsymm _ _ r15))
                        · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                          · exact Or.inl (cyc6 0 1 5 4 6 3 (by decide) w0.1 r15 (G.rsymm _ _ w4.1) r46 (G.rsymm _ _ r36) (G.rsymm _ _ r03))
                          · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
                            · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                              · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                                · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                                  · exact Or.inl (cyc6 0 1 3 6 4 5 (by decide) w0.1 r13 r36 (G.rsymm _ _ r46) w4.1 (G.rsymm _ _ r05))
                                  · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
                                    · exact Or.inl (cyc6 0 1 6 3 2 4 (by decide) w0.1 r16 (G.rsymm _ _ r36) (G.rsymm _ _ w2.1) r24 (G.rsymm _ _ r04))
                                    · exact Or.inr (cyc7 0 3 7 6 2 4 5 (by decide) b03 b37 (G.bsymm _ _ w6.2) (G.bsymm _ _ b26) b24 w4.2 (G.bsymm _ _ b05))
                                · exact Or.inr (cyc7 0 3 2 6 7 5 4 (by decide) b03 (G.bsymm _ _ w2.2) b26 w6.2 (G.bsymm _ _ b57) (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
                              · exact Or.inr (cyc7 0 1 6 7 5 2 3 (by decide) w0.2 b16 w6.2 (G.bsymm _ _ b57) (G.bsymm _ _ b25) w2.2 (G.bsymm _ _ b03))
                            · exact Or.inr (cyc7 0 2 6 7 5 4 3 (by decide) b02 b26 w6.2 (G.bsymm _ _ b57) (G.bsymm _ _ w4.2) (G.bsymm _ _ b34) (G.bsymm _ _ b03))
                    · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                      · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                        · exact Or.inl (cyc6 0 1 3 2 5 4 (by decide) w0.1 r13 (G.rsymm _ _ w2.1) r25 (G.rsymm _ _ w4.1) (G.rsymm _ _ r04))
                        · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
                          · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                            · exact Or.inl (cyc6 0 1 5 7 6 4 (by decide) w0.1 r15 r57 (G.rsymm _ _ w6.1) (G.rsymm _ _ r46) (G.rsymm _ _ r04))
                            · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                              · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                                · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                                  · exact Or.inl (cyc6 0 1 6 5 4 3 (by decide) w0.1 r16 (G.rsymm _ _ r56) (G.rsymm _ _ w4.1) (G.rsymm _ _ r34) (G.rsymm _ _ r03))
                                  · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                                    · exact Or.inl (cyc6 0 3 2 1 5 4 (by decide) r03 (G.rsymm _ _ w2.1) (G.rsymm _ _ r12) r15 (G.rsymm _ _ w4.1) (G.rsymm _ _ r04))
                                    · exact Or.inr (cyc7 0 1 2 3 6 5 7 (by decide) w0.2 b12 w2.2 b36 (G.bsymm _ _ b56) b57 (G.bsymm _ _ b07))
                                · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                                  · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
                                    · exact Or.inl (cyc6 1 3 2 4 7 6 (by decide) r13 (G.rsymm _ _ w2.1) r24 r47 (G.rsymm _ _ w6.1) (G.rsymm _ _ r16))
                                    · exact Or.inr (cyc7 0 2 4 5 7 6 3 (by decide) b02 b24 w4.2 b57 (G.bsymm _ _ w6.2) (G.bsymm _ _ b36) (G.bsymm _ _ b03))
                                  · exact Or.inr (cyc7 0 2 5 4 7 6 3 (by decide) b02 b25 (G.bsymm _ _ w4.2) b47 (G.bsymm _ _ w6.2) (G.bsymm _ _ b36) (G.bsymm _ _ b03))
                              · exact Or.inr (cyc7 0 1 6 3 2 5 7 (by decide) w0.2 b16 (G.bsymm _ _ b36) (G.bsymm _ _ w2.2) b25 b57 (G.bsymm _ _ b07))
                          · exact Or.inr (cyc7 0 2 5 4 3 6 7 (by decide) b02 b25 (G.bsymm _ _ w4.2) (G.bsymm _ _ b34) b36 w6.2 (G.bsymm _ _ b07))
                      · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                        · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                          · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                            · exact Or.inl (cyc6 1 3 5 7 6 4 (by decide) r13 r35 r57 (G.rsymm _ _ w6.1) (G.rsymm _ _ r46) (G.rsymm _ _ r14))
                            · exact Or.inr (cyc7 0 2 3 6 7 5 4 (by decide) b02 w2.2 b36 w6.2 (G.bsymm _ _ b57) (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
                          · exact Or.inr (cyc7 0 2 3 7 6 5 4 (by decide) b02 w2.2 b37 (G.bsymm _ _ w6.2) (G.bsymm _ _ b56) (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
                        · exact Or.inr (cyc7 0 4 5 3 2 6 7 (by decide) b04 w4.2 (G.bsymm _ _ b35) (G.bsymm _ _ w2.2) b26 w6.2 (G.bsymm _ _ b07))
                · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
                  · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                    · exact Or.inl (cyc6 1 3 4 6 7 5 (by decide) r13 r34 r46 w6.1 (G.rsymm _ _ r57) (G.rsymm _ _ r15))
                    · exact Or.inr (cyc7 0 1 4 5 7 3 2 (by decide) w0.2 b14 w4.2 b57 (G.bsymm _ _ b37) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
                  · exact Or.inr (cyc7 0 1 4 3 2 6 7 (by decide) w0.2 b14 (G.bsymm _ _ b34) (G.bsymm _ _ w2.2) b26 w6.2 (G.bsymm _ _ b07))
          · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
            · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
              · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
                · exact Or.inl (cyc6 0 1 5 6 7 3 (by decide) w0.1 r15 r56 w6.1 (G.rsymm _ _ r37) (G.rsymm _ _ r03))
                · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
                  · exact Or.inl (cyc6 0 1 5 6 4 3 (by decide) w0.1 r15 r56 (G.rsymm _ _ r46) (G.rsymm _ _ r34) (G.rsymm _ _ r03))
                  · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                    · exact Or.inl (cyc6 0 1 5 6 2 3 (by decide) w0.1 r15 r56 (G.rsymm _ _ r26) w2.1 (G.rsymm _ _ r03))
                    · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
                      · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                        · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
                          · exact Or.inl (cyc6 0 1 5 4 2 3 (by decide) w0.1 r15 (G.rsymm _ _ w4.1) (G.rsymm _ _ r24) w2.1 (G.rsymm _ _ r03))
                          · exact Or.inr (cyc7 0 1 3 4 2 6 7 (by decide) w0.2 b13 b34 (G.bsymm _ _ b24) b26 w6.2 (G.bsymm _ _ b07))
                        · exact Or.inr (cyc7 0 5 4 3 2 6 7 (by decide) b05 (G.bsymm _ _ w4.2) (G.bsymm _ _ b34) (G.bsymm _ _ w2.2) b26 w6.2 (G.bsymm _ _ b07))
                      · exact Or.inr (cyc7 0 1 4 3 2 6 7 (by decide) w0.2 b14 (G.bsymm _ _ b34) (G.bsymm _ _ w2.2) b26 w6.2 (G.bsymm _ _ b07))
              · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                  · exact Or.inl (cyc6 1 2 7 6 4 5 (by decide) r12 r27 (G.rsymm _ _ w6.1) (G.rsymm _ _ r46) w4.1 (G.rsymm _ _ r15))
                  · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
                    · exact Or.inl (cyc6 1 2 3 4 6 5 (by decide) r12 w2.1 r34 r46 (G.rsymm _ _ r56) (G.rsymm _ _ r15))
                    · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                      · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                        · exact Or.inl (cyc6 1 2 3 6 4 5 (by decide) r12 w2.1 r36 (G.rsymm _ _ r46) w4.1 (G.rsymm _ _ r15))
                        · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                          · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
                            · exact Or.inl (cyc6 2 3 7 6 4 5 (by decide) w2.1 r37 (G.rsymm _ _ w6.1) (G.rsymm _ _ r46) w4.1 (G.rsymm _ _ r25))
                            · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                              · exact Or.inl (cyc6 0 1 5 7 6 4 (by decide) w0.1 r15 r57 (G.rsymm _ _ w6.1) (G.rsymm _ _ r46) (G.rsymm _ _ r04))
                              · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
                                · exact Or.inl (cyc6 1 2 5 7 6 4 (by decide) r12 r25 r57 (G.rsymm _ _ w6.1) (G.rsymm _ _ r46) (G.rsymm _ _ r14))
                                · exact Or.inr (cyc7 0 1 4 3 6 7 2 (by decide) w0.2 b14 (G.bsymm _ _ b34) b36 w6.2 (G.bsymm _ _ b27) (G.bsymm _ _ b02))
                          · exact Or.inr (cyc7 0 1 3 4 5 2 7 (by decide) w0.2 b13 b34 w4.2 (G.bsymm _ _ b25) b27 (G.bsymm _ _ b07))
                      · exact Or.inr (cyc7 0 1 3 4 5 7 2 (by decide) w0.2 b13 b34 w4.2 b57 (G.bsymm _ _ b27) (G.bsymm _ _ b02))
                · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                  · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                    · exact Or.inl (cyc6 0 1 5 7 6 4 (by decide) w0.1 r15 r57 (G.rsymm _ _ w6.1) (G.rsymm _ _ r46) (G.rsymm _ _ r04))
                    · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                      · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                        · exact Or.inl (cyc6 0 1 5 4 7 6 (by decide) w0.1 r15 (G.rsymm _ _ w4.1) r47 (G.rsymm _ _ w6.1) (G.rsymm _ _ r06))
                        · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                          · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
                            · exact Or.inl (cyc6 2 3 4 6 7 5 (by decide) w2.1 r34 r46 w6.1 (G.rsymm _ _ r57) (G.rsymm _ _ r25))
                            · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                              · exact Or.inl (cyc6 2 3 6 7 4 5 (by decide) w2.1 r36 w6.1 (G.rsymm _ _ r47) w4.1 (G.rsymm _ _ r25))
                              · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
                                · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
                                  · exact Or.inl (cyc6 2 3 7 6 4 5 (by decide) w2.1 r37 (G.rsymm _ _ w6.1) (G.rsymm _ _ r46) w4.1 (G.rsymm _ _ r25))
                                  · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
                                    · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                                      · exact Or.inl (cyc6 1 4 2 5 7 6 (by decide) r14 (G.rsymm _ _ r24) r25 r57 (G.rsymm _ _ w6.1) (G.rsymm _ _ r16))
                                      · exact Or.inr (cyc7 0 4 3 2 1 6 7 (by decide) b04 (G.bsymm _ _ b34) (G.bsymm _ _ w2.2) (G.bsymm _ _ b12) b16 w6.2 (G.bsymm _ _ b07))
                                    · exact Or.inr (cyc7 0 4 1 2 3 6 7 (by decide) b04 (G.bsymm _ _ b14) b12 w2.2 b36 w6.2 (G.bsymm _ _ b07))
                                · exact Or.inr (cyc7 0 1 2 4 3 6 7 (by decide) w0.2 b12 b24 (G.bsymm _ _ b34) b36 w6.2 (G.bsymm _ _ b07))
                          · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                            · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
                              · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                                · exact Or.inl (cyc6 2 3 7 4 5 6 (by decide) w2.1 r37 (G.rsymm _ _ r47) w4.1 r56 (G.rsymm _ _ r26))
                                · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
                                  · exact Or.inl (cyc6 1 5 4 3 7 6 (by decide) r15 (G.rsymm _ _ w4.1) (G.rsymm _ _ r34) r37 (G.rsymm _ _ w6.1) (G.rsymm _ _ r16))
                                  · exact Or.inr (cyc7 0 1 3 4 5 2 6 (by decide) w0.2 b13 b34 w4.2 (G.bsymm _ _ b25) b26 (G.bsymm _ _ b06))
                              · exact Or.inr (cyc7 0 4 5 2 3 7 6 (by decide) b04 w4.2 (G.bsymm _ _ b25) w2.2 b37 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                            · exact Or.inr (cyc7 0 4 5 2 1 6 7 (by decide) b04 w4.2 (G.bsymm _ _ b25) (G.bsymm _ _ b12) b16 w6.2 (G.bsymm _ _ b07))
                      · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                        · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                          · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                            · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
                              · exact Or.inl (cyc6 2 3 4 5 7 6 (by decide) w2.1 r34 w4.1 r57 (G.rsymm _ _ w6.1) (G.rsymm _ _ r26))
                              · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                                · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
                                  · exact Or.inl (cyc6 2 3 7 6 4 5 (by decide) w2.1 r37 (G.rsymm _ _ w6.1) (G.rsymm _ _ r46) w4.1 (G.rsymm _ _ r25))
                                  · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                                    · exact Or.inl (cyc6 0 1 6 2 3 5 (by decide) w0.1 r16 (G.rsymm _ _ r26) w2.1 r35 (G.rsymm _ _ r05))
                                    · exact Or.inr (cyc7 0 1 2 3 7 4 5 (by decide) w0.2 b12 w2.2 b37 (G.bsymm _ _ b47) w4.2 (G.bsymm _ _ b05))
                                · exact Or.inr (cyc7 0 1 6 7 4 3 2 (by decide) w0.2 b16 w6.2 (G.bsymm _ _ b47) (G.bsymm _ _ b34) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
                            · exact Or.inr (cyc7 0 1 3 2 6 7 4 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b26 w6.2 (G.bsymm _ _ b47) (G.bsymm _ _ b04))
                          · exact Or.inr (cyc7 0 1 2 3 5 4 7 (by decide) w0.2 b12 w2.2 b35 (G.bsymm _ _ w4.2) b47 (G.bsymm _ _ b07))
                        · exact Or.inr (cyc7 0 1 3 2 5 4 7 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b25 (G.bsymm _ _ w4.2) b47 (G.bsymm _ _ b07))
                  · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
                    · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
                      · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
                        · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                          · exact Or.inl (cyc6 2 3 4 5 6 7 (by decide) w2.1 r34 w4.1 r56 w6.1 (G.rsymm _ _ r27))
                          · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                            · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                              · exact Or.inl (cyc6 0 1 5 6 3 4 (by decide) w0.1 r15 r56 (G.rsymm _ _ r36) r34 (G.rsymm _ _ r04))
                              · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                                · exact Or.inl (cyc6 0 1 5 2 3 4 (by decide) w0.1 r15 (G.rsymm _ _ r25) w2.1 r34 (G.rsymm _ _ r04))
                                · exact Or.inr (cyc7 0 1 2 5 7 6 3 (by decide) w0.2 b12 b25 b57 (G.bsymm _ _ w6.2) (G.bsymm _ _ b36) (G.bsymm _ _ b03))
                            · exact Or.inr (cyc7 0 1 3 2 7 5 4 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b27 (G.bsymm _ _ b57) (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
                        · exact Or.inr (cyc7 0 1 2 3 4 5 7 (by decide) w0.2 b12 w2.2 b34 w4.2 b57 (G.bsymm _ _ b07))
                      · exact Or.inr (cyc7 0 2 3 1 4 5 7 (by decide) b02 w2.2 (G.bsymm _ _ b13) b14 w4.2 b57 (G.bsymm _ _ b07))
                    · exact Or.inr (cyc7 0 1 3 2 4 5 7 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b24 w4.2 b57 (G.bsymm _ _ b07))
            · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
              · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                  · exact Or.inl (cyc6 1 5 2 3 4 6 (by decide) r15 (G.rsymm _ _ r25) w2.1 r34 r46 (G.rsymm _ _ r16))
                  · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                    · exact Or.inl (cyc6 2 3 4 6 7 5 (by decide) w2.1 r34 r46 w6.1 (G.rsymm _ _ r57) (G.rsymm _ _ r25))
                    · exact Or.inr (cyc7 0 2 3 1 6 5 7 (by decide) b02 w2.2 (G.bsymm _ _ b13) b16 (G.bsymm _ _ b56) b57 (G.bsymm _ _ b07))
                · exact Or.inr (cyc7 0 1 3 2 5 6 7 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b25 b56 w6.2 (G.bsymm _ _ b07))
              · exact Or.inr (cyc7 0 1 3 4 5 6 7 (by decide) w0.2 b13 b34 w4.2 b56 w6.2 (G.bsymm _ _ b07))
      · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
        · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
          · exact Or.inl (cyc6 2 3 7 6 4 5 (by decide) w2.1 r37 (G.rsymm _ _ w6.1) (G.rsymm _ _ r46) w4.1 (G.rsymm _ _ r25))
          · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
            · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
              · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                · exact Or.inl (cyc6 0 1 3 6 4 5 (by decide) w0.1 r13 r36 (G.rsymm _ _ r46) w4.1 (G.rsymm _ _ r05))
                · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
                  · exact Or.inl (cyc6 0 5 4 6 3 7 (by decide) r05 (G.rsymm _ _ w4.1) r46 (G.rsymm _ _ r36) r37 (G.rsymm _ _ r07))
                  · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                    · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                      · exact Or.inl (cyc6 0 3 6 7 4 5 (by decide) r03 r36 w6.1 (G.rsymm _ _ r47) w4.1 (G.rsymm _ _ r05))
                      · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                        · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
                          · exact Or.inl (cyc6 0 1 7 6 4 5 (by decide) w0.1 r17 (G.rsymm _ _ w6.1) (G.rsymm _ _ r46) w4.1 (G.rsymm _ _ r05))
                          · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
                            · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                              · exact Or.inl (cyc6 0 5 4 3 7 6 (by decide) r05 (G.rsymm _ _ w4.1) (G.rsymm _ _ r34) r37 (G.rsymm _ _ w6.1) (G.rsymm _ _ r06))
                              · exact Or.inr (cyc7 0 3 2 5 1 7 6 (by decide) b03 (G.bsymm _ _ w2.2) b25 (G.bsymm _ _ b15) b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                            · exact Or.inr (cyc7 0 2 3 4 5 1 7 (by decide) b02 w2.2 b34 w4.2 (G.bsymm _ _ b15) b17 (G.bsymm _ _ b07))
                        · exact Or.inr (cyc7 0 1 3 2 5 6 7 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b25 b56 w6.2 (G.bsymm _ _ b07))
                    · exact Or.inr (cyc7 0 1 3 2 5 4 7 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b25 (G.bsymm _ _ w4.2) b47 (G.bsymm _ _ b07))
              · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
                  · exact Or.inl (cyc6 1 2 3 7 6 4 (by decide) r12 w2.1 r37 (G.rsymm _ _ w6.1) (G.rsymm _ _ r46) (G.rsymm _ _ r14))
                  · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                    · exact Or.inl (cyc6 0 1 2 3 6 4 (by decide) w0.1 r12 w2.1 r36 (G.rsymm _ _ r46) (G.rsymm _ _ r04))
                    · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                      · exact Or.inl (cyc6 0 1 2 3 7 6 (by decide) w0.1 r12 w2.1 r37 (G.rsymm _ _ w6.1) (G.rsymm _ _ r06))
                      · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                        · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                          · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
                            · exact Or.inl (cyc6 1 2 3 6 4 7 (by decide) r12 w2.1 r36 (G.rsymm _ _ r46) r47 (G.rsymm _ _ r17))
                            · exact Or.inr (cyc7 0 2 5 4 1 7 6 (by decide) b02 b25 (G.bsymm _ _ w4.2) (G.bsymm _ _ b14) b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                          · exact Or.inr (cyc7 0 2 5 1 4 7 6 (by decide) b02 b25 (G.bsymm _ _ b15) b14 b47 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                        · exact Or.inr (cyc7 0 1 4 5 2 7 6 (by decide) w0.2 b14 w4.2 (G.bsymm _ _ b25) b27 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                  · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                    · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
                      · exact Or.inl (cyc6 0 1 4 6 7 3 (by decide) w0.1 r14 r46 w6.1 (G.rsymm _ _ r37) (G.rsymm _ _ r03))
                      · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                        · exact Or.inl (cyc6 0 1 6 4 7 3 (by decide) w0.1 r16 (G.rsymm _ _ r46) r47 (G.rsymm _ _ r37) (G.rsymm _ _ r03))
                        · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
                          · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                            · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                              · exact Or.inl (cyc6 0 3 2 7 6 4 (by decide) r03 (G.rsymm _ _ w2.1) r27 (G.rsymm _ _ w6.1) (G.rsymm _ _ r46) (G.rsymm _ _ r04))
                              · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                                · exact Or.inl (cyc6 2 3 6 4 5 7 (by decide) w2.1 r36 (G.rsymm _ _ r46) w4.1 r57 (G.rsymm _ _ r27))
                                · exact Or.inr (cyc7 0 2 1 6 7 5 4 (by decide) b02 (G.bsymm _ _ b12) b16 w6.2 (G.bsymm _ _ b57) (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
                            · exact Or.inr (cyc7 0 2 7 6 1 4 5 (by decide) b02 b27 (G.bsymm _ _ w6.2) (G.bsymm _ _ b16) b14 w4.2 (G.bsymm _ _ b05))
                          · exact Or.inr (cyc7 0 2 5 4 1 6 7 (by decide) b02 b25 (G.bsymm _ _ w4.2) (G.bsymm _ _ b14) b16 w6.2 (G.bsymm _ _ b07))
                    · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                      · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                        · exact Or.inl (cyc6 2 3 6 5 4 7 (by decide) w2.1 r36 (G.rsymm _ _ r56) (G.rsymm _ _ w4.1) r47 (G.rsymm _ _ r27))
                        · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                          · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                            · exact Or.inl (cyc6 1 3 7 4 5 6 (by decide) r13 r37 (G.rsymm _ _ r47) w4.1 r56 (G.rsymm _ _ r16))
                            · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                              · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
                                · exact Or.inl (cyc6 0 1 6 5 4 7 (by decide) w0.1 r16 (G.rsymm _ _ r56) (G.rsymm _ _ w4.1) r47 (G.rsymm _ _ r07))
                                · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
                                  · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
                                    · exact Or.inl (cyc6 0 1 7 4 5 6 (by decide) w0.1 r17 (G.rsymm _ _ r47) w4.1 r56 (G.rsymm _ _ r06))
                                    · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                                      · exact Or.inl (cyc6 0 1 6 7 3 4 (by decide) w0.1 r16 w6.1 (G.rsymm _ _ r37) r34 (G.rsymm _ _ r04))
                                      · exact Or.inr (cyc7 0 3 2 7 1 5 4 (by decide) b03 (G.bsymm _ _ w2.2) b27 (G.bsymm _ _ b17) b15 (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
                                  · exact Or.inr (cyc7 0 1 5 4 3 2 7 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) (G.bsymm _ _ b34) (G.bsymm _ _ w2.2) b27 (G.bsymm _ _ b07))
                              · exact Or.inr (cyc7 0 5 1 3 2 7 6 (by decide) b05 (G.bsymm _ _ b15) b13 (G.bsymm _ _ w2.2) b27 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                          · exact Or.inr (cyc7 0 3 2 7 6 1 5 (by decide) b03 (G.bsymm _ _ w2.2) b27 (G.bsymm _ _ w6.2) (G.bsymm _ _ b16) b15 (G.bsymm _ _ b05))
                      · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
                        · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                          · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                            · exact Or.inl (cyc6 0 1 7 3 6 4 (by decide) w0.1 r17 (G.rsymm _ _ r37) r36 (G.rsymm _ _ r46) (G.rsymm _ _ r04))
                            · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                              · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                                · exact Or.inl (cyc6 2 3 5 4 6 7 (by decide) w2.1 r35 (G.rsymm _ _ w4.1) r46 w6.1 (G.rsymm _ _ r27))
                                · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
                                  · exact Or.inl (cyc6 0 1 6 3 2 7 (by decide) w0.1 r16 (G.rsymm _ _ r36) (G.rsymm _ _ w2.1) r27 (G.rsymm _ _ r07))
                                  · exact Or.inr (cyc7 0 1 2 3 5 6 7 (by decide) w0.2 b12 w2.2 b35 b56 w6.2 (G.bsymm _ _ b07))
                              · exact Or.inr (cyc7 0 3 2 1 6 5 4 (by decide) b03 (G.bsymm _ _ w2.2) (G.bsymm _ _ b12) b16 (G.bsymm _ _ b56) (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
                          · exact Or.inr (cyc7 0 1 5 6 7 2 3 (by decide) w0.2 b15 b56 w6.2 (G.bsymm _ _ b27) w2.2 (G.bsymm _ _ b03))
                        · exact Or.inr (cyc7 0 1 7 6 5 2 3 (by decide) w0.2 b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b56) (G.bsymm _ _ b25) w2.2 (G.bsymm _ _ b03))
                  · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                    · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                      · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                        · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                          · exact Or.inl (cyc6 2 3 7 5 4 6 (by decide) w2.1 r37 (G.rsymm _ _ r57) (G.rsymm _ _ w4.1) r46 (G.rsymm _ _ r26))
                          · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
                            · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                              · exact Or.inl (cyc6 0 1 6 2 3 4 (by decide) w0.1 r16 (G.rsymm _ _ r26) w2.1 r34 (G.rsymm _ _ r04))
                              · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
                                · exact Or.inl (cyc6 0 1 4 3 2 6 (by decide) w0.1 r14 (G.rsymm _ _ r34) (G.rsymm _ _ w2.1) r26 (G.rsymm _ _ r06))
                                · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                                  · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                                    · exact Or.inl (cyc6 0 1 6 5 4 3 (by decide) w0.1 r16 (G.rsymm _ _ r56) (G.rsymm _ _ w4.1) (G.rsymm _ _ r34) (G.rsymm _ _ r03))
                                    · exact Or.inr (cyc7 0 1 4 7 5 2 3 (by decide) w0.2 b14 b47 (G.bsymm _ _ b57) (G.bsymm _ _ b25) w2.2 (G.bsymm _ _ b03))
                                  · exact Or.inr (cyc7 0 1 2 5 6 7 4 (by decide) w0.2 b12 b25 b56 w6.2 (G.bsymm _ _ b47) (G.bsymm _ _ b04))
                            · exact Or.inr (cyc7 0 1 2 3 4 7 5 (by decide) w0.2 b12 w2.2 b34 b47 (G.bsymm _ _ b57) (G.bsymm _ _ b05))
                        · exact Or.inr (cyc7 0 1 2 6 7 4 5 (by decide) w0.2 b12 b26 w6.2 (G.bsymm _ _ b47) w4.2 (G.bsymm _ _ b05))
                      · exact Or.inr (cyc7 0 1 6 7 4 5 2 (by decide) w0.2 b16 w6.2 (G.bsymm _ _ b47) w4.2 (G.bsymm _ _ b25) (G.bsymm _ _ b02))
                    · exact Or.inr (cyc7 0 1 2 5 4 7 6 (by decide) w0.2 b12 b25 (G.bsymm _ _ w4.2) b47 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
            · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
              · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                  · exact Or.inl (cyc6 0 1 6 4 5 7 (by decide) w0.1 r16 (G.rsymm _ _ r46) w4.1 r57 (G.rsymm _ _ r07))
                  · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                    · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                      · exact Or.inl (cyc6 2 3 7 5 4 6 (by decide) w2.1 r37 (G.rsymm _ _ r57) (G.rsymm _ _ w4.1) r46 (G.rsymm _ _ r26))
                      · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                        · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
                          · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                            · exact Or.inl (cyc6 0 1 3 4 5 7 (by decide) w0.1 r13 r34 w4.1 r57 (G.rsymm _ _ r07))
                            · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                              · exact Or.inl (cyc6 0 1 2 3 4 7 (by decide) w0.1 r12 w2.1 r34 r47 (G.rsymm _ _ r07))
                              · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                                · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                                  · exact Or.inl (cyc6 0 3 4 5 6 7 (by decide) r03 r34 w4.1 r56 w6.1 (G.rsymm _ _ r07))
                                  · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
                                    · exact Or.inl (cyc6 0 3 2 4 5 7 (by decide) r03 (G.rsymm _ _ w2.1) r24 w4.1 r57 (G.rsymm _ _ r07))
                                    · exact Or.inr (cyc7 0 1 3 6 5 4 2 (by decide) w0.2 b13 b36 (G.bsymm _ _ b56) (G.bsymm _ _ w4.2) (G.bsymm _ _ b24) (G.bsymm _ _ b02))
                                · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
                                  · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
                                    · exact Or.inl (cyc6 0 1 4 2 3 7 (by decide) w0.1 r14 (G.rsymm _ _ r24) w2.1 r37 (G.rsymm _ _ r07))
                                    · exact Or.inr (cyc7 0 1 5 4 2 6 3 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) (G.bsymm _ _ b24) b26 (G.bsymm _ _ b36) (G.bsymm _ _ b03))
                                  · exact Or.inr (cyc7 0 1 4 5 2 6 3 (by decide) w0.2 b14 w4.2 (G.bsymm _ _ b25) b26 (G.bsymm _ _ b36) (G.bsymm _ _ b03))
                          · exact Or.inr (cyc7 0 1 5 4 3 6 2 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) (G.bsymm _ _ b34) b36 (G.bsymm _ _ b26) (G.bsymm _ _ b02))
                        · exact Or.inr (cyc7 0 1 5 4 7 6 2 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) b47 (G.bsymm _ _ w6.2) (G.bsymm _ _ b26) (G.bsymm _ _ b02))
                    · exact Or.inr (cyc7 0 1 6 3 2 5 4 (by decide) w0.2 b16 (G.bsymm _ _ b36) (G.bsymm _ _ w2.2) b25 (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
                · exact Or.inr (cyc7 0 1 5 7 6 3 2 (by decide) w0.2 b15 b57 (G.bsymm _ _ w6.2) (G.bsymm _ _ b36) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
              · exact Or.inr (cyc7 0 1 5 2 3 6 7 (by decide) w0.2 b15 (G.bsymm _ _ b25) w2.2 b36 w6.2 (G.bsymm _ _ b07))
        · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
          · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
            · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
              · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                · exact Or.inl (cyc6 0 1 7 6 4 5 (by decide) w0.1 r17 (G.rsymm _ _ w6.1) (G.rsymm _ _ r46) w4.1 (G.rsymm _ _ r05))
                · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                  · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                    · exact Or.inl (cyc6 0 1 7 6 5 4 (by decide) w0.1 r17 (G.rsymm _ _ w6.1) (G.rsymm _ _ r56) (G.rsymm _ _ w4.1) (G.rsymm _ _ r04))
                    · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                      · exact Or.inl (cyc6 0 1 7 4 5 6 (by decide) w0.1 r17 (G.rsymm _ _ r47) w4.1 r56 (G.rsymm _ _ r06))
                      · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                        · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                          · exact Or.inl (cyc6 1 2 5 4 6 7 (by decide) r12 r25 (G.rsymm _ _ w4.1) r46 w6.1 (G.rsymm _ _ r17))
                          · exact Or.inr (cyc7 0 5 1 2 3 7 6 (by decide) b05 (G.bsymm _ _ b15) b12 w2.2 b37 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                        · exact Or.inr (cyc7 0 1 5 2 3 7 6 (by decide) w0.2 b15 (G.bsymm _ _ b25) w2.2 b37 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                  · exact Or.inr (cyc7 0 2 3 7 6 1 5 (by decide) b02 w2.2 b37 (G.bsymm _ _ w6.2) (G.bsymm _ _ b16) b15 (G.bsymm _ _ b05))
              · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                  · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                    · exact Or.inl (cyc6 2 3 5 4 6 7 (by decide) w2.1 r35 (G.rsymm _ _ w4.1) r46 w6.1 (G.rsymm _ _ r27))
                    · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
                      · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                        · exact Or.inl (cyc6 0 1 6 5 3 4 (by decide) w0.1 r16 (G.rsymm _ _ r56) (G.rsymm _ _ r35) r34 (G.rsymm _ _ r04))
                        · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
                          · exact Or.inl (cyc6 2 3 5 6 7 4 (by decide) w2.1 r35 r56 w6.1 (G.rsymm _ _ r47) (G.rsymm _ _ r24))
                          · exact Or.inr (cyc7 1 5 4 2 3 7 6 (by decide) b15 (G.bsymm _ _ w4.2) (G.bsymm _ _ b24) w2.2 b37 (G.bsymm _ _ w6.2) (G.bsymm _ _ b16))
                      · exact Or.inr (cyc7 0 1 5 4 3 7 2 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) (G.bsymm _ _ b34) b37 (G.bsymm _ _ b27) (G.bsymm _ _ b02))
                  · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                    · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                      · exact Or.inl (cyc6 0 3 2 6 5 4 (by decide) r03 (G.rsymm _ _ w2.1) r26 (G.rsymm _ _ r56) (G.rsymm _ _ w4.1) (G.rsymm _ _ r04))
                      · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
                        · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                          · exact Or.inl (cyc6 0 1 2 6 5 4 (by decide) w0.1 r12 r26 (G.rsymm _ _ r56) (G.rsymm _ _ w4.1) (G.rsymm _ _ r04))
                          · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                            · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                              · exact Or.inl (cyc6 0 1 3 2 4 6 (by decide) w0.1 r13 (G.rsymm _ _ w2.1) r24 r46 (G.rsymm _ _ r06))
                              · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                                · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                                  · exact Or.inl (cyc6 0 5 4 2 7 6 (by decide) r05 (G.rsymm _ _ w4.1) (G.rsymm _ _ r24) r27 (G.rsymm _ _ w6.1) (G.rsymm _ _ r06))
                                  · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
                                    · exact Or.inl (cyc6 0 1 4 7 6 5 (by decide) w0.1 r14 r47 (G.rsymm _ _ w6.1) (G.rsymm _ _ r56) (G.rsymm _ _ r05))
                                    · exact Or.inr (cyc7 0 1 4 5 3 7 2 (by decide) w0.2 b14 w4.2 (G.bsymm _ _ b35) b37 (G.bsymm _ _ b27) (G.bsymm _ _ b02))
                                · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                                  · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                                    · exact Or.inl (cyc6 0 1 6 3 2 4 (by decide) w0.1 r16 (G.rsymm _ _ r36) (G.rsymm _ _ w2.1) r24 (G.rsymm _ _ r04))
                                    · exact Or.inr (cyc7 0 2 3 7 6 1 5 (by decide) b02 w2.2 b37 (G.bsymm _ _ w6.2) (G.bsymm _ _ b16) b15 (G.bsymm _ _ b05))
                                  · exact Or.inr (cyc7 0 2 3 6 7 1 5 (by decide) b02 w2.2 b36 w6.2 (G.bsymm _ _ b17) b15 (G.bsymm _ _ b05))
                            · exact Or.inr (cyc7 0 2 3 5 1 7 6 (by decide) b02 w2.2 b35 (G.bsymm _ _ b15) b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                        · exact Or.inr (cyc7 0 1 7 3 5 4 2 (by decide) w0.2 b17 (G.bsymm _ _ b37) b35 (G.bsymm _ _ w4.2) (G.bsymm _ _ b24) (G.bsymm _ _ b02))
                    · exact Or.inr (cyc7 0 1 5 3 7 6 2 (by decide) w0.2 b15 (G.bsymm _ _ b35) b37 (G.bsymm _ _ w6.2) (G.bsymm _ _ b26) (G.bsymm _ _ b02))
                · exact Or.inr (cyc7 0 2 3 7 1 5 4 (by decide) b02 w2.2 b37 (G.bsymm _ _ b17) b15 (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
            · exact Or.inr (cyc7 0 1 5 6 7 3 2 (by decide) w0.2 b15 b56 w6.2 (G.bsymm _ _ b37) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
          · exact Or.inr (cyc7 0 1 5 4 7 3 2 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) b47 (G.bsymm _ _ b37) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
    · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r15|b15
      · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
        · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
          · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
            · exact Or.inl (cyc6 1 5 4 2 6 7 (by decide) r15 (G.rsymm _ _ w4.1) (G.rsymm _ _ r24) r26 w6.1 (G.rsymm _ _ r17))
            · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
              · exact Or.inl (cyc6 1 5 4 2 3 7 (by decide) r15 (G.rsymm _ _ w4.1) (G.rsymm _ _ r24) w2.1 r37 (G.rsymm _ _ r17))
              · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                  · exact Or.inl (cyc6 0 1 7 2 4 5 (by decide) w0.1 r17 (G.rsymm _ _ r27) r24 w4.1 (G.rsymm _ _ r05))
                  · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
                    · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                      · exact Or.inl (cyc6 0 1 5 4 2 3 (by decide) w0.1 r15 (G.rsymm _ _ w4.1) (G.rsymm _ _ r24) w2.1 (G.rsymm _ _ r03))
                      · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                        · exact Or.inl (cyc6 0 1 4 2 3 5 (by decide) w0.1 r14 (G.rsymm _ _ r24) w2.1 r35 (G.rsymm _ _ r05))
                        · exact Or.inr (cyc7 0 2 7 6 4 5 3 (by decide) b02 b27 (G.bsymm _ _ w6.2) (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b35) (G.bsymm _ _ b03))
                    · exact Or.inr (cyc7 0 1 4 6 7 3 2 (by decide) w0.2 b14 b46 w6.2 (G.bsymm _ _ b37) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
                · exact Or.inr (cyc7 0 2 3 7 6 4 5 (by decide) b02 w2.2 b37 (G.bsymm _ _ w6.2) (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b05))
          · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
            · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
              · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
                · exact Or.inl (cyc6 0 1 5 2 3 7 (by decide) w0.1 r15 (G.rsymm _ _ r25) w2.1 r37 (G.rsymm _ _ r07))
                · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                  · exact Or.inl (cyc6 1 5 2 3 6 7 (by decide) r15 (G.rsymm _ _ r25) w2.1 r36 w6.1 (G.rsymm _ _ r17))
                  · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                    · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
                      · exact Or.inl (cyc6 1 4 5 2 3 7 (by decide) r14 w4.1 (G.rsymm _ _ r25) w2.1 r37 (G.rsymm _ _ r17))
                      · exact Or.inr (cyc7 0 1 4 2 3 6 7 (by decide) w0.2 b14 (G.bsymm _ _ b24) w2.2 b36 w6.2 (G.bsymm _ _ b07))
                    · exact Or.inr (cyc7 0 2 3 5 4 6 7 (by decide) b02 w2.2 b35 (G.bsymm _ _ w4.2) b46 w6.2 (G.bsymm _ _ b07))
              · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                  · exact Or.inl (cyc6 0 1 5 3 7 6 (by decide) w0.1 r15 (G.rsymm _ _ r35) r37 (G.rsymm _ _ w6.1) (G.rsymm _ _ r06))
                  · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                    · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
                      · exact Or.inl (cyc6 1 5 4 3 7 6 (by decide) r15 (G.rsymm _ _ w4.1) (G.rsymm _ _ r34) r37 (G.rsymm _ _ w6.1) (G.rsymm _ _ r16))
                      · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
                        · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                          · exact Or.inl (cyc6 0 1 2 3 7 6 (by decide) w0.1 r12 w2.1 r37 (G.rsymm _ _ w6.1) (G.rsymm _ _ r06))
                          · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                            · exact Or.inl (cyc6 0 4 5 1 6 7 (by decide) r04 w4.1 (G.rsymm _ _ r15) r16 w6.1 (G.rsymm _ _ r07))
                            · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                              · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                                · exact Or.inl (cyc6 0 1 6 2 3 7 (by decide) w0.1 r16 (G.rsymm _ _ r26) w2.1 r37 (G.rsymm _ _ r07))
                                · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                                  · exact Or.inl (cyc6 0 1 5 7 3 6 (by decide) w0.1 r15 r57 (G.rsymm _ _ r37) r36 (G.rsymm _ _ r06))
                                  · exact Or.inr (cyc7 0 1 2 6 3 5 4 (by decide) w0.2 b12 b26 (G.bsymm _ _ b36) b35 (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
                              · exact Or.inr (cyc7 0 1 2 5 7 6 4 (by decide) w0.2 b12 b25 b57 (G.bsymm _ _ w6.2) (G.bsymm _ _ b46) (G.bsymm _ _ b04))
                        · exact Or.inr (cyc7 0 2 3 5 4 6 7 (by decide) b02 w2.2 b35 (G.bsymm _ _ w4.2) b46 w6.2 (G.bsymm _ _ b07))
                    · exact Or.inr (cyc7 0 1 6 4 5 3 2 (by decide) w0.2 b16 (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b35) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
                · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                  · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                    · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                      · exact Or.inl (cyc6 0 1 5 6 7 3 (by decide) w0.1 r15 r56 w6.1 (G.rsymm _ _ r37) (G.rsymm _ _ r03))
                      · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                        · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                          · exact Or.inl (cyc6 1 3 2 6 7 5 (by decide) r13 (G.rsymm _ _ w2.1) r26 w6.1 (G.rsymm _ _ r57) (G.rsymm _ _ r15))
                          · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                            · exact Or.inl (cyc6 0 1 7 6 5 4 (by decide) w0.1 r17 (G.rsymm _ _ w6.1) (G.rsymm _ _ r56) (G.rsymm _ _ w4.1) (G.rsymm _ _ r04))
                            · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                              · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                                · exact Or.inl (cyc6 1 3 6 7 4 5 (by decide) r13 r36 w6.1 (G.rsymm _ _ r47) w4.1 (G.rsymm _ _ r15))
                                · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                                  · exact Or.inl (cyc6 1 3 7 4 5 6 (by decide) r13 r37 (G.rsymm _ _ r47) w4.1 r56 (G.rsymm _ _ r16))
                                  · exact Or.inr (cyc7 0 1 6 3 2 5 4 (by decide) w0.2 b16 (G.bsymm _ _ b36) (G.bsymm _ _ w2.2) b25 (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
                              · exact Or.inr (cyc7 0 3 2 5 4 7 6 (by decide) b03 (G.bsymm _ _ w2.2) b25 (G.bsymm _ _ w4.2) b47 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                        · exact Or.inr (cyc7 0 3 2 4 5 7 6 (by decide) b03 (G.bsymm _ _ w2.2) b24 w4.2 b57 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                    · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
                      · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                        · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                          · exact Or.inl (cyc6 0 1 5 4 7 3 (by decide) w0.1 r15 (G.rsymm _ _ w4.1) r47 (G.rsymm _ _ r37) (G.rsymm _ _ r03))
                          · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                            · exact Or.inl (cyc6 0 1 4 5 7 3 (by decide) w0.1 r14 w4.1 r57 (G.rsymm _ _ r37) (G.rsymm _ _ r03))
                            · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                              · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                                · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                                  · exact Or.inl (cyc6 0 3 2 1 5 4 (by decide) r03 (G.rsymm _ _ w2.1) (G.rsymm _ _ r12) r15 (G.rsymm _ _ w4.1) (G.rsymm _ _ r04))
                                  · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                                    · exact Or.inl (cyc6 1 4 5 3 7 6 (by decide) r14 w4.1 (G.rsymm _ _ r35) r37 (G.rsymm _ _ w6.1) (G.rsymm _ _ r16))
                                    · exact Or.inr (cyc7 0 2 3 5 4 7 6 (by decide) b02 w2.2 b35 (G.bsymm _ _ w4.2) b47 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                                · exact Or.inr (cyc7 0 1 6 7 4 5 2 (by decide) w0.2 b16 w6.2 (G.bsymm _ _ b47) w4.2 (G.bsymm _ _ b25) (G.bsymm _ _ b02))
                              · exact Or.inr (cyc7 0 1 2 4 5 7 6 (by decide) w0.2 b12 b24 w4.2 b57 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                        · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
                          · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                            · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
                              · exact Or.inl (cyc6 0 1 5 4 3 7 (by decide) w0.1 r15 (G.rsymm _ _ w4.1) (G.rsymm _ _ r34) r37 (G.rsymm _ _ r07))
                              · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                                · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                                  · exact Or.inl (cyc6 0 1 6 7 5 4 (by decide) w0.1 r16 w6.1 (G.rsymm _ _ r57) (G.rsymm _ _ w4.1) (G.rsymm _ _ r04))
                                  · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                                    · exact Or.inl (cyc6 0 1 3 2 6 7 (by decide) w0.1 r13 (G.rsymm _ _ w2.1) r26 w6.1 (G.rsymm _ _ r07))
                                    · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                                      · exact Or.inl (cyc6 1 2 3 7 5 4 (by decide) r12 w2.1 r37 (G.rsymm _ _ r57) (G.rsymm _ _ w4.1) (G.rsymm _ _ r14))
                                      · exact Or.inr (cyc7 0 1 2 3 4 5 6 (by decide) w0.2 b12 w2.2 b34 w4.2 b56 (G.bsymm _ _ b06))
                                · exact Or.inr (cyc7 0 2 3 4 5 7 6 (by decide) b02 w2.2 b34 w4.2 b57 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                            · exact Or.inr (cyc7 0 1 6 4 5 2 3 (by decide) w0.2 b16 (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b25) w2.2 (G.bsymm _ _ b03))
                          · exact Or.inr (cyc7 0 3 2 4 5 6 7 (by decide) b03 (G.bsymm _ _ w2.2) b24 w4.2 b56 w6.2 (G.bsymm _ _ b07))
                      · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                        · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                          · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                            · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                              · exact Or.inl (cyc6 1 3 2 7 4 5 (by decide) r13 (G.rsymm _ _ w2.1) r27 (G.rsymm _ _ r47) w4.1 (G.rsymm _ _ r15))
                              · exact Or.inr (cyc7 0 1 4 7 6 5 2 (by decide) w0.2 b14 b47 (G.bsymm _ _ w6.2) (G.bsymm _ _ b56) (G.bsymm _ _ b25) (G.bsymm _ _ b02))
                            · exact Or.inr (cyc7 0 1 4 5 2 3 6 (by decide) w0.2 b14 w4.2 (G.bsymm _ _ b25) w2.2 b36 (G.bsymm _ _ b06))
                          · exact Or.inr (cyc7 0 1 4 5 2 7 6 (by decide) w0.2 b14 w4.2 (G.bsymm _ _ b25) b27 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                        · exact Or.inr (cyc7 0 1 4 2 3 5 6 (by decide) w0.2 b14 (G.bsymm _ _ b24) w2.2 b35 b56 (G.bsymm _ _ b06))
                  · exact Or.inr (cyc7 0 1 3 2 5 4 6 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b25 (G.bsymm _ _ w4.2) b46 (G.bsymm _ _ b06))
            · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
              · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
                · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                  · exact Or.inl (cyc6 0 5 4 1 7 6 (by decide) r05 (G.rsymm _ _ w4.1) (G.rsymm _ _ r14) r17 (G.rsymm _ _ w6.1) (G.rsymm _ _ r06))
                  · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                    · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                      · exact Or.inl (cyc6 0 1 7 2 3 5 (by decide) w0.1 r17 (G.rsymm _ _ r27) w2.1 r35 (G.rsymm _ _ r05))
                      · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                        · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                          · exact Or.inl (cyc6 0 1 7 6 3 5 (by decide) w0.1 r17 (G.rsymm _ _ w6.1) (G.rsymm _ _ r36) r35 (G.rsymm _ _ r05))
                          · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                            · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                              · exact Or.inl (cyc6 1 3 2 6 7 5 (by decide) r13 (G.rsymm _ _ w2.1) r26 w6.1 (G.rsymm _ _ r57) (G.rsymm _ _ r15))
                              · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                                · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                                  · exact Or.inl (cyc6 0 1 7 4 5 3 (by decide) w0.1 r17 (G.rsymm _ _ r47) w4.1 (G.rsymm _ _ r35) (G.rsymm _ _ r03))
                                  · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                                    · exact Or.inl (cyc6 0 3 2 1 4 5 (by decide) r03 (G.rsymm _ _ w2.1) (G.rsymm _ _ r12) r14 w4.1 (G.rsymm _ _ r05))
                                    · exact Or.inr (cyc7 0 1 2 3 7 4 6 (by decide) w0.2 b12 w2.2 b37 (G.bsymm _ _ b47) b46 (G.bsymm _ _ b06))
                                · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                                  · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                                    · exact Or.inl (cyc6 1 3 2 5 6 7 (by decide) r13 (G.rsymm _ _ w2.1) r25 r56 w6.1 (G.rsymm _ _ r17))
                                    · exact Or.inr (cyc7 0 2 5 4 6 7 3 (by decide) b02 b25 (G.bsymm _ _ w4.2) b46 w6.2 (G.bsymm _ _ b37) (G.bsymm _ _ b03))
                                  · exact Or.inr (cyc7 0 2 4 5 6 7 3 (by decide) b02 b24 w4.2 b56 w6.2 (G.bsymm _ _ b37) (G.bsymm _ _ b03))
                            · exact Or.inr (cyc7 0 2 3 7 5 4 6 (by decide) b02 w2.2 b37 (G.bsymm _ _ b57) (G.bsymm _ _ w4.2) b46 (G.bsymm _ _ b06))
                        · exact Or.inr (cyc7 0 1 3 7 6 4 2 (by decide) w0.2 b13 b37 (G.bsymm _ _ w6.2) (G.bsymm _ _ b46) (G.bsymm _ _ b24) (G.bsymm _ _ b02))
                    · exact Or.inr (cyc7 0 2 4 5 3 7 6 (by decide) b02 b24 w4.2 (G.bsymm _ _ b35) b37 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                · exact Or.inr (cyc7 0 1 4 6 7 3 2 (by decide) w0.2 b14 b46 w6.2 (G.bsymm _ _ b37) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
              · exact Or.inr (cyc7 0 2 3 7 6 4 5 (by decide) b02 w2.2 b37 (G.bsymm _ _ w6.2) (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b05))
        · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
          · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
            · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
              · exact Or.inl (cyc6 0 1 5 2 3 4 (by decide) w0.1 r15 (G.rsymm _ _ r25) w2.1 r34 (G.rsymm _ _ r04))
              · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                  · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                    · exact Or.inl (cyc6 1 3 2 7 4 5 (by decide) r13 (G.rsymm _ _ w2.1) r27 (G.rsymm _ _ r47) w4.1 (G.rsymm _ _ r15))
                    · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                      · exact Or.inl (cyc6 2 3 6 7 4 5 (by decide) w2.1 r36 w6.1 (G.rsymm _ _ r47) w4.1 (G.rsymm _ _ r25))
                      · exact Or.inr (cyc7 0 1 7 2 3 6 4 (by decide) w0.2 b17 (G.bsymm _ _ b27) w2.2 b36 (G.bsymm _ _ b46) (G.bsymm _ _ b04))
                  · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                    · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                      · exact Or.inl (cyc6 2 5 4 3 6 7 (by decide) r25 (G.rsymm _ _ w4.1) (G.rsymm _ _ r34) r36 w6.1 (G.rsymm _ _ r27))
                      · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                        · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                          · exact Or.inl (cyc6 0 1 5 2 3 6 (by decide) w0.1 r15 (G.rsymm _ _ r25) w2.1 r36 (G.rsymm _ _ r06))
                          · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
                            · exact Or.inl (cyc6 0 1 5 3 6 7 (by decide) w0.1 r15 (G.rsymm _ _ r35) r36 w6.1 (G.rsymm _ _ r07))
                            · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                              · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                                · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
                                  · exact Or.inl (cyc6 1 3 2 4 5 6 (by decide) r13 (G.rsymm _ _ w2.1) r24 w4.1 r56 (G.rsymm _ _ r16))
                                  · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
                                    · exact Or.inl (cyc6 1 5 2 3 7 6 (by decide) r15 (G.rsymm _ _ r25) w2.1 r37 (G.rsymm _ _ w6.1) (G.rsymm _ _ r16))
                                    · exact Or.inr (cyc7 0 1 7 3 2 4 6 (by decide) w0.2 b17 (G.bsymm _ _ b37) (G.bsymm _ _ w2.2) b24 b46 (G.bsymm _ _ b06))
                                · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                                  · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
                                    · exact Or.inl (cyc6 0 1 5 6 7 3 (by decide) w0.1 r15 r56 w6.1 (G.rsymm _ _ r37) (G.rsymm _ _ r03))
                                    · exact Or.inr (cyc7 0 1 6 4 7 3 2 (by decide) w0.2 b16 (G.bsymm _ _ b46) b47 (G.bsymm _ _ b37) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
                                  · exact Or.inr (cyc7 0 1 6 4 7 2 3 (by decide) w0.2 b16 (G.bsymm _ _ b46) b47 (G.bsymm _ _ b27) w2.2 (G.bsymm _ _ b03))
                              · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                                · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                                  · exact Or.inl (cyc6 1 2 6 3 4 5 (by decide) r12 r26 (G.rsymm _ _ r36) r34 w4.1 (G.rsymm _ _ r15))
                                  · exact Or.inr (cyc7 0 1 7 2 6 5 4 (by decide) w0.2 b17 (G.bsymm _ _ b27) b26 (G.bsymm _ _ b56) (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
                                · exact Or.inr (cyc7 0 1 2 7 6 5 4 (by decide) w0.2 b12 b27 (G.bsymm _ _ w6.2) (G.bsymm _ _ b56) (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
                        · exact Or.inr (cyc7 0 1 7 2 3 5 4 (by decide) w0.2 b17 (G.bsymm _ _ b27) w2.2 b35 (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
                    · exact Or.inr (cyc7 0 1 7 4 6 3 2 (by decide) w0.2 b17 (G.bsymm _ _ b47) b46 (G.bsymm _ _ b36) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
                · exact Or.inr (cyc7 0 2 3 1 7 6 4 (by decide) b02 w2.2 (G.bsymm _ _ b13) b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b46) (G.bsymm _ _ b04))
            · exact Or.inr (cyc7 0 1 7 6 4 3 2 (by decide) w0.2 b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b46) (G.bsymm _ _ b34) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
          · exact Or.inr (cyc7 0 1 7 6 4 5 2 (by decide) w0.2 b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b25) (G.bsymm _ _ b02))
      · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
        · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
          · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
            · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
              · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                · exact Or.inl (cyc6 0 1 2 3 7 6 (by decide) w0.1 r12 w2.1 r37 (G.rsymm _ _ w6.1) (G.rsymm _ _ r06))
                · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
                  · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                    · exact Or.inl (cyc6 0 1 3 2 7 6 (by decide) w0.1 r13 (G.rsymm _ _ w2.1) r27 (G.rsymm _ _ w6.1) (G.rsymm _ _ r06))
                    · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
                      · exact Or.inl (cyc6 0 1 7 2 3 6 (by decide) w0.1 r17 (G.rsymm _ _ r27) w2.1 r36 (G.rsymm _ _ r06))
                      · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                        · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                          · exact Or.inl (cyc6 0 5 2 3 6 7 (by decide) r05 (G.rsymm _ _ r25) w2.1 r36 w6.1 (G.rsymm _ _ r07))
                          · exact Or.inr (cyc7 0 2 1 7 6 4 5 (by decide) b02 (G.bsymm _ _ b12) b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b05))
                        · exact Or.inr (cyc7 0 1 7 6 4 5 2 (by decide) w0.2 b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b25) (G.bsymm _ _ b02))
                  · exact Or.inr (cyc7 0 2 1 5 4 6 7 (by decide) b02 (G.bsymm _ _ b12) b15 (G.bsymm _ _ w4.2) b46 w6.2 (G.bsymm _ _ b07))
              · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
                  · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                    · exact Or.inl (cyc6 2 3 7 6 5 4 (by decide) w2.1 r37 (G.rsymm _ _ w6.1) (G.rsymm _ _ r56) (G.rsymm _ _ w4.1) (G.rsymm _ _ r24))
                    · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
                      · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
                        · exact Or.inl (cyc6 0 1 3 4 2 7 (by decide) w0.1 r13 r34 (G.rsymm _ _ r24) r27 (G.rsymm _ _ r07))
                        · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                          · exact Or.inl (cyc6 2 4 5 3 6 7 (by decide) r24 w4.1 (G.rsymm _ _ r35) r36 w6.1 (G.rsymm _ _ r27))
                          · exact Or.inr (cyc7 0 2 3 5 4 6 7 (by decide) b02 w2.2 b35 (G.bsymm _ _ w4.2) b46 w6.2 (G.bsymm _ _ b07))
                      · exact Or.inr (cyc7 0 1 5 6 4 3 2 (by decide) w0.2 b15 b56 (G.bsymm _ _ b46) (G.bsymm _ _ b34) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
                  · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                    · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                      · exact Or.inl (cyc6 0 1 3 2 7 5 (by decide) w0.1 r13 (G.rsymm _ _ w2.1) r27 (G.rsymm _ _ r57) (G.rsymm _ _ r05))
                      · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
                        · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
                          · exact Or.inl (cyc6 1 3 2 7 5 4 (by decide) r13 (G.rsymm _ _ w2.1) r27 (G.rsymm _ _ r57) (G.rsymm _ _ w4.1) (G.rsymm _ _ r14))
                          · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                            · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                              · exact Or.inl (cyc6 0 1 3 7 5 4 (by decide) w0.1 r13 r37 (G.rsymm _ _ r57) (G.rsymm _ _ w4.1) (G.rsymm _ _ r04))
                              · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                                · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                                  · exact Or.inl (cyc6 1 2 3 5 6 7 (by decide) r12 w2.1 r35 r56 w6.1 (G.rsymm _ _ r17))
                                  · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                                    · exact Or.inl (cyc6 0 1 2 7 6 3 (by decide) w0.1 r12 r27 (G.rsymm _ _ w6.1) (G.rsymm _ _ r36) (G.rsymm _ _ r03))
                                    · exact Or.inr (cyc7 0 1 5 6 4 2 3 (by decide) w0.2 b15 b56 (G.bsymm _ _ b46) (G.bsymm _ _ b24) w2.2 (G.bsymm _ _ b03))
                                · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                                  · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
                                    · exact Or.inl (cyc6 0 1 3 5 4 7 (by decide) w0.1 r13 r35 (G.rsymm _ _ w4.1) r47 (G.rsymm _ _ r07))
                                    · exact Or.inr (cyc7 0 2 1 5 4 6 7 (by decide) b02 (G.bsymm _ _ b12) b15 (G.bsymm _ _ w4.2) b46 w6.2 (G.bsymm _ _ b07))
                                  · exact Or.inr (cyc7 0 2 1 5 4 7 6 (by decide) b02 (G.bsymm _ _ b12) b15 (G.bsymm _ _ w4.2) b47 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                            · exact Or.inr (cyc7 0 1 5 3 2 4 6 (by decide) w0.2 b15 (G.bsymm _ _ b35) (G.bsymm _ _ w2.2) b24 b46 (G.bsymm _ _ b06))
                        · exact Or.inr (cyc7 0 2 4 5 1 7 6 (by decide) b02 b24 w4.2 (G.bsymm _ _ b15) b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                    · exact Or.inr (cyc7 0 1 5 7 6 4 2 (by decide) w0.2 b15 b57 (G.bsymm _ _ w6.2) (G.bsymm _ _ b46) (G.bsymm _ _ b24) (G.bsymm _ _ b02))
                · exact Or.inr (cyc7 0 2 3 1 5 4 6 (by decide) b02 w2.2 (G.bsymm _ _ b13) b15 (G.bsymm _ _ w4.2) b46 (G.bsymm _ _ b06))
            · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
              · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                · exact Or.inl (cyc6 0 1 2 7 6 3 (by decide) w0.1 r12 r27 (G.rsymm _ _ w6.1) (G.rsymm _ _ r36) (G.rsymm _ _ r03))
                · exact Or.inr (cyc7 0 1 5 4 6 7 3 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) b46 w6.2 (G.bsymm _ _ b37) (G.bsymm _ _ b03))
              · exact Or.inr (cyc7 1 2 3 7 6 4 5 (by decide) b12 w2.2 b37 (G.bsymm _ _ w6.2) (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b15))
          · exact Or.inr (cyc7 0 1 5 4 6 3 2 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) b46 (G.bsymm _ _ b36) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
        · exact Or.inr (cyc7 0 1 5 4 6 7 2 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) b46 w6.2 (G.bsymm _ _ b27) (G.bsymm _ _ b02))

set_option maxHeartbeats 2400000
set_option maxRecDepth 2048
end WildCycles

namespace WildCycles

theorem six_six : Exact 6 6 8 := exact_of_upper (by decide) (by decide) seed66
theorem six_seven : Exact 6 7 8 := exact_of_upper (by decide) (by decide) seed67

end WildCycles

namespace WildCycles
variable {s t : Nat}

/-- All of the row with shorter cycle six, including the diagonal. -/
theorem six_row (ht : 6 ≤ t) : Exact 6 t (target 6 t) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases small : t = 6 ∨ t = 7
    · rcases small with rfl|rfl
      · exact six_six
      · exact six_seven
    apply exact_of_upper (by omega) ht
    exact lift_off (by omega) (by omega) (ih (t-1) (by omega) (by omega)).1 (six_step (by omega))

theorem six_off (ht : 7 ≤ t) : Exact 6 t (t+1) := by
  have eq : target 6 t = t+1 := by unfold target thirds; split <;> omega
  rw [← eq]
  exact six_row (by omega)

theorem conditional_six_up (work : DenseRemaining) (hs : 6 ≤ s) (ht : s ≤ t) :
    Exact s t (target s t) := by
  apply exact_of_upper (by omega) ht
  apply upper_from 6 (by omega) (six_row (t:=6) (by omega)).1 _ hs ht
  intro a b ha hb _
  by_cases e : a = 6
  · subst a
    intro J _ no
    exact ((six_row hb).1 J).resolve_right no
  exact dense_reduction (by omega) hb (work a b (by omega) hb)

end WildCycles

namespace WildCycles
variable {n m k d s t i j r q : Nat} {G : Game n} {P : Nat → Prop}

theorem Covered.weaken (h : Covered i P) (le : i ≤ j) : Covered j P := by
  obtain ⟨f,hf⟩ := h
  refine ⟨f,?_⟩
  intro z hz
  obtain ⟨a,ha,e⟩ := hf z hz
  exact ⟨a,by omega,e⟩

/-- Some number j of outsiders have at least q+1+(d-1-j) blue contacts
    each. Natural subtraction truncates at zero. -/
def Crowded (G : Game n) (c : Tour n m G.blue) (d q : Nat) : Prop :=
  ∃ j, 1 ≤ j ∧ j ≤ max 1 (d-1) ∧
    Picks j (fun z => c.Out z ∧ Picks (q+(d-1-j)+1) (Mask G c z))

def placeCap (k d r i : Nat) := r+(d-1-(if i=0 then k else i))

/-- Select the least demanding outside vertices first and place them at
    positions 0,k-1,k-2,...,1. No sorting library is required. -/
theorem order_bases (c : Tour n m G.blue) (sz : m+k ≤ n) (hk : 2 ≤ k)
    (room : ¬ Crowded G c d r) :
    ∃ x : Nat → Nat, (∀ i, i < k → c.Out (x i)) ∧
      (∀ i j, i < k → j < k → x i = x j → i = j) ∧
      ∀ i, i < k → Covered (placeCap k d r i) (Mask G c (x i)) := by
  obtain ⟨f,hf,inj⟩ := c.outsiders (k:=k) (by omega) sz
  let Q := fun i z => c.Out z ∧ Covered (r+(d-1-(k-i))) (Mask G c z)
  have fresh : ∀ i, i < k → ∀ g : Nat → Nat, ∃ z, Q i z ∧ ∀ j, j < i → z ≠ g j := by
    intro i hi g
    let l := min (k-i) (max 1 (d-1))
    have low : 1 ≤ l := by unfold l; omega
    have top : l ≤ max 1 (d-1) := by unfold l; omega
    have rest : l+i ≤ k := by unfold l; omega
    let B := fun z => c.Out z ∧ Picks (r+(d-1-l)+1) (Mask G c z)
    have few : Covered (l-1) B := by
      have alt := pick_or_cover (l-1) B
      rw [show l-1+1=l by omega] at alt
      exact alt.resolve_left (fun large => room ⟨l,low,top,large⟩)
    have used : Covered i (fun b => ∃ j, j < i ∧ g j = b) := ⟨g,fun _ e => e⟩
    obtain ⟨a,ha,safe⟩ := (few.add used).escape (p:=k) (by omega) f inj
    have h := (pick_or_cover (r+(d-1-l)) (Mask G c (f a))).resolve_left
      (fun high => safe (Or.inl ⟨hf a ha,high⟩))
    have eq : d-1-l = d-1-(k-i) := by unfold l; omega
    rw [eq] at h
    exact ⟨f a,⟨hf a ha,h⟩,fun j hj e => safe (Or.inr ⟨j,hj,e.symm⟩)⟩
  obtain ⟨g,hg,ig⟩ := greedy k Q fresh
  let rev := fun i => if i=0 then 0 else k-i
  have small : ∀ i, i < k → rev i < k := by
    intro i hi; unfold rev; split <;> omega
  refine ⟨fun i => g (rev i),fun i hi => (hg _ (small i hi)).1,?_,?_⟩
  · intro i j hi hj e
    have h := ig _ _ (small i hi) (small j hj) e
    unfold rev at h
    split at h <;> split at h <;> omega
  · intro i hi
    have eq : k-rev i = (if i=0 then k else i) := by
      unfold rev
      split <;> omega
    have h := (hg _ (small i hi)).2
    rw [eq] at h
    exact h

theorem profile_ring (c : Tour n m G.blue) (H : PairedRing (G:=G) c)
    (size : n = m+k) (hk : 2 ≤ k) (hd : d ≤ k)
    (room : ¬ Crowded G c d r)
    (pairs : r+r+k+2*d ≤ m+3) (singles : d < k → r+r+k+d ≤ m) :
    Has n (2*k+d) G.red := by
  obtain ⟨x,hx,xi,cap⟩ := order_bases c (by omega : m+k ≤ n) hk room
  let Q := fun i y => InTour c y ∧ (i < d → InTour c (mate y)) ∧ G.red (x i) y ∧
    (d ≤ i → G.red y (x (step k i))) ∧ (i < d → G.red (mate y) (x (step k i)))
  have fresh : ∀ i, i < k → ∀ g : Nat → Nat, ∃ a, Q i a ∧ ∀ j, j < i → GapApart d i a j (g j) := by
    intro i hi g
    have il := hx i hi
    have ih := step_lt hi
    have ir := hx _ ih
    have diff : x i ≠ x (step k i) := by
      intro eq
      have u := xi i _ hi ih eq
      unfold step at u
      split at u <;> omega
    have cl : placeCap k d r i ≤ r+(d-1-i) := by
      unfold placeCap
      split <;> omega
    have cr : placeCap k d r (step k i) ≤ r+(d-1-i) := by
      unfold placeCap step
      split <;> split <;> omega
    by_cases dbl : i < d
    · obtain ⟨a,la,lb,e,f,sep⟩ := choose_pair (i:=i) c H (by omega : n ≤ m+k) hk il ir diff
        ((cap i hi).weaken cl) ((cap _ ih).weaken cr) (by omega) g
      refine ⟨a,⟨la,fun _ => lb,e,fun h => False.elim (by omega),fun _ => f⟩,?_⟩
      intro j hj
      obtain ⟨q,w,v⟩ := sep j hj
      exact ⟨q,fun _ => w,fun _ => v⟩
    · have enough := singles (by omega)
      obtain ⟨a,la,e,f,sep⟩ := choose_single (i:=i) (d:=d) c il ir
        ((cap i hi).weaken cl) ((cap _ ih).weaken cr) (by omega) g
      refine ⟨a,⟨la,fun h => False.elim (dbl h),e,fun _ => f,fun h => False.elim (dbl h)⟩,?_⟩
      intro j hj
      exact ⟨(sep j hj).1,(sep j hj).2,fun h => False.elim (dbl h)⟩
  obtain ⟨y,hy,yi⟩ := choose_mixed k d Q fresh
  refine mixed_blocks hd hk x y (fun i hi => (hx i hi).1) xi ?_ yi ?_ (fun i hi => (hy i hi).2.2)
  · intro i hi
    exact ⟨(hy i hi).1.bd,fun e => ((hy i hi).2.1 e).bd⟩
  · intro i j hi hj
    exact ⟨(hx i hi).ne (hy j hj).1,fun e => (hx i hi).ne ((hy j hj).2.1 e)⟩

end WildCycles

namespace WildCycles
variable {s t : Nat}

theorem profile_necessary (hs : 7 ≤ s) (ht : s ≤ t)
    (J : Game (target s t)) (C : Tour (target s t) (t-1) J.blue) (H : PairedRing (G:=J) C)
    (nr : ¬ Has (target s t) s J.red) :
    Crowded J C (doubles s t) (allowance s t) := by
  obtain ⟨eq,hk,hd,es,len⟩ := standard_sizes hs ht
  apply Classical.byContradiction
  intro few
  apply nr
  have red := profile_ring C H eq hk hd few (by unfold allowance; omega)
    (by intro; unfold allowance; omega)
  rwa [es] at red

def ProfileRemaining : Prop :=
  ∀ s t, 7 ≤ s → s ≤ t → t < stepCut s →
    ∀ (J : Game (target s t)) (C : Tour (target s t) (t-1) J.blue),
      PairedRing (G:=J) C → ¬ Has (target s t) t J.blue →
      Crowded J C (doubles s t) (allowance s t) → Has (target s t) s J.red

theorem profile_reduction (work : ProfileRemaining) : DenseRemaining := by
  intro s t hs ht lt J C H no _
  apply Classical.byContradiction
  intro nr
  exact nr (work s t hs ht lt J C H no (profile_necessary hs ht J C H nr))


end WildCycles

namespace WildCycles
variable {n m k d s t i j x y : Nat} {G : Game n} {E : Adj}

def rotateAt (m i r : Nat) := if i+r < m then i+r else i+r-m

theorem rot_lt (hi : i < m) (hj : j < m) : rotateAt m i j < m := by
  unfold rotateAt
  split <;> omega

theorem rot_step (hi : i < m) (hj : j < m) :
    rotateAt m i (step m j) = step m (rotateAt m i j) := by
  unfold rotateAt step
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

def Tour.shift (c : Tour n m E) (hi : i < m) : Tour n m E :=
  ⟨fun r => c.v (rotateAt m i r), c.long,fun r hr => c.bound _ (rot_lt hi hr),by
    intro a b ha hb eq
    have e := c.simple _ _ (rot_lt hi ha) (rot_lt hi hb) eq
    unfold rotateAt at e
    split at e <;> split at e <;> omega,by
    intro r hr
    dsimp only
    rw [rot_step hi hr]
    exact c.link _ (rot_lt hi hr)⟩

/-- Drop the successor of j. Enter x from vertex 0, traverse the arc
    backwards from j to 1, use y and finish the other arc in its old order. -/
theorem double_exchange (c : Tour n m G.blue) (hx : c.Out x) (hy : c.Out y) (xy : x ≠ y)
    (lo : 0 < j) (hi : j+1 < m)
    (a : G.blue x (c.v 0)) (b : G.blue x (c.v j))
    (p : G.blue y (c.v 1)) (q : G.blue y (c.v (step m (j+1)))) :
    Has n (m+1) G.blue := by
  let ix := fun r => if r ≤ j then j+1-r else if r < m then r else 0
  let v := fun r => if r=0 then x else if r=j+1 then y else c.v (ix r)
  have old : ∀ r, r < m+1 → r ≠ 0 → r ≠ j+1 →
      ix r < m ∧ v r = c.v (ix r) := by
    intro r hr e f
    refine ⟨?_,?_⟩
    · unfold ix; split
      · omega
      · split <;> omega
    · unfold v; rw [if_neg e,if_neg f]
  have zero : v 0 = x := if_pos rfl
  have special : v (j+1) = y := by unfold v; rw [if_neg (by omega),if_pos rfl]
  have back : ∀ r, 1 ≤ r → r ≤ j → v r = c.v (j+1-r) := by
    intro r hr h
    rw [(old r (by omega) (by omega) (by omega)).2]
    unfold ix
    rw [if_pos h]
  have front : ∀ r, j+1 < r → r < m → v r = c.v r := by
    intro r hr h
    rw [(old r (by omega) (by omega) (by omega)).2]
    unfold ix
    rw [if_neg (by omega),if_pos h]
  have last : v m = c.v 0 := by
    rw [(old m (by omega) (by omega) (by omega)).2]
    unfold ix
    rw [if_neg (by omega),if_neg (by omega)]
  have nxt : ∀ r, j+1 ≤ r → r < m → v (r+1) = c.v (step m r) := by
    intro r hr hr'
    unfold step
    split
    · exact front _ (by omega) (by omega)
    · rw [show r+1 = m by omega]; exact last
  have freshX : ∀ r, r < m+1 → r ≠ 0 → x ≠ v r := by
    intro r hr ne
    by_cases h : r=j+1
    · rw [h,special]; exact xy
    · rw [(old _ hr ne h).2]; exact hx.2 _ (old _ hr ne h).1
  have freshY : ∀ r, r < m+1 → r ≠ j+1 → y ≠ v r := by
    intro r hr ne
    by_cases h : r=0
    · rw [h,zero]; exact Ne.symm xy
    · rw [(old _ hr h ne).2]; exact hy.2 _ (old _ hr h ne).1
  refine ⟨⟨v,Nat.le.step c.long,?_,?_,?_⟩⟩
  · intro r hr
    by_cases h : r=0
    · rw [h,zero]; exact hx.1
    by_cases g : r=j+1
    · rw [g,special]; exact hy.1
    · rw [(old _ hr h g).2]
      exact c.bound _ (old _ hr h g).1
  · intro r u hr hu e
    apply Classical.byContradiction
    intro ne
    by_cases h : r=0
    · rw [h,zero] at e; exact freshX _ hu (by omega) e
    by_cases k : u=0
    · rw [k,zero] at e; exact freshX _ hr h e.symm
    by_cases g : r=j+1
    · rw [g,special] at e; exact freshY _ hu (by omega) e
    by_cases l : u=j+1
    · rw [l,special] at e; exact freshY _ hr g e.symm
    rw [(old r hr h g).2,(old u hu k l).2] at e
    have z := c.simple _ _ (old _ hr h g).1 (old _ hu k l).1 e
    unfold ix at z
    split at z <;> (try split at z) <;> (try split at z) <;> (try split at z)
    all_goals omega
  · intro r hr
    by_cases endpt : r=m
    · rw [endpt,last,show step (m+1) m = 0 from if_neg (by omega),zero]
      exact G.bsymm _ _ a
    rw [show step (m+1) r = r+1 from if_pos (by omega)]
    by_cases e : r=0
    · rw [e,zero,back 1 (by omega) lo,show j+1-1=j by omega]
      exact b
    by_cases mid : r<j
    · rw [back r (by omega) (by omega),back (r+1) (by omega) (by omega)]
      have link := c.link (j+1-(r+1)) (by omega)
      rw [show step m (j+1-(r+1)) = j+1-r by unfold step; split <;> omega] at link
      exact G.bsymm _ _ link
    by_cases eq : r=j
    · rw [eq,back j lo (by omega),show j+1-j=1 by omega,special]
      exact G.bsymm _ _ p
    rw [nxt r (by omega) (by omega)]
    by_cases atY : r=j+1
    · rw [atY,special]; exact q
    · rw [front r (by omega) (by omega)]; exact c.link r (by omega)

/-- A second outsider cannot meet both the first and second successors
    of blue contacts of x. The two starting positions need not be distinct. -/
theorem no_cross (c : Tour n m G.blue) (no : ¬ Has n (m+1) G.blue)
    (hx : c.Out x) (hy : c.Out y) (xy : x ≠ y)
    (a : Mask G c x i) (b : Mask G c x j) (p : G.blue y (c.v (step m i))) :
    ¬ G.blue y (c.v (step m (step m j))) := by
  intro q
  have stop : Stuck G c := fun ⟨d,_⟩ => no ⟨d⟩
  have diff : i ≠ j := by
    intro eq
    subst j
    exact no_next c stop hy (i:=step m i) ⟨step_lt a.1,p⟩ q
  have away : step m j ≠ i := by
    intro eq
    exact no_next c stop hx b (by rw [eq]; exact a.2)
  have hi := a.1
  have hj := b.1
  have ml := c.long
  let b0 := if i ≤ j then j-i else m+j-i
  have rev : rotateAt m i b0 = j := by
    unfold rotateAt b0
    split <;> split <;> omega
  have lim : b0+1 < m := by
    unfold step at away
    unfold b0
    split at away <;> split <;> omega
  have pos : 0 < b0 := by unfold b0; split <;> omega
  have eq0 : rotateAt m i 0 = i := by unfold rotateAt; split <;> omega
  have eq1 : rotateAt m i 1 = step m i := by
    have h := rot_step hi (j:=0) (by omega)
    rw [eq0,show step m 0 = 1 from if_pos (by omega)] at h
    exact h
  have eqb : rotateAt m i (b0+1) = step m j := by
    have h := rot_step hi (j:=b0) (by omega)
    rw [rev,show step m b0 = b0+1 from if_pos lim] at h
    exact h
  let U := c.shift hi
  have hx' : U.Out x := ⟨hx.1,fun r hr => hx.2 _ (rot_lt hi hr)⟩
  have hy' : U.Out y := ⟨hy.1,fun r hr => hy.2 _ (rot_lt hi hr)⟩
  apply no
  apply double_exchange (G:=G) U hx' hy' xy pos lim
  · change G.blue x (c.v (rotateAt m i 0))
    rw [eq0]; exact a.2
  · change G.blue x (c.v (rotateAt m i b0))
    rw [rev]; exact b.2
  · change G.blue y (c.v (rotateAt m i 1))
    rw [eq1]; exact p
  · change G.blue y (c.v (rotateAt m i (step m (b0+1))))
    rw [rot_step hi lim,eqb]; exact q

theorem outsider_partition (c : Tour n m G.blue) (no : ¬ Has n (m+1) G.blue)
    (hx : c.Out x) (hy : c.Out y) :
    (∀ i, Mask G c x i → G.red y (c.v (step m i))) ∨
    (∀ i, Mask G c x i → G.red y (c.v (step m (step m i)))) := by
  by_cases e : ∃ i, Mask G c x i ∧ G.blue y (c.v (step m i))
  · obtain ⟨i,a,p⟩ := e
    have xy : x ≠ y := by
      intro eq
      subst y
      exact no_next c (fun ⟨d,_⟩ => no ⟨d⟩) hx a p
    right
    intro j b
    have hb := step_lt (step_lt b.1)
    exact G.otherwise hy.1 (c.bound _ hb) (hy.2 _ hb) (no_cross c no hx hy xy a b p)
  · left
    intro i a
    have hi := step_lt a.1
    exact G.otherwise hy.1 (c.bound _ hi) (hy.2 _ hi) (fun p => e ⟨i,a,p⟩)


end WildCycles

namespace WildCycles
variable {n m k d s t p : Nat} {G : Game n} {P : Nat → Prop}

theorem oriented_blocks (hd : d ≤ k) (hk : 2 ≤ k) (x y : Nat → Nat)
    (xb : ∀ i, i < k → x i < n)
    (xi : ∀ i j, i < k → j < k → x i = x j → i = j)
    (yb : ∀ i, i < k → y i/2 < n/2)
    (yi : ∀ i j, i < k → j < k → y i/2 = y j/2 → i = j)
    (apart : ∀ i j, i < k → j < k → x i ≠ y j ∧ x i ≠ mate (y j))
    (adj : ∀ i, i < k →
      G.red (x i) (y i) ∧ (d ≤ i → G.red (y i) (x (step k i))) ∧ (i < d → G.red (mate (y i)) (x (step k i)))) :
    Has n (2*k+d) G.red := by
  let v := fun r =>
    let i := blockAt d r
    if r = startAt d i then x i else if r = startAt d i+1 then y i else mate (y i)
  have v0 : ∀ i, i < k → v (startAt d i) = x i := by
    intro i hi
    have bi : blockAt d (startAt d i) = i := by
      unfold blockAt startAt
      by_cases a : i < d
      · rw [if_pos a,if_pos (by omega)]; omega
      · rw [if_neg a,if_neg (by omega)]; omega
    dsimp only [v]
    rw [bi,if_pos rfl]
  have v1 : ∀ i, i < k → v (startAt d i+1) = y i := by
    intro i hi
    have bi : blockAt d (startAt d i+1) = i := by
      unfold blockAt startAt
      by_cases a : i < d
      · rw [if_pos a,if_pos (by omega)]; omega
      · rw [if_neg a,if_neg (by omega)]; omega
    dsimp only [v]
    rw [bi,if_neg (by omega),if_pos rfl]
  have v2 : ∀ i, i < d → v (startAt d i+2) = mate (y i) := by
    intro i hi
    have bi : blockAt d (startAt d i+2) = i := by
      unfold blockAt startAt
      rw [if_pos hi,if_pos (by omega)]; omega
    dsimp only [v]
    rw [bi,if_neg (by omega),if_neg (by omega)]
  have nxt : ∀ i, i < k → step (2*k+d) (startAt d i + (if i < d then 2 else 1)) =
      startAt d (step k i) := by
    intro i hi
    by_cases more : i+1 < k
    · rw [show step k i = i+1 by exact if_pos more]
      unfold startAt step
      by_cases r : i < d
      · rw [if_pos r,if_pos r,if_pos (by omega)]
        split <;> omega
      · rw [if_neg r,if_neg r,if_pos (by omega),if_neg (by omega)]
        omega
    · rw [show step k i = 0 by exact if_neg more]
      unfold startAt step
      by_cases r : i < d
      · rw [if_pos r,if_pos r,if_neg (by omega)]
        split <;> omega
      · rw [if_neg r,if_neg r,if_neg (by omega)]
        split <;> omega
  have bd : ∀ r, r < 2*k+d → v r < n := by
    intro r hr
    obtain ⟨i,hi,_,h⟩ := block_index hd r hr
    have := yb i hi
    have lab := (has_mate (y i)).1
    rcases h with e|e|⟨a,e⟩
    · rw [e,v0 i hi]; exact xb i hi
    · rw [e,v1 i hi]; omega
    · rw [e,v2 i a]; omega
  have inj : ∀ r t, r < 2*k+d → t < 2*k+d → v r = v t → r = t := by
    intro r t hr ht eq
    obtain ⟨i,hi,_,a⟩ := block_index hd r hr
    obtain ⟨j,hj,_,b⟩ := block_index hd t ht
    have li := (has_mate (y i)).1
    have lj := (has_mate (y j)).1
    have ne1 : y i ≠ mate (y j) := by
      intro e
      have same := yi i j hi hj (by omega)
      rw [same] at e
      exact (has_mate (y j)).2 e
    have ne2 : mate (y i) ≠ y j := by
      intro e
      have same := yi i j hi hj (by omega)
      rw [same] at e
      exact (has_mate (y j)).2 e.symm
    have aij := apart i j hi hj
    have aji := apart j i hj hi
    rcases a with a|a|⟨ai,a⟩
    · rw [a,v0 i hi] at eq
      rcases b with b|b|⟨bj,b⟩
      · rw [b,v0 j hj] at eq
        rw [a,b,xi i j hi hj eq]
      · rw [b,v1 j hj] at eq; omega
      · rw [b,v2 j bj] at eq; omega
    · rw [a,v1 i hi] at eq
      rcases b with b|b|⟨bj,b⟩
      · rw [b,v0 j hj] at eq; omega
      · rw [b,v1 j hj] at eq
        rw [a,b,yi i j hi hj (by omega)]
      · rw [b,v2 j bj] at eq; omega
    · rw [a,v2 i ai] at eq
      rcases b with b|b|⟨bj,b⟩
      · rw [b,v0 j hj] at eq; omega
      · rw [b,v1 j hj] at eq; omega
      · rw [b,v2 j bj] at eq
        rw [a,b,yi i j hi hj (by omega)]
  refine ⟨⟨v,by omega,bd,inj,?_⟩⟩
  intro r hr
  obtain ⟨i,hi,_,a⟩ := block_index hd r hr
  obtain ⟨l,u,w⟩ := adj i hi
  have z := nxt i hi
  rcases a with a|a|⟨ai,a⟩
  · have one : startAt d i+1 < 2*k+d := by unfold startAt; split <;> omega
    rw [a,show step (2*k+d) (startAt d i) = startAt d i+1 from if_pos one,v0 i hi,v1 i hi]
    exact l
  · by_cases ai : i < d
    · have two : startAt d i+1+1 < 2*k+d := by unfold startAt; split <;> omega
      rw [a,show step (2*k+d) (startAt d i+1) = startAt d i+2 from if_pos two,v1 i hi,v2 i ai]
      have := yb i hi
      have lab := (has_mate (y i)).1
      exact (G.pair (by omega) (by omega) (has_mate (y i))).1
    · rw [if_neg ai] at z
      rw [a,z,v1 i hi,v0 _ (step_lt hi)]
      exact u (by omega)
  · rw [if_pos ai] at z
    rw [a,z,v2 i ai,v0 _ (step_lt hi)]
    exact w ai

end WildCycles

namespace WildCycles
variable {n m k d s t p : Nat} {G : Game n} {P : Nat → Prop} {E : Adj}

theorem choose_oriented (k : Nat) (P : Nat → Nat → Prop)
    (fresh : ∀ i, i < k → ∀ g : Nat → Nat, ∃ a, P i a ∧ ∀ j, j < i → a/2 ≠ g j/2) :
    ∃ g : Nat → Nat, (∀ i, i < k → P i (g i)) ∧
      ∀ i j, i < k → j < k → g i/2 = g j/2 → i = j := by
  induction k with
  | zero => exact ⟨fun _ => 0,by intro i hi; omega,by intro i j hi; omega⟩
  | succ k ih =>
    obtain ⟨g,hg,inj⟩ := ih (fun i hi => fresh i (by omega))
    obtain ⟨a,pa,ne⟩ := fresh k (by omega) g
    let f := fun i => if i < k then g i else a
    refine ⟨f,?_,?_⟩
    · intro i hi
      unfold f
      split
      · exact hg i (by omega)
      · rw [show i = k by omega]; exact pa
    · intro i j hi hj eq
      unfold f at eq
      split at eq <;> split at eq
      · exact inj i j (by omega) (by omega) eq
      · exact False.elim (ne i (by omega) eq.symm)
      · exact False.elim (ne j (by omega) eq)
      · omega

/-- For every pair in the pool we can try both orientations. Rejecting a
    particular endpoint now discards at most one candidate. -/
theorem oriented_pool (c : Tour n m G.blue) (pool : PairPool p c)
    (hk : 2 ≤ k) (hd : d ≤ k) (space : m+k ≤ n)
    (r : Nat) (room : r+k ≤ p)
    (masks : ∀ x, c.Out x → Covered r (Mask G c x)) : Has n (2*k+d) G.red := by
  obtain ⟨x,hx,xi⟩ := c.outsiders (k:=k) (by omega) space
  obtain ⟨f,hf,inj⟩ := pool
  let v := fun j => 2*f (j/2) + j%2
  have iv : ∀ i j, i < 2*p → j < 2*p → v i = v j → i = j := by
    intro i j hi hj e
    unfold v at e
    have := inj (i/2) (j/2) (by omega) (by omega) (by omega)
    omega
  have inside : ∀ i, i < 2*p → InTour c (v i) ∧ InTour c (mate (v i)) := by
    intro i hi
    obtain ⟨a,b⟩ := hf (i/2) (by omega)
    have h := has_mate (v i)
    unfold Wild at h
    unfold v at h ⊢
    rcases (show i%2 = 0 ∨ i%2 = 1 by omega) with e|e
    · rw [show mate (2*f (i/2)+i%2) = 2*f (i/2)+1 by omega,e,Nat.add_zero]
      exact ⟨a,b⟩
    · rw [show mate (2*f (i/2)+i%2) = 2*f (i/2) by omega,e]
      exact ⟨b,a⟩
  let Q := fun i y => InTour c y ∧ InTour c (mate y) ∧
    G.red (x i) y ∧ (d ≤ i → G.red y (x (step k i))) ∧ (i < d → G.red (mate y) (x (step k i)))
  have choices : ∀ i, i < k → ∀ g : Nat → Nat, ∃ a, Q i a ∧ ∀ j, j < i → a/2 ≠ g j/2 := by
    intro i hi g
    have old : Covered i (fun b => ∃ j, j < i ∧ g j/2 = b) :=
      ⟨fun j => g j/2,fun _ e => e⟩
    have used := (old.map (fun b => 2*b)).add (old.map (fun b => 2*b+1))
    have left := (masks _ (hx i hi)).map c.v
    have right := (masks _ (hx _ (step_lt hi))).map
      (fun j => if i < d then mate (c.v j) else c.v j)
    obtain ⟨l,hl,miss⟩ := ((left.add right).add used).escape (p:=2*p) (by omega) v iv
    obtain ⟨a,b⟩ := inside l hl
    have out := hx i hi
    have next := hx _ (step_lt hi)
    refine ⟨v l,⟨a,b,?_,?_,?_⟩,?_⟩
    · apply G.otherwise out.1 a.bd (out.ne a)
      intro blue
      obtain ⟨j,hj,e⟩ := a
      exact miss (Or.inl (Or.inl ⟨j,⟨hj,by rw [e]; exact blue⟩,e⟩))
    · intro small
      apply G.rsymm
      apply G.otherwise next.1 a.bd (next.ne a)
      intro blue
      obtain ⟨j,hj,e⟩ := a
      apply miss
      exact Or.inl (Or.inr ⟨j,⟨hj,by rw [e]; exact blue⟩,by rw [if_neg (by omega),e]⟩)
    · intro big
      apply G.rsymm
      apply G.otherwise next.1 b.bd (next.ne b)
      intro blue
      obtain ⟨j,hj,e⟩ := b
      apply miss
      exact Or.inl (Or.inr ⟨j,⟨hj,by rw [e]; exact blue⟩,by rw [if_pos big,e,mate_back]⟩)
    · intro j hj eq
      apply miss
      right
      by_cases even : 2*(g j/2) = v l
      · exact Or.inl ⟨g j/2,⟨j,hj,rfl⟩,even⟩
      · exact Or.inr ⟨g j/2,⟨j,hj,rfl⟩,by omega⟩
  obtain ⟨y,hy,yi⟩ := choose_oriented k Q choices
  refine oriented_blocks hd hk x y (fun i hi => (hx i hi).1) xi ?_ yi
    (fun i j hi hj => ⟨(hx i hi).ne (hy j hj).1,(hx i hi).ne (hy j hj).2.1⟩)
    (fun i hi => (hy i hi).2.2)
  intro i hi
  have a := (hy i hi).1.bd
  have b := (hy i hi).2.1.bd
  have u := has_mate (y i)
  unfold Wild at u
  omega

end WildCycles

namespace WildCycles
variable {n l r L h k d p : Nat} {G : Game n} {a x : Nat → Nat}

/-- A path through l whole pairs, in the order entry, mate of entry. -/
structure Chain (G : Game n) (l : Nat) (a : Nat → Nat) : Prop where
  bd : ∀ i, i < l → a i / 2 < n / 2
  inj : ∀ i j, i < l → j < l → a i / 2 = a j / 2 → i = j
  link : ∀ i, i+1 < l → G.blue (mate (a i)) (a (i+1))

/-- The excluded pair labels are exactly the stack and the popped tips. -/
def FreePair (n l r : Nat) (a x : Nat → Nat) (y : Nat) : Prop :=
  y < n/2 ∧ (∀ i, i < l → a i/2 ≠ y) ∧ (∀ j, j < r → x j/2 ≠ y)

structure Search (G : Game n) (l r : Nat) (a x : Nat → Nat) : Prop where
  path : Chain G l a
  saved : ∀ i, i < r → x i/2 < n/2
  inj : ∀ i j, i < r → j < r → x i/2 = x j/2 → i = j
  sep : ∀ i j, i < l → j < r → a i/2 ≠ x j/2
  dead : ∀ j, j < r → ∀ z, FreePair n l r a x (z/2) → G.red (x j) z

theorem free_select (a x : Nat → Nat) (pos : 1 ≤ k) (sz : l+r+k ≤ n/2) :
    Picks k (FreePair n l r a x) := by
  have st : Covered l (fun y => ∃ i, i < l ∧ a i/2 = y) :=
    ⟨fun i => a i/2,fun _ e => e⟩
  have tips : Covered r (fun y => ∃ i, i < r ∧ x i/2 = y) :=
    ⟨fun i => x i/2,fun _ e => e⟩
  have alt := pick_or_cover (k-1) (FreePair n l r a x)
  rw [show k-1+1=k by omega] at alt
  rcases alt with many|few
  · exact many
  obtain ⟨y,hy,miss⟩ := ((st.add tips).add few).miss (n:=n/2) (by omega)
  exact False.elim (miss (Or.inr ⟨hy,fun i hi eq => miss (Or.inl (Or.inl ⟨i,hi,eq⟩)),
    fun j hj eq => miss (Or.inl (Or.inr ⟨j,hj,eq⟩))⟩))

theorem Search.red (S : Search G l r a x) (hk : 2 ≤ k) (hd : d ≤ k)
    (many : k ≤ r) (sz : l+r+k ≤ n/2) : Has n (2*k+d) G.red := by
  obtain ⟨y,hy,inj⟩ := free_select a x (by omega : 1 ≤ k) sz
  apply block_cycle hd hk x y _ _ _ inj
  · intro i j hi hj
    have := (hy j hj).2.2 i (by omega)
    omega
  · intro i hi
    have hl := step_lt hi
    have e : FreePair n l r a x (2*y i/2) := by
      rw [show 2*y i/2 = y i by omega]; exact hy i hi
    have f : FreePair n l r a x ((2*y i+1)/2) := by
      rw [show (2*y i+1)/2 = y i by omega]; exact hy i hi
    exact ⟨S.dead i (by omega) _ e,G.rsymm _ _ (S.dead (step k i) (by omega) _ e),
      G.rsymm _ _ (S.dead (step k i) (by omega) _ f)⟩
  · intro i hi
    have := S.saved i (by omega); omega
  · intro i j hi hj eq
    exact S.inj i j (by omega) (by omega) (by rw [eq])
  · intro i hi
    have := (hy i hi).1; omega

def snocAt (a : Nat → Nat) (l z i : Nat) := if i < l then a i else z

theorem Search.push (S : Search G l r a x) {z : Nat} (free : FreePair n l r a x (z/2))
    (edge : 0 < l → G.blue (mate (a (l-1))) z) : Search G (l+1) r (snocAt a l z) x := by
  refine ⟨⟨?_,?_,?_⟩,S.saved,S.inj,?_,?_⟩
  · intro i hi
    unfold snocAt
    split
    · exact S.path.bd i (by omega)
    · exact free.1
  · intro i j hi hj eq
    unfold snocAt at eq
    split at eq <;> split at eq
    · exact S.path.inj i j (by omega) (by omega) eq
    · exact False.elim (free.2.1 i (by omega) eq)
    · exact False.elim (free.2.1 j (by omega) eq.symm)
    · omega
  · intro i hi
    unfold snocAt
    rw [if_pos (show i < l by omega)]
    split
    · exact S.path.link i (by omega)
    · rw [show i = l-1 by omega]
      exact edge (by omega)
  · intro i j hi hj
    unfold snocAt
    split
    · exact S.sep i j (by omega) hj
    · exact Ne.symm (free.2.2 j hj)
  · intro j hj w fw
    refine S.dead j hj w ⟨fw.1,?_,fw.2.2⟩
    intro i hi
    have e := fw.2.1 i (by omega)
    rwa [snocAt,if_pos hi] at e

theorem Search.pop (S : Search G (l+1) r a x)
    (stop : ∀ z, FreePair n (l+1) r a x (z/2) → ¬ G.blue (mate (a l)) z) :
    Search G l (r+1) a (snocAt x r (mate (a l))) := by
  have lab := (has_mate (a l)).1
  have bd := S.path.bd l (by omega)
  refine ⟨⟨fun i hi => S.path.bd i (by omega),
    fun i j hi hj => S.path.inj i j (by omega) (by omega),
    fun i hi => S.path.link i (by omega)⟩,?_,?_,?_,?_⟩
  · intro i hi
    unfold snocAt
    split
    · exact S.saved i (by omega)
    · omega
  · intro i j hi hj eq
    unfold snocAt at eq
    split at eq <;> split at eq
    · exact S.inj i j (by omega) (by omega) eq
    · have := S.sep l i (by omega) (by omega); omega
    · have := S.sep l j (by omega) (by omega); omega
    · omega
  · intro i j hi hj
    unfold snocAt
    split
    · exact S.sep i j (by omega) (by omega)
    · intro eq
      have := S.path.inj i l (by omega) (by omega) (by omega)
      omega
  · intro j hj z hz
    have ne := hz.2.2 r (by omega)
    rw [snocAt,if_neg (by omega : ¬ r < r)] at ne
    have old : FreePair n (l+1) r a x (z/2) := by
      refine ⟨hz.1,?_,?_⟩
      · intro i hi
        by_cases e : i < l
        · exact hz.2.1 i e
        · rw [show i = l by omega]; omega
      · intro i hi
        have u := hz.2.2 i (by omega)
        rwa [snocAt,if_pos hi] at u
    unfold snocAt
    split
    · exact S.dead j (by omega) z old
    · have lim := hz.1
      exact G.otherwise (by omega) (by omega) (by omega) (stop z old)

/-- The quantity l + 2r increases by one at either kind of move.
    We test for the red obstruction immediately after the h-th pop. -/
theorem dfs_chain (hk : 2 ≤ k) (hd : d ≤ k) (nr : ¬ Has n (2*k+d) G.red)
    (sz : L+2*k ≤ n/2+2) : ∃ a, Chain G L a := by
  suffices go : ∀ fuel l r a x, Search G l r a x → l ≤ L → r < k →
      L+2*k ≤ fuel+l+2*r → ∃ b, Chain G L b by
    refine go (L+2*k) 0 0 (fun _ => 0) (fun _ => 0) ?_ (by omega) (by omega) (by omega)
    exact ⟨⟨by intro i hi; omega,by intro i j hi; omega,by intro i hi; omega⟩,
      by intro i hi; omega,by intro i j hi; omega,by intro i j hi; omega,by intro i hi; omega⟩
  intro fuel
  induction fuel with
  | zero => intro l r a x S short few enough; omega
  | succ fuel ih =>
    intro l r a x S short few enough
    by_cases hit : l = L
    · subst l; exact ⟨a,S.path⟩
    by_cases can : ∃ z, FreePair n l r a x (z/2) ∧ (0 < l → G.blue (mate (a (l-1))) z)
    · obtain ⟨z,f,e⟩ := can
      exact ih (l+1) r _ x (S.push f e) (by omega) few (by omega)
    cases l with
    | zero =>
      obtain ⟨y,hy,_⟩ := free_select (l:=0) (r:=r) (n:=n) a x (k:=1) (by omega) (by omega)
      have good := hy 0 (by omega)
      exact False.elim (can ⟨2*y 0,by rw [show 2*y 0/2 = y 0 by omega]; exact good,
        by intro e; omega⟩)
    | succ l =>
      have stopped : ∀ z, FreePair n (l+1) r a x (z/2) → ¬ G.blue (mate (a l)) z := by
        intro z hz e
        exact can ⟨z,hz,fun _ => e⟩
      have next := S.pop stopped
      by_cases last : k ≤ r+1
      · exact False.elim (nr (next.red hk hd last (by omega)))
      · exact ih l (r+1) _ _ next (by omega) (by omega) (by omega)

end WildCycles

namespace WildCycles
variable {n l k d p u i j : Nat} {G : Game n} {a : Nat → Nat}

def flatPath (a : Nat → Nat) (r : Nat) :=
  if r%2 = 0 then a (r/2) else mate (a (r/2))

theorem flat_even (a : Nat → Nat) (q : Nat) : flatPath a (2*q) = a q := by
  rw [flatPath,if_pos (by omega),show 2*q/2 = q by omega]

theorem flat_odd (a : Nat → Nat) (q : Nat) : flatPath a (2*q+1) = mate (a q) := by
  rw [flatPath,if_neg (by omega),show (2*q+1)/2 = q by omega]

theorem flat_label (a : Nat → Nat) (q : Nat) : flatPath a q / 2 = a (q/2) / 2 := by
  unfold flatPath
  split
  · rfl
  · exact (has_mate _).1.symm

theorem Chain.bound (H : Chain G l a) (hi : i < 2*l) : flatPath a i < n := by
  have := H.bd (i/2) (by omega)
  have := flat_label a i
  omega

theorem Chain.simple (H : Chain G l a) (hi : i < 2*l) (hj : j < 2*l)
    (e : flatPath a i = flatPath a j) : i = j := by
  have li := flat_label a i
  have lj := flat_label a j
  have lab := H.inj (i/2) (j/2) (by omega) (by omega) (by omega)
  have ne := (has_mate (a (j/2))).2
  unfold flatPath at e
  rw [lab] at e
  split at e <;> split at e <;> omega

theorem Chain.linkFlat (H : Chain G l a) (hi : i+1 < 2*l) :
    G.blue (flatPath a i) (flatPath a (i+1)) := by
  by_cases even : i%2 = 0
  · have one := H.bound (i:=i) (by omega)
    have two := H.bound (i:=i+1) hi
    apply (G.pair one two _).2
    unfold flatPath
    rw [if_pos even,if_neg (by omega),show (i+1)/2 = i/2 by omega]
    exact has_mate _
  · unfold flatPath
    rw [if_neg even,if_pos (by omega),show (i+1)/2 = i/2+1 by omega]
    exact H.link _ (by omega)

/-- Close a segment by a chord, retaining all p pairs in its middle. -/
theorem Chain.segment (H : Chain G l a) (hp : 1 ≤ p)
    (hi : i ≤ 2*u) (lo : 2*(u+p) ≤ j) (hj : j < 2*l)
    (edge : G.blue (flatPath a i) (flatPath a j)) :
    ∃ c : Tour n (j+1-i) G.blue, PairPool p c := by
  let f := fun b => flatPath a (i+b)
  have link : ∀ b, b < j+1-i → G.blue (f b) (f (step (j+1-i) b)) := by
    intro b hb
    unfold f step
    split
    · rw [← Nat.add_assoc]
      exact H.linkFlat (by omega)
    · rw [Nat.add_zero,show i+b = j by omega]
      exact G.bsymm _ _ edge
  let c : Tour n (j+1-i) G.blue :=
    ⟨f,by omega,fun b hb => H.bound (by omega),by
      intro b r hb hr eq
      have := H.simple (i:=i+b) (j:=i+r) (by omega) (by omega) eq
      omega,link⟩
  have inside : ∀ b, i ≤ b → b ≤ j → InTour c (flatPath a b) := by
    intro b hb he
    refine ⟨b-i,by omega,?_⟩
    change flatPath a (i+(b-i)) = _
    rw [show i+(b-i) = b by omega]
  refine ⟨c,fun b => a (u+b)/2,?_,?_⟩
  · intro b hb
    have le := inside (2*(u+b)) (by omega) (by omega)
    have ri := inside (2*(u+b)+1) (by omega) (by omega)
    rw [flat_even] at le
    rw [flat_odd] at ri
    dsimp only
    have hw := has_mate (a (u+b))
    unfold Wild at hw
    by_cases o : a (u+b) = 2*(a (u+b)/2)
    · rw [show 2*(a (u+b)/2)+1 = mate (a (u+b)) by omega,← o]
      exact ⟨le,ri⟩
    · rw [show 2*(a (u+b)/2)+1 = a (u+b) by omega,
        show 2*(a (u+b)/2) = mate (a (u+b)) by omega]
      exact ⟨ri,le⟩
  · intro b r hb hr eq
    have := H.inj (u+b) (u+r) (by omega) (by omega) eq
    omega

/-- All first k vertices lie no later than the entry of pair floor(k/2).
    Test every edge from them to both vertices of each of the last k pairs. -/
theorem Chain.chord (H : Chain G (u+p+k) a) (hk : 2 ≤ k) (hd : d ≤ k)
    (nr : ¬ Has n (2*k+d) G.red) (early : k ≤ 2*u+1) (hp : 1 ≤ p) :
    ∃ i j, i < k ∧ 2*(u+p) ≤ j ∧ j < 2*(u+p+k) ∧ G.blue (flatPath a i) (flatPath a j) := by
  apply Classical.byContradiction
  intro none
  let y := fun j => a (u+p+j)/2
  have sep : ∀ i j, i < k → j < k → flatPath a i/2 ≠ y j := by
    intro i j hi hj e
    rw [flat_label] at e
    have := H.inj (i/2) (u+p+j) (by omega) (by omega) e
    omega
  have red : ∀ i j z, i < k → j < k → z/2 = y j → G.red (flatPath a i) z := by
    intro i j z hi hj eq
    have ne := sep i j hi hj
    have bd : y j < n/2 := H.bd (u+p+j) (by omega)
    apply G.otherwise (H.bound (by omega)) (by omega) (by omega)
    intro blue
    unfold y at eq
    have w := has_mate (a (u+p+j))
    unfold Wild at w
    by_cases e : z = a (u+p+j)
    · apply none
      exact ⟨i,2*(u+p+j),hi,by omega,by omega,by rw [flat_even,← e]; exact blue⟩
    · have e' : z = mate (a (u+p+j)) := by omega
      apply none
      exact ⟨i,2*(u+p+j)+1,hi,by omega,by omega,by rw [flat_odd,← e']; exact blue⟩
  apply nr
  refine block_cycle hd hk (flatPath a) y (fun i hi => H.bound (by omega))
    (fun i j hi hj => H.simple (by omega) (by omega)) ?_ ?_ ?_ ?_
  · intro j hj
    have : y j < n/2 := H.bd (u+p+j) (by omega)
    omega
  · intro i j hi hj eq
    have := H.inj (u+p+i) (u+p+j) (by omega) (by omega) eq
    omega
  · intro i j hi hj
    have := sep i j hi hj
    omega
  · intro i hi
    exact ⟨red i i _ hi hi (by omega),
      G.rsymm _ _ (red _ i _ (step_lt hi) hi (by omega)),
      G.rsymm _ _ (red _ i _ (step_lt hi) hi (by omega))⟩

theorem linear_seed (hk : 2 ≤ k) (hd : d ≤ k) (nr : ¬ Has n (2*k+d) G.red)
    (hp : 1 ≤ p) (sz : k/2+p+k+2*k ≤ n/2+2) :
    ∃ m, m ≤ 2*(k/2+p+k) ∧ ∃ c : Tour n m G.blue, PairPool p c := by
  obtain ⟨a,H⟩ := dfs_chain hk hd nr sz
  obtain ⟨i,j,hi,lo,hj,e⟩ := H.chord hk hd nr (by omega) hp
  exact ⟨j+1-i,by omega,H.segment hp (by omega : i ≤ 2*(k/2)) lo hj e⟩

end WildCycles

namespace WildCycles
variable {n m k s t p : Nat} {G : Game n}

def quota (s : Nat) := (s-2)+thirds s

theorem extend_once (hs : 4 ≤ s) (no : ¬ Has n s G.red)
    (c : Tour n m G.blue) (pool : PairPool (quota s) c) (room : m+thirds s ≤ n) :
    ∃ d : Tour n (m+1) G.blue, PairPool (quota s) d := by
  have cannot : ¬ Stuck G c := by
    intro stuck
    have hk : 2 ≤ thirds s := by unfold thirds; omega
    have hd : s-2*thirds s ≤ thirds s := by unfold thirds; omega
    have red := oriented_pool c pool hk hd room (s-2) (Nat.le_refl _)
      (fun _ hx => mask_bound (by omega) no c stuck hx)
    rw [show 2*thirds s+(s-2*thirds s) = s by unfold thirds; omega] at red
    exact no red
  unfold Stuck at cannot
  obtain ⟨d,h⟩ := Classical.byContradiction cannot
  exact ⟨d,pool.grow h⟩

theorem extend_to (hs : 4 ≤ s) (no : ¬ Has n s G.red)
    (seed : ∃ c : Tour n m G.blue, PairPool (quota s) c) (mt : m ≤ t)
    (room : t-1+thirds s ≤ n) : ∃ c : Tour n t G.blue, PairPool (quota s) c := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h : m = t
    · subst t; exact seed
    obtain ⟨c,pool⟩ := ih (t-1) (by omega) (by omega) (by omega)
    have grown := extend_once hs no c pool room
    rwa [show t-1+1 = t by omega] at grown

/-- A sufficient length for the second cycle. -/
def linearCut (s : Nat) := 2*s + 7*thirds s + 2*(thirds s/2) - 7

theorem linear_row (hs : 4 ≤ s) (ht : linearCut s ≤ t) :
    Exact s t (t+thirds s-1) := by
  have hk : 2 ≤ thirds s := by unfold thirds; omega
  have hd : s-2*thirds s ≤ thirds s := by unfold thirds; omega
  have eq : 2*thirds s + (s-2*thirds s) = s := by unfold thirds; omega
  unfold linearCut at ht
  have st : s < t := by omega
  have tar : target s t = t+thirds s-1 := by unfold target; split <;> omega
  rw [← tar]
  apply exact_of_upper (by omega) (by omega)
  intro G
  by_cases yes : Has (target s t) s G.red
  · exact Or.inl yes
  have nr : ¬ Has (target s t) (2*thirds s+(s-2*thirds s)) G.red := by rwa [eq]
  have hp : 1 ≤ quota s := by unfold quota; omega
  obtain ⟨m,hm,seed⟩ := linear_seed hk hd nr hp (by unfold quota; omega)
  obtain ⟨c,_⟩ := extend_to (t:=t) hs yes seed (by unfold quota at hm; omega) (by omega)
  exact Or.inr ⟨c⟩

theorem simple_linear (hs : 4 ≤ s) (ht : 3*t ≥ 14*s-5) :
    Exact s t (t+thirds s-1) := by
  apply linear_row hs
  unfold linearCut thirds
  omega

end WildCycles

namespace WildCycles
variable {n m k s t p : Nat} {G : Game n} {E : Adj}

theorem Tour.many_pairs (c : Tour n m E) (size : n ≤ m+k) (hp : 1 ≤ p)
    (room : k+p ≤ n/2) : PairPool p c := by
  have bad := (c.outside_cover size).map (fun x => x/2)
  have alt := pick_or_cover (p-1) (fun y => InTour c (2*y) ∧ InTour c (2*y+1))
  rw [show p-1+1 = p by omega] at alt
  rcases alt with a|b
  · exact a
  obtain ⟨i,hi,miss⟩ := (bad.add b).miss (n:=n/2) (by omega)
  have inside : ∀ x, x < n → x/2 = i → InTour c x := by
    intro x hx half
    apply Classical.byContradiction
    intro notIn
    have out : c.Out x := ⟨hx,fun j hj e => notIn ⟨j,hj,e.symm⟩⟩
    exact miss (Or.inl ⟨x,out,half⟩)
  exact False.elim (miss (Or.inr ⟨inside (2*i) (by omega) (by omega),
    inside (2*i+1) (by omega) (by omega)⟩))

end WildCycles

namespace WildCycles
variable {n m k s t p : Nat} {G : Game n} {E : Adj}

/-- Once a (t-1)-cycle is available, this linear cut-off suffices. -/
theorem oriented_step (hs : 5 ≤ s) (ht : s ≤ t)
    (wide : 2*s+3*thirds s ≤ t+3) : Extension s t := by
  intro J h no
  have le : evenPart (target s t) ≤ target s t := Nat.sub_le _ _
  obtain ⟨c⟩ := h.enlarge le
  have eq : target s t = t+thirds s-1 := by
    unfold target
    split <;> omega
  have size : target s t = t-1+thirds s := by omega
  have pool : PairPool (quota s) c := by
    apply c.many_pairs (k:=thirds s) (by omega)
    · unfold quota; omega
    · unfold quota; omega
  apply Classical.byContradiction
  intro nr
  obtain ⟨d,_⟩ := extend_once (by omega) nr c pool (by omega)
  have yes : Has (target s t) (t-1+1) J.blue := ⟨d⟩
  rw [show t-1+1 = t by omega] at yes
  exact no yes

end WildCycles

