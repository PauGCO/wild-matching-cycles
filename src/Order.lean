import Selection
import Turn
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace WildCycles.Split
variable {k n l i j p q r B : Nat} {P Q : Nat → Prop} {f g x a : Nat → Nat} {G : Game n}

theorem least_key (key : Nat → Nat) (one : ∃u,P u) :
    ∃v, P v ∧ ∀w,P w → key v ≤ key w := by
  obtain ⟨u,h⟩ := one
  suffices go : ∀b, (∃v,P v ∧ key v≤b) → ∃v, P v ∧ ∀w,P w → key v ≤ key w from
    go (key u) ⟨u,h,by omega⟩
  intro b
  induction b with
  | zero =>
    rintro ⟨v,hv,small⟩
    exact ⟨v,hv,by intro w hw;omega⟩
  | succ b ih =>
    rintro ⟨v,hv,small⟩
    by_cases next : ∃w,P w ∧ key w≤b
    · exact ih next
    exact ⟨v,hv,fun w hw => Nat.le_of_not_gt (fun e => next ⟨w,hw,by omega⟩)⟩

theorem ordered_row (key : Nat → Nat) (stock : Picks k P) :
    ∃f,Row P k f ∧ ∀i j,i<j → j<k → key (f i)≤key (f j) := by
  induction k generalizing P with
  | zero => exact ⟨id,⟨by intro i hi;omega,by intro i j hi;omega⟩,by intro i j hi hj;omega⟩
  | succ k ih =>
    obtain ⟨v,hv,small⟩ := least_key key (first_at stock (by omega))
    obtain ⟨f,rf,mono⟩ := ih (drop_set (p:=k) stock (one_cover v) (by omega))
    have rx : Row P k f := rf.mapPred (fun _ h => h.1)
    have free : ¬ Used f k v := by
      rintro ⟨i,hi,e⟩
      exact (rf.mem i hi).2 e
    refine ⟨insertV f 0 v,rx.insertV (by omega) hv free,?_⟩
    intro i j lt hj
    unfold insertV
    rw [if_neg (by omega),if_neg (by omega : ¬ j<0),if_neg (by omega : ¬ j=0)]
    split
    · exact small _ (rx.mem _ (by omega))
    exact mono _ _ (by omega) (by omega)

/-- Start with a partial injection on the exceptional positions.
All other positions have at least k choices. -/
theorem finish_gaps (R : Nat → Nat → Prop) (E : Nat → Prop) (u : Nat → Nat)
    (ok : ∀i,i<k → E i → R i (u i))
    (inj : ∀i j,i<k → j<k → E i → E j → u i=u j → i=j)
    (supply : ∀i,i<k → ¬E i → Picks k (R i)) :
    ∃g, Row (fun _ => True) k g ∧ ∀i,i<k → R i (g i) := by
  have aux : ∀h,h≤k → ∃g : Nat → Nat,
      (∀i,i<k → (E i ∨ i<h) → R i (g i)) ∧
      (∀i j,i<k → j<k → (E i ∨ i<h) → (E j ∨ j<h) → g i=g j → i=j) := by
    intro h
    induction h with
    | zero =>
      intro _
      exact ⟨u,fun i hi e => ok i hi (e.resolve_right (by omega)),
        fun i j hi hj e t => inj i j hi hj (e.resolve_right (by omega)) (t.resolve_right (by omega))⟩
    | succ h ih =>
      intro lim
      obtain ⟨g,hg,gi⟩ := ih (by omega)
      by_cases yes : E h
      · have kept : ∀i,E i ∨ i<h+1 → E i ∨ i<h := by
          intro i a
          by_cases e : i=h
          · exact .inl (e.symm ▸ yes)
          exact a.imp_right (fun _ => by omega)
        exact ⟨g,fun i hi e => hg i hi (kept i e),
          fun i j hi hj e t => gi i j hi hj (kept i e) (kept j t)⟩
      let F := fun j => if j<h then g j else g (j+1)
      obtain ⟨v,hv,miss⟩ := has_extra (supply h lim yes) (used_cov F (k-1)) (by omega)
      have free : ∀i,i<k → i≠h → v≠g i := by
        intro i hi ne e
        by_cases lt : i<h
        · exact miss ⟨i,by omega,by unfold F;rw [if_pos lt,e]⟩
        exact miss ⟨i-1,by omega,by unfold F;rw [if_neg (by omega),show i-1+1=i by omega,e]⟩
      have kept : ∀i,i≠h → (E i ∨ i<h+1) → E i ∨ i<h := by
        intro i ne a;exact a.imp_right (fun _ => by omega)
      refine ⟨fun i => if i=h then v else g i,?_,?_⟩
      · intro i hi e;dsimp only;split
        · subst i;exact hv
        exact hg i hi (kept i (by assumption) e)
      intro i j hi hj a b e
      dsimp only at e
      split at e <;> split at e
      · omega
      · exact False.elim (free j hj (by assumption) e)
      · exact False.elim (free i hi (by assumption) e.symm)
      exact gi i j hi hj (kept i (by assumption) a) (kept j (by assumption) b) e
  obtain ⟨g,ok',gi⟩ := aux k (Nat.le_refl _)
  exact ⟨g,⟨by intros;trivial,fun i j hi hj => gi i j hi hj (.inr hi) (.inr hj)⟩,
    fun i hi => ok' i hi (.inr hi)⟩
end WildCycles.Split
