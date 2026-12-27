import JamXI
set_option autoImplicit false
set_option maxHeartbeats 6200000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}

variable {F : Nat → Prop} {e : Nat → Nat}

variable {B : Nat}

theorem base_fit (ac : Picks D A) (stock : Picks p P) (sep : Sep A P)
    (ha : A a) (hb : A b) (ne : a≠b) (len : 2≤D) (lt : p<D) :
    Fit G A P V F (D+p) 0 a b := by
  obtain ⟨f,rf,first,last⟩ := ends_row ac len ha hb ne
  obtain ⟨g,mem,inj⟩ := stock
  have rg : Row P p g := ⟨mem,inj⟩
  have anchor : ∀i,i<D+p → (2*p≤i ∨ i%2=0) → A (alt p f g i) := by
    intro i hi x
    unfold alt;split
    · rw [if_pos (by omega)];exact rf.mem _ (by omega)
    exact rf.mem _ (by omega)
  refine ⟨alt p f g,id,id,⟨⟨⟨?_,?_⟩,⟨by intro i h;omega,by intro i j h;omega⟩,
    ⟨by intro i h;omega,by intro i j h;omega⟩,by intro i h;omega⟩,?_,by intro i h;omega⟩,
      .inl ⟨by unfold alt; split <;> simp [first],?_⟩⟩
  · intro i hi;unfold alt;split
    · split
      · exact .inl (rf.mem _ (by omega))
      exact .inr (rg.mem _ (by omega))
    exact .inl (rf.mem _ (by omega))
  · intro i j hi hj eq
    unfold alt at eq
    split at eq <;> (try split at eq) <;> (try split at eq) <;> (try split at eq)
    all_goals first
      | (have e := rf.inj _ _ (by omega) (by omega) eq; omega)
      | (have e := rg.inj _ _ (by omega) (by omega) eq; omega)
      | exact False.elim (sep.ne (rf.mem _ (by omega)) (rg.mem _ (by omega)) eq)
      | exact False.elim (sep.ne (rf.mem _ (by omega)) (rg.mem _ (by omega)) eq.symm)
  · intro i hi _
    by_cases par : i%2=0
    · exact .inl (anchor i (by omega) (.inr par))
    exact .inr (anchor _ hi (by omega))
  unfold alt;rw [if_neg (by omega),show D+p-1-p=D-1 by omega,last]

theorem grow (C : Board G A P V F L p B h a b) (ha : A a) (hb : A b)
    (base : Fit G A P V F L 0 a b) (num : ∀i,i<j → i≤p ∧ i+2≤h ∧ B<(p-i)*(h-i)+i) :
    Fit G A P V F L j a b := by
  induction j with
  | zero => exact base
  | succ j ih =>
    obtain ⟨f,e,g,H,ends⟩ := ih (fun i hi => num i (by omega))
    obtain ⟨le,slack,big⟩ := num j (by omega)
    exact Classical.byContradiction (fun bad =>
      Nat.not_lt_of_ge (jam C H ends ha hb bad le slack) big)

theorem frame_arc (fit : Fit G A P V F L j a b)
    (size : 0<L) (ba : ∀u,A u → u<n) (bv : ∀u,V u → u<n) (bp : ∀u,P u → u<n)
    (av : Sep A V) (pv : Sep P V)
    (cl : ∀x y,A x → A y → x≠y → G.red x y)
    (rich : ∀x,P x → ∀y,A y → G.red x y) :
    ∃g,Row V j g ∧ Arc G (fun u => (A u ∨ P u) ∨ Used g j u) (L+j) b a := by
  obtain ⟨f,e,g,H,endp⟩ := fit
  have orient : ∃f e, Frame G A P V F L j f e g ∧ f 0=b ∧ f (L-1)=a := by
    rcases endp with m|m
    · exact ⟨_,_,rev H,by simpa only [Nat.sub_zero] using m.2,by simpa only [Nat.sub_self] using m.1⟩
    exact ⟨_,_,H,m⟩
  obtain ⟨r,s,W,rb,ra⟩ := orient
  refine ⟨g,W.S.ways,?_⟩
  have bound : ∀u,A u ∨ P u → u<n := fun _ h => h.elim (ba _) (bp _)
  have link : ∀i,i+1<L → ¬ Used s j i → G.red (r i) (r (i+1)) := by
    intro i hi op
    have ne : r i≠r (i+1) := by
      intro eq;have := W.S.row.inj i _ (by omega) hi eq;omega
    rcases W.bare i hi op with left|right
    · rcases W.S.row.mem _ hi with q|q
      · exact cl _ _ left q ne
      exact G.rsymm _ _ (rich _ q _ left)
    rcases W.S.row.mem i (by omega) with q|q
    · exact cl _ _ q right ne
    exact rich _ q _ right
  have sol := chain W.S bound bv (by rintro _ (h|h);exact av _ h;exact pv _ h) link size
  rwa [rb,ra] at sol

theorem cost_bound (hq : 1≤q) (top : q≤k)
    (g3 : 3≤r ∨ (r=2 ∧ k+3≤w+r)) (gk : r<k) (surplus : k+1≤w+r)
    (hm : a≤w) (old : i<k-r+1-q-a) :
    i≤k-q ∧ i+2≤w-a ∧ w+q+2<(k-q-i)*(w-a-i)+i := by
  rcases g3 with three|two
  · have f := Nat.mul_le_mul_right (w-a-i) (show 2+a+1≤k-q-i by omega)
    rw [Nat.add_mul,Nat.add_mul] at f
    have := Nat.mul_le_mul_left a (show 1≤w-a-i by omega)
    omega
  have f := Nat.mul_le_mul_right (w-a-i) (show 2+a≤k-q-i by omega)
  rw [Nat.add_mul] at f
  have := Nat.mul_le_mul_left a (show 1≤w-a-i by omega)
  omega

#print axioms Track.frame_arc
#print axioms Track.cost_bound
end WildCycles.Track
