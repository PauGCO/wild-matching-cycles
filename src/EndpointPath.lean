import Displace
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace WildCycles.Degree
open Split Critical
variable {n m k i j x y z u v s t a b d r p q : Nat} {J : Game n} {P Q W : Nat → Prop} {f : Nat → Nat}

variable {U : Tour n m J.blue}

structure Span (U : Tour n m J.blue) (x a b : Nat) (f : Nat → Nat) : Prop where
  src : f 0=a
  dst : f m=b
  mem : ∀j,j≤m → InTour U (f j) ∨ f j=x
  bd : ∀j,j≤m → f j<n
  inj : ∀i j,i≤m → j≤m → f i=f j → i=j
  edge : ∀j,j<m → J.blue (f j) (f (j+1))

theorem close_span (p : Span (J:=J) U x a b f) (hi : i<m)
    (first : J.blue a (f (i+1))) (last : J.blue (f i) b) : Has n (m+1) J.blue := by
  let g := fun j => if j≤i then j else m+i+1-j
  have inv : ∀j,j≤m → g (g j)=j := by
    intro j hj;unfold g;split <;> (try split) <;> omega
  have bd : ∀j,j≤m → g j≤m := by intro j hj;unfold g;split <;> omega
  have len := U.long
  refine ⟨⟨fun j => f (g j),by omega,fun j hj => p.bd _ (bd _ (by omega)),?_,?_⟩⟩
  · intro j k hj hk e
    have h := congrArg g (p.inj _ _ (bd j (by omega)) (bd k (by omega)) e)
    rwa [inv j (by omega),inv k (by omega)] at h
  intro j hj
  change J.blue (f (g j)) (f (g (step (m+1) j)))
  by_cases endp : j=m
  · rw [endp,show step (m+1) m=0 from if_neg (by omega),
        show g m=i+1 by unfold g;split <;> omega,show g 0=0 from if_pos (by omega),p.src]
    exact J.bsymm _ _ first
  rw [show step (m+1) j=j+1 from if_pos (by omega)]
  by_cases small : j<i
  · rw [show g j=j from if_pos (by omega),show g (j+1)=j+1 from if_pos (by omega)]
    exact p.edge _ (by omega)
  by_cases same : j=i
  · rw [same,show g i=i from if_pos (by omega),show g (i+1)=m by unfold g;split <;> omega,p.dst]
    exact last
  rw [show g j=g (j+1)+1 by unfold g;split <;> (try split) <;> omega]
  exact J.bsymm _ _ (p.edge _ (by unfold g;split <;> omega))

/-- The non-blue degree counted in U. It counts only red-only edges. -/
def Pure (J : Game n) (U : Tour n m J.blue) (x v : Nat) :=
  InTour U v ∧ x≠v ∧ J.red x v ∧ ¬J.blue x v

theorem span_count (p : Span (J:=J) U x a b f) (no : ¬ Has n (m+1) J.blue)
    (ca : Covered r (Pure J U a)) (cb : Covered s (Pure J U b)) :
    m≤r+s+2 := by
  classical
  let pos := fun v => if h : ∃i,i≤m ∧ f i=v then Classical.choose h else 0
  have val : ∀i,i≤m → pos (f i)=i := by
    intro i hi
    have h : ∃j,j≤m ∧ f j=f i := ⟨i,hi,rfl⟩
    unfold pos;rw [dif_pos h]
    exact p.inj _ _ (Classical.choose_spec h).1 hi (Classical.choose_spec h).2
  have A := (ca.add (one_cover x)).map (fun v => pos v-1)
  have B := (cb.add (one_cover x)).map pos
  have cover : Covered (r+1+(s+1)) (fun k => k<m) := by
    apply restrict_cov (A.add B)
    intro k hk
    by_cases start : J.blue a (f (k+1))
    · have nb : ¬J.blue b (f k) := fun h => no (close_span p hk start (J.bsymm _ _ h))
      refine .inr ⟨f k,?_,val k (by omega)⟩
      rcases p.mem k (by omega) with hv|hx
      · have ne : b≠f k := by
          intro e
          have := p.inj m k (by omega) (by omega) (p.dst.trans e)
          omega
        have bb : b<n := p.dst ▸ p.bd m (Nat.le_refl _)
        exact .inl ⟨hv,ne,J.otherwise bb hv.bd ne nb,nb⟩
      exact .inr hx
    refine .inl ⟨f (k+1),?_,by rw [val (k+1) (by omega)];omega⟩
    rcases p.mem (k+1) (by omega) with hv|hx
    · have ne : a≠f (k+1) := by
        intro e
        have := p.inj 0 (k+1) (by omega) (by omega) (p.src.trans e)
        omega
      have aa : a<n := p.src ▸ p.bd 0 (Nat.zero_le _)
      exact .inl ⟨hv,ne,J.otherwise aa hv.bd ne start,start⟩
    exact .inr hx
  apply Nat.le_of_not_gt;intro le
  obtain ⟨_,yes,absent⟩ := cover.miss (n:=m) (by omega)
  exact absent yes

#print axioms Degree.close_span
#print axioms Degree.span_count
end WildCycles.Degree
