import Critical
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace WildCycles.Critical
open Split
variable {n m k s t x a b i j D : Nat} {J : Game n}

def transpose (a b i : Nat) := if i=a then b else if i=b then a else i

theorem trans_back (a b i : Nat) : transpose a b (transpose a b i)=i := by
  by_cases h : i=a
  · subst i;by_cases g : a=b <;> simp [transpose,g,Ne.symm]
  by_cases g : i=b
  · subst i;simp [transpose,h]
  simp [transpose,h,g]

theorem trans_inj (a b : Nat) (e : transpose a b i=transpose a b j) : i=j := by
  have h := congrArg (transpose a b) e
  rwa [trans_back,trans_back] at h

/-- Swap pair labels, then choose the parity so the final label maps to x. -/
def perm (n x i : Nat) :=
  2*transpose ((n-1)/2) (x/2) (i/2)+(if x%2=1 then i%2 else 1-i%2)

theorem half_perm (n x i : Nat) : perm n x i / 2=transpose ((n-1)/2) (x/2) (i/2) := by
  unfold perm;split <;> omega

theorem perm_inj (e : perm n x i=perm n x j) : i=j := by
  have g : perm n x i / 2=perm n x j / 2 := by rw [e]
  rw [half_perm,half_perm] at g
  have eq := trans_inj _ _ g
  unfold perm at e
  rw [eq] at e
  split at e <;> omega

theorem omitting (hx : x<n) (ok : n%2=0 ∨ x=n-1) :
    ∃f : Nat → Nat, Placement n (n-1) f ∧ ∀j,j<n-1 → x≠f j := by
  rcases ok with even|e
  · have last : perm n x (n-1)=x := by
      unfold perm
      rw [show transpose ((n-1)/2) (x/2) ((n-1)/2)=x/2 by simp [transpose]]
      split <;> omega
    refine ⟨perm n x,⟨?_,fun _ _ _ _ => perm_inj,?_⟩,?_⟩
    · intro i hi
      have := half_perm n x i
      unfold transpose at this
      split at this <;> (try split at this) <;> omega
    · intro i j _ _
      unfold Wild
      rw [half_perm,half_perm]
      exact ⟨fun h => ⟨trans_inj _ _ h.1,fun e => h.2 (by rw [e])⟩,
        fun h => ⟨by rw [h.1],fun e => h.2 (perm_inj e)⟩⟩
    intro i hi g
    have := perm_inj (last.trans g)
    omega
  exact ⟨id,initial (by omega),fun i hi => by change x≠i;omega⟩

theorem red_omitting (below : Below n s t J.red) (hs : 4≤s) (drop : cost (s-1) t < n)
    (hx : x<n) (ok : n%2=0 ∨ x=n-1) : ∃R : Tour n (s-1) J.red, R.Out x := by
  obtain ⟨f,p,avoid⟩ := omitting hx ok
  obtain ⟨c⟩ := below (s-1) (by omega) (by omega) (n-1) (by omega) (by omega) f p
  exact ⟨⟨fun i => f (c.v i),c.long,fun i hi => p.bound _ (c.bound _ hi),fun i j hi hj e =>
    c.simple _ _ hi hj (p.inj _ _ (c.bound _ hi) (c.bound _ hj) e),c.link⟩,
    hx,fun i hi => avoid _ (c.bound _ hi)⟩

theorem blue_budget (U : Tour n m J.blue) (hx : U.Out x)
    (sz : n=m+k) (bound : Covered D (Mask J U x)) :
    Covered (D+(k-1)) (fun v => v<n ∧ x≠v ∧ J.blue x v) := by
  apply restrict_cov ((spokes_cov U bound).add ((U.outside_cover (k:=k) (by omega)).erase hx))
  rintro v ⟨hv,ne,blue⟩
  by_cases h : InTour U v
  · exact .inl ⟨h,blue⟩
  exact .inr ⟨⟨hv,fun i hi e => h ⟨i,hi,e.symm⟩⟩,ne.symm⟩

theorem opposite (R : Tour n (s-1) J.red) (hr : R.Out x) (no : ¬ Has n s J.red)
    (bound : Covered D (fun v => v<n ∧ x≠v ∧ J.blue x v ∧ ¬J.red x v)) : s/2 ≤ D := by
  have l := R.long
  have stop : Stuck J.swap R := by
    rintro ⟨c,_⟩
    have h : Has n (s-1+1) J.red := ⟨c⟩
    exact no (by rwa [show s-1+1=s by omega] at h)
  have misses : Covered ((s-1)/2) (Mask J.swap R x) := by
    rcases pick_or_cover ((s-1)/2) (Mask J.swap R x) with yes|yes
    · have impossible := half_ring (G:=J.swap) R hr stop yes
      omega
    exact yes
  have cv := (spokes_cov (G:=J.swap) R misses).add bound
  apply Nat.le_of_not_gt;intro bad
  obtain ⟨i,hi,miss⟩ := cv.escape (p:=s-1) (by omega) R.v R.simple
  have ne := hr.2 i hi
  by_cases red : J.red x (R.v i)
  · exact miss (.inl ⟨⟨i,hi,rfl⟩,red⟩)
  exact miss (.inr ⟨R.bound i hi,ne,(J.cover _ _ hr.1 (R.bound _ hi) ne).resolve_left red,red⟩)

theorem forced_degree (U : Tour n m J.blue) (R : Tour n (s-1) J.red) (hx : U.Out x)
    (hr : R.Out x) (no : ¬Has n s J.red) (sz : n=m+k) (bound : Covered D (Mask J U x)) :
    s/2+1+(if mate x<n then 1 else 0) ≤ D+k := by
  have hk : 1≤k := by
    have cv := U.outside_cover (k:=k) (by omega)
    obtain ⟨_,h⟩ := cv
    obtain ⟨_,lt,_⟩ := h _ hx
    omega
  have budget := blue_budget U hx sz bound
  split
  · rename_i h
    have wild := J.pair hx.1 h (has_mate x)
    have tight := budget.erase (x:=mate x) ⟨h,(has_mate x).2,wild.2⟩
    have cap := opposite R hr no (D:=D+(k-1)-1) (restrict_cov tight (by
      rintro v ⟨hv,ne,b,r⟩
      exact ⟨⟨hv,ne,b⟩,fun e => r (e.symm ▸ wild.1)⟩))
    have l := R.long
    omega
  have cap := opposite R hr no (D:=D+(k-1)) (restrict_cov budget
    (fun _ z => ⟨z.1,z.2.1,z.2.2.1⟩))
  omega
end WildCycles.Critical
