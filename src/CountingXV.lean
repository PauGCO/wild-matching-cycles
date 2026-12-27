import OffersXV
import Links
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace WildCycles.Finish
open Split Critical Degree
variable {I U V Y H P J : Nat → Prop} {R : Nat → Nat → Prop}
    {k z f v c a s L C M F h t : Nat}

/-- A uniform quota on selected paths, with extra contacts on a distinguished
subcollection. Lower bounds suffice for the total, while z is exact. -/
theorem two_rates (all : Picks k I) (special : Picks z U) (cap : Covered z U)
    (sub : ∀i,U i → I i) (each : ∀i,I i → Picks f (R i))
    (bonus : ∀i,U i → Picks (f+s) (R i)) (inside : ∀i,I i → ∀x,R i x → V x)
    (sep : ∀i j,I i → I j → i≠j → Sep (R i) (R j)) :
    Picks (k*f+z*s) V := by
  have high := distinct_supply special R bonus (fun i j x y => sep i j (sub i x) (sub j y))
    (Q:=fun y => V y ∧ ∃i,U i ∧ R i y) (fun i x j y => ⟨inside i (sub i x) j y,i,x,y⟩)
  have size : k*f+z*s≤z*(f+s)+(k-z)*f := by
    have H := Nat.mul_le_mul_right f (show k≤z+(k-z) by omega)
    rw [Nat.add_mul] at H
    rw [Nat.mul_add];omega
  by_cases small : k≤z
  · have aux : k*f+z*s≤z*(f+s) := by
      have := Nat.mul_le_mul_right f small
      rw [Nat.mul_add];omega
    exact picks_mono high aux (fun _ x => x.1)
  have low := drop_set (p:=k-z) all cap (by omega)
  have other := distinct_supply low R (fun i x => each i x.1)
    (fun i j x y => sep i j x.1 y.1) (Q:=fun y => V y ∧ ¬∃i,U i ∧ R i y) (by
      intro i x j y
      refine ⟨inside i x.1 j y,?_⟩
      rintro ⟨l,u,b⟩
      exact sep i l x.1 (sub l u) (fun e => x.2 (e.symm ▸ u)) j y b)
  exact picks_mono (picks_join (W:=V) high other (fun _ u w => w.2 u.2)
      (fun _ w => w.1) (fun _ w => w.1)) size (fun _ w => w)

/-- Derive (4) from disjoint neighbourhoods. U indexes the unattached paths. -/
theorem path_deficit (pos : 1≤L) (pv : 1≤v) (cost : 2*c≤a)
    (all : Picks (L+a-c) I) (un : Picks (L+c) U) (cap : Covered (L+c) U)
    (sub : ∀i,U i → I i) (each : ∀i,I i → Picks v (R i))
    (bonus : ∀i,U i → Picks (v+2*c) (R i)) (inside : ∀i,I i → ∀x,R i x → V x)
    (sep : ∀i j,I i → I j → i≠j → Sep (R i) (R j))
    (pool : Covered (v+C+a) V) :
    (L-1)*v+3*c+(a-c)*(v-1)≤C := by
  have many := two_rates all un cap sub each bonus inside sep
  rw [Nat.mul_comm (L+c) (2*c)] at many
  apply deficit pos pv cost
  apply Nat.le_of_not_gt;intro bad
  obtain ⟨_,yes,absent⟩ := has_extra many pool bad
  exact absent yes

/-- All fresh positions outside V work, and all but at most one within V work. -/
theorem missing_bound (pool : Covered k V) (seen : Picks t (fun j => V j ∧ J j))
    (lim : k≤t+1) (use : ∀i,P i → ¬J i → V i) :
    Covered 1 (fun i => P i ∧ ¬J i) := by
  rcases pick_or_cover 1 (fun i => P i ∧ ¬J i) with many|few
  · have all := picks_join (W:=V) seen many (fun i a b => b.2 a.2)
      (fun _ d => d.1) (fun i e => use i e.1 e.2)
    obtain ⟨_,yes,absent⟩ := has_extra all pool (by omega)
    exact False.elim (absent yes)
  exact few

theorem fixed_unseen (pos : 1≤F) (cap : M≤F) (cost : 2*c≤a)
    (kind : f=1 ∨ (f=2 ∧ 1≤c))
    (all : Picks (F-1+a-c) I) (un : Picks (F-1+c) U) (uq : Covered (F-1+c) U)
    (sub : ∀i,U i → I i) (each : ∀i,I i → Picks f (R i))
    (bonus : ∀i,U i → Picks (f+(2*c-f)) (R i))
    (inside : ∀i,I i → ∀x,R i x → V x ∧ J x)
    (sep : ∀i j,I i → I j → i≠j → Sep (R i) (R j))
    (pool : Covered (M+a) V) (use : ∀i,P i → ¬J i → V i) :
    Covered 1 (fun i => P i ∧ ¬J i) := by
  have many := two_rates all un uq sub each bonus (V:=fun x => V x ∧ J x) inside sep
  apply missing_bound pool many _ use
  rw [Nat.mul_comm (F-1+a-c) f]
  exact no_transfer pos cap cost kind (Nat.le_refl _)

/-- c counts only doubles outside the exceptional path. I contains retained
ends, Y contains at most F-M exceptions to the one-contact lower bound. -/
theorem fixed_seen (width : 2≤h) (small : M≤F) (notless : c≤z)
    (all : Picks (F+a-(3+c)) I) (un : Picks z U) (uq : Covered z U)
    (sub : ∀i,U i → I i) (err : Covered (F-M) Y)
    (each : ∀i,I i → ¬Y i → Picks 1 (R i))
    (bonus : ∀i,U i → Picks (2*c) (R i))
    (inside : ∀i,I i → ∀x,R i x → V x ∧ J x)
    (sep : ∀i j,I i → I j → i≠j → Sep (R i) (R j))
    (hs : Picks h H) (hgood : ∀j,H j → V j ∧ J j)
    (avoid : ∀i,I i → Sep H (R i))
    (pool : Covered (M+a) V) (use : ∀i,P i → ¬J i → V i) :
    Covered 1 (fun i => P i ∧ ¬J i) := by
  let k := F+a-(3+c)
  let m := k-(F-M)
  let W := fun x => (V x ∧ J x) ∧ ¬H x
  have insideW : ∀i,I i → ∀x,R i x → W x := fun i i0 x r => ⟨inside i i0 x r,fun h => avoid i i0 x h r⟩
  have present : Picks (m+z*(2*c-1)) W := by
    have good : Picks m (fun i => I i ∧ (¬Y i ∨ U i)) := by
      by_cases over : k≤F-M
      · exact ⟨id,by intro i hi;unfold m at hi;omega,by intro i j hi;unfold m at hi;omega⟩
      have some := drop_set (p:=m) all err (by unfold m k at *;omega)
      exact picks_mono some (Nat.le_refl _) (fun _ r => ⟨r.1,.inl r.2⟩)
    by_cases zero : c=0
    · have good0 : Picks m (fun i => I i ∧ ¬Y i) := by
        by_cases over : k≤F-M
        · exact ⟨id,by intro i hi;unfold m at hi;omega,by intro i j hi;unfold m at hi;omega⟩
        exact drop_set all err (by unfold m k at *;omega)
      have main := distinct_supply good0 R (fun i w => each i w.1 w.2)
        (fun i j w y => sep i j w.1 y.1) (Q:=W) (fun i w => insideW i w.1)
      simpa [zero] using main
    have eq : 2*c=1+(2*c-1) := by omega
    have main := two_rates (s:=2*c-1) (f:=1) good un uq (fun i h => ⟨sub i h,.inr h⟩)
      (by
        rintro i ⟨w,e|e⟩
        · exact each i w e
        exact picks_mono (bonus i e) (by omega) (fun _ h => h))
      (by intro i e;rw [←eq];exact bonus i e)
      (fun i v => insideW i v.1) (fun i j v w => sep i j v.1 w.1)
    simpa using main
  have more := picks_join (W:=fun i => V i ∧ J i) hs present
    (fun i s t => t.2 s) hgood (fun _ s => s.1)
  apply missing_bound pool more _ use
  apply transfer width small notless
  unfold m k;omega

#print axioms Finish.two_rates
#print axioms Finish.path_deficit
#print axioms Finish.missing_bound
#print axioms Finish.fixed_unseen
#print axioms Finish.fixed_seen
end WildCycles.Finish
