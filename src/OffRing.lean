import StrictIX
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace WildCycles.Degree
open Split Critical
variable {n m k i j x y z u v s t a b d r p q : Nat} {J : Game n} {P Q W : Nat → Prop} {f : Nat → Nat}

/-- An insertion whose new vertex is specified and which still omits x. -/
theorem insert_away (U : Tour n m J.blue) (hx : U.Out x) (hy : U.Out y)
    (diff : y≠x) (hi : i<m) (l : J.blue y (U.v i)) (r : J.blue y (U.v (step m i))) :
    ∃C : Tour n (m+1) J.blue, ¬InTour C x := by
  let C := U.shift (step_lt hi)
  have last : C.v (m-1)=U.v i := by
    change U.v (rotateAt m (step m i) (m-1))=U.v i
    congr 1;unfold rotateAt step;split <;> split <;> omega
  have first : C.v 0=U.v (step m i) := by
    change U.v (rotateAt m (step m i) 0)=U.v (step m i)
    rw [rotateAt,Nat.add_zero,if_pos (step_lt hi)]
  let g := fun j => if j<m then C.v j else y
  have bnd : ∀j,j<m+1 → g j<n := by
    intro j _;unfold g;split
    · exact C.bound _ (by assumption)
    exact hy.1
  have nh : ∀j,j<m → y≠C.v j := fun j hj => hy.2 _ (rot_lt (step_lt hi) hj)
  have inj : ∀j z,j<m+1 → z<m+1 → g j=g z → j=z := by
    intro j z hj hz e
    unfold g at e; split at e <;> split at e
    · exact C.simple _ _ (by omega) (by omega) e
    · exact False.elim (nh j (by omega) e.symm)
    · exact False.elim (nh z (by omega) e)
    omega
  have link : ∀j,j<m+1 → J.blue (g j) (g (step (m+1) j)) := by
    intro j hj
    by_cases h : j+1<m
    · rw [show step (m+1) j=j+1 by exact if_pos (by omega)]
      unfold g;rw [if_pos (by omega),if_pos h,←show step m j=j+1 by exact if_pos h]
      exact C.link _ (by omega)
    by_cases lft : j<m
    · rw [show step (m+1) j=m by unfold step;split <;> omega]
      unfold g;rw [if_pos lft,if_neg (by omega),show j=m-1 by omega,last]
      exact J.bsymm _ _ l
    rw [show step (m+1) j=0 by exact if_neg (by omega)]
    unfold g;rw [if_neg lft,if_pos (by omega),first];exact r
  refine ⟨⟨g,by have := U.long;omega,bnd,inj,link⟩,?_⟩
  rintro ⟨j,_,e⟩
  change g j=x at e
  unfold g at e;split at e
  · rename_i h;exact hx.2 _ (rot_lt (step_lt hi) h) e.symm
  exact diff e

def Base (U : Tour n m J.blue) (x y : Nat) : Prop := U.Out y ∧ y≠x

theorem half_away (U : Tour n m J.blue) (hx : U.Out x) (hy : Base (J:=J) U x y)
    (all : ∀C : Tour n (m+1) J.blue, InTour C x) :
    Covered (m/2) (Spoke J U y) := by
  apply spokes_cov
  rcases pick_or_cover (m/2) (Mask J U y) with many|few
  · obtain ⟨f,hf,inj⟩ := many
    have one : Picks (m/2+1) (Mask J U y) := ⟨f,hf,inj⟩
    let Q := fun i => ∃ j,Mask J U y j ∧ step m j=i
    have two : Picks (m/2+1) Q :=
      ⟨fun i => step m (f i),fun i hi => ⟨f i,hf i hi,rfl⟩,
      fun i j hi hj e => inj i j hi hj (step_inj (hf _ hi).1 (hf _ hj).1 e)⟩
    have sep : Sep (Mask J U y) Q := by
      rintro _ a ⟨i,h,rfl⟩
      obtain ⟨C,miss⟩ := insert_away U hx hy.1 hy.2 h.1 h.2 a.2
      exact miss (all C)
    have extra := picks_join (W:=fun i => i<m) one two sep (fun _ h => h.1)
      (by rintro _ ⟨i,h,rfl⟩;exact step_lt h.1)
    have cov : Covered m (fun i => i<m) := ⟨id,fun i hi => ⟨i,hi,rfl⟩⟩
    obtain ⟨i,h,nh⟩ := has_extra extra cov (by omega)
    exact False.elim (nh h)
  exact few

def Bad (U : Tour n m J.blue) (x y : Nat) := Base (J:=J) U x y ∧ ¬ J.blue x y
def Scar (U : Tour n m J.blue) (x u : Nat) :=
  InTour U u ∧ ∃y, Base (J:=J) U x y ∧ J.blue x y ∧ J.blue y u

/-- Count a bad base once, and any ring contact of a good base once,
even if used by several good bases. Each distinct charge goes to
a different nonpartner red neighbour of x. -/
theorem charges (U : Tour n m J.blue) (hx : U.Out x) (hy : U.Out (mate x))
    (nb : ¬ Has n (m+2) J.blue)
    (low : Covered (r+1) (Neighbours n J.red x)) :
    ∃a b, a+b≤r ∧ Picks a (Bad (J:=J) U x) ∧ Covered a (Bad (J:=J) U x) ∧
      Covered b (Scar (J:=J) U x) := by
  have pair := J.pair hx.1 hy.1 (has_mate x)
  have rem := low.erase (x:=mate x) ⟨hy.1,(has_mate x).2,pair.1⟩
  rw [Nat.add_sub_cancel] at rem
  let A := Bad (J:=J) U x
  have sub : ∀v,A v → Neighbours n J.red x v ∧ v≠mate x := by
    rintro v ⟨⟨g,ne⟩,miss⟩
    exact ⟨⟨g.1,ne.symm,J.otherwise hx.1 g.1 ne.symm miss⟩,fun e => miss (e.symm ▸ pair.2)⟩
  have init : Picks 0 A := ⟨id,by intro j hj;omega,by intro i j hi;omega⟩
  obtain ⟨a,_,aa,yes,few⟩ := (cutoff_size init (p:=r+1) (by omega)).resolve_left (by
    intro many
    obtain ⟨v,h,veto⟩ := has_extra many rem (by omega)
    exact veto (sub _ h))
  refine ⟨a,r-a,by omega,yes,few,?_⟩
  have cost := budget (V:=InTour U) rem (k:=a) (A:=A)
    (picks_mono yes (Nat.le_refl _) (fun _ h => ⟨h,sub _ h⟩))
    (fun _ h g => h.1.1.ne g rfl)
  rcases pick_or_cover (r-a) (Scar (J:=J) U x) with plenty|little
  · obtain ⟨g,hg,inj⟩ := plenty
    have hits : ∀i,i<r-a+1 → ∃j,j<m ∧ U.v j=g i := fun i hi => (hg i hi).1
    let pos := fun i => if hi : i<r-a+1 then Classical.choose (hits i hi) else 0
    have spec : ∀i,i<r-a+1 → pos i<m ∧ U.v (pos i)=g i := by
      intro i hi;unfold pos;rw [dif_pos hi];exact Classical.choose_spec (hits i hi)
    let f := fun i => U.v (step m (pos i))
    have fi : ∀i j,i<r-a+1 → j<r-a+1 → f i=f j → i=j := by
      intro i j hi hj eq
      obtain ⟨li,vi⟩ := spec i hi
      obtain ⟨lj,vj⟩ := spec j hj
      have e := step_inj li lj (U.simple _ _ (step_lt li) (step_lt lj) eq)
      exact inj i j hi hj (vi.symm.trans ((congrArg U.v e).trans vj))
    obtain ⟨i,hi,miss⟩ := cost.escape (p:=r-a+1) (by omega) _ fi
    obtain ⟨lt,e⟩ := spec i hi
    obtain ⟨z,hz,b,c⟩ := (hg i hi).2
    rw [←e] at c
    have h := step_lt lt
    have red := (J.cover _ _ hx.1 (U.bound _ h) (hx.2 _ h)).resolve_right
      (fun blue => nb (insert_pair U hz.1 hx hz.2 (J.bsymm _ _ b) lt c blue))
    exact False.elim (miss ⟨⟨_,h,rfl⟩,⟨U.bound _ h,hx.2 _ h,red⟩,(hy.2 _ h).symm⟩)
  exact little
end WildCycles.Degree
