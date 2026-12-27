import OffRing
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace WildCycles.Degree
open Split Critical
variable {n m k i j x y z u v s t a b d r p q : Nat} {J : Game n} {P Q W : Nat → Prop} {f : Nat → Nat}

/-- Place bad bases at 1,3,...,2a-1. Thus the first 2a gaps
touch exactly one of them each, and later gaps touch none. -/
theorem interleave (stock : Picks k P) (sub : ∀u,Q u → P u)
    (many : Picks a Q) (few : Covered a Q) (space : 2*a≤k) :
    ∃f,Row P k f ∧ ∀i,i<k → (Q (f i) ↔ i<2*a ∧ i%2=1) := by
  obtain ⟨g,bg,ig⟩ := many
  obtain ⟨h,bh,ih⟩ := drop_set (p:=k-a) stock few (by omega)
  let A := fun i => i<2*a ∧ i%2=1
  let ix := fun i => if i<2*a then i/2 else i-a
  have bound : ∀i,i<k → ¬A i → ix i<k-a := by
    intro i hi _;unfold ix;split <;> omega
  let f := fun i => if A i then g (i/2) else h (ix i)
  have goal : ∀i,i<k → (Q (f i) ↔ A i) := by
    intro i hi; unfold f;split
    · rename_i h; exact iff_of_true (bg _ (by unfold A at h;omega)) h
    · rename_i no; exact iff_of_false (bh _ (bound i hi no)).2 no
  refine ⟨f,⟨?_,?_⟩,goal⟩
  · intro i hi;by_cases yes : A i
    · exact sub _ ((goal i hi).mpr yes)
    unfold f; rw [if_neg yes];exact (bh _ (bound i hi yes)).1
  intro i j hi hj e
  have eq : A i ↔ A j := by rw [←goal i hi,←goal j hj,e]
  unfold f at e
  by_cases ai : A i
  · have aj := eq.mp ai
    rw [if_pos ai,if_pos aj] at e
    unfold A at ai aj
    have := ig _ _ (by omega) (by omega) e
    omega
  have aj := mt eq.mpr ai
  rw [if_neg ai,if_neg aj] at e
  have same := ih _ _ (bound i hi ai) (bound j hj aj) e
  unfold A at ai aj;unfold ix at same;split at same <;> split at same <;> omega

/-- A start in U may lose its mate to a bad base, to the single unmatched
vertex, or to the common exceptional set. Other losses are impossible. -/
theorem ready (U : Tour n m J.blue) (_hx : U.Out x) (hy : U.Out (mate x))
    (hu : InTour U u) (clean : ¬Scar (J:=J) U x u) (last : u≠n-1)
    (good : ¬∃v,Bad (J:=J) U x v ∧ mate v=u) : InTour U (mate u) := by
  have bd := hu.bd
  have mb : mate u<n := by unfold mate;split <;> omega
  apply Classical.byContradiction;intro no
  have away : U.Out (mate u) := ⟨mb,fun i hi e => no ⟨i,hi,e.symm⟩⟩
  have diff : mate u≠x := fun e => hy.ne hu (by rw [←e,mate_back])
  have base : Base (J:=J) U x (mate u) := ⟨away,diff⟩
  have blue := (J.pair bd mb (has_mate u)).2
  by_cases see : J.blue x (mate u)
  · exact clean ⟨hu,_,base,see,J.bsymm _ _ blue⟩
  exact good ⟨_,⟨base,see⟩,mate_back _⟩

theorem red_clean (U : Tour n m J.blue) (hy : Base (J:=J) U x y)
    (nice : ¬Bad (J:=J) U x y) (hu : InTour U u) (clean : ¬Scar (J:=J) U x u) :
    J.red y u := by
  apply J.otherwise hy.1.1 hu.bd (hy.1.ne hu)
  intro blue
  exact clean ⟨hu,_,hy,Classical.byContradiction (fun h => nice ⟨hy,h⟩),blue⟩

def Free (U : Tour n m J.blue) (x u : Nat) :=
  InTour U u ∧ ¬Scar (J:=J) U x u

/-- A pair usable at either end for a good base. When the specified
base is bad we additionally require one red edge into it. -/
theorem fresh_pair (U : Tour n m J.blue) (hx : U.Out x) (hy : U.Out (mate x))
    (few : Covered a (Bad (J:=J) U x)) (lim : Covered b (Scar (J:=J) U x))
    (avoid : Covered p P) (space : 2*i+a+1+2*b+p<m) (g : Nat → Nat) :
    ∃u, Free (J:=J) U x u ∧ Free (J:=J) U x (mate u) ∧ ¬P u ∧
       ∀j,j<i → u≠g j ∧ u≠mate (g j) ∧ g j≠mate u := by
  have used : Covered i (fun v => ∃ j,j<i ∧ g j=v) := ⟨g,fun _ e => e⟩
  have ban := (((used.add (used.map mate)).add ((few.map mate).add (one_cover (n-1)))).add
    (lim.add (lim.map mate))).add avoid
  obtain ⟨j,hj,free⟩ := ban.escape (p:=m) (by omega) U.v U.simple
  have here : InTour U (U.v j) := ⟨j,hj,rfl⟩
  have clean : ¬Scar (J:=J) U x (U.v j) := fun h => free (.inl (.inr (.inl h)))
  have partner := ready U hx hy here clean (fun e => free (.inl (.inl (.inr (.inr e)))))
    (fun e => free (.inl (.inl (.inr (.inl e)))))
  have other : ¬Scar (J:=J) U x (mate (U.v j)) :=
    fun h => free (.inl (.inr (.inr ⟨_,h,mate_back _⟩)))
  refine ⟨_,⟨here,clean⟩,⟨partner,other⟩,fun h => free (.inr h),?_⟩
  intro l hl
  have old : U.v j ≠ mate (g l) :=
    fun e => free (.inl (.inl (.inl (.inr ⟨g l,⟨l,hl,rfl⟩,e.symm⟩))))
  exact ⟨fun e => free (.inl (.inl (.inl (.inl ⟨l,hl,e.symm⟩)))),old,fun e => old (by rw [e,mate_back])⟩

theorem fresh_single (U : Tour n m J.blue) (lim : Covered b (Scar (J:=J) U x))
    (space : i+d+b<m) (g : Nat → Nat) :
    ∃u, Free (J:=J) U x u ∧ ∀j,j<i → GapApart d i u j (g j) ∨ (i<d) := by
  have used : Covered i (fun v => ∃j,j<i ∧ g j=v) := ⟨g,fun _ e => e⟩
  have extra : Covered d (fun v => ∃j,j<d ∧ mate (g j)=v) :=
    ⟨fun j => mate (g j),fun _ e => e⟩
  obtain ⟨l,hl,free⟩ := ((used.add extra).add lim).escape space U.v U.simple
  refine ⟨_,⟨⟨l,hl,rfl⟩,fun h => free (.inr h)⟩,?_⟩
  intro j hj
  by_cases h : i<d
  · exact .inr h
  exact .inl ⟨fun e => free (.inl (.inl ⟨j,hj,e.symm⟩)),fun v e => free (.inl (.inr ⟨j,v,e.symm⟩)),
    fun v => False.elim (h v)⟩
end WildCycles.Degree
