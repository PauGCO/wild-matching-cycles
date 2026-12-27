import CriticalChoices
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace WildCycles.Degree
open Split Critical
variable {n m k i j x y z u v s t a b d r p q : Nat} {J : Game n} {P Q W : Nat → Prop} {f : Nat → Nat}

variable {U : Tour n m J.blue}

theorem close_positions (many : Picks k P) (bd : ∀u,P u → u<m) (dense : m<3*k) :
    ∃i,P i ∧ (P (step m i) ∨ P (step m (step m i))) := by
  apply Classical.byContradiction;intro no
  let S := fun u => ∃i,P i ∧ step m i=u
  let T := fun u => ∃i,P i ∧ step m (step m i)=u
  obtain ⟨f,hf,inj⟩ := many
  have p : Picks k P := ⟨f,hf,inj⟩
  have s : Picks k S :=
    ⟨fun i => step m (f i),fun i hi => ⟨_,hf i hi,rfl⟩,fun i j hi hj e =>
      inj i j hi hj (step_inj (bd _ (hf i hi)) (bd _ (hf j hj)) e)⟩
  have t : Picks k T :=
    ⟨fun i => step m (step m (f i)),fun i hi => ⟨_,hf i hi,rfl⟩,fun i j hi hj e =>
      inj i j hi hj (step_inj (bd _ (hf i hi)) (bd _ (hf j hj))
        (step_inj (step_lt (bd _ (hf i hi))) (step_lt (bd _ (hf j hj))) e))⟩
  have dis : Sep S T := by
    rintro u ⟨i,hi,e⟩ ⟨j,hj,h⟩
    have eq := step_inj (bd _ hi) (step_lt (bd _ hj)) (e.trans h.symm)
    exact no ⟨j,hj,.inl (eq ▸ hi)⟩
  have union := picks_join (W:=fun u => S u ∨ T u) s t dis
    (fun _ x => .inl x) (fun _ x => .inr x)
  have apart : Sep P (fun u => S u ∨ T u) := by
    rintro u h (⟨i,a,rfl⟩|⟨i,a,rfl⟩)
    · exact no ⟨i,a,.inl h⟩
    exact no ⟨i,a,.inr h⟩
  have all := picks_join (W:=fun u => u<m) p union apart bd (by
    rintro u (⟨i,a,rfl⟩|⟨i,a,rfl⟩)
    · exact step_lt (bd _ a)
    exact step_lt (step_lt (bd _ a)))
  have cap : Covered m (fun u => u<m) := ⟨id,fun i hi => ⟨i,hi,rfl⟩⟩
  obtain ⟨_,yes,absent⟩ := has_extra all cap (by omega)
  exact absent yes

theorem jump_pair (hx : U.Out x) (hy : U.Out y)
    (ne : x≠y) (edge : J.blue x y) (hi : i<m)
    (l : J.blue x (U.v i)) (r : J.blue y (U.v (step m (step m i)))) :
    Has n (m+1) J.blue := by
  have hm := U.long
  have h := step_lt (step_lt hi)
  let C := U.shift h
  have last : C.v (m-1-1)=U.v i := by
    change U.v (rotateAt m (step m (step m i)) (m-1-1))=U.v i
    congr 1;unfold rotateAt step;split <;> (try split) <;> (try split) <;> omega
  have first : C.v 0=U.v (step m (step m i)) := by
    change U.v (rotateAt m (step m (step m i)) 0)=U.v _
    rw [rotateAt, Nat.add_zero, if_pos h]
  have body : Arc J.swap (InTour U) (m-1) (U.v (step m (step m i))) (U.v i) := by
    refine ⟨by omega,C.v,⟨fun j hj => ⟨_,rot_lt h (by omega : j<m),rfl⟩,
      fun a b ha hb => C.simple a b (by omega) (by omega)⟩,
      fun j hj => C.bound j (by omega),first,last,?_⟩
    intro j hj
    have e := C.link j (by omega)
    rw [show step m j=j+1 by exact if_pos (by omega)] at e
    exact e
  have arm := Arc.two (G:=J.swap) (P:=U.Out) hx.1 hy.1 ne hx hy edge
  have sep : Sep (InTour U) U.Out := by
    rintro u ⟨j,hj,e⟩ out
    exact out.2 j hj e.symm
  have got := (body.join arm sep (J.bsymm _ _ l)).close (by omega) r
  rwa [show m-1+2=m+1 by omega] at got

theorem both_next (no : ¬ Has n (m+1) J.blue) (hx : U.Out x) (hy : U.Out y)
    (w : Wild x y) (hi : i<m)
    (l : J.blue x (U.v i)) (r : J.blue y (U.v i))
    (near : j=step m i ∨ j=step m (step m i)) :
    J.red x (U.v j) ∧ J.red y (U.v j) := by
  have stop : Stuck J U := fun ⟨V,_⟩ => no ⟨V⟩
  have hj : j<m := by rcases near with rfl|rfl;exact step_lt hi;exact step_lt (step_lt hi)
  have edge := (J.pair hx.1 hy.1 w).2
  refine ⟨J.otherwise hx.1 (U.bound _ hj) (hx.2 _ hj) ?_,
          J.otherwise hy.1 (U.bound _ hj) (hy.2 _ hj) ?_⟩
  · rcases near with rfl|rfl
    · exact no_next U stop hx ⟨hi,l⟩
    exact fun h => no (jump_pair hy hx w.2.symm (J.bsymm _ _ edge) hi r h)
  rcases near with rfl|rfl
  · exact no_next U stop hy ⟨hi,r⟩
  exact fun h => no (jump_pair hx hy w.2 edge hi l h)

/-- When two different wild pairs are available, more than m/3 ring
positions force one position with two red contacts among their four ends. -/
theorem shared_red (no : ¬ Has n (m+1) J.blue) (hx : U.Out x) (hy : U.Out y)
    (ha : U.Out a) (hb : U.Out b) (one : Wild x y) (two : Wild a b)
    (sep : ∀u v,(u=x ∨ u=y) → (v=a ∨ v=b) → u≠v)
    (many : Picks k P) (bd : ∀u,P u → u<m) (dense : m<3*k) :
    ∃i,P i ∧ ∃u v,(u=x ∨ u=y ∨ u=a ∨ u=b) ∧ (v=x ∨ v=y ∨ v=a ∨ v=b) ∧
        u≠v ∧ J.red u (U.v i) ∧ J.red v (U.v i) := by
  obtain ⟨i,hi,close⟩ := close_positions many bd dense
  have hit : ∃j,P j ∧ (j=step m i ∨ j=step m (step m i)) := by
    rcases close with h|h
    · exact ⟨_,h,.inl rfl⟩
    exact ⟨_,h,.inr rfl⟩
  obtain ⟨j,hj,near⟩ := hit
  have li := bd _ hi
  by_cases left : J.blue x (U.v i) ∧ J.blue y (U.v i)
  · exact ⟨j,hj,x,y,.inl rfl,.inr (.inl rfl),one.2,both_next no hx hy one li left.1 left.2 near⟩
  by_cases right : J.blue a (U.v i) ∧ J.blue b (U.v i)
  · exact ⟨j,hj,a,b,.inr (.inr (.inl rfl)),.inr (.inr (.inr rfl)),two.2,
      both_next no ha hb two li right.1 right.2 near⟩
  have pick : ∀u v,U.Out u → U.Out v → ¬(J.blue u (U.v i) ∧ J.blue v (U.v i)) →
      ∃z,(z=u ∨ z=v) ∧ J.red z (U.v i) := by
    intro u v ou ov miss
    by_cases h : J.blue u (U.v i)
    · exact ⟨v,.inr rfl,J.otherwise ov.1 (U.bound i li) (ov.2 i li) (fun k => miss ⟨h,k⟩)⟩
    exact ⟨u,.inl rfl,J.otherwise ou.1 (U.bound i li) (ou.2 i li) h⟩
  obtain ⟨u,hu,ru⟩ := pick x y hx hy left
  obtain ⟨v,hv,rv⟩ := pick a b ha hb right
  exact ⟨i,hi,u,v,hu.imp_right Or.inl,.inr (.inr hv),sep u v hu hv,ru,rv⟩

#print axioms Degree.close_positions
#print axioms Degree.jump_pair
#print axioms Degree.both_next
#print axioms Degree.shared_red
end WildCycles.Degree
