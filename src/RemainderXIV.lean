import FirstOpenXIII
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem extra_circle (R : Regions G A V X D) (xc : Picks k X)
    (hk : 4≤k) (hd : 3≤D)
    (rich : ∀u,X u → ∀b,A b → G.red u b)
    (stock : Picks (k-2) W) (sub : ∀u,W u → V u)
    (shared : ∀u,X u → ∀b,W b → G.red u b)
    (hv : V v) (outside : ¬W v) (hx : X x) (red : G.red x v)
    (more : (∃y,X y ∧ y≠x ∧ G.red y v) ∨ ∃a,A a ∧ G.red a v) :
    Has n (D+(2*k-1)) G.red := by
  obtain ⟨y,a,hy,ha,ne,tr⟩ : ∃y a,X y ∧ A a ∧ y≠x ∧ (G.red y v ∨ G.red a v) := by
    rcases more with ⟨y,hy,ne,t⟩|⟨a,ha,t⟩
    · obtain ⟨a,ha⟩ := first_at R.size (by omega)
      exact ⟨y,a,hy,ha,ne,.inl t⟩
    obtain ⟨y,hy,ne⟩ := first_at (drop_set (p:=1) xc (one_cover x) (by omega)) (by decide)
    exact ⟨y,a,hy,ha,ne,.inr t⟩
  let Z := fun z => X z ∧ z≠y
  have ps : Picks (k-1) Z := drop_set xc (one_cover y) (by omega)
  obtain ⟨h,mh,nh⟩ := first_at (drop_set (p:=1) ps (one_cover x) (by omega)) (by decide)
  obtain ⟨f,rf,eq,_⟩ := front_two ps (by omega) ⟨hx,Ne.symm ne⟩ mh (Ne.symm nh)
  obtain ⟨g,mg,ig⟩ := stock
  have body := weave (G:=G) f g (by omega : k-2<k-1) rf (show Row W (k-2) g from ⟨mg,ig⟩)
    (fun _ z => R.bx _ z.1) (fun _ w => R.bv _ (sub _ w)) (fun _ h t => R.vx _ (sub _ t) h.1)
    (fun i l => ⟨shared _ (rf.mem i (by omega)).1 _ (mg _ l),
      G.rsymm _ _ (shared _ (rf.mem (i+1) (by omega)).1 _ (mg _ l))⟩) (by intro i h t;omega)
  let C := fun z => A z ∧ z≠a
  obtain ⟨b,mb,ib⟩ := (show Picks (D-1) C from drop_set R.size (one_cover a) (by omega))
  have back := weave (G:=G) b id (by omega : 0<D-1) (show Row C (D-1) b from ⟨mb,ib⟩)
    (show Row (fun _ => False) 0 id from ⟨by intro i hi;omega,by intro i hi;omega⟩)
    (fun _ t => R.ba _ t.1) (by intro _ f;contradiction) (by intro i _ f;contradiction)
    (by intro i hi;omega)
    (fun i _ h => R.red _ _ (mb _ (by omega)).1 (mb _ h).1
      (by intro e;have := ib i (i+1) (by omega) h e;omega))
  have dis : Sep (fun z => Z z ∨ W z) (fun z => C z ∨ False) := by
    rintro u (hu|hu) (t|t) <;> first | contradiction | exact R.ax _ t.1 hu.1 | exact R.av _ t.1 (sub _ hu)
  have both := body.join back dis (rich _ (rf.mem _ (by omega)).1 _ (mb _ (by omega)).1)
  let B := fun z => z=y ∨ z=a
  obtain ⟨i,j,p,e,l⟩ : ∃i j, Arc G B 2 i j ∧ G.red (b (D-1-1)) i ∧ G.red j v := by
    have d := mb (D-1-1) (by omega)
    rcases tr with t|t
    · exact ⟨a,y,Arc.two (R.ba _ ha) (R.bx _ hy) (R.ax.ne ha hy) (.inr rfl) (.inl rfl)
        (G.rsymm _ _ (rich _ hy _ ha)),R.red _ _ d.1 ha d.2,t⟩
    exact ⟨y,a,Arc.two (R.bx _ hy) (R.ba _ ha) (R.ax.ne ha hy).symm (.inl rfl) (.inr rfl)
        (rich _ hy _ ha),G.rsymm _ _ (rich _ hy _ d.1),t⟩
  have bs : Sep (fun z => (Z z ∨ W z) ∨ C z ∨ False) B := by
    rintro z ((h|h)|h|h) (rfl|rfl) <;> first | contradiction | exact h.2 rfl | exact R.ax _ ha h.1 | exact R.ax _ h.1 hy | exact R.av _ ha (sub _ h) | exact R.vx _ (sub _ h) hy
  have only := Arc.one (G:=G) (P:=fun z => z=v) (R.bv _ hv) rfl
  have last : Sep (fun z => ((Z z ∨ W z) ∨ C z ∨ False) ∨ B z) (fun z => z=v) := by
    rintro z h rfl;rcases h with (((h|h)|h|h)|h|h)
    · exact R.vx _ hv h.1
    · exact outside h
    · exact R.av _ h.1 hv
    · contradiction
    · exact R.vx _ hv (h.symm ▸ hy)
    exact R.av _ (h.symm ▸ ha) hv
  have fin := (((both.join p bs e).join only last l).close (by omega)
      (by rw [eq];exact G.rsymm _ _ red))
  rwa [show k-1+(k-2)+(D-1+0)+2+1=D+(2*k-1) by omega] at fin

#print axioms Track.extra_circle
end WildCycles.Track
