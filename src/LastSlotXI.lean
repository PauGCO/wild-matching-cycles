import EqualArmsXI
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

def FreshPair (G : Game n) (X U : Nat → Prop) (D : Nat) : Prop :=
  ∀ (j : Nat) (g : Nat → Nat),j+1=D → Row U j g → (∀u,X u → Picks D (Avoid G U u)) →
    ∃v x y,U v ∧ ¬Used g j v ∧ X x ∧ X y ∧ x≠y ∧ G.red x v ∧ G.red y v

theorem balance_finish (rf : Row Y (j+1) f) (rg : Row U j g) (edges : Links G j f g)
    (ha : Y a) (free : ¬ Used f (j+1) a)
    (size : Picks (2*D) U) (cap : ∀u,Y u → Covered D (Avoid G U u))
    (short : j<D) (large : 4≤D) (hj : 0<j)
    (inX : ∀u,Y u → u≠f 0 → X u) (xs : Covered D X)
    (near : ∃u v,Used f (j+1) u ∧ u≠f 0 ∧ U v ∧ G.red u v ∧ G.red a v)
    (more : FreshPair G X U D) :
    ∃u,Y u ∧ u≠f 0 ∧ AP G Y U (j+1) (f 0) u := by
  apply Classical.byContradiction;intro no
  have bad : ∀u,Y u → u≠f 0 → ¬ AP G Y U (j+1) (f 0) u := fun u h ne q => no ⟨u,h,ne,q⟩
  have a0 : a≠f 0 := fun h => free ⟨0,by omega,h.symm⟩
  obtain ⟨tight,late,all⟩ := jam_all rf rg edges ha free size cap short bad hj
  obtain ⟨u,v,old,ne,hv,uv,av⟩ := near
  obtain ⟨i,hi,e⟩ := (all _ old ne).2.2 _ hv uv av
  have hit : G.red a (g i) := by rw [e];exact av
  have final := late _ hi hit
  have arms := first_arms rf rg edges ha free size cap final (by omega) ⟨i,hi,hit⟩
    (bad (f j) (rf.mem j (by omega)) (fun e => by have := rf.inj j 0 (by omega) (by omega) e;omega))
  let Z := fun t => Used f (j+1) t ∧ t≠f 0
  have pick : Picks j Z := drop_set (used_picks rf) (one_cover (f 0)) (by omega)
  have incl : ∀u,Z u → X u := by
    rintro _ ⟨⟨l,hl,rfl⟩,q⟩
    exact inX _ (rf.mem _ hl) q
  have xa := inX _ ha a0
  have sub : ∀u,X u → u≠a → Z u := by
    have bd := xs.erase xa
    rw [show D-1=j by omega] at bd
    exact fun _ h q => all_if_full pick
      (fun _ z => ⟨incl _ z,fun eq => free (eq ▸ z.1)⟩) bd ⟨h,q⟩
  have rigid : ∀u,X u → Picks D (Avoid G U u) := by
    intro b hb
    by_cases q : b=a
    · rw [q];exact tight
    exact (all _ (sub b hb q).1 (sub b hb q).2).1
  obtain ⟨z,x,y,hz,fz,hx,hy,xy,xz,yz⟩ := more j g final rg rigid
  have nx : x≠a := by
    rintro rfl
    have t := sub y hy xy.symm
    exact fz ((all _ t.1 t.2).2.2 z hz yz xz)
  have ny : y≠a := by
    rintro rfl
    have t := sub x hx xy
    exact fz ((all _ t.1 t.2).2.2 z hz xz yz)
  have rx := sub x hx nx
  have ry := sub y hy ny
  exact bad _ ha a0 (fresh_finish rf rg ha free (by omega) arms
    (fun _ h q => (all _ h q).2.1) rx.1 ry.1 rx.2 ry.2 xy hz fz xz yz)

#print axioms Track.balance_finish
end WildCycles.Track
