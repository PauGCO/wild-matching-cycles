import TicketXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

variable {M : Nat}

theorem strong_insert {d : Nat} (rf : Row X (j+1) f) (rg : Row U j g) (edges : Links G j f g)
    (ha : X a) (free : ¬ Used f (j+1) a)
    (size : Picks M U) (cap : ∀i,i<j → Covered r (Avoid G U (f i)))
    (tight : Covered d (Avoid G U a)) (pair : r+d+2 ≤ M) (hj : 2≤j) (short : r+j+1 ≤ M) :
    AP G X U (j+1) (f 0) (f j) := by
  have join : ∀i,i<j → Common G U 2 a (f i) := by
    intro u hu
    apply picks_mono (drop_set (p:=2) size (tight.add (cap _ hu)) (by omega)) (Nat.le_refl _)
    rintro v ⟨hv,t⟩
    exact ⟨hv,Classical.byContradiction (fun e => t (.inl ⟨hv,e⟩)),
      Classical.byContradiction (fun e => t (.inr ⟨hv,e⟩))⟩
  by_cases hit : ∃i,i<j ∧ G.red a (g i)
  case neg =>
    obtain ⟨w,hw,aw,bw⟩ := first_at (join _ (by omega : 1<j))
      (by omega)
    obtain ⟨v,⟨hv,av,bv⟩,vw⟩ := has_extra (join _ (by omega : 0<j))
      (one_cover w) (by decide)
    have unused : ∀z,G.red a z → ¬ Used g j z := by
      rintro _ e ⟨l,hl,rfl⟩;exact hit ⟨l,hl,e⟩
    exact insert_front rf rg edges (by omega) ha free hv hw (unused v av) (unused w aw)
      vw bv (G.rsymm _ _ av) aw (G.rsymm _ _ bw)
  obtain ⟨i,hi,ci⟩ := hit
  apply Classical.byContradiction
  intro bad
  have supply : ∀l,l<j → Picks (M-r-j) (Fresh G U g j (f l)) :=
    fun l hl => fresh_supply size (cap _ hl) (by omega) g
  let slot := fun l v => Avoid G U a v ∧ G.red (f l) v ∧
    ((¬G.red a (g l) ∧ v=g l) ∨ (G.red a (g l) ∧ ¬Used g j v))
  have choices : ∀l,l<j → ∃v,slot l v := by
    intro l hl
    by_cases h : G.red a (g l)
    · obtain ⟨v,hv⟩ := first_at (supply _ hl) (by omega)
      have miss := (Split.incompatible rf rg edges ha free bad hl h hv).1
      exact ⟨v,⟨hv.1,miss⟩,hv.2.1,.inr ⟨h,hv.2.2⟩⟩
    · exact ⟨g l,⟨rg.mem _ hl,h⟩,(edges _ hl).1,.inl ⟨h,rfl⟩⟩
  have unique : ∀l t v,l<j → t<j → slot l v → slot t v → l=t := by
    rintro l t v hl ht ⟨hv,r1,⟨_,e⟩|⟨p,h⟩⟩ ⟨_,r2,⟨_,d⟩|⟨q,g'⟩⟩
    · exact rg.inj _ _ hl ht (e.symm.trans d)
    · exact False.elim (g' ⟨l,hl,e.symm⟩)
    · exact False.elim (h ⟨t,ht,d.symm⟩)
    · exact (Split.incompatible rf rg edges ha free bad hl p ⟨hv.1,r1,h⟩).2 t ht q r2
  let other := fun v => ∃l,l<j ∧ l≠i ∧ slot l v
  have count : Picks (j-1) other := by
    let h := fun l => if e : l<j then Classical.choose (choices l e) else 0
    have hs : ∀l,l<j → slot l (h l) := by
      intro l hl;unfold h;rw [dif_pos hl];exact Classical.choose_spec (choices l hl)
    let ix := fun l => if l<i then l else l+1
    have pos : ∀l,l<j-1 → ix l<j := by intro l hl;unfold ix;split <;> omega
    refine ⟨fun l => h (ix l),fun l hl => ⟨_,pos l hl,by unfold ix;split <;> omega,hs _ (pos l hl)⟩,?_⟩
    intro l t hl ht eq
    dsimp only at eq
    have e := unique _ _ _ (pos l hl) (pos t ht) (hs _ (pos l hl)) (eq.symm ▸ hs _ (pos t ht))
    unfold ix at e;split at e <;> split at e <;> omega
  have sep : Sep (Fresh G U g j (f i)) other := by
    rintro v h ⟨l,hl,ne,t⟩
    have hv : slot i v := ⟨⟨h.1,(Split.incompatible rf rg edges ha free bad hi ci h).1⟩,
      h.2.1,.inr ⟨ci,h.2.2⟩⟩
    exact ne (unique _ _ _ hl hi t hv)
  have excess := picks_join (W:=Avoid G U a) (supply i hi) count sep
    (fun _ h => ⟨h.1,(Split.incompatible rf rg edges ha free bad hi ci h).1⟩)
    (by rintro _ ⟨_,_,_,h⟩;exact h.1)
  obtain ⟨v,h,nh⟩ := has_extra excess tight (by omega)
  exact nh h


theorem seeded {r : Nat} (P : Nat → Prop)
    (size : Picks (2*D+1) V) (stock : Picks r P)
    (hx : X x) (hy : X y) (xy : x≠y) (notx : ¬X a)
    (cap : ∀u,X u → Covered D (Avoid G V u))
    (rest : ∀u,P u → X u ∧ u≠x ∧ u≠y ∧ Covered (D-1) (Avoid G V u))
    (hv : V v) (hw : V w) (ne : v≠w) (xv : G.red x v) (yv : G.red y v)
    (yw : G.red y w) (aw : G.red a w) (lt : r+2≤D+1) :
    AP G (fun u => X u ∨ u=a) V (r+2) x a := by
  induction r generalizing P X with
  | zero =>
    let f := fun i : Nat => if i=0 then x else if i=1 then y else a
    let g := fun i : Nat => if i=0 then v else w
    have ux : x≠a := by rintro rfl;contradiction
    have uy : y≠a := by rintro rfl;contradiction
    refine ⟨f,g,⟨?_,?_⟩,⟨?_,?_⟩,rfl,rfl,?_⟩
    · intro i hi;unfold f;split
      · exact .inl hx
      split
      · exact .inl hy
      exact .inr rfl
    · intro i j hi hj e;unfold f at e
      repeat first | split at e | solve | omega
    · intro i hi;unfold g;split <;> assumption
    · intro i j hi hj e;unfold g at e;split at e <;> split at e <;> omega
    intro i hi;rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact ⟨xv,G.rsymm _ _ yv⟩
    exact ⟨yw,G.rsymm _ _ aw⟩
  | succ r ih =>
    obtain ⟨u,hu⟩ := first_at stock (by omega)
    obtain ⟨xu,nx,ny,tight⟩ := rest _ hu
    have ua : u≠a := by rintro rfl;contradiction
    let S := fun v => X v ∧ v≠u
    have old := ih (X:=S) _ (drop_set (p:=r) stock (one_cover u) (by omega))
      ⟨hx,nx.symm⟩ ⟨hy,ny.symm⟩ (fun h => notx h.1) (fun _ t => cap _ t.1)
      (fun z hz => ⟨⟨(rest _ hz.1).1,hz.2⟩,(rest _ hz.1).2⟩) (by omega)
    obtain ⟨f,g,rf,rg,fx,fa,edges⟩ := old
    have fresh : ¬Used f (r+2+1) u := by
      rintro ⟨i,hi,e⟩
      have uo := rf.mem i hi
      rw [e] at uo
      exact uo.elim (fun t => t.2 rfl) ua
    have alt : Row (fun z => X z ∨ z=a) (r+2+1) f :=
      rf.mapPred (fun _ t => t.imp And.left id)
    have bound : ∀i,i<r+2 → Covered D (Avoid G V (f i)) := by
      intro i hi
      apply cap
      apply (alt.mem i (by omega)).resolve_right
      intro eq;have := alt.inj i (r+2) (by omega) (by omega) (eq.trans fa.symm);omega
    have sol := strong_insert alt rg edges (.inl xu) fresh size bound tight
      (by omega) (by omega) (by omega)
    rwa [fx,fa] at sol

#print axioms Track.seeded
end WildCycles.Track
