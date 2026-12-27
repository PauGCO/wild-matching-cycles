import TipXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

variable {M : Nat}

theorem strict_augment {d : Nat} (rf : Row X (j+1) f) (rg : Row U j g) (edges : Links G j f g)
    (ha : X a) (free : ¬ Used f (j+1) a)
    (size : Picks M U) (cap : ∀u,X u → Covered r (Avoid G U u))
    (tight : Covered d (Avoid G U a)) (pair : r+d+2 ≤ M) (hj : 0<j) (short : r+j+1 ≤ M) :
    AP G X U (j+1) (f 0) (f j) := by
  have join : ∀u,X u → Common G U 2 a u := by
    intro u hu
    apply picks_mono (drop_set (p:=2) size (tight.add (cap _ hu)) (by omega)) (Nat.le_refl _)
    rintro v ⟨hv,t⟩
    exact ⟨hv,Classical.byContradiction (fun e => t (.inl ⟨hv,e⟩)),
      Classical.byContradiction (fun e => t (.inr ⟨hv,e⟩))⟩
  by_cases hit : ∃i,i<j ∧ G.red a (g i)
  case neg =>
    obtain ⟨w,hw,aw,bw⟩ := first_at (join _ (rf.mem 1 (by omega)))
      (by omega)
    obtain ⟨v,⟨hv,av,bv⟩,vw⟩ := has_extra (join _ (rf.mem 0 (by omega)))
      (one_cover w) (by decide)
    have unused : ∀z,G.red a z → ¬ Used g j z := by
      rintro _ e ⟨l,hl,rfl⟩;exact hit ⟨l,hl,e⟩
    exact insert_front rf rg edges hj ha free hv hw (unused v av) (unused w aw)
      vw bv (G.rsymm _ _ av) aw (G.rsymm _ _ bw)
  obtain ⟨i,hi,ci⟩ := hit
  apply Classical.byContradiction
  intro bad
  have supply : ∀l,l<j → Picks (M-r-j) (Fresh G U g j (f l)) :=
    fun l hl => fresh_supply size (cap _ (rf.mem l (by omega))) (by omega) g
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

theorem loose_augment (rf : Row X (j+1) f) (rg : Row U j g) (edges : Links G j f g)
    (ha : X a) (free : ¬ Used f (j+1) a)
    (size : Picks M U) (cap : ∀u,X u → Covered r (Avoid G U u))
    (pair : 2*r+1 ≤ M) (short : r+j+1 ≤ M) :
    AP G X U (j+1) (f 0) (f j) ∨ AP G X U (j+1) (f 0) a := by
  apply Classical.byContradiction
  intro both
  have bad : ¬AP G X U (j+1) (f 0) (f j) := fun h => both (.inl h)
  have last : ¬AP G X U (j+1) (f 0) a := fun h => both (.inr h)
  have supply : ∀l,l<j → Picks (M-r-j) (Fresh G U g j (f l)) :=
    fun l hl => fresh_supply size (cap _ (rf.mem l (by omega))) (by omega) g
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
  let other := fun v => ∃l,l<j ∧ slot l v
  have count : Picks j other := by
    let h := fun l => if e : l<j then Classical.choose (choices l e) else 0
    have hs : ∀l,l<j → slot l (h l) := by
      intro l hl;unfold h;rw [dif_pos hl];exact Classical.choose_spec (choices l hl)
    refine ⟨h,fun l hl => ⟨_,hl,hs _ hl⟩,?_⟩
    intro l t hl ht eq
    exact unique _ _ _ hl ht (hs _ hl) (eq.symm ▸ hs _ ht)
  have sep : Sep (Fresh G U g j (f j)) other := by
    rintro v h ⟨l,hl,_,red,⟨_,e⟩|⟨cl,_⟩⟩
    · exact h.2.2 ⟨l,hl,e.symm⟩
    exact last (to_end rf rg edges hl ha free h.1 h.2.2 red cl h.2.1)
  have extra := fresh_supply size (cap _ (rf.mem j (by omega))) (by omega : r+j≤M) g
  have excess := picks_join (W:=Avoid G U a) extra count sep
    (fun _ h => ⟨h.1,fun t => last (direct_end rf rg edges ha free h.1 h.2.2 h.2.1 t)⟩)
    (by rintro _ ⟨_,_,h⟩;exact h.1)
  obtain ⟨v,h,nh⟩ := has_extra excess (cap _ ha) (by omega)
  exact nh h

#print axioms Track.loose_augment
#print axioms Track.strict_augment
end WildCycles.Track
