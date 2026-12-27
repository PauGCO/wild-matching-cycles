import FourTestsXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}



theorem first_over (rf : Row X (j+1) f) (rg : Row U j g) (edges : Links G j f g)
    (ha : X a) (free : ¬ Used f (j+1) a)
    (size : Picks (2*D-1) U) (cap : ∀u,X u → Covered D (Avoid G U u))
    (light : ∀u,X u → u≠f 0 → Covered (D-1) (Avoid G U u))
    (short : j+1<D) (hj : 0<j) :
    AP G X U (j+1) (f 0) (f j) ∨ AP G X U (j+1) (f 0) a := by
  apply Classical.byContradiction;intro no
  have bad : ¬AP G X U (j+1) (f 0) (f j) := fun h => no (.inl h)
  have last : ¬AP G X U (j+1) (f 0) a := fun h => no (.inr h)
  have supply : ∀l,l<j → Picks (2*D-1-D-j) (Fresh G U g j (f l)) :=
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
  let h := fun l => if e : l<j then Classical.choose (choices l e) else 0
  have hs : ∀l,l<j → slot l (h l) := by
      intro l hl;unfold h;rw [dif_pos hl];exact Classical.choose_spec (choices l hl)
  have count : Picks j (Used h j) := by
    refine ⟨h,fun l hl => ⟨_,hl,rfl⟩,?_⟩
    intro l t hl ht eq
    exact unique _ _ _ hl ht (hs _ hl) (eq.symm ▸ hs _ ht)
  have sep : Sep (Fresh G U g j (f j)) other := by
    rintro v h ⟨l,hl,_,red,⟨_,e⟩|⟨cl,_⟩⟩
    · exact h.2.2 ⟨l,hl,e.symm⟩
    exact last (to_end rf rg edges hl ha free h.1 h.2.2 red cl h.2.1)
  have nc : f j≠f 0 := fun e => by have := rf.inj j 0 (by omega) (by omega) e;omega
  have extra := fresh_supply size (light _ (rf.mem _ (by omega)) nc) (by omega : D-1+j≤2*D-1) g
  have o : ∀v,Used h j v → other v := by rintro _ ⟨l,hl,rfl⟩;exact ⟨_,hl,hs _ hl⟩
  have excess := picks_join (W:=Avoid G U a) extra count (fun v q t => sep v q (o v t))
    (fun _ p => ⟨p.1,fun t => last (direct_end rf rg edges ha free p.1 p.2.2 p.2.1 t)⟩)
    (by intro v r;obtain ⟨_,_,p⟩ := o _ r;exact p.1)
  have := count_le excess (light _ ha (fun e => free ⟨0,by omega,e.symm⟩));omega

theorem over_path (xs : Picks (j+1) X) (size : Picks (2*D-1) U)
    (cap : ∀u,X u → Covered D (Avoid G U u))
    (light : ∀u,X u → u≠x → Covered (D-1) (Avoid G U u))
    (hx : X x) (hy : X y) (xy : x≠y)
    (hv : U v) (xv : G.red x v) (yv : G.red y v)
    (pos : 0<j) (len : j<D) : ∃b,AP G X U j x b := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases small : j=0
    · subst j
      refine ⟨y,fun t => if t=0 then x else y,fun _ => v,⟨?_,?_⟩,
        ⟨fun _ _ => hv,by intro i j hi hj _;omega⟩,rfl,rfl,?_⟩
      · intro t h;split <;> assumption
      · intro t u ht hu eq;split at eq <;> split at eq <;>
          first | omega | exact False.elim (xy eq) | exact False.elim (xy eq.symm)
      · intro i hi;rw [show i=0 by omega];exact ⟨xv,G.rsymm _ _ yv⟩
    obtain ⟨b,f,g,rf,rg,st,_,edges⟩ := ih (picks_mono xs (by omega) (fun _ h => h)) (by omega) (by omega)
    obtain ⟨a,ha,free⟩ := has_extra xs (used_cov f (j+1)) (by omega)
    rw [←st] at light ⊢
    rcases first_over rf rg edges ha free size cap light len (by omega) with done|done
    · exact ⟨_,done⟩
    exact ⟨_,done⟩

#print axioms Track.over_path
end WildCycles.Track
