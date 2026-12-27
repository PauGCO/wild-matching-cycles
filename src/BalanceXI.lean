import Alternating
import JamXI
import TipXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem used_picks (rg : Row U j g) : Picks j (Used g j) :=
  ⟨g,fun i h => ⟨i,h,rfl⟩,rg.inj⟩

theorem sharp_arrest (rf : Row X (j+1) f) (rg : Row U j g) (edges : Links G j f g)
    (ha : X a) (free : ¬ Used f (j+1) a)
    (size : Picks (2*D) U) (cap : ∀u,X u → Covered D (Avoid G U u))
    (short : j<D) (bad : ¬AP G X U (j+1) (f 0) (f j))
    (last : ¬AP G X U (j+1) (f 0) a) :
    Picks D (Avoid G U a) ∧ (∀i,i<j → G.red (f j) (g i)) ∧
    (∀i,i<j → G.red a (g i) → j+1=D) ∧ Picks D (Avoid G U (f j)) := by
  have supply : ∀l,l<j → Picks (2*D-D-j) (Fresh G U g j (f l)) :=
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
  have extra := fresh_supply size (cap _ (rf.mem j (by omega))) (by omega : D+j≤2*D) g
  have o : ∀v,Used h j v → other v := by rintro _ ⟨l,hl,rfl⟩;exact ⟨_,hl,hs _ hl⟩
  have excess := picks_join (W:=fun v => Fresh G U g j (f j) v ∨ Used h j v) extra count (fun v q t => sep v q (o v t))
    (fun _ => Or.inl) (fun _ => Or.inr)
  rw [show 2*D-D-j+j=D by omega] at excess
  have sub : ∀v,Fresh G U g j (f j) v ∨ Used h j v → Avoid G U a v := by
    rintro v (p|q)
    · exact ⟨p.1,fun t => last (direct_end rf rg edges ha free p.1 p.2.2 p.2.1 t)⟩
    obtain ⟨_,_,p⟩ := o _ q
    exact p.1
  have cnt : ∀r,Covered r (Avoid G U (f j)) → D≤r := by
    intro r cr
    by_cases large : D≤r
    · exact large
    have extra' := fresh_supply size cr (by omega : r+j≤2*D) g
    have ex := picks_join (W:=Avoid G U a) extra' count (fun v q t => sep v q (o v t))
      (fun _ p => sub _ (.inl p)) (fun _ p => sub _ (.inr p))
    have := count_le ex (cap _ ha)
    omega
  refine ⟨picks_mono excess (Nat.le_refl _) sub,?_,?_,?_⟩
  · intro l hl
    apply Classical.byContradiction;intro miss
    have pr := (cap _ (rf.mem j (by omega))).erase (x:=g l) ⟨rg.mem _ hl,miss⟩
    have fresh : Picks (2*D-((D-1)+j)) (Fresh G U g j (f j)) := by
      apply picks_mono (drop_set (p:=2*D-((D-1)+j)) size (pr.add (used_cov g j)) (by omega)) (Nat.le_refl _)
      intro v t
      have nv : ¬Used g j v := fun q => t.2 (.inr q)
      exact ⟨t.1,Classical.byContradiction (fun u => t.2 (.inl ⟨⟨t.1,u⟩,fun e => nv ⟨_,hl,e.symm⟩⟩)),nv⟩
    have ex := picks_join (W:=Avoid G U a) fresh count (fun v q t => sep v q (o v t))
      (fun _ p => sub _ (.inl p)) (fun _ p => sub _ (.inr p))
    have := count_le ex (cap _ ha);omega
  · intro i hi atg
    apply Classical.byContradiction;intro early
    obtain ⟨v,hv,ne⟩ := has_extra (supply _ hi) (one_cover (h i)) (by omega)
    have yep : slot i v := ⟨⟨hv.1,(Split.incompatible rf rg edges ha free bad hi atg hv).1⟩,
      hv.2.1,.inr ⟨atg,hv.2.2⟩⟩
    rcases all_if_full excess sub (cap _ ha) yep.1 with same|⟨l,hl,e⟩
    · exact sep _ same ⟨_,hi,yep⟩
    have eq := unique i l v hi hl yep (e ▸ hs l hl)
    subst l;exact ne e.symm
  · have res := (pick_or_cover (D-1) (Avoid G U (f j))).resolve_right (by intro t;have := cnt _ t;omega)
    rwa [show D-1+1=D by omega] at res
end WildCycles.Track
