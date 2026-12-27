import TrioXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem trio_gap
    (R : Regions G A V X 4) (ac : Count 4 A)
    (pc : Count 3 P) (px : ∀u,P u → X u)
    (oy : X y) (apart : ¬P y)
    (left : Arm G A V y a z 2) (right : Arm G A V y b u l) (zu : z≠u) (ne : a≠b)
    (rich : ∀x,P x → ∀v,A v → G.red x v)
    (stock : ∀x,P x → Picks 2 (fun v => V v ∧ G.red x v))
    (pool : Covered 4 (Loose A V a b)) (cut : Loose A V a b z)
    (extra : ∃x,P x ∧ Picks 3 (fun v => V v ∧ G.red x v)) :
    Has n 10 G.red := by
  have ap : Sep A P := fun _ h t => R.ax _ h (px _ t)
  let W := fun v => V v ∧ ¬(v=z ∨ v=u)
  let F := fun v => Loose A V a b v ∧ v≠z
  let j := 2-l
  have ll : l=1 ∨ l=2 := right.2.2.imp And.left And.left
  have base : Fit G A P W F (4+3) 0 a b :=
    base_fit ac.1 pc.1 ap left.1 right.1 ne (by omega) (by omega)
  have path : Fit G A P W F (4+3) j a b := by
    rcases ll with eq|eq
    · rw [show j=1 by unfold j;omega]
      have mk : ∀h p,Picks p (fun x => P x ∧ Picks (h+1) (fun v => V v ∧ G.red x v)) →
          Board G A P W F (4+3) p 3 h a b := by
        intro h p rows
        refine ⟨ac.sum pc ap,?_,ap,pool.erase cut,?_⟩
        · apply picks_mono rows (Nat.le_refl _)
          intro v hv;refine ⟨hv.1,?_⟩
          have ban := (arm_cov R left).add (arm_cov R right)
          apply picks_mono (drop_set (p:=h) hv.2 ban (by omega)) (Nat.le_refl _)
          rintro t ⟨hv',notin⟩
          refine ⟨⟨hv'.1,?_⟩,hv'.2⟩
          rintro (e|e)
          · exact notin (.inl ⟨hv'.1,e⟩)
          exact notin (.inr ⟨hv'.1,e⟩)
        intro v hv free
        have no : ¬Loose A V a b v := fun t => free ⟨t,fun e => hv.2 (.inl e)⟩
        have m : A (mate v) := Classical.byContradiction (fun e => no ⟨hv.1,.inl e⟩)
        exact ⟨m,fun e => no ⟨hv.1,.inr (.inl e)⟩,fun e => no ⟨hv.1,.inr (.inr e)⟩,
          G.rsymm _ _ (G.pair (R.bv _ hv.1) (R.ba _ m) (has_mate _)).1⟩
      obtain ⟨x,hx,s⟩ := extra
      obtain ⟨f,e,g,H,ends⟩ := base
      apply Classical.byContradiction;intro no
      have := mixed_jam (mk 1 3 (picks_mono pc.1 (Nat.le_refl _) (fun _ t => ⟨t,stock _ t⟩)))
        H ends left.1 right.1 no (mk 2 1 ⟨fun _ => x,fun _ _ => ⟨hx,s⟩,by intro i h hi hh;omega⟩) rfl
      omega
    rwa [show j=0 by unfold j;omega]
  have row : Row (fun t => t=y) 1 (fun _ => y) := ⟨fun _ _ => rfl,by intro i h hi hh;omega⟩
  apply join_return (k:=4) (r:=2) R px (by rintro _ rfl;exact oy)
    (by rintro _ py rfl;exact apart py) (by omega) (by omega) (by omega)
    row (by rintro _ _ rfl rfl e;exact False.elim (e rfl)) left right zu
  obtain ⟨g,rg,arc⟩ := frame_arc path (by omega) R.ba (fun _ t => R.bv _ t.1)
    (fun _ h => R.bx _ (px _ h)) (fun _ h t => R.av _ h t.1)
    (fun _ h t => R.vx _ t.1 (px _ h)) R.red rich
  exact ⟨j,g,by unfold j;omega,rg,by
    rw [show 4+(2*4-2)-(2-1+(1+(1-1))+(l-1))=4+3+j by unfold j;omega];exact arc⟩

#print axioms Track.trio_gap
end WildCycles.Track
