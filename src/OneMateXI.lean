import VarJoinXI
import LastOfferXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem one_mate (R : Regions G A V X D) (ac : Count D A) (vc : Count (D+w) V)
    (mates : Covered 1 (fun u => A u ∧ ¬V (mate u))) (pc : Count (D-1) P)
    (px : ∀u,P u → X u) (hy : X y) (ny : ¬P y)
    (left : Arm G A V y a a 1) (right : Arm G A V y b (mate b) 2) (ne : a≠b)
    (rich : ∀x,P x → ∀v,A v → G.red x v)
    (stock : ∀x,P x → Picks w (fun v => V v ∧ G.red x v))
    (large : 5≤D) (rate : w+2=D)
    (low : Covered 1 (fun z => Unclaimed A V z ∧ ¬G.red y z)) :
    Has n (3*D-2) G.red := by
  let W := fun z => V z ∧ ¬(z=a ∨ z=mate b)
  let F := Loose A V a b
  have ap : Sep A P := fun _ h t => R.ax _ h (px _ t)
  have mv : V (mate b) := ((right.2.2).resolve_left (by rintro ⟨h,_⟩;contradiction)).2.1
  have zu : a≠mate b := by intro e;exact R.av _ left.1 (e.symm ▸ mv)
  have C : Board G A P W F (D+(D-1)) (D-1) (w+1+2) (w-1) a b := by
    refine ⟨ac.sum pc ap,?_,ap,lock_count ac vc mates a b,?_⟩
    · apply picks_mono pc.1 (Nat.le_refl _)
      intro v hv;refine ⟨hv,?_⟩
      apply picks_mono (drop_set (p:=w-1) (stock _ hv) (one_cover (mate b)) (by omega)) (Nat.le_refl _)
      rintro t ⟨h,f⟩
      exact ⟨⟨h.1,by rintro (rfl|e);exact R.av _ left.1 h.1;exact f e⟩,h.2⟩
    intro v h no
    have m : A (mate v) := Classical.byContradiction (fun e => no ⟨h.1,.inl e⟩)
    exact ⟨m,fun e => no ⟨h.1,.inr (.inl e)⟩,fun e => no ⟨h.1,.inr (.inr e)⟩,
      G.rsymm _ _ (G.pair (R.bv _ h.1) (R.ba _ m) (has_mate _)).1⟩
  have short : Covered 2 (fun z => W z ∧ F z ∧ ¬G.red y z) := by
    apply restrict_cov (low.add (one_cover (mate a)))
    rintro z ⟨hz,⟨hv,t|t|t⟩,miss⟩
    · exact .inl ⟨⟨hv,t⟩,miss⟩
    · exact .inr (by rw [←t,mate_back])
    exact False.elim (hz.2 (.inr (by rw [←t,mate_back])))
  have row : Row (fun z => z=y) 1 (fun _ => y) := ⟨fun _ _ => rfl,by intro i j hi hj;omega⟩
  have poor : ∀u v,u=y → v=y → u≠v → Common G V D u v :=
    fun _ _ e f h => False.elim (h (e.trans f.symm))
  have qx : ∀u,u=y → X u := by rintro _ rfl;exact hy
  have pq : Sep P (fun z => z=y) := by rintro _ t rfl;exact ny t
  have left' : Arm G (fun t => A t ∨ P t) V y a a 1 := ⟨.inl left.1,left.2⟩
  have right' : Arm G (fun t => A t ∨ P t) V y b (mate b) 2 := ⟨.inl right.1,right.2⟩
  rw [show 3*D-2=D+(2*D-2) by omega]
  rcases last_offer C (base_fit ac.1 pc.1 ap left.1 right.1 ne (by omega) (by omega))
      left.1 right.1 (by omega) (by omega) (by omega) short with done|openL
  · exact var_join R px qx pq (by decide) (by omega) (by omega) (by omega)
      row poor left' right' zu rich done (by decide) (by omega)
  obtain ⟨d,v,hd,hv,red,hit,fit⟩ := openL
  have lhs : Arm G (fun t => A t ∨ P t) V y d v 2 := ⟨hd,red,.inr ⟨rfl,hv.1,hit⟩⟩
  apply var_join (p:=D-1) (F:=F) (j:=w-1-1) R px qx pq (by decide) (by omega) (by omega) (by omega)
    row poor lhs right' (fun e => hv.2 (.inr e)) rich _ (by decide) (by omega)
  exact fit_change fit (fun _ h => ⟨h.1.1,fun t => t.elim h.2 (fun z => h.1.2 (.inr z))⟩)

#print axioms Track.one_mate
end WildCycles.Track
