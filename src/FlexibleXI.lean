import MixedStartXI
set_option autoImplicit false
set_option maxHeartbeats 6200000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}

variable {F : Nat → Prop} {e : Nat → Nat}
variable {B : Nat}



def Flexible (G : Game n) (A : Nat → Prop) (f e g : Nat → Nat) (L j : Nat) :=
  ∃i, Ready A f e L j i ∧ ∀l,l<j → G.red (f i) (g l)

theorem stiff (C : Board G A P V F L p B h a b) (H : Frame G A P V F L j f e g)
    (ends : Ends f L a b) (ha : A a) (hb : A b) (bad : ¬Fit G A P V F L (j+1) a b)
    (no : ¬Flexible G A f e g L j) (high : j+1=h)
    (cost : Covered u (Cost A f e j)) (paid : Picks w (fun l => l<j ∧ F (g l))) :
    (p-u)*2+w≤B := by
  have sources := preimage H.S.row C.size C.stock (fun _ t => Or.inr t.1)
  let T := fun i => Ready A f e L j i ∧ Picks h (fun v => V v ∧ G.red (f i) v)
  have ready : Picks (p-u) T := by
    by_cases small : p<u
    · exact ⟨id,by intro i hi;omega,by intro i hi;omega⟩
    apply picks_mono (drop_set (p:=p-u) sources (cost.map e) (by omega)) (Nat.le_refl _)
    rintro i ⟨⟨hi,v⟩,no⟩
    have off := fun z => C.apart _ z v.1
    refine ⟨⟨?_,?_,off⟩,v.2⟩
    · have ne : i≠L-1 := by
        intro eq;apply off;rw [eq];rcases ends with t|t
        · rwa [t.2]
        rwa [t.2]
      omega
    rintro ⟨l,hl,rfl⟩;exact no ⟨_,⟨hl,off⟩,rfl⟩
  have offers : ∀i,T i → Picks 2 (Offer G V f g j i) := by
    intro i hi
    have lack : ∃l,l<j ∧ ¬G.red (f i) (g l) := by
      apply Classical.byContradiction;intro rich
      exact no ⟨i,hi.1,fun l hl => Classical.byContradiction (fun h => rich ⟨l,hl,h⟩)⟩
    obtain ⟨l,hl,miss⟩ := lack
    have cv := (used_cov g j).erase (x:=g l) ⟨_,hl,rfl⟩
    apply picks_mono (drop_set (p:=2) hi.2 cv (by omega)) (Nat.le_refl _)
    rintro v ⟨⟨hv,red⟩,free⟩
    exact ⟨hv,red,fun use => free ⟨use,by rintro rfl;exact miss red⟩⟩
  have dis := disjoint_offers C H ends bad
  have stock : Picks ((p-u)*2) (fun v => F v ∧ ¬Used g j v) :=
    distinct_supply ready _ offers (fun _ _ h t => dis _ _ h.1 t.1) (fun _ h _ a => ⟨open_only C H ends bad h.1 a,a.2.2⟩)
  have old : Picks w (fun v => F v ∧ Used g j v) := by
    obtain ⟨l,mem,inj⟩ := paid
    exact ⟨fun i => g (l i),fun i hi => ⟨(mem _ hi).2,_,(mem i hi).1,rfl⟩,
      fun i z hi hz h => inj _ _ hi hz (H.S.ways.inj _ _ (mem _ hi).1 (mem _ hz).1 h)⟩
  exact count_le (picks_join stock old (fun _ l r => l.2 r.2) (fun _ t => t.1) (fun _ t => t.1)) C.pool

theorem can_turn (C : Board G A P V F L p B h a b) (H : Frame G A P V F L j f e g)
    (ends : Ends f L a b) (ha : A a) (hb : A b) (bad : ¬Fit G A P V F L (j+1) a b)
    (pj : j<p) (pb : p=B) (high : j+1=h) :
    ∃r s,Frame G A P V F L j r s g ∧ Ends r L a b ∧ Flexible G A r s g L j := by
  apply Classical.byContradiction;intro no
  obtain ⟨u,lim,q⟩ := measure (restrict_cov (range j).2 (Q:=Cost A f e j) (fun _ t => t.1))
  let Y := fun l => l<j ∧ F (g l)
  obtain ⟨w,_,wc⟩ := measure (restrict_cov (range j).2 (Q:=Y) (fun _ t => t.1))
  have rest := (show Count (u+(j-u)) (fun i => i<j) from by
    rw [show u+(j-u)=j by omega];exact range _).split q (fun _ t => t.1)
  have cv : Covered (j-u+w) (Cost A (fun i => f (L-1-i)) (fun l => L-2-e l) j) := by
    apply restrict_cov (rest.2.add wc.2)
    rintro i ⟨hi,off⟩
    have t : e i+1<L := H.S.gaps.mem _ hi
    dsimp only at off
    rw [show L-1-(L-2-e i)=e i+1 by omega] at off
    by_cases left : Cost A f e j i
    · exact .inr ⟨hi,(H.paid i hi).2.2.mpr ⟨left.2,off⟩⟩
    exact .inl ⟨hi,left⟩
  have flip : Ends (fun i => f (L-1-i)) L a b := by
    unfold Ends;dsimp only;rw [Nat.sub_zero,Nat.sub_self]
    exact ends.symm.imp And.symm And.symm
  have l := stiff C H ends ha hb bad (fun t => no ⟨_,_,H,ends,t⟩) high q.2 wc.1
  have z := stiff C (rev H) flip ha hb bad (fun t => no ⟨_,_,rev H,flip,t⟩) high cv wc.1
  omega

#print axioms Track.can_turn
end WildCycles.Track
