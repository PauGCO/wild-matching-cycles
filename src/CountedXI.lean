import DistinctXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}


theorem counted (C : Board (Paint G W) A P V F L p B h a b)
    (H : Frame (Paint G W) A P V F L j f e g) (ends : Ends f L a b)
    (mw : Mates W) (wp : ∀u,W u → P u) (vw : Sep V W) (ha : A a) (hb : A b)
    (bad : ¬Supported G A P V W L (j+1) (j+1) a b)
    (stuck : ¬Fit (Paint G W) A P V F L (j+1) a b)
    (act : Picks 2 (Active G V W g j)) (high : j+2=h)
    (cost : Covered u (Cost A f e j)) (paid : Picks w (fun l => l<j ∧ F (g l))) :
    (p-u)*2+2+w≤B := by
  let T := fun i => Ready A f e L j i ∧ Picks 2 (Offer (Paint G W) V f g j i)
  have ready : Picks (p-u) T := by
    have rr := offers_ready C H ends ha hb cost
    rwa [show h-j=2 by omega] at rr
  have dis := disjoint_offers C H ends stuck
  have stock : Picks ((p-u)*2) (fun v => (F v ∧ ¬Used g j v) ∧ ¬Active G V W g j v) :=
    distinct_supply ready _ (fun _ z => z.2) (fun _ _ h t => dis _ _ h.1 t.1)
     (fun _ h _ a => ⟨⟨open_only C H ends stuck h.1 a,a.2.2⟩,
       distinct_hit C H ends mw wp vw ha hb bad h.1 a⟩)
  have both : Picks ((p-u)*2+2) (fun v => F v ∧ ¬Used g j v) :=
    picks_join stock act (fun _ h z => h.2 z) (fun _ t => t.1)
      (fun _ t => ⟨protected_hit C H ends mw wp vw ha hb bad t,t.2.1⟩)
  have old : Picks w (fun v => F v ∧ Used g j v) := by
    obtain ⟨l,mem,inj⟩ := paid
    exact ⟨fun i => g (l i),fun i hi => ⟨(mem _ hi).2,_,(mem i hi).1,rfl⟩,
      fun i z hi hz h => inj _ _ hi hz (H.S.ways.inj _ _ (mem _ hi).1 (mem _ hz).1 h)⟩
  exact count_le (picks_join both old (fun _ l r => l.2 r.2) (fun _ t => t.1) (fun _ t => t.1)) C.pool


theorem counted_both (C : Board (Paint G W) A P V F L p B h a b)
    (H : Frame (Paint G W) A P V F L j f e g) (ends : Ends f L a b)
    (mw : Mates W) (wp : ∀u,W u → P u) (vw : Sep V W) (ha : A a) (hb : A b)
    (act : Picks 2 (Active G V W g j)) (high : j+2=h)
    (num : B+j<2*p+2) :
    Supported G A P V W L (j+1) (j+1) a b := by
  by_cases ok : Fit (Paint G W) A P V F L (j+1) a b
  · obtain ⟨f,e,g,F,H,ends,save⟩ := unpaint ok mw vw
    exact ⟨f,e,g,F,H,ends,fun i h => ⟨.inl (save _ h).1,fun _ => save _ h⟩⟩
  apply Classical.byContradiction;intro bad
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
  have l := counted C H ends mw wp vw ha hb bad ok act high q.2 wc.1
  have z := counted C (rev H) flip mw wp vw ha hb bad ok act high cv wc.1
  omega

#print axioms Track.counted_both
end WildCycles.Track
