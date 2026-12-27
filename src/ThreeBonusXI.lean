import ThreeTestsXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}


theorem counted_three (C : Board (Paint G W) A P V F L p B h a b)
    (H : Frame (Paint G W) A P V F L j f e g) (ends : Ends f L a b)
    (mw : Mates W) (wp : ∀u,W u → P u) (vw : Sep V W) (ha : A a) (hb : A b)
    (bad : ¬Supported G A P V W L (j+1) (j+1) a b)
    (stuck : ¬Fit (Paint G W) A P V F L (j+1) a b)
    (act : Picks 3 (Active G V W g j)) (high : j+2=h)
    (cost : Covered u (Cost A f e j)) (paid : Picks w (fun l => l<j ∧ F (g l))) :
    (p-u)*2+3+w≤B := by
  let T := fun i => Ready A f e L j i ∧ Picks 2 (Offer (Paint G W) V f g j i)
  have ready : Picks (p-u) T := by
    have rr := offers_ready C H ends ha hb cost
    rwa [show h-j=2 by omega] at rr
  have dis := disjoint_offers C H ends stuck
  have stock : Picks ((p-u)*2) (fun v => (F v ∧ ¬Used g j v) ∧ ¬Active G V W g j v) :=
    distinct_supply ready _ (fun _ z => z.2) (fun _ _ h t => dis _ _ h.1 t.1)
     (fun _ h _ a => ⟨⟨open_only C H ends stuck h.1 a,a.2.2⟩,
       distinct_hit C H ends mw wp vw ha hb bad h.1 a⟩)
  have both : Picks ((p-u)*2+3) (fun v => F v ∧ ¬Used g j v) :=
    picks_join stock act (fun _ h z => h.2 z) (fun _ t => t.1)
      (fun _ t => ⟨protected_hit C H ends mw wp vw ha hb bad t,t.2.1⟩)
  have old : Picks w (fun v => F v ∧ Used g j v) := by
    obtain ⟨l,mem,inj⟩ := paid
    exact ⟨fun i => g (l i),fun i hi => ⟨(mem _ hi).2,_,(mem i hi).1,rfl⟩,
      fun i z hi hz h => inj _ _ hi hz (H.S.ways.inj _ _ (mem _ hi).1 (mem _ hz).1 h)⟩
  exact count_le (picks_join both old (fun _ l r => l.2 r.2) (fun _ t => t.1) (fun _ t => t.1)) C.pool


theorem counted_three_both (C : Board (Paint G W) A P V F L p B h a b)
    (H : Frame (Paint G W) A P V F L j f e g) (ends : Ends f L a b)
    (mw : Mates W) (wp : ∀u,W u → P u) (vw : Sep V W) (ha : A a) (hb : A b)
    (act : Picks 3 (Active G V W g j)) (high : j+2=h)
    (num : B+j<2*p+3) :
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
  have l := counted_three C H ends mw wp vw ha hb bad ok act high q.2 wc.1
  have z := counted_three C (rev H) flip mw wp vw ha hb bad ok act high cv wc.1
  omega

#print axioms Track.counted_three_both
theorem three_bonus {E t : Nat}
    (no : ¬ Has n (m+1) G.blue) (ring : ∀v,V v → InTour c v)
    (R : Regions G A V c.Out D) (ac : Count D A) (vc : Count (D+w) V)
    (pc : Count p P) (px : ∀u,P u → c.Out u)
    (ha : A a) (hb : A b) (ne : a≠b) (sz : Count (2*B) W) (mw : Mates W) (wp : ∀v,W v → P v)
    (rich : ∀x,P x → ∀v,A v → G.red x v)
    (ec : Covered E (Unclaimed A V)) (hi : E≤w+q)
    (stock : Picks t (fun x => P x ∧ ¬W x ∧ Picks w (fun v => V v ∧ G.red x v)))
    (ww : 4≤w) (pos : 2≤B) (lim : p<D) (large : 2≤D)
    (order : t+4=w+q) (pq : 2≤q) (len : j=w-4+B) (close : m<3*D) (dense : m<3*(D+w-1-j)) :
    ∃g,Row (fun v => V v ∧ ¬(v=mate a ∨ v=mate b)) j g ∧
      Arc G (fun v => (A v ∨ P v) ∨ Used g j v) (D+p+j) b a := by
  let T := fun v => V v ∧ ¬(v=mate a ∨ v=mate b)
  let N := w-4
  have ap : Sep A P := fun _ h t => R.ax _ h (px _ t)
  have vw : Sep T W := fun _ h t => R.vx _ h.1 (px _ (wp _ t))
  have aw : Sep A W := fun _ h t => ap _ h (wp _ t)
  have wt : ∀v,W v → c.Out v := fun _ z => px _ (wp _ z)
  have pts : Picks (D+w-2) T :=
    drop_set vc.1 ((one_cover (mate a)).add (one_cover (mate b))) (by omega)
  have C := start_board R ac pc px ec a b wp stock
  have pre : Fit (Paint G W) A P T (Unclaimed A V) (D+p) N a b := by
    refine grow C ha hb (base_fit ac.1 pc.1 ap ha hb ne large lim) ?_
    intro i hi
    have le : 3≤w-2-i := by unfold N at hi;omega
    have big := Nat.mul_le_mul_left (t-i) le
    omega
  have gained : Supported G A P T W (D+p) (N+1) (N+1) a b := by
    obtain ⟨f,e,g,H,ends⟩ := pre
    have fresh := drop_set (p:=D+2) pts (used_cov g N) (by unfold N;omega)
    have triple : Picks 3 (Active G T W g N) := by
      apply (pick_or_cover 2 _).resolve_right
      intro two
      have more := drop_set (p:=D) fresh two (by omega)
      obtain ⟨o,h,wo,target,red⟩ := touch no mw wt (first_at sz.1 (by omega))
        (fun _ z => ring _ z.1.1.1) more close
      exact target.2 ⟨target.1.1,target.1.2,o,wo,red⟩
    exact counted_three_both C H ends mw wp vw ha hb triple (by unfold N;omega) (by unfold N;omega)
  obtain ⟨F,fit⟩ := guarded_extra (j:=j) no sz mw wt (ac.sum pc ap) aw wp ha hb
    (fun _ h => ring _ h.1) pts (by omega) (by omega) (by unfold N;omega) (by unfold N;omega) gained
  exact frame_arc fit (by omega) R.ba (fun _ t => R.bv _ t.1)
    (fun _ h => R.bx _ (px _ h)) (fun _ h t => R.av _ h t.1)
    (fun _ h t => R.vx _ t.1 (px _ h)) R.red rich

#print axioms Track.three_bonus
theorem mixed_even {E t : Nat}
    (R : Regions G A V c.Out D) (ac : Count D A) (pc : Count p P) (px : ∀u,P u → c.Out u)
    (ec : Covered E (Unclaimed A V)) (ha : A a) (hb : A b) (ne : a≠b)
    (lim : p<D) (large : 2≤D)
    (mw : Mates W) (wp : ∀v,W v → P v)
    (stock : Picks t (fun x => P x ∧ ¬W x ∧ Picks w (fun v => V v ∧ G.red x v)))
    (more : Picks (E-2) (fun x => P x ∧ ¬W x ∧ Picks (w+1) (fun v => V v ∧ G.red x v)))
    (scale : t+2=w+q) (hi : E≤w+q) (lo : 2≤q) (need : N≤w-2) :
    Guard G A P (fun v => V v ∧ ¬(v=mate a ∨ v=mate b)) W (D+p) N N a b := by
  let T := fun v => V v ∧ ¬(v=mate a ∨ v=mate b)
  have ap : Sep A P := fun _ h t => R.ax _ h (px _ t)
  have C := start_board R ac pc px ec a b wp stock
  have fit : Fit (Paint G W) A P T (Unclaimed A V) (D+p) N a b := by
    have begin0 : Fit (Paint G W) A P T (Unclaimed A V) (D+p) 0 a b :=
      base_fit ac.1 pc.1 ap ha hb ne large lim
    have first : ∀i,i+2≤w-2 → i≤t ∧ i+2≤w-2 ∧ E<(t-i)*(w-2-i)+i := by
      intro i h
      have m := Nat.mul_le_mul_left (t-i) (show 2≤w-2-i by omega)
      omega
    by_cases sm : N≤w-3
    · exact grow C ha hb begin0 (fun i h => first i (by omega))
    have upper := start_board R ac pc px ec a b wp more
    rw [show w+1-2=w-2+1 by omega] at upper
    have prev := grow (j:=N-1) C ha hb begin0 (fun i h => first i (by omega))
    obtain ⟨f,e,g,H,ends⟩ := prev
    rw [show N=N-1+1 by omega]
    apply Classical.byContradiction;intro bad
    have := mixed_jam C H ends ha hb bad upper (by omega)
    omega
  exact unpaint fit mw (fun _ h t => R.vx _ h.1 (px _ (wp _ t)))

#print axioms Track.mixed_even
end WildCycles.Track
