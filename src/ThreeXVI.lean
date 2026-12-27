import FifteenXVI
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace WildCycles.Finish
open Split
variable {n b c a j k i l u v x y z f g e r w B m D : Nat} {G : Game n}
  {p q s h t : List Nat} {P V J Y A : Nat → Prop} {R : Adj}
variable {M α L v₀ H₀ N : Nat} {H Q X : Nat → Prop} {l₁ l₂ t₁ t₂ : List Nat} {d₀ : Int}
variable {C : Tour n m G.blue} {I : Nat → Prop} {d : Nat}
open Critical Degree Folds Track

/-- Assignments can be made from a specified sublist of the anchors when
the other anchors have all their mates outside the ordinary construction. -/
theorem Crew.partition (f : Crew G P V J p b a c) (ma : MatchTo G J A)
    (nd : p.Nodup) (sep : Sep P V) (incl : ∀z,J z → V z)
    (lab : ∀z∈s,A z) (guard : ∀z,A z → mate z∈p → z∈s) :
    Lay G A P (s++p) ((s.length:Int)-b) := by
  obtain ⟨t,h,g⟩ := f.place ma nd sep incl
  obtain ⟨l,pe⟩ := removeSub h.simple (s:=s)
    (fun _ z => guard _ (h.labels _ z).1 (h.labels _ z).2)
  have := pe.length_eq
  rw [List.length_append,h.length] at this
  have mem : ∀u∈l,A u := fun _ e => lab _ (pe.mem_iff.mpr (List.mem_append.mpr (.inr e)))
  rw [show (↑s.length:Int)-b=(↑a-↑b)+l.length by omega]
  exact (g.both (anchors G P mem)).move (finishPerm pe p)

/-- Spend a single ordinary position before selecting the attachments. -/
theorem Prepared.three (o : Prepared G C A P V Q H p q k D N w M u)
    (W : Window n m k d D g w u) (target : k-N=g+2)
    (gap : w+M+3≤D) (enough : w+M<(k-N)*w) : Has n (2*k+d) G.red := by
  let J := fun z => V z ∧ A (mate z)
  have f := o.data
  have ord : ∀z∈p,P z := fun _ e => (f.ordinary.exacts _).mp e
  have incl : ∀z,J z → V z := fun _ h => h.1
  have loose : Covered (w+M) (fun z => V z ∧ ¬J z) :=
    restrict_cov f.loose (fun _ z => ⟨z.1,fun v => z.2 ⟨z.1,v⟩⟩)
  have sep : Sep P V := fun _ z h => f.regions.vx _ h (.inr z)
  have sz := f.ordinary.length
  have one : Attain G P V J p (w+M) 1 := by
    apply Classical.byContradiction
    intro stop
    have st : Stage G P V J p [] (w+M) p.length 0 0 :=
      ⟨Crew.bases G V J ord,f.ordinary.simple,by simp,ord,rfl,by simp,by simp,
        restrict_cov loose (fun _ z => ⟨z.1,z.2.2⟩)⟩
    have cost := st.crowd (v:=w) sep incl (fun _ _ => Nat.zero_le _) stop
      (fun _ h => o.low _ (ord _ h)) (by simp)
    simp only [List.length_nil,Nat.sub_zero,Nat.add_zero,sz] at cost
    omega
  obtain ⟨t,B,i,c,len,st⟩ := one
  have pick : Picks 2 (fun z => H z ∧ A (mate z) ∧ z∉t) := by
    apply picks_mono (drop_set (p:=2) f.common (f.loose.add (coverList t)) (by omega)) (Nat.le_refl _)
    exact fun _ h => ⟨h.1,Classical.byContradiction
      (fun e => h.2 (.inl ⟨f.sub _ h.1,e⟩)),fun e => h.2 (.inr e)⟩
  obtain ⟨v,z,hv,hz,ne⟩ := two_points pick (by decide)
  have diff : mate v≠mate z := fun e => ne (mate_inj e)
  obtain ⟨x,qx⟩ := first_at o.qc.1 f.num
  obtain ⟨y,qy,xy⟩ := chooseLast o.qc.1 qx f.num
  have ra := railQ f.red f.others qx qy xy
  have arm : ∀x,Q x → ∀z,H z → A (mate z) → Tie G V x (mate z) [z] := by
    intro x h z e a
    simpa only [mate_back] using Tie.via (x:=x) (a:=mate z) (V:=V) (G:=G)
      (by rw [mate_back];exact f.sub _ e) (by rw [mate_back];exact f.red _ h _ e)
      (by rw [mate_back];exact (G.pair (f.regions.bv _ (f.sub _ e))
        (f.regions.ba _ a) (has_mate z)).1)
  have left := arm _ qx _ hv.1 hv.2.1
  have right := arm _ qy _ hz.1 hz.2.1
  obtain ⟨l,all⟩ := takeFull f.anchors.1 f.anchors.2
  obtain ⟨s,pe⟩ := removeSub (show [mate v,mate z].Nodup by simp [diff]) (s:=l) (by
    intro y h;apply (all.exacts _).mpr;simp at h
    rcases h with rfl|rfl;exact hv.2.1;exact hz.2.1)
  have al := all.change pe
  have mem : ∀u∈s,A u := fun _ e => (al.exacts _).mp (List.mem_append.mpr (.inr e))
  have ma : MatchTo G J A := ⟨fun _ h => ⟨h.2,(G.pair (f.regions.ba _ h.2)
    (f.regions.bv _ h.1) (has_mate _).symm).1⟩⟩
  have guard : ∀u,A u → mate u∈t++p → u∈s := by
    intro y h e
    apply (List.mem_append.mp ((al.exacts _).mpr h)).resolve_left
    intro eq
    simp at eq
    rcases eq with rfl|rfl <;> rw [mate_back] at e
    · exact hv.2.2 (st.spent sep e (f.sub _ hv.1))
    exact hz.2.2 (st.spent sep e (f.sub _ hz.1))
  have lay := st.crew.partition ma st.simple sep incl mem guard
  have tn : (v::z::t).Nodup := List.nodup_cons.mpr
    ⟨fun e => (List.mem_cons.mp e).elim ne hv.2.2,
    List.nodup_cons.mpr ⟨hz.2.2,(List.nodup_append.mp st.simple).1⟩⟩
  have tv : ∀u∈v::z::t,V u := by
    intro y h
    simp only [List.mem_cons] at h
    rcases h with rfl|rfl|e
    · exact f.sub _ hv.1
    · exact f.sub _ hz.1
    exact st.positions _ e
  have sl := al.length
  simp at sl
  have := st.size
  have := st.paid
  have := f.small
  have := f.num
  have := W.positive
  have := W.shift
  have := W.room
  have := W.big
  refine f.close hv.2.1 hz.2.1 al.simple mem tn tv (by simp only [List.length_cons];omega)
    ?_ (by simp only [List.length_cons];omega) (by omega)
  intro h wh ok
  have piece := ra.stay hv.2.1 hz.2.1 P left right wh ok
  refine ⟨1+(↑s.length-↑B),by omega,(lay.add piece).move ?_⟩
  apply List.perm_iff_count.mpr;intro l;simp only [List.count_cons,List.count_append,List.count_nil];omega

#print axioms Finish.Crew.partition
#print axioms Finish.Prepared.three
end WildCycles.Finish
