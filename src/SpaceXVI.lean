import SpareXVI
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace WildCycles.Finish
open Split
variable {n b c a j k i l u v x y z f g e r w B m D : Nat} {G : Game n}
  {p q s h t : List Nat} {P V J Y A : Nat → Prop} {R : Adj}
variable {M α L v₀ H₀ N : Nat} {H Q X : Nat → Prop} {l₁ l₂ t₁ t₂ : List Nat} {d₀ : Int}
variable {C : Tour n m G.blue} {I : Nat → Prop} {d : Nat}
open Critical Degree Folds Track

/-- Two indirect assignments can wait until all ordinary operations are
complete. This argument works for either amount of spare ordinary matching. -/
theorem Prepared.spacious (o : Prepared G C A P V Q H p q k D N w M u)
    (W : Window n m k d D g w u) (no : ¬ Has n (m+1) G.blue)
    (eq : r+N+u=g) (budget : i+2+(r-1)=w+r+1)
    (step : i≤w) (gap : w+M+i+2≤D) : Has n (2*k+d) G.red := by
  let J := fun z => V z ∧ A (mate z)
  have f := o.data
  have ord : ∀z∈p,P z := fun _ e => (f.ordinary.exacts _).mp e
  have incl : ∀z,J z → V z := fun _ h => h.1
  have loose : Covered (w+M) (fun z => V z ∧ ¬J z) :=
    restrict_cov f.loose (fun _ z => ⟨z.1,fun v => z.2 ⟨z.1,v⟩⟩)
  have sep : Sep P V := fun _ z h => f.regions.vx _ h (.inr z)
  have sz := f.ordinary.length

  obtain ⟨stock,active,res,perm,count,rich⟩ := o.extract W eq
  have inv := f.ordinary.change perm
  have live : ∀u∈active,P u := fun _ h => ord _ (perm.mem_iff.mpr (List.mem_append.mpr (.inr h)))
  obtain ⟨t,B,fee,c,len,st⟩ := growFull (List.nodup_append.mp inv.simple).2.1 live sep incl
    loose (fun _ z => o.low _ (live _ z)) count o.pairs f.num rich step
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
  have guard : ∀u,A u → mate u∈t++active → u∈s := by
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

  have bal := balances W
  have cap := W.cutoff
  have bound : (v::z::t).length+(m/3+(r-1))≤D+w := by
    simp only [List.length_cons];omega
  let I := FreshIndex C V (v::z::t)
  have pool : Pool (G:=G) C I stock (r-1) := by
    have pool0 := drop_set o.vc.1 (coverList (v::z::t)) bound
    refine ⟨on_positions (c:=C) (fun _ z => o.ring _ z.1) pool0,fun _ e => e.1,?_⟩
    rintro j ⟨_,jv,_⟩ h
    exact sep _ ((inv.exacts _).mp (List.mem_append.mpr (.inl h))) jv
  obtain ⟨add,alen,and0,src,book⟩ := res.roll no pool A
  have av : ∀x∈add,V x ∧ x∉v::z::t := by
    intro x h
    obtain ⟨j,hj,rfl⟩ := src _ h
    exact hj.2
  have full : (add++(v::z::t)).Nodup := List.nodup_append.mpr
    ⟨and0,tn,by rintro x a y b rfl;exact (av _ a).2 b⟩
  have allv : ∀x∈add++(v::z::t),V x := fun _ e =>
    (List.mem_append.mp e).elim (fun h => (av _ h).1) (tv _)
  have := W.reserve
  have leftNum : (add++(v::z::t)).length+(N-1)=k-g := by
    simp only [List.length_cons,List.length_append];omega
  refine f.close hv.2.1 hz.2.1 al.simple mem full allv (by omega) ?_ (by omega) (by omega)
  intro h wh ok
  have piece := ra.stay hv.2.1 hz.2.1 P left right wh ok
  refine ⟨1+((↑s.length-↑B)+(↑(r-1)-2*↑r)),?_,((lay.both book).add piece).move ?_⟩
  · have := res.len
    have := perm.length_eq
    rw [List.length_append] at this
    omega
  apply List.perm_iff_count.mpr
  intro u
  have := List.perm_iff_count.mp perm u
  simp only [List.count_cons,List.count_append,List.count_nil] at *
  omega

#print axioms Finish.Prepared.spacious
end WildCycles.Finish
