import DoubleXVI
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace WildCycles.Finish
open Split
variable {n b c a j k i l u v x y z f g e r w B m D : Nat} {G : Game n}
  {p q s h t : List Nat} {P V J Y A : Nat → Prop} {R : Adj}
variable {M α L v₀ H₀ N : Nat} {H Q X : Nat → Prop} {l₁ l₂ t₁ t₂ : List Nat} {d₀ : Int}
variable {C : Tour n m G.blue} {I : Nat → Prop} {d : Nat}

theorem finishFour (ord : ∀u∈p,P u) (nd : p.Nodup) (sep : Sep P V)
    (incl : ∀z,J z → V z) (al : FullList A s 5) (ma : MatchTo G J A)
    (ok : LastFour G P V J H p) :
    ∃(t : List Nat) (z : Nat),t.length=2 ∧ t.Nodup ∧ (∀z∈t,V z) ∧
       V z ∧ H z ∧ z∉t ∧ Receives G A P (s++(t++p)) 0 z := by
  obtain ⟨t,b,a,c,len,nt,lab,lim,crew,z,vz,hz,off,choice⟩ := ok
  have simple : (t++p).Nodup := List.nodup_append.mpr ⟨nt,nd,by
    rintro u a v b rfl;exact sep _ (ord _ b) (lab _ a)⟩
  refine ⟨t,z,len,nt,lab,vz,hz,off,?_⟩
  rcases choice with jz|⟨x,j,l,hz⟩
  · have abs : z∉t++p := fun h =>
      (List.mem_append.mp h).elim off (fun e => sep _ (ord _ e) vz)
    exact (crew.accept ma simple sep incl al abs jz).lower (by omega)
  exact ((l.realize ma simple sep incl al).receives hz.2).lower (by omega)

theorem Receives.triple (take : Receives G A P p 0 z) (rz : G.red x z)
    (rv : G.red x v) (rb : G.red v b) (ab : A b) : Room G A P ([b,v,x,z]++p) 0 := by
  obtain ⟨u,y,i,f,l,d,e,side,run,lay,pe,score⟩ := take
  have body : Piece G A P ([b,v,x,z]++f) i := by
    refine ⟨b,y,1,i,_,.inl ⟨ab,rfl⟩,side,?_,.refl _,by omega⟩
    exact .push (fun _ => G.rsymm _ _ rb) (.push (fun _ => G.rsymm _ _ rv)
      (.push (fun _ => rz) (.push (fun _ => G.rsymm _ _ e) run)))
  refine ⟨i+d,by omega,(lay.add body).move ?_⟩
  rw [List.append_assoc]
  exact pe.append_left _

theorem Scene.singleQ (o : Scene G A P V Q H p q 5 6 1 3 0) (ab : A b)
    (al : FullList A (b::s) 6)
    (xq : Q x) (vv : V v) (vz : V z) (ne : z≠v)
    (len : t.length=2) (nt : t.Nodup) (sub : ∀u∈t,LeftV V [v] u)
    (off : z∉t) (built : Room G A P ([b,v,x,z]++(s++(t++p))) 0) :
    Has n 15 G.red := by
  have sl := al.length
  have qx := (o.others.exacts _).mpr xq
  have eq := List.perm_cons_erase qx
  have ql := eq.length_eq
  rw [o.others.length,List.length_cons] at ql
  rw [List.eq_nil_of_length_eq_zero (l:=q.erase x) (by omega)] at eq
  cases s with
  | nil => simp at sl
  | cons a r =>
    have pe : (b::a::r).Perm ([a,b]++r) := .swap _ _ _
    have all := al.change pe
    have nd : (z::v::t).Nodup := by
      exact List.nodup_cons.mpr ⟨fun h => (List.mem_cons.mp h).elim ne off,
        List.nodup_cons.mpr ⟨fun hv => (sub _ hv).2 (by simp),nt⟩⟩
    have tv : ∀u∈z::v::t,V u := by
      intro u h
      rcases List.mem_cons.mp h with rfl|e
      · exact vz
      rcases List.mem_cons.mp e with rfl|e
      · exact vv
      exact (sub _ e).1
    refine o.close ((all.exacts a).mp (by simp)) ab all.simple
      (fun _ e => (all.exacts _).mp (List.mem_append.mpr (.inr e))) nd tv
      (by simp only [List.length_cons];omega) ?_ (by simp only [List.length_cons] at *;omega) (by decide)
    intro h hl _
    rw [o.others.length] at hl
    have empty := List.eq_nil_of_length_eq_zero (l:=h) (by omega)
    subst h
    apply built.move
    apply List.perm_iff_count.mpr
    intro w
    have := List.perm_iff_count.mp eq w
    simp only [List.count_cons,List.count_append,List.count_nil] at *
    omega

theorem Prepared.indirect15 (o : Prepared G C A P V Q H p q 5 6 1 3 0 0) :
    Has n 15 G.red := by
  have f := o.data
  obtain ⟨x,qx⟩ := first_at o.qc.1 (by decide)
  obtain ⟨v,hv,ok⟩ := has_extra f.common f.loose (by decide)
  have vv := f.sub _ hv
  have ab : A (mate v) := Classical.byContradiction (fun g => ok ⟨vv,g⟩)
  obtain ⟨l,r⟩ := takeFull f.anchors.1 f.anchors.2
  let s := l.erase (mate v)
  have al : FullList A (mate v::s) 6 := r.change (List.perm_cons_erase ((r.exacts _).mpr ab))
  let U := LeftV V [v]
  let J := Ports U s
  have am : ∀y∈s,A y := fun _ h => (al.exacts _).mp (.tail _ h)
  have sl : FullList (fun z => z∈s) s 5 := by
    have := al.length
    rw [List.length_cons] at this
    exact ⟨by omega,(List.nodup_cons.mp al.simple).2,fun _ => Iff.rfl⟩
  have ma : MatchTo G J (fun z => z∈s) := by
    refine ⟨fun z e => ⟨e.2,?_⟩⟩
    exact (G.pair (f.regions.ba _ (am _ e.2)) (f.regions.bv _ e.1.1) (has_mate _).symm).1
  have cap : Covered 3 (fun z => U z ∧ ¬J z) := by
    apply restrict_cov f.loose
    rintro z ⟨h,no⟩
    refine ⟨h.1,fun az => no ⟨h,?_⟩⟩
    exact (List.mem_cons.mp ((al.exacts _).mpr az)).resolve_left
      (fun e => h.2 (by simp [mate_inj e]))
  have sep : Sep P U := fun _ z h => f.regions.vx _ h.1 (.inr z)
  have incl : ∀z,J z → U z := fun _ z => z.1
  have ord : ∀z∈p,P z := fun _ e => (f.ordinary.exacts _).mp e
  have low : ∀y∈p,DegreeV G U y 2 := fun _ e => shrink (o.low _ (ord _ e)) [v] (by simp)
  have rich : ∃y∈p,DegreeV G U y 3 := by
    obtain ⟨y,py,gone⟩ := has_extra o.pc.1 o.few (by decide)
    by_cases good : DegreeV G V y 4
    · exact ⟨y,(f.ordinary.exacts _).mpr py,shrink good [v] (by simp)⟩
    have pm : P (mate y) := Classical.byContradiction (fun h => gone ⟨py,good,h⟩)
    exact ⟨_,(f.ordinary.exacts _).mpr pm,shrink (o.two y py pm good) [v] (by simp)⟩
  have sup : Picks 5 (fun z => U z ∧ H z) :=
    picks_mono (drop_set (p:=5) f.common (coverList [v]) (by simp))
      (Nat.le_refl _) (fun _ e => ⟨⟨f.sub _ e.1,e.2⟩,e.1⟩)
  have go := endFour f.ordinary.simple ord sep incl cap low f.ordinary.length rich sup
  obtain ⟨t,z,len,nt,sub,vz,hz,off,recv⟩ := finishFour ord f.ordinary.simple sep incl sl ma go
  exact f.singleQ ab al qx vv vz.1 (fun e => vz.2 (by simp [e])) len nt sub off
    ((recv.wider am).triple (f.red _ qx _ hz) (f.red _ qx _ hv)
      (G.pair (f.regions.bv _ vv) (f.regions.ba _ ab) (has_mate v)).1 ab)

#print axioms Finish.finishFour
#print axioms Finish.Scene.singleQ
#print axioms Finish.Prepared.indirect15
end WildCycles.Finish
