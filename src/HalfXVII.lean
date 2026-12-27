import ReserveXVII
set_option autoImplicit false
set_option maxHeartbeats 6500000
namespace WildCycles.Finish
open Split Critical Degree Folds Track
variable {n b c a j k i l u v x y z f g e r w B m D d δ ρ σ T F M α L N : Nat} {G : Game n}
  {p q s h t o l₁ l₂ t₁ t₂ : List Nat} {P V J Y A H Q X U I Z : Nat → Prop} {R : Adj}
  {C : Tour n m G.blue} {d₀ d₁ : Int}
variable {a₁ a₂ x₁ x₂ : Nat} {s₁ s₂ : List Nat}

structure Half (G : Game n) (A V Q : Nat → Prop) (N D a b x y z : Nat)
    (s : List Nat) : Prop where
  full : FullList A ([a,b]++s) D
  first : Q x
  last : Q y
  diff : x=y → N=1
  left : Tie G V x a [z]

theorem Booking.half (bk : Booking G A V Q N D a b x y z o s) :
    Half G A V Q N D a b x y z s := ⟨bk.full,bk.first,bk.last,bk.diff,bk.left⟩

theorem Booking.reverse (bk : Booking G A V Q N D a b x y z [v] s) :
    Booking G A V Q N D b a y x v [z] s := by
  refine ⟨bk.full.change (List.Perm.swap _ _ _),bk.last,bk.first,fun h => bk.diff h.symm,
    bk.right,bk.left,?_⟩
  have := (bk.left.list.2 z (by simp)).2
  simp [this]

/-- Position v reaches the open exceptional end. After finalising the
internal connectors this becomes an ordinary cap with a longer path. -/
theorem Half.arm (bk : Half G A V Q N D a b x y z s)
    (f0 : Scene G A P V Q H p q k D N w M)
    (hv : H v) (len : h.length+1=q.length) (ok : ∀u∈h,H u) :
    ∃l : List Nat,l.Perm (q++h++[z,a]) ∧ Arm G A P v l 1 := by
  have rail := railQ f0.red f0.others bk.last bk.first (fun e => bk.diff e.symm)
  obtain ⟨t0,run,pe⟩ := rail h len ok
  refine ⟨t0++([z]++[a]),?_,y,a,f0.red _ bk.last _ hv,.inl ⟨(bk.full.exacts _).mp
    (by simp),rfl⟩,bk.left.append run⟩
  exact (pe.trans List.perm_append_comm).append_right _

theorem Half.info (bk : Half G A V Q N D a b x y z s)
    (f0 : Prepared G C A P V Q H p q k D N w M u) (le : M≤D) :
    let U := LeftV V [z]
    let Y := fun v => v∈b::s
    let J := Ports U (b::s)
    V z ∧ (∀v,Y v → A v) ∧ FullList Y (b::s) (D-1) ∧ MatchTo G J Y ∧
    (∀v,Y v → ¬P (mate v)) ∧ Picks (w+M) (fun u => U u ∧ ¬J u) := by
  intro U Y J
  obtain ⟨vz,ez⟩ := bk.left.list.2 z (by simp)
  have f1 := f0.data
  have mem : ∀v,Y v → A v := fun _ h => (bk.full.exacts _).mp (.tail _ h)
  have len := bk.full.length
  simp at len
  refine ⟨vz,mem,⟨by simp;omega,(List.nodup_cons.mp bk.full.simple).2,fun _ => Iff.rfl⟩,
    ⟨fun _ h => ⟨h.2,(G.pair (f1.regions.ba _ (mem _ h.2))
      (f1.regions.bv _ h.1.1) (has_mate _).symm).1⟩⟩,
    fun _ e p0 => f0.iso _ (mem _ e) (.inr p0),?_⟩
  apply picks_mono (f0.plain le) (by omega)
  rintro v ⟨vv,bad⟩
  refine ⟨⟨vv,?_⟩,fun h => bad (mem _ h.2)⟩
  intro h;have eq := List.mem_singleton.mp h
  exact bad (by rw [eq,ez,mate_back];exact (bk.full.exacts _).mp (by simp))

theorem Half.expand (bk : Half G A V Q N D a b x y z s)
    (f0 : Reserve G C A P V Q H p q l₁ l₂ k D N w M u d g r)
    (st : Stage G P (LeftV V [z]) (Plus (Ports (LeftV V [z]) (b::s)) v)
      l₂ t (w+M-1) B i c) (mem : v∈t) (hv : H v)
    (len : h.length+1=q.length) (ok : ∀u∈h,H u) :
    let U := LeftV V [z]
    let J := Plus (Ports U (b::s)) v
    let body := [a,b]++(z::t)++q++h++s++l₂
    Lay G A P body ((D:Int)-B) ∧
    ∀w0,U w0 → w0∉t → Hit G P U J l₂ t B i w0 → Receives G A P body ((D:Int)-B-1) w0 := by
  intro U J body
  have := f0.count
  obtain ⟨_,sub,al,ma,guard,pk⟩ := bk.info f0.src (by omega)
  have sep : Sep P U := fun _ h e => f0.src.data.regions.vx _ e.1 (.inr h)
  have incl : ∀u,Ports U (b::s) u → U u := fun _ h => h.1
  obtain ⟨l,pe,arm⟩ := bk.arm f0.src.data hv len ok
  have must := st.must sep incl ma guard (fun _ x0 y0 => ⟨x0,y0⟩)
    (by rw [show w+M-1+1=w+M by omega];exact pk) mem
  obtain ⟨lay,recv⟩ := st.crew.marked (st.positions _ mem) ma sub sep incl st.simple arm must al
  have mv : ((b::s)++(t++l₂)++l).Perm body := by
    unfold body;apply List.perm_iff_count.mpr;intro j
    have := List.perm_iff_count.mp pe j
    simp only [List.count_cons,List.count_nil,List.count_append] at *
    omega
  rw [show (D:Int)-B=↑(D-1)-↑B+1 by omega]
  refine ⟨lay.move mv,?_⟩
  intro w0 _ off take
  rw [show (↑(D-1):Int)-↑B+1-1=↑(D-1)-↑B by omega]
  apply Receives.move _ mv
  apply recv
  rcases take with ⟨h0,neg⟩|e
  · exact .inl ⟨h0.resolve_right (fun e => off (e.symm ▸ mem)),neg⟩
  exact .inr e

theorem Half.finish (bk : Half G A V Q N D a b x y z s)
    (f0 : Reserve G C A P V Q H p q l₁ l₂ k D N w M u d g r)
    (st : Stage G P (LeftV V [z]) (Plus (Ports (LeftV V [z]) (b::s)) v)
      l₂ t (w+M-1) B i c) (mem : v∈t) (hv : H v)
    (len : t.length+1=w) : Has n (2*k+d) G.red := by
  let U := LeftV V [z]
  let J := Plus (Ports U (b::s)) v
  have := f0.count
  obtain ⟨vz,_⟩ := bk.info f0.src (by omega)
  have incl : ∀u,J u → U u := by
    rintro u (e|rfl)
    · exact e.1
    exact st.positions _ mem
  have tn : (z::t).Nodup := List.nodup_cons.mpr
    ⟨fun e => (st.positions _ e).2 (by simp),(List.nodup_append.mp st.simple).1⟩
  have tv : ∀u∈z::t,V u := by
    intro u h;rcases List.mem_cons.mp h with rfl|e;exact vz;exact (st.positions _ e).1
  by_cases stop : Stopped G P U J l₂ t (w+M-1)
  · have := st.size
    have := st.paid
    have en := (f0.obstruction st incl stop (by simp [len]) (by simp) (by omega)).resolve_right
      (by intro h;have := h.1;omega)
    refine f0.closeLast bk.full tn tv (by simp [len]) en ?_ ?_
    · intro u e off
      simp only [List.mem_cons,not_or] at off;exact ⟨⟨e,by simp [off.1]⟩,off.2⟩
    intro h lh wh
    obtain ⟨lay,recv⟩ := bk.expand f0 st mem hv lh wh
    exact ⟨⟨_,by omega,lay⟩,fun _ e off a0 => (recv _ e off a0).lower (by omega)⟩
  obtain ⟨v0,B0,i0,c0,next,off,vv⟩ := localMove stop
  have := next.size
  have := next.paid
  refine f0.closeMore bk.full (t:=z::v0::t) ?_ ?_ (by simp [len]) ?_
  · have ne : v0≠z := by simpa using vv.2
    exact List.nodup_cons.mpr ⟨by simp [ne.symm,(List.nodup_cons.mp tn).1],
      (List.nodup_append.mp next.simple).1⟩
  · intro j h
    rcases List.mem_cons.mp h with rfl|e;exact vz;exact (next.positions _ e).1
  intro h lh wh
  exact ⟨_,by omega,(bk.expand f0 next (.tail _ mem) hv lh wh).1⟩

#print axioms Finish.Half.finish
end WildCycles.Finish
