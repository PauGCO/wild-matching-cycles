import ColdXVI
import TopRingXIII
import ReductionXV
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace WildCycles.Finish
open Split
variable {n b c a j k i l u v x y z f g e r w B m D : Nat} {G : Game n}
  {p q s h t : List Nat} {P V J Y A : Nat → Prop} {R : Adj}
variable {C : Tour n m G.blue} {I : Nat → Prop} {d : Nat}

open Critical Degree Folds Track

theorem Stock.stable (res : Stock G C P r q) : ∀u∈q,mate u∈q := by
  induction res with
  | none => simp
  | @next x y r q _ _ pair _ _ _ ih =>
    intro u hu
    have eq := mate_unique (has_mate x) pair
    rcases List.mem_cons.mp hu with rfl|e
    · simp [eq]
    rcases List.mem_cons.mp e with rfl|e
    · rw [←eq,mate_back];simp
    exact .tail _ (.tail _ (ih _ e))

theorem harvest (out : ∀x,P x → C.Out x) (many : Picks r (Later P)) :
    ∃q,Stock G C P r q ∧ q.Nodup ∧ ∀x∈q,P x := by
  induction r generalizing P with
  | zero => exact ⟨[],.none,by simp,by simp⟩
  | succ r ih =>
    obtain ⟨x,hx⟩ := first_at many (by omega)
    let T := fun z => P z ∧ z≠x ∧ z≠mate x
    have next : Picks r (Later T) := by
      apply picks_mono (drop_set (p:=r) many (one_cover x) (by omega)) (Nat.le_refl _)
      rintro y ⟨⟨py,my,lt⟩,ne⟩
      have off : y≠mate x := by
        intro e
        rw [e,mate_back] at lt
        have := hx.2.2
        omega
      exact ⟨⟨py,ne,off⟩,⟨my,fun e => off (by rw [←e,mate_back]),fun e => ne (mate_inj e)⟩,lt⟩
    obtain ⟨q,h,s,sub⟩ := ih (fun _ z => out _ z.1) next
    have widen : ∀{j l},Stock G C T j l → Stock G C P j l := by
      intro j l stk
      induction stk with
      | none => exact .none
      | next o u e a b _ ind => exact .next o u e a.1 b.1 ind
    refine ⟨x::mate x::q,.next (out _ hx.1) (out _ hx.2.1) (has_mate _) hx.1 hx.2.1 (widen h),
      List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨fun z => (sub _ z).2.2 rfl,s⟩⟩,?_⟩
    · exact fun z => (List.mem_cons.mp z).elim (has_mate _).2 (fun z => (sub _ z).2.1 rfl)
    intro u hu
    rcases List.mem_cons.mp hu with rfl|e
    · exact hx.1
    rcases List.mem_cons.mp e with rfl|e
    · exact hx.2.1
    exact (sub _ e).1

theorem residual (xc : Count k C.Out) (many : Picks r (Later C.Out)) (len : 2*r+b=k) :
    ∃q p,Stock G C C.Out r q ∧ FullList C.Out (q++p) k ∧ p.length=b := by
  obtain ⟨q,st,nd,out⟩ := harvest (G:=G) (C:=C) (fun _ h => h) many
  obtain ⟨s,h⟩ := takeFull xc.1 xc.2
  obtain ⟨p,pe⟩ := removeSub nd (s:=s) (fun _ z => (h.exacts _).mpr (out _ z))
  have eq := pe.length_eq.symm.trans h.length
  refine ⟨q,p,st,⟨eq,pe.nodup h.simple,fun _ => pe.mem_iff.symm.trans (h.exacts _)⟩,?_⟩
  rw [List.length_append,st.len] at eq
  omega

theorem minimumRed (sub : ∀v,V v → InTour C v) (vc : Picks (D+w) V)
    (hx : C.Out x) (top : Covered D (Mask G C x)) : DegreeV G V x w := by
  apply picks_mono (drop_set (p:=w) vc (spokes_cov C top) (by omega)) (Nat.le_refl _)
  rintro v ⟨h,no⟩
  obtain ⟨i,hi,rfl⟩ := sub _ h
  exact ⟨h,G.otherwise hx.1 (C.bound _ hi) (hx.2 _ hi) (fun b => no ⟨sub _ h,b⟩)⟩

theorem weakMask (sub : ∀v,V v → InTour C v) (vc : Picks (D+w) V)
    (hx : C.Out x) (top : Covered D (Mask G C x)) (h : ¬DegreeV G V x (w+1)) :
    ¬InTour C (mate x) ∧ Picks D (Mask G C x) := by
  have cap := (pick_or_cover w (fun z => V z ∧ G.red x z)).resolve_left h
  have av : Picks D (Avoid G V x) :=
    picks_mono (drop_set (p:=D) vc cap (by omega)) (Nat.le_refl _)
      (fun _ e => ⟨e.1,fun r => e.2 ⟨e.1,r⟩⟩)
  refine ⟨avoid_mate hx sub top av,?_⟩
  have pts := on_positions (c:=C) (P:=Avoid G V x) (fun _ t => sub _ t.1) av
  exact picks_mono pts (Nat.le_refl _) (fun _ e =>
    ⟨e.1,(G.cover _ _ hx.1 (C.bound _ e.1) (hx.2 _ e.1)).resolve_left e.2.2⟩)

theorem partners (sub : ∀v,V v → InTour C v) (vc : Picks (D+w) V)
    (top : ∀y,C.Out y → Covered D (Mask G C y))
    (no : ¬Has n (m+1) G.blue) (hx : C.Out x) (many : Picks D (Mask G C x))
    (clean : ∀y,C.Out y → Sep (Mask G C y) (Shifted m (Mask G C x)))
    (short : m<3*D) (stk : Stock G C C.Out r q) (out : FullList C.Out (q++p) k) :
    Partner G V p w := by
  intro y hy fail bd
  have oy := (out.exacts y).mp (List.mem_append.mpr (.inr hy))
  obtain ⟨off,pk⟩ := weakMask sub vc oy (top _ oy) fail
  have mo : C.Out (mate y) := ⟨bd,fun i hi e => off ⟨_,hi,e.symm⟩⟩
  refine ⟨(List.mem_append.mp ((out.exacts _).mpr mo)).resolve_left ?_,?_⟩
  · intro hm
    have := stk.stable _ hm
    rw [mate_back] at this
    exact (List.nodup_append.mp out.simple).2.2 _ this _ hy rfl
  apply Classical.byContradiction
  intro weak
  have second := (weakMask sub vc mo (top _ mo) weak).2
  have := pair_capacity no oy mo hx (has_mate _) (clean _ oy) (clean _ mo) pk second many
  omega

#print axioms Finish.harvest
#print axioms Finish.residual
#print axioms Finish.minimumRed
#print axioms Finish.partners
end WildCycles.Finish
