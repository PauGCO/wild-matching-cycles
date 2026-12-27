import RailXVI
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace WildCycles.Finish
open Split
variable {n b c a j k i l u v x y z f g e r w B m D : Nat} {G : Game n}
  {p q s h t : List Nat} {P V J Y A : Nat → Prop} {R : Adj}
variable {M α L v₀ H₀ N : Nat} {H Q X : Nat → Prop} {l₁ l₂ t₁ t₂ : List Nat} {d₀ : Int}

open Folds Track

structure ChoiceQ (G : Game n) (A V Q : Nat → Prop) (N M a b x y : Nat)
    (l₁ l₂ : List Nat) : Prop where
  left : A a
  right : A b
  ne : a≠b
  first : Q x
  last : Q y
  diff : x=y → N=1
  start : Tie G V x a l₁
  ender : Tie G V y b l₂
  firstDirect : (l₁++l₂).length<2 → l₁=[]
  two : 2≤(l₁++l₂).length → (l₁++l₂).length=2 ∧ M=0
  backL : V (mate a) → mate a∈l₁
  backR : V (mate b) → mate b∈l₂

theorem chooseLast (pk : Picks N Q) (qx : Q x) (pos : 1≤N) :
    ∃y,Q y ∧ (x=y → N=1) := by
  by_cases sm : N=1
  · exact ⟨x,qx,fun _ => sm⟩
  obtain ⟨y,h,n⟩ := has_extra pk (one_cover x) (by omega)
  exact ⟨y,h,fun e => False.elim (n e.symm)⟩

theorem selectQ (ac : ∀u,A u → u<n) (vc : ∀u,V u → u<n)
    (qc : Picks N Q) (pos : 1≤N) (direct : Picks M (fun a => A a ∧ ¬V (mate a)))
    (off : ∀a,A a → ¬V (mate a) → Q (mate a) ∧ G.red (mate a) a)
    (sup : Picks D H) (sub : ∀z,H z → V z)
    (hit : ∀x,Q x → ∀v,H v → G.red x v)
    (loose : Covered (w+M) (fun z => V z ∧ ¬A (mate z))) (gap : w+2≤D) :
    ∃a b x y l₁ l₂,ChoiceQ G A V Q N M a b x y l₁ l₂ := by
  have indirect : Picks (2-M) (fun z => H z ∧ A (mate z)) := by
    by_cases small : M≤2
    · apply picks_mono (drop_set (p:=2-M) sup loose (by omega)) (Nat.le_refl _)
      exact fun _ h => ⟨h.1,Classical.byContradiction (fun e => h.2 ⟨sub _ h.1,e⟩)⟩
    exact ⟨id,by intro i hi;omega,by intro i j hi;omega⟩
  have make : ∀x,Q x → ∀z,H z ∧ A (mate z) → Tie G V x (mate z) [z] := by
    intro x h z e
    simpa only [mate_back] using Tie.via (x:=x) (a:=mate z) (V:=V) (G:=G)
      (by rw [mate_back];exact sub _ e.1) (by rw [mate_back];exact hit _ h _ e.1)
      (by rw [mate_back];exact (G.pair (vc _ (sub _ e.1)) (ac _ e.2) (has_mate z)).1)
  by_cases big : 2≤M
  · obtain ⟨a,b,ha,hb,ne⟩ := two_points direct big
    obtain ⟨xa,l⟩ := off _ ha.1 ha.2
    obtain ⟨xb,r⟩ := off _ hb.1 hb.2
    exact ⟨_,_,_,_,[],[],ha.1,hb.1,ne,xa,xb,fun e => False.elim (ne (mate_inj e)),
      .direct l,.direct r,by simp,by simp,fun e => False.elim (ha.2 e),fun e => False.elim (hb.2 e)⟩
  by_cases one : M=1
  · obtain ⟨a,ha⟩ := first_at direct (by omega)
    obtain ⟨x,hx⟩ := off _ ha.1 ha.2
    obtain ⟨y,hy,ne⟩ := chooseLast qc x pos
    obtain ⟨z,hz⟩ := first_at indirect (by omega)
    have diff : a≠mate z := fun e => ha.2 (by rw [e,mate_back];exact sub _ hz.1)
    exact ⟨_,_,_,_,[],[z],ha.1,hz.2,diff,x,hy,ne,.direct hx,make y hy z hz,by simp,
      by simp,fun e => False.elim (ha.2 e),by simp [mate_back]⟩
  obtain ⟨x,hx⟩ := first_at qc pos
  obtain ⟨y,hy,ne⟩ := chooseLast qc hx pos
  obtain ⟨z,w,hz,hw,diff⟩ := two_points indirect (by omega)
  exact ⟨_,_,_,_,[z],[w],hz.2,hw.2,fun e => diff (mate_inj e),hx,hy,ne,make x hx z hz,
    make y hy w hw,by simp,by simp;omega,by simp [mate_back],by simp [mate_back]⟩

theorem Tie.list (u : Tie G V x a t) : t.Nodup ∧ ∀z∈t,V z ∧ z=mate a := by
  cases u with
  | direct _ => simp
  | via h _ _ => simp [h]

theorem ChoiceQ.list (u : ChoiceQ G A V Q N M a b x y l₁ l₂) :
    (l₁++l₂).Nodup ∧ ∀z∈l₁++l₂,V z := by
  obtain ⟨f,g⟩ := u.start.list
  obtain ⟨h,k⟩ := u.ender.list
  refine ⟨List.nodup_append.mpr ⟨f,h,?_⟩,fun _ e => (List.mem_append.mp e).elim
    (fun z => (g _ z).1) (fun z => (k _ z).1)⟩
  rintro z l v r rfl
  exact u.ne (mate_inj ((g _ l).2.symm.trans (k _ r).2))

theorem ChoiceQ.leftovers (o : ChoiceQ G A V Q N M a b x y l₁ l₂) (ac : Count D A) :
    ∃s,FullList A ([a,b]++s) D := by
  obtain ⟨t,fl⟩ := takeFull ac.1 ac.2
  obtain ⟨s,pe⟩ := removeSub (s:=t) (show [a,b].Nodup by simp [o.ne]) (by
    intro z h; apply (fl.exacts _).mpr
    simp at h;rcases h with rfl|rfl;exact o.left;exact o.right)
  exact ⟨s,fl.change pe⟩

#print axioms Finish.selectQ
#print axioms Finish.ChoiceQ.leftovers
end WildCycles.Finish
