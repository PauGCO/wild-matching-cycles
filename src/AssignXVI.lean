import ScreenXVI
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace WildCycles.Finish
open Split
variable {n b c a j k i l u v x y z f g e r w B m D : Nat} {G : Game n}
  {p q s h t : List Nat} {P V J Y A : Nat → Prop} {R : Adj}
variable {M α L v₀ H₀ N : Nat} {H Q X : Nat → Prop} {l₁ l₂ t₁ t₂ : List Nat} {d₀ : Int}
variable {C : Tour n m G.blue} {I : Nat → Prop} {d : Nat}

open Folds Track

def Ports (V : Nat → Prop) (s : List Nat) (z : Nat) := V z ∧ mate z∈s

theorem Scene.ports (o : Scene G A P V Q H p q k D N w M)
    (ch : ChoiceQ G A V Q N M a b x y l₁ l₂) (al : FullList A ([a,b]++s) D) :
    let U := LeftV V (l₁++l₂)
    MatchTo G (Ports U s) (fun z => z∈s) ∧ Covered (w+M) (fun z => U z ∧ ¬Ports U s z) := by
  intro U
  constructor
  · refine ⟨fun z e => ⟨e.2,?_⟩⟩
    have ha := (al.exacts _).mp (List.mem_append.mpr (.inr e.2))
    exact (G.pair (o.regions.ba _ ha) (o.regions.bv _ e.1.1) (has_mate _).symm).1
  apply restrict_cov o.loose
  rintro z ⟨h,fail⟩
  refine ⟨h.1,fun az => ?_⟩
  rcases List.mem_append.mp ((al.exacts _).mpr az) with e|e
  · apply h.2
    simp at e
    rcases e with eq|eq
    · have r : mate a=z := by rw [←eq,mate_back]
      exact List.mem_append.mpr (.inl (r ▸ ch.backL (r.symm ▸ h.1)))
    have r : mate b=z := by rw [←eq,mate_back]
    exact List.mem_append.mpr (.inr (r ▸ ch.backR (r.symm ▸ h.1)))
  exact fail ⟨h,e⟩

theorem Scene.short (o : Scene G A P V Q H p q k D N w M)
    (ch : ChoiceQ G A V Q N M a b x y l₁ l₂)
    (al : FullList A ([a,b]++s) D) (size : D=d+g) (ds : 3≤d)
    (short : p.length+1≤g+(l₁++l₂).length) (big : 5≤k) (room : k≤D) :
    Has n (2*k+d) G.red := by
  let j := p.length+d-1-(l₁++l₂).length
  have bound : (l₁++l₂).length≤2 := by have := ch.two;omega
  have len := o.ordinary.length
  have lt := o.small
  have ineq := al.length
  simp at ineq
  have ge : p.length≤j ∧ j≤s.length := by unfold j;omega
  have sn : ([a,b]++s.take j).Nodup := by
    have sub : ([a,b]++s.take j).Sublist ([a,b]++s) :=
      (List.take_sublist _ _).append_left _
    exact al.simple.sublist sub
  have lab : ∀u∈s.take j,A u := fun _ h => (al.exacts _).mp
    (List.mem_append.mpr (.inr (List.mem_of_mem_take h)))
  have free : Lay G A P p (-↑p.length) := by
    suffices ∀l : List Nat,(∀z∈l,P z) → Lay G A P l (-↑l.length) from
      this p (fun _ z => (o.ordinary.exacts _).mp z)
    intro l
    induction l with
    | nil => intro _;simpa using (Lay.empty (G:=G) (A:=A) (P:=P))
    | cons x l ih =>
      intro e
      rw [show -(↑(x::l).length:Int)= -1+ -↑l.length by simp;omega]
      exact (ih (fun _ z => e _ (.tail _ z))).add (Piece.free G A (e _ (by simp)))
  have sl : (s.take j).length=j := by rw [List.length_take];omega
  have := o.num
  exact o.fixed (t:=[]) ch sn lab (by simp) (by simp) (by simp only [List.length_nil];omega)
    ((Finish.anchors G P lab).both free) (by omega) (by simp only [List.length_nil];unfold j at *;omega) (by omega)

theorem shrink {w' : Nat} (deg : DegreeV G V x w) (t : List Nat) (le : w' + t.length≤w) :
    DegreeV G (LeftV V t) x w' :=
  picks_mono (drop_set (p:=w') deg (coverList t) (by omega)) (Nat.le_refl _)
    (fun _ h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩)

theorem Scene.second (o : Scene G A P V Q H p q k D N w M)
    (ch : ChoiceQ G A V Q N M a b x y l₁ l₂)
    (size : D=d+g) (ds : 3≤d) (big : 5≤k) (room : k≤D) (gap : w+2≤D)
    (rate : w+2*g=k+u) (pg : 1≤g) (base : g<N+u) (pairs : M≤N)
    (low : ∀x∈p,DegreeV G V x w)
    (rich : (M=N ∧ u=0 ∨ N+u=2) → ∃y∈p,DegreeV G V y (w+1)) :
    Has n (2*k+d) G.red := by
  obtain ⟨s,al⟩ := ch.leftovers o.anchors
  by_cases short : p.length+1≤g+(l₁++l₂).length
  · exact o.short ch al size ds short big room
  let α := (l₁++l₂).length
  let U := LeftV V (l₁++l₂)
  let J := Ports U s
  have len := o.ordinary.length
  have lt := o.small
  have np := o.num
  have bound : α≤2 := by unfold α;have := ch.two;omega
  have enough : α≤w := by unfold α;omega
  have sc := al.length
  simp at sc
  obtain ⟨ma,cap⟩ := o.ports ch al
  have sep : Sep P U := fun _ z h => o.regions.vx _ h.1 (.inr z)
  have incl : ∀z,J z → U z := fun _ z => z.1
  have ord : ∀z∈p,P z := fun _ e => (o.ordinary.exacts _).mp e
  have am : ∀z∈s,A z := fun _ e => (al.exacts _).mp (List.mem_append.mpr (.inr e))
  have sl : FullList (fun z => z∈s) s s.length :=
    ⟨rfl,(List.nodup_append.mp al.simple).2.1,fun _ => Iff.rfl⟩
  have sup : Picks (w-α+(D-w)) (fun z => U z ∧ H z) := by
    apply picks_mono (drop_set (p:=w-α+(D-w)) o.common (coverList (l₁++l₂))
      (by unfold α at *;omega)) (Nat.le_refl _)
    exact fun _ e => ⟨⟨o.sub _ e.1,e.2⟩,e.1⟩
  have richer : (M=N ∧ u=0 ∨ N+u=2) → ∃y∈p,DegreeV G U y (w-α+1) := by
    intro cond
    obtain ⟨v,h,dv⟩ := rich cond
    exact ⟨v,h,shrink dv _ (by unfold α at *;omega)⟩
  let i := p.length+1-g-α
  have go := growII (i:=i) (v₀:=N+u-g) (g:=g) (α:=α) (w:=w-α)
    o.ordinary.simple ord sep incl cap (fun _ h => shrink (low _ h) _ (by unfold α at *;omega))
    (by omega) (by omega) pg pairs (by omega) (by omega) richer sup (by omega) ch.two
    (by unfold i α at *;omega)
  rcases go with ⟨t,B,f,c,sz,st⟩|⟨sm,_,t,B,f,c,sz,st,z,vz,hz,off,good⟩
  · have := st.size
    have := st.paid
    have lay := (st.crew.realize ma st.simple sep incl sl).wider am
    refine o.fixed ch al.simple am (List.nodup_append.mp st.simple).1 st.positions ?_
      lay (by omega) ?_ (by omega) <;> unfold i α at * <;> omega
  have := st.size
  have := st.paid
  have recv := (st.receive sep incl sl ma vz off good).wider am
  refine o.change ch al.simple am (List.nodup_append.mp st.simple).1 st.positions ?_
    sm hz vz off recv (by omega) ?_ (by omega) <;> unfold i α at * <;> omega

#print axioms Finish.Scene.ports
#print axioms Finish.Scene.short
#print axioms Finish.Scene.second
end WildCycles.Finish
