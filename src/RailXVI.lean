import SecondXVI
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace WildCycles.Finish
open Split
variable {n b c a j k i l u v x y z f g e r w B m D : Nat} {G : Game n}
  {p q s h t : List Nat} {P V J Y A : Nat → Prop} {R : Adj}
variable {M α L v₀ H₀ N : Nat} {H Q X : Nat → Prop} {l₁ l₂ t₁ t₂ : List Nat} {d₀ : Int}

theorem Side.wider {d : Int} (o : Side Y P x d) (sub : ∀u,Y u → A u) : Side A P x d :=
  o.imp (fun e => ⟨sub _ e.1,e.2⟩) id

theorem Lay.wider (o : Lay G Y P p d₀) (sub : ∀u,Y u → A u) : Lay G A P p d₀ := by
  obtain ⟨k,d⟩ := o
  refine ⟨k,?_⟩
  induction d with
  | empty => exact .empty
  | put h _ ih =>
    obtain ⟨_,_,_,_,_,l,r,f,e,z⟩ := h
    exact .put ⟨_,_,_,_,_,l.wider sub,r.wider sub,f,e,z⟩ ih
  | perm _ e ih => exact .perm ih e

theorem Receives.wider (o : Receives G Y P p d₀ z) (sub : ∀u,Y u → A u) :
    Receives G A P p d₀ z := by
  obtain ⟨_,_,_,_,_,_,h,side,run,lay,pe,sco⟩ := o
  exact ⟨_,_,_,_,_,_,h,side.wider sub,run,lay.wider sub,pe,sco⟩

def Rail (G : Game n) (H : Nat → Prop) (q : List Nat) (x y : Nat) :=
   ∀h : List Nat, h.length+1=q.length → (∀z∈h,H z) →
     ∃l,Run (Link G) x l y ∧ l.Perm (h++q)

theorem threadQ (hit : ∀x,Q x → ∀v,H v → G.red x v)
    (qx : Q x) (qy : Q y) (all : ∀z∈q,Q z) :
    Rail G H (x::(q++[y])) x y := by
  induction q generalizing x with
  | nil =>
    rintro (_|⟨a,t⟩) len h
    · simp at len
    have := List.eq_nil_of_length_eq_zero (l:=t) (by simp only [List.length_cons,List.length_append,List.length_nil] at len;omega)
    subst t
    have ha := h a (by simp)
    exact ⟨[x,a,y],.push (fun _ => hit _ qx _ ha)
      (.push (fun _ => G.rsymm _ _ (hit _ qy _ ha)) (.one _)),.swap _ _ _⟩
  | cons u q ih =>
    rintro (_|⟨a,t⟩) len h
    · simp at len
    have qu := all u (by simp)
    have ha := h a (by simp)
    obtain ⟨l,r,pe⟩ := ih qu (fun _ e => all _ (.tail _ e)) t (by simp at len ⊢;omega)
      (fun _ e => h _ (.tail _ e))
    refine ⟨x::a::l,.push (fun _ => hit _ qx _ ha)
      (.push (fun _ => G.rsymm _ _ (hit _ qu _ ha)) r),?_⟩
    apply List.perm_iff_count.mpr
    intro z;have := List.perm_iff_count.mp pe z
    simp only [List.count_cons,List.count_append,List.count_nil] at *
    omega

theorem FullList.change (o : FullList A p k) (pe : p.Perm s) : FullList A s k :=
  ⟨pe.length_eq.symm.trans o.length,pe.nodup o.simple,fun z => pe.mem_iff.symm.trans (o.exacts z)⟩

theorem railQ (hit : ∀x,Q x → ∀v,H v → G.red x v) (full : FullList Q q N)
    (qx : Q x) (qy : Q y) (ne : x=y → N=1) : Rail G H q x y := by
  by_cases eq : x=y
  · subst y
    have len := full.length.trans (ne rfl)
    have pe := List.perm_cons_erase ((full.exacts _).mpr qx)
    have l := pe.length_eq
    rw [List.eq_nil_of_length_eq_zero (l:=q.erase x) (by simp at l;omega)] at pe
    intro h hl _
    rw [List.eq_nil_of_length_eq_zero (l:=h) (by omega)]
    exact ⟨_,.one _,pe.symm⟩
  have sm : [x,y].Nodup := by simp [eq]
  obtain ⟨t,pe⟩ := removeSub sm (s:=q) (by
    intro z h;apply (full.exacts _).mpr
    simp at h;rcases h with rfl|rfl;exact qx;exact qy)
  have f : q.Perm (x::(t++[y])) := pe.trans (.cons x (List.perm_append_comm (l₁:=[y])))
  have all := full.change f
  intro h hl ok
  obtain ⟨l,r,g⟩ := threadQ hit qx qy (q:=t)
    (fun z hz => (all.exacts _).mp (.tail _ (List.mem_append.mpr (.inl hz)))) h
    (by rw [←f.length_eq];exact hl) ok
  exact ⟨l,r,g.trans (f.symm.append_left _)⟩

/-- An end assigned directly or via its anchor's wild mate. -/
inductive Tie (G : Game n) (V : Nat → Prop) (x a : Nat) : List Nat → Prop where
 | direct : G.red x a → Tie G V x a []
 | via : V (mate a) → G.red x (mate a) → G.red (mate a) a → Tie G V x a [mate a]

theorem Tie.append (t : Tie G V y b l₂) (r : Run (Link G) x p y) :
    Run (Link G) x (p++(l₂++[b])) b := by
  cases t with
  | direct h => exact r.concat (fun _ => h) (.one _)
  | via _ e f => exact r.concat (fun _ => e) (.push (fun _ => f) (.one _))

theorem Tie.prepend (t : Tie G V x a l₁) (r : Run (Link G) x p y) :
    Run (Link G) a (a::(l₁++p)) y := by
  cases t with
  | direct h => exact .push (fun _ => G.rsymm _ _ h) r
  | via _ e f => exact .push (fun _ => G.rsymm _ _ f) (.push (fun _ => G.rsymm _ _ e) r)

theorem Rail.stay (ra : Rail G H q x y) (aa : A a) (ab : A b) (P : Nat → Prop)
    (l : Tie G V x a l₁) (r : Tie G V y b l₂)
    (len : h.length+1=q.length) (ok : ∀z∈h,H z) :
    Piece G A P ([a,b]++(l₁++l₂)++q++h) 1 := by
  obtain ⟨t,f,pe⟩ := ra h len ok
  refine ⟨a,b,1,1,_,.inl ⟨aa,rfl⟩,.inl ⟨ab,rfl⟩,l.prepend (r.append f),?_,by decide⟩
  apply List.perm_iff_count.mpr
  intro z;have := List.perm_iff_count.mp pe z
  simp only [List.count_cons,List.count_append,List.count_nil] at *
  omega

theorem Rail.replace (ra : Rail G H q x y) (aa : A a) (ab : A b)
    (r : Tie G V y b l₂) (len : h.length+1=q.length) (ok : ∀z∈h,H z)
    (take : Receives G A P p d₀ z) (red : G.red x z) :
    Room G A P ([a,b]++l₂++q++h++(z::p)) (d₀+2) := by
  obtain ⟨t,f,pe⟩ := ra h len ok
  obtain ⟨u,v,j,s,l,d,e,side,run,lay,pl,score⟩ := take
  have body : Piece G A P (s.reverse++(z::(t++(l₂++[b])))) j := by
    refine ⟨v,b,j,1,_,side,.inl ⟨ab,rfl⟩,(run.turn (flipLink G)).concat
      (x:=z) (fun _ => e) (.push (fun _ => G.rsymm _ _ red) (r.append f)),.refl _,by omega⟩
  refine ⟨_,?_,((lay.add body).add (Piece.anchor G P aa)).move ?_⟩
  · omega
  apply List.perm_iff_count.mpr
  intro w;have := List.perm_iff_count.mp pe w;have := List.perm_iff_count.mp pl w
  simp only [List.count_cons,List.count_append,List.count_nil,List.count_reverse] at *
  omega

#print axioms Finish.railQ
#print axioms Finish.Rail.stay
#print axioms Finish.Rail.replace
end WildCycles.Finish
