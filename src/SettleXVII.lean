import StallXVII
set_option autoImplicit false
set_option maxHeartbeats 6500000
namespace WildCycles.Finish
open Split Critical Degree Folds Track
variable {n b c a j k i l u v x y z f g e r w B m D d δ ρ σ T F M α L N : Nat} {G : Game n}
  {p q s h t o l₁ l₂ t₁ t₂ : List Nat} {P V J Y A H Q X U I Z : Nat → Prop} {R : Adj}
  {C : Tour n m G.blue} {d₀ d₁ : Int}

/-- Positions in W are guaranteed usable for one last outside contact. -/
def Supply (G : Game n) (A P W : Nat → Prop) (p : List Nat) (r : Nat) :=
  Room G A P p r ∧ ∀z,W z → Receives G A P p r z

theorem Receives.keep (f0 : Receives G A P p d₀ z) (lay : Lay G A P q d₁) :
    Receives G A P (q++p) (d₀+d₁) z := by
  obtain ⟨x,y,j,l₁,l₂,d₂,hx,sy,run,rest,pe,num⟩ := f0
  refine ⟨_,_,_,_,_,_,hx,sy,run,rest.both lay,?_,by omega⟩
  · apply List.perm_iff_count.mpr
    intro u
    have := List.perm_iff_count.mp pe u
    simp only [List.count_append] at *;omega

theorem Supply.move (h0 : Supply G A P Y p r) (pe : p.Perm q) : Supply G A P Y q r :=
  ⟨h0.1.move pe,fun _ e => (h0.2 _ e).move pe⟩

theorem Supply.add (h0 : Supply G A P Y p r) (piece : Piece G A P q d₀)
    (bound : (k:Int)≤d₀+r) : Supply G A P Y (q++p) k := by
  obtain ⟨d₂,e,lay⟩ := h0.1
  exact ⟨⟨_,by omega,lay.add piece⟩,fun _ h => ((h0.2 _ h).keep (Lay.single piece)).lower (by omega)⟩

def Endgame (G : Game n) (C : Tour n m G.blue) (A P V H : Nat → Prop)
    (a b r : Nat) (s t q p : List Nat) :=
  (r=0 ∧ ∀h : List Nat,h.length+1=q.length → (∀z∈h,H z) →
      Room G A P ([a,b]++t++q++h++s++p) 0) ∨
  ∃Y : Nat → Prop,Adequate G C (FreshIndex C V t) (fun j => Y (C.v j)) ∧
    ∀h : List Nat,h.length+1=q.length → (∀z∈h,H z) →
      Supply G A P Y ([a,b]++t++q++h++s++p) r

theorem Scene.settle (f0 : Scene G A P V Q H p q k D N w M)
    (win : Window n m k d D g w u) (no : ¬Has n (m+1) G.blue)
    (ring : ∀z,V z → InTour C z) (vc : Picks (D+w) V)
    (full : FullList A ([a,b]++s) D)
    (res : Stock G C P r l₁) (pe : p.Perm (l₁++l₂))
    (tn : t.Nodup) (tv : ∀z∈t,V z) (budget : t.length+i+(N-1)=k-g)
    (plan : (i=r-1 ∧ ∀h : List Nat,h.length+1=q.length → (∀z∈h,H z) →
        Room G A P ([a,b]++t++q++h++s++l₂) (2*↑r-i)) ∨
       (i=r ∧ Endgame G C A P V H a b r s t q l₂)) :
    Has n (2*k+d) G.red := by
  have bal := balances win
  have small := f0.small
  have pos := f0.num
  have big := win.big
  have sl := full.length
  simp at sl
  have aa : A a := (full.exacts _).mp (by simp)
  have ab : A b := (full.exacts _).mp (by simp)
  have am : ∀z∈s,A z := fun _ h => (full.exacts _).mp (List.mem_append.mpr (.inr h))
  have pool : Pool (G:=G) C (FreshIndex C V t) l₁ i := by
    have cap := win.cutoff
    have sh := win.shift
    have pm := win.reserve
    have sz := win.unit
    have nz := win.positive
    have room := win.margin
    have reg := win.length
    have lim : t.length+(m/3+i)≤D+w := by
      have := win.split;omega
    refine ⟨on_positions (c:=C) (fun _ z => ring _ z.1)
      (drop_set vc (coverList t) lim),fun _ h => h.1,?_⟩
    intro j h e
    exact f0.regions.vx _ h.2.1 (.inr ((f0.ordinary.exacts _).mp
      (pe.mem_iff.mpr (List.mem_append.mpr (.inl e)))))
  have finish : ∃o : List Nat, o.length=i ∧ o.Nodup ∧ (∀z∈o,V z ∧ z∉t) ∧
      ∀h : List Nat,h.length+1=q.length → (∀z∈h,H z) →
        Room G A P (o++(l₁++([a,b]++t++q++h++s++l₂))) 0 := by
    rcases plan with ⟨rfl,make⟩|⟨rfl,done⟩
    · obtain ⟨o,len,nd,src,lay⟩ := res.roll no pool A
      refine ⟨o,len,nd,?_,?_⟩
      · intro z hz;obtain ⟨_,h,rfl⟩ := src z hz;exact h.2
      intro h lh wh
      obtain ⟨_,cost,other⟩ := make h lh wh
      exact ⟨_,by omega,(lay.both other).move (by simp [List.append_assoc])⟩
    cases i with
    | zero =>
      have empty := List.eq_nil_of_length_eq_zero (show l₁.length=0 by rw [res.len])
      subst l₁
      refine ⟨[],rfl,by simp,by simp,?_⟩
      intro h lh wh
      rcases done with ⟨_,z⟩|⟨_,_,z⟩
      · exact z h lh wh
      exact (z h lh wh).1
    | succ i =>
      obtain ⟨Y,good,make⟩ := done.resolve_left (by omega)
      obtain ⟨o,len,nd,src,build⟩ := res.plan no pool good A
      refine ⟨o,len,nd,?_,?_⟩
      · intro z hz;obtain ⟨_,h,rfl⟩ := src z hz;exact h.2
      intro h lh wh
      exact build _ (make h lh wh).1 (fun _ _ y _ => (make h lh wh).2 _ y)
  obtain ⟨o,len,nd,src,make⟩ := finish
  refine f0.close (t:=o++t) aa ab full.simple am
    (List.nodup_append.mpr ⟨nd,tn,by rintro x h y e rfl;exact (src _ h).2 e⟩)
    (fun _ h => (List.mem_append.mp h).elim (fun e => (src _ e).1) (tv _))
    (by rw [List.length_append];omega) ?_ (by rw [List.length_append];cases win;omega) (by omega)
  intro h lh wh
  apply (make h lh wh).move
  apply List.perm_iff_count.mpr
  intro y
  have := List.perm_iff_count.mp pe y
  simp only [List.count_append] at *
  omega

#print axioms Finish.Scene.settle
end WildCycles.Finish
