import BeforeXVII
set_option autoImplicit false
set_option maxHeartbeats 6500000
namespace WildCycles.Finish
open Split Critical Degree Folds Track
variable {n b c a j k i l u v x y z f g e r w B m D d δ ρ σ T F M α L N : Nat} {G : Game n}
  {p q s h t o l₁ l₂ t₁ t₂ : List Nat} {P V J Y A H Q X U I Z : Nat → Prop} {R : Adj}
  {C : Tour n m G.blue} {d₀ d₁ : Int}
variable {a₁ a₂ x₁ x₂ : Nat} {s₁ s₂ : List Nat}

/-- The extra reserved pair costs two ordinary vertices. For v≥2 the
only possible obstruction is equality at v=2. -/
theorem growReserve (nd : p.Nodup) (ord : ∀u∈p,P u) (sep : Sep P V)
    (incl : ∀z,J z → V z) (cap : Covered (w+α+M) (fun v => V v ∧ ¬J v))
    (low : ∀x∈p,DegreeV G V x w) (sz : p.length+2=w+α+N+u)
    (pm : M≤N) (pos : 1≤N) (book : 1≤α)
    (rich : M=N+u → ∃y∈p,DegreeV G V y (w+1)) (le : i+1≤w) :
    Attain G P V J p (w+α+M) i := by
  induction i with
  | zero => exact beginStage G nd ord cap
  | succ i ih =>
    obtain ⟨t,b,a,c,rfl,st⟩ := ih (by omega)
    obtain ⟨d0,h,mn⟩ := st.crew.minimum
    have f1 := st.alt h
    apply Classical.byContradiction
    intro stop
    have cost := f1.crowd (v:=w-t.length) sep incl mn stop low (by omega)
    have len := f1.size
    have := h.limits
    let L0 := p.length-t.length
    have bl : b=L0+a := by unfold L0;omega
    have shape : L0+2=w-t.length+α+N+u := by unfold L0;omega
    rw [bl,show L0+a+d0-a=L0+d0 by omega,show w+α+M+a-t.length=w-t.length+(α+M)+a by omega] at cost
    have rule := light (by omega) (by omega) h.limits.1 cost
    have := Nat.mul_le_mul_left (L0-1) (show 2≤w-t.length by omega)
    split at rule
    · have eq : d0=0 := by omega
      subst d0
      have := Nat.mul_le_mul_left (a-0) (show 1≤w-t.length-1 by omega)
      rw [Nat.mul_one] at this
      have be : b=2 := by omega
      exact f1.breach (v:=w-t.length) sep incl stop low (by omega)
        (by rw [be];omega) (by omega) (rich (by omega))
    omega

theorem Reserve.finish (f0 : Reserve G C A P V Q H p q l₁ l₂ k D N w M u d g r) :
    Has n (2*k+d) G.red := by
  have eq := f0.eq
  have := f0.count
  obtain ⟨a,b,x,y,z,o,s,bk,_,indirect⟩ := f0.src.book f0.win (by omega)
  let α := (z::o).length
  let U := LeftV V (z::o)
  let J := Ports U s
  have bound : 1≤α ∧ α≤2 := ⟨by unfold α;simp,bk.details.2.2.2.2.1⟩
  have incl : ∀v,J v → U v := fun _ h => h.1
  have sep : Sep P U := fun _ h e => f0.src.data.regions.vx _ e.1 (.inr h)
  obtain ⟨nd,act,_,low,_,rich⟩ := f0.active
  obtain ⟨_,cap,_⟩ := bk.ports f0.src.data
  by_cases start : w=α
  · obtain ⟨_,_,_,_,sz,st⟩ := beginStage G nd act cap
    exact bk.atWidth f0 st (by unfold α at *;omega)
  have att : Attain G P U J l₂ (w+M) (w-α-1) := by
    have le : w-α+α=w := by omega
    rw [show w+M=w-α+α+M by omega]
    refine growReserve (w:=w-α) (α:=α) (M:=M) (N:=N) (u:=u) nd act sep incl
      (by rw [le];exact cap) (fun _ e => shrink (low _ e) _ (by unfold α at *;omega))
      (by omega) (by omega) (by omega) bound.1 ?_ (by omega)
    intro e
    obtain ⟨v,hv,deg⟩ := rich e
    exact ⟨v,hv,shrink deg _ (by unfold α at *;omega)⟩
  obtain ⟨t,B,i,c,h,st⟩ := att
  exact bk.before f0 indirect st (by unfold α at *;omega)

/-- This argument covers both outstanding cases of the local theorem.
The upper bound on the width from the earlier reduction is unnecessary. -/
theorem Prepared.general (f0 : Prepared G C A P V Q H p q k D N w M u)
    (win : Window n m k d D g w u) (no : ¬ Has n (m+1) G.blue) (width : 2≤w)
    (small : N+u≤g) : Has n (2*k+d) G.red := by
  let r := g-(N+u)
  have eq : r+N+u=g := by unfold r;omega
  obtain ⟨l₁,l₂,res,pe,len,rich⟩ := f0.extract win eq
  by_cases pair : ∃x∈l₂,mate x∈l₂
  · obtain ⟨x,hx,hm⟩ := pair
    have ne := (has_mate x).2
    have inv := f0.data.ordinary.change pe
    have act : ∀u∈l₂,P u := fun _ h => (inv.exacts _).mp (List.mem_append.mpr (.inr h))
    obtain ⟨l,pl⟩ := removeSub (s:=l₂) (t:=[x,mate x]) (by simp [ne]) (by
      intro j h;simp at h;rcases h with rfl|rfl;exact hx;exact hm)
    have stock : Stock G C P (r+1) (x::mate x::l₁) :=
      .next (f0.out _ (act _ hx)) (f0.out _ (act _ hm)) (has_mate _)
        (act _ hx) (act _ hm) res
    have perm : p.Perm ((x::mate x::l₁)++l) := by
      apply List.perm_iff_count.mpr;intro j
      have := List.perm_iff_count.mp pe j
      have := List.perm_iff_count.mp pl j
      simp only [List.count_cons,List.count_nil,List.count_append] at *;omega
    exact Reserve.finish ⟨f0,win,no,stock,perm,by omega,by omega,width⟩
  exact f0.minimumPairs win no (by omega) res pe eq (fun _ h e => pair ⟨_,h,e⟩) rich

/-- With width zero and no reserve, use one direct and one indirect
attachment if possible. With two indirect ones omit one spare anchor. -/
theorem Prepared.zeroWidth (f0 : Prepared G C A P V Q H p q k D N w M u)
    (win : Window n m k d D g w u) (zero : w=0) (eq : N+u=g) :
    Has n (2*k+d) G.red := by
  obtain ⟨a,b,x,y,z,l,s,bk,_,direct⟩ := f0.book win (by omega)
  obtain ⟨aa,ab,_,_,lim,_,_⟩ := bk.details
  have ne : a≠b := by have := (List.nodup_append.mp bk.full.simple).1; simpa using this
  have ch : ChoiceQ G A V Q N M b a y x l [z] := by
    refine ⟨ab,aa,ne.symm,bk.last,bk.first,fun h => bk.diff h.symm,bk.right,bk.left,
      ?_,?_,bk.off,?_⟩
    · intro h
      rw [List.length_append,List.length_singleton] at h
      exact List.eq_nil_of_length_eq_zero (by omega)
    · intro h
      simp only [List.length_append,List.length_cons,List.length_nil] at h lim ⊢
      by_cases pos : 0<M
      · rw [direct pos,List.length_nil] at h;omega
      omega
    · intro _
      have hz := bk.left.list.2 z (by simp)
      rw [←hz.2]
      simp
  obtain ⟨a₀,al⟩ := ch.leftovers f0.data.anchors
  have bal := balances win
  have len := f0.data.ordinary.length
  apply f0.data.short ch al win.shift win.short _ win.big win.room
  rw [List.length_append,List.length_singleton]
  omega

/-- The extension is valid over the entire numerical Window, with no
height, width or lower-row restriction beyond its defining inequalities. -/
theorem Prepared.unrestricted (f0 : Prepared G C A P V Q H p q k D N w M u)
    (win : Window n m k d D g w u) (no : ¬ Has n (m+1) G.blue) (le : N+u≤g) :
    Has n (2*k+d) G.red := by
  by_cases wide : 2≤w
  · exact f0.general win no wide le
  have pm := f0.pairs
  have d0 := win.short
  have sh := win.shift
  by_cases eq : N+u=g
  · by_cases z : w=0
    · exact f0.zeroWidth win z eq
    exact f0.spacious (r:=0) (i:=0) win no (by omega) (by omega) (by omega) (by omega)
  exact f0.spacious (r:=g-(N+u)) (i:=w) win no (by omega) (by omega) (by omega) (by omega)

#print axioms Finish.Prepared.zeroWidth
#print axioms Finish.Prepared.unrestricted

#print axioms Finish.growReserve
#print axioms Finish.Reserve.finish
#print axioms Finish.Prepared.general
end WildCycles.Finish
