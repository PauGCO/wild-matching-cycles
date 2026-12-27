import LightXVI
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace WildCycles.Finish
open Split
variable {n b c a j k i l u v x y z f g e r w B m D : Nat} {G : Game n}
  {p q s h t : List Nat} {P V J Y A : Nat → Prop} {R : Adj}
variable {M α Q L v₀ H₀ : Nat} {H : Nat → Prop}

def Useful (G : Game n) (P V J : Nat → Prop) (p t : List Nat) (b a c z : Nat) :=
   J z ∨ Seen G P V J (OpenR G V J t) (t++p) b a c z

theorem Stage.receive (st : Stage G P V J p t B b a c) (sep : Sep P V)
    (incl : ∀z,J z → V z) (al : FullList A s D) (ma : MatchTo G J A)
    (vz : V z) (fresh : z∉t) (good : Useful G P V J p t b a c z) :
    Receives G A P (s++(t++p)) ((D:Int)-b-1) z := by
  rcases good with e|⟨x,j,l,hz⟩
  · exact st.crew.accept ma st.simple sep incl al (fun e => fresh (st.spent sep e vz)) e
  exact ((l.realize ma st.simple sep incl al).receives hz.2).lower (by omega)

theorem Stage.hook (st : Stage G P V J p t B b a c) (sep : Sep P V)
    (incl : ∀z,J z → V z) (mn : Least G P V J (t++p) b a c)
    (stop : ¬ Attain G P V J p B (t.length+1))
    (low : ∀x∈p,DegreeV G V x w) (le : t.length+v=w)
    (supply : Picks (w+H₀) (fun z => V z ∧ H z))
    (lt : B+a-t.length < (b-c)*v+(b+c-a)*(if c=0 then 0 else 2)+(v+H₀)) :
    ∃z,V z ∧ H z ∧ z∉t ∧ Useful G P V J p t b a c z := by
  apply Classical.byContradiction
  intro neg
  have more := drop_set (p:=v+H₀) supply (coverList t) (by omega)
  have both := picks_join (W:=Plain V J t) (st.claim (v:=v) sep incl mn stop low (by omega))
    more (fun z e h => neg ⟨z,h.1.1,h.1.2,h.2,.inr e⟩)
    (by rintro _ ⟨_,_,_,hz⟩;exact hz.1)
    (fun z h => ⟨h.1.1,h.2,fun jz => neg ⟨z,h.1.1,h.1.2,h.2,.inl jz⟩⟩)
  exact Nat.not_lt_of_ge (numBound both st.left (fun _ x => x)) lt

theorem forbidEarly (st : Stage G P V J p t B b a c) (sep : Sep P V)
    (incl : ∀z,J z → V z) (mn : Least G P V J (t++p) b a c)
    (stop : ¬ Attain G P V J p B (t.length+1))
    (low : ∀x∈p,DegreeV G V x w) (le : t.length+v=w)
    (base : v₀+g=Q+u) (pv : 1≤v₀) (pg : 1≤g) (pairs : M≤Q)
    (pool : B=w+α+M) (num : p.length+v₀=w+g+α)
    (rich : (M=Q ∧ u=0 ∨ Q+u=2) → ∃y∈p,DegreeV G V y (w+1))
    (early : v₀<v ∨ (v₀=v ∧ α=2 ∧ M=0)) : False := by
  let L := p.length-t.length
  have shape : L+v₀=g+α+v := by unfold L;omega
  have bl : b=L+a := by have := st.size;unfold L;omega
  have cost := st.crowd (v:=v) sep incl mn stop low (by omega)
  rw [bl,show L+a+c-a=L+c by omega,show B+a-t.length=v+(M+α)+a by omega] at cost
  rcases early with h|⟨eq,rfl,rfl⟩
  · have := earlyCost pg base pv h pairs shape st.crew.limits.1 cost
    obtain ⟨_,_,_,_,_,_,rfl,rfl,_⟩ := this
    exact st.breach (v:=v) sep incl stop low (by omega)
      (by rw [show b=2 by omega];omega) (by omega) (rich (.inl (by omega)))
  have := indirectCost (L:=L) pg (by omega) (v:=v) (q₀:=Q) (u:=u)
    (by omega) (by omega) st.crew.limits.1 cost
  obtain ⟨rfl,_,_,_,rfl⟩ := this
  exact st.breach (v:=1) sep incl stop low (by omega) (by omega) (by omega) (rich (.inr (by omega)))

/-- Either all operations are ordinary or the final one is a single
replacement of a direct wild edge. -/
theorem growII (nd : p.Nodup) (ord : ∀u∈p,P u) (sep : Sep P V)
    (incl : ∀z,J z → V z) (cap : Covered B (fun v => V v ∧ ¬J v))
    (low : ∀x∈p,DegreeV G V x w)
    (base : v₀+g=Q+u) (pv : 1≤v₀) (pg : 1≤g) (pairs : M≤Q)
    (pool : B=w+α+M) (num : p.length+v₀=w+g+α)
    (rich : (M=Q ∧ u=0 ∨ Q+u=2) → ∃y∈p,DegreeV G V y (w+1))
    (supply : Picks (w+H₀) (fun z => V z ∧ H z)) (width : 2≤H₀)
    (book : 2≤α → α=2 ∧ M=0) (target : i+v₀≤w+1) :
    Attain G P V J p B i ∨ (α<2 ∧ i+v₀=w+1 ∧
      ∃t b a c,t.length+1=i ∧ Stage G P V J p t B b a c ∧
         ∃z,V z ∧ H z ∧ z∉t ∧ Useful G P V J p t b a c z) := by
  induction i with
  | zero => exact .inl (beginStage G nd ord cap)
  | succ i ih =>
    rcases ih (by omega) with ok|other
    · obtain ⟨t,b,a,c,rfl,st⟩ := ok
      obtain ⟨d,h,minimal⟩ := st.crew.minimum
      have f := st.alt h
      by_cases good : Attain G P V J p B (t.length+1)
      · exact .inl good
      have fail := forbidEarly (v:=w-t.length) f sep incl minimal good low (by omega)
        base pv pg pairs pool num rich
      have eq : t.length+v₀=w := by apply Classical.byContradiction;intro e;exact fail (.inl (by omega))
      have ht : α<2 := by apply Classical.byContradiction;intro e;exact fail (.inr ⟨by omega,book (by omega)⟩)
      refine .inr ⟨ht,by omega,t,b,a,d,rfl,f,?_⟩
      apply f.hook (v:=v₀) sep incl minimal good low eq supply
      have lt := directCost (α:=α) pg pv base pairs width
      have lim := h.limits
      have len := f.size
      have r : b-d=(g+α)+(a-d) := by omega
      rw [r,Nat.add_mul]
      have := Nat.mul_le_mul_left (a-d) pv
      have extra : d≤(b+d-a)*(if d=0 then 0 else 2) := by split <;> omega
      omega
    omega

#print axioms Finish.Stage.hook
#print axioms Finish.forbidEarly
#print axioms Finish.growII
end WildCycles.Finish
