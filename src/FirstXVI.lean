import AdvanceXVI
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace WildCycles.Finish
open Split
variable {n b c a j k i l u v x y z f g e r w B m D : Nat} {G : Game n}
  {p q s h t : List Nat} {P V J Y A : Nat → Prop} {R : Adj}

theorem advance_cost (size : b+i=w+u+a) (lim : 2*c≤a) (start : i<w)
    (cost : (b-c)*(w-i)+(b+c-a)*(if c=0 then 0 else 2)≤w+a-i) :
    c=0 ∧ u=0 ∧ w-i=1 := by
  have one := Nat.mul_le_mul_left (b-c) (show 1≤w-i by omega)
  by_cases z : c=0
  · simp [z] at cost one
    by_cases v : w-i=1
    · simp [v] at cost
      omega
    have := Nat.mul_le_mul_left b (show 2≤w-i by omega)
    omega
  rw [if_neg z] at cost
  omega

theorem reachFirst (nd : p.Nodup) (ord : ∀u∈p,P u)
    (cap : Covered w (fun v => V v ∧ ¬J v)) (sep : Sep P V)
    (incl : ∀z,J z → V z) (size : p.length=w+u)
    (low : ∀x∈p,DegreeV G V x w)
    (rich : u=0 → 0<w → ∃y∈p,DegreeV G V y (w+1)) (le : i≤w) :
    Attain G P V J p w i := by
  induction i with
  | zero => exact beginStage G nd ord cap
  | succ i ih =>
    obtain ⟨t,b,a,c,rfl,st⟩ := ih (by omega)
    obtain ⟨d,h,minimal⟩ := st.crew.minimum
    have f := st.alt h
    apply Classical.byContradiction
    intro stop
    have cost := f.crowd (v:=w-t.length) sep incl minimal stop low (by omega)
    have len := f.size
    obtain ⟨rfl,hu,v⟩ := advance_cost (u:=u) (by omega) h.limits.1 le cost
    exact f.breach (v:=1) sep incl stop low (by omega) (by omega) (by omega)
      (rich hu (by omega))

def Cold (G : Game n) (V : Nat → Prop) (p t : List Nat) (x : Nat) :=
   x∈p ∧ ¬Picks 1 (FreeR G V t x)

def Token (G : Game n) (V J : Nat → Prop) (p t : List Nat) (x z : Nat) :=
   OpenR G V J t x z ∨ x=z ∧ Cold G V p t z

theorem sameToken (ord : ∀u∈p,P u) (sep : Sep P V)
    (ne : x≠y) (f : Token G V J p t x z) (g : Token G V J p t y z) :
    OpenR G V J t x z ∧ OpenR G V J t y z := by
  rcases f with f|⟨rfl,h⟩ <;> rcases g with g|⟨rfl,k⟩
  · exact ⟨f,g⟩
  · exact False.elim (sep _ (ord _ k.1) f.1.1)
  · exact False.elim (sep _ (ord _ h.1) g.1.1)
  exact False.elim (ne rfl)

theorem exhaustPick (pk : Picks i P) (cov : Covered k Y) (sub : ∀z,P z → Y z)
    (le : k≤i) (hz : Y z) : P z := by
  apply Classical.byContradiction
  intro neg
  have all := picks_join (W:=Y) pk (unitPick (P:=fun u => u=z) rfl)
    (by rintro _ a rfl;exact neg a) sub (by rintro _ rfl;exact hz)
  have := numBound all cov (fun _ h => h)
  omega

theorem Stage.saturated (st : Stage G P V J p t B b a c) (sep : Sep P V)
    (incl : ∀z,J z → V z) (mn : Least G P V J (t++p) b a c)
    (stop : ¬ Attain G P V J p B (t.length+1))
    (low : ∀x∈p,DegreeV G V x w) (le : t.length≤w)
    (cold : Covered u (fun z => Cold G V p t z ∧ ∃j,Lead G P V J (t++p) b a c z j)) (enough : B+a-t.length+u≤b)
    (af : a≤b) (hz : Plain V J t z) :
    Seen G P V J (OpenR G V J t) (t++p) b a c z := by
  have share : Shared G P V (Token G V J p t) := by
    intro x y z _ _ ne f g
    obtain ⟨l,r⟩ := sameToken st.ordinary sep ne f g
    exact ⟨l.1.1,l.2,r.2⟩
  have block : Block G P V J (Token G V J p t) (t++p) b a :=
    st.noJoin (R:=Token G V J p t) sep stop (fun ne f g => (sameToken st.ordinary sep ne f g).1.1)
  have each : ∀{x j},Lead G P V J (t++p) b a c x j →
      Picks (1+(1-j)*(if c=0 then 0 else 1)) (Token G V J p t x) := by
    intro x j l
    have one : Picks 1 (Token G V J p t x) := by
      by_cases good : Picks 1 (FreeR G V t x)
      · exact picks_mono (st.visible sep stop l good) (by omega) (fun _ f => .inl f)
      exact unitPick (z:=x) (.inr ⟨rfl,st.ord sep l,good⟩)
    by_cases e : c=0
    · simpa [e] using one
    by_cases y : j=0
    · subst j
      have more := (low _ (st.ord sep l)).extra (k:=2) (st.two sep incl mn l (by omega)) (by omega)
      exact picks_mono (st.visible sep stop l more) (by simp [e]) (fun _ f => .inl f)
    simpa [show 1-j=0 by omega] using one
  have count := quota (v:=1) (t:=if c=0 then 0 else 1) (R:=Token G V J p t)
    st.crew st.simple share block each
  obtain ⟨x,j,f,hit⟩ := exhaustPick count (st.left.add cold)
    (by rintro _ ⟨x,j,f,l|⟨rfl,l⟩⟩;exact .inl l.1;exact .inr ⟨l,j,f⟩)
    (by split <;> omega) (.inl hz)
  exact ⟨x,j,f,hit.resolve_right (fun l => sep _ (st.ordinary _ l.2.1) hz.1)⟩

#print axioms Finish.advance_cost
#print axioms Finish.reachFirst
#print axioms Finish.Stage.saturated
end WildCycles.Finish
