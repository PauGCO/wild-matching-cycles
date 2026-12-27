import ThreeXVI
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace WildCycles.Finish
open Split
variable {n b c a j k i l u v x y z f g e r w B m D : Nat} {G : Game n}
  {p q s h t : List Nat} {P V J Y A : Nat → Prop} {R : Adj}
variable {M α L v₀ H₀ N : Nat} {H Q X : Nat → Prop} {l₁ l₂ t₁ t₂ : List Nat} {d₀ : Int}
variable {C : Tour n m G.blue} {I : Nat → Prop} {d : Nat}
open Critical Degree Folds Track

/-- Start with exactly g-u-q reserved pairs. The ordinary vertices can
always absorb w positions if we have not booked any exceptional attachments. -/
theorem growFull (nd : p.Nodup) (ord : ∀u∈p,P u) (sep : Sep P V)
    (incl : ∀z,J z → V z) (cap : Covered (w+M) (fun v => V v ∧ ¬J v))
    (low : ∀x∈p,DegreeV G V x w) (sz : p.length=w+N+u) (pm : M≤N) (pos : 1≤N)
    (rich : M=N+u → ∃y∈p,DegreeV G V y (w+1)) (le : i≤w) :
    Attain G P V J p (w+M) i := by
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
    let L := p.length-t.length
    have bl : b=L+a := by unfold L;omega
    have shape : L=N+u+0+(w-t.length) := by unfold L;omega
    rw [bl,show L+a+d-a=L+d by omega,show w+M+a-t.length=w-t.length+(M+0)+a by omega] at cost
    have p0 := thirdCost (F:=N+u) (α:=0) (by omega) (by omega) (by omega) shape h.limits.1 cost
    obtain ⟨e,z,rfl,_⟩ := p0
    exact f.breach (v:=1) sep incl stop low (by omega) (by omega) (by omega) (rich e)

theorem Prepared.extract (o : Prepared G C A P V Q H p q k D N w M u)
    (W : Window n m k d D g w u) (eq : B+N+u=g) :
    ∃r l : List Nat,Stock G C P B r ∧ p.Perm (r++l) ∧ l.length=w+N+u ∧
      (M=N+u → ∃y∈l,DegreeV G V y (w+1)) := by
  have f := o.data
  have bd : ∀z,A z ∨ P z → z<2*((n+1)/2) := by
    intro z h
    have : z<n := h.elim (f.regions.ba _) (fun t => (o.out _ t).1)
    omega
  have size := f.ordinary.length
  have gt := f.small
  have pos := f.num
  have bal := balances W
  have shift := W.shift
  have many := pair_stock (j:=B) f.anchors.1 o.pc.1 (fun _ z h => f.regions.ax _ z (.inr h))
    bd o.iso (by omega)
  obtain ⟨r,res,nd,src⟩ := harvest o.out many
  obtain ⟨l,pe⟩ := removeSub nd (s:=p) (fun _ t => (f.ordinary.exacts _).mpr (src _ t))
  have count := pe.length_eq
  rw [List.length_append,res.len] at count
  have len : l.length=w+N+u := by omega
  refine ⟨r,l,res,pe,len,?_⟩
  intro tie
  have all := f.ordinary.change pe
  have le := o.pairs
  have ad : ∀x∈l,P x := fun _ h => (all.exacts _).mp (List.mem_append.mpr (.inr h))
  have rich : ∃x,x∈l := by
    cases l with
    | nil => simp at len;omega
    | cons h t => exact ⟨h,by simp⟩
  obtain ⟨x,hx⟩ := rich
  by_cases good : DegreeV G V x (w+1)
  · exact ⟨x,hx,good⟩
  have px := ad _ hx
  have pm : P (mate x) := by
    apply Classical.byContradiction
    intro neg
    obtain ⟨_,cov⟩ := o.few
    obtain ⟨_,a,_⟩ := cov _ ⟨px,good,neg⟩
    omega
  refine ⟨_,(List.mem_append.mp ((all.exacts _).mpr pm)).resolve_left ?_,o.two _ px pm good⟩
  intro t
  have := res.stable _ t
  rw [mate_back] at this
  exact (List.nodup_append.mp all.simple).2.2 _ this _ hx rfl

theorem Stock.roll (res : Stock G C P B q) (no : ¬ Has n (m+1) G.blue)
    (pool : Pool (G:=G) C I q (B-1)) (A : Nat → Prop) :
    ∃t : List Nat,t.length=B-1 ∧ t.Nodup ∧ (∀z∈t,∃i,I i ∧ C.v i=z) ∧
      Lay G A P (t++q) ((↑(B-1):Int)-2*B) := by
  cases res with
  | none => exact ⟨[],rfl,by simp,by simp,by simpa using (Lay.empty (G:=G) (A:=A) (P:=P))⟩
  | @next x y r q hx hy pair px py rest =>
    have first := Ready.fresh G C A hx hy pair px py
    have pe : (x::y::q).Perm (q++[x,y]) := List.perm_append_comm (l₁:=[x,y])
    obtain ⟨t,len,nd,src,_,g,_⟩ := first.grow (k:=0) no rest (pool.move pe)
    refine ⟨t,len,nd,src,?_⟩
    rw [show (↑(r+1-1):Int)-2*↑(r+1)= -2-r by omega]
    exact g.seal.move (pe.symm.append_left _)

#print axioms Finish.growFull
#print axioms Finish.Prepared.extract
#print axioms Finish.Stock.roll
end WildCycles.Finish
