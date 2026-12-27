import AssignXVI
import ReductionXV
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace WildCycles.Finish
open Split
variable {n b c a j k i l u v x y z f g e r w B m D : Nat} {G : Game n}
  {p q s h t : List Nat} {P V J Y A : Nat → Prop} {R : Adj}
variable {M α L v₀ H₀ N : Nat} {H Q X : Nat → Prop} {l₁ l₂ t₁ t₂ : List Nat} {d₀ : Int}
variable {C : Tour n m G.blue} {I : Nat → Prop} {d : Nat}

open Degree Folds

/-- A weak ordinary vertex either belongs to an ordinary pair with a rich
partner or is paid for by a nonanchored exception or the singleton. -/
theorem weakCovered (par : n%2=u) (qc : Count N Q) (pc : ∀y,P y → C.Out y)
    (part : ∀y,C.Out y → Q y ∨ P y) (ap : Sep A P)
    (mc : Count M (fun a => A a ∧ ¬V (mate a)))
    (link : ∀a,A a → ¬V (mate a) → Q (mate a))
    (off : ∀y,P y → ¬DegreeV G V y (w+1) → ¬InTour C (mate y))
    (away : ∀y,Q y → ¬V y) (le : M≤N) :
    Covered (N-M+u) (fun y => P y ∧ ¬DegreeV G V y (w+1) ∧ ¬P (mate y)) := by
  let T := fun y => Q y ∧ A (mate y)
  have tc : Count M T := by
    constructor
    · obtain ⟨f,mem,inj⟩ := mc.1
      refine ⟨fun i => mate (f i),?_,fun i j hi hj e => inj _ _ hi hj (mate_inj e)⟩
      intro i hi
      have h := mem i hi
      exact ⟨link _ h.1 h.2,by rw [mate_back];exact h.1⟩
    exact restrict_cov (mc.2.map mate)
      (fun z h => ⟨_,⟨h.2,by rw [mate_back];exact away _ h.1⟩,mate_back z⟩)
  have rem := (show Count (M+(N-M)) Q by rwa [show M+(N-M)=N by omega]).split tc
    (fun _ z => z.1)
  have single : Covered u (fun y => y<n ∧ ¬mate y<n) := by
    refine ⟨fun _ => n-1,?_⟩
    rintro y ⟨hy,h⟩
    unfold mate at h
    exact ⟨0,by split at h <;> omega,by change n-1=y;split at h <;> omega⟩
  apply restrict_cov ((rem.2.map mate).add single)
  rintro y ⟨py,weak,neg⟩
  by_cases b : mate y<n
  · have hy : C.Out (mate y) := ⟨b,fun i hi e => off _ py weak ⟨_,hi,e.symm⟩⟩
    exact .inl ⟨mate y,⟨(part _ hy).resolve_right neg,
       fun h => ap _ (by rw [←mate_back y];exact h.2) py⟩,mate_back y⟩
  exact .inr ⟨(pc _ py).1,b⟩

theorem richOrdinary (pc : Count (k-N) P)
    (bound : Covered (N-M+u) (fun y => P y ∧ ¬DegreeV G V y (w+1) ∧ ¬P (mate y)))
    (two : ∀y,P y → P (mate y) → ¬DegreeV G V y (w+1) → DegreeV G V (mate y) (w+1))
    (full : FullList P p (k-N)) (big : 4≤k) (small : N<k) (pay : k=4 → u=0 → 0<M)
    (cond : M=N ∧ u=0 ∨ N+u=2) : ∃y∈p,DegreeV G V y (w+1) := by
  apply Classical.byContradiction
  intro neg
  have weak : ∀y,P y → ¬DegreeV G V y (w+1) :=
    fun y z h => neg ⟨y,(full.exacts _).mpr z,h⟩
  have := numBound pc.1 bound (fun _ h =>
    ⟨h,weak _ h,fun a => weak _ a (two _ h a (weak _ h))⟩)
  omega

structure Prepared (G : Game n) (C : Tour n m G.blue) (A P V Q H : Nat → Prop)
    (p q : List Nat) (k D N w M u : Nat) : Prop where
  data : Scene G A P V Q H p q k D N w M
  pairs : M≤N
  off : ∀a,A a → ¬V (mate a) → Q (mate a) ∧ G.red (mate a) a
  direct : Count M (fun a => A a ∧ ¬V (mate a))
  pc : Count (k-N) P
  out : ∀y,P y → C.Out y
  qc : Count N Q
  iso : ∀a,A a → ¬(A (mate a) ∨ P (mate a))
  low : ∀y,P y → DegreeV G V y w
  few : Covered (N-M+u) (fun y => P y ∧ ¬DegreeV G V y (w+1) ∧ ¬P (mate y))
  two : ∀y,P y → P (mate y) → ¬DegreeV G V y (w+1) → DegreeV G V (mate y) (w+1)
  ring : ∀v,V v → InTour C v
  vc : Count (D+w) V

theorem Prepared.second (o : Prepared G C A P V Q H p q k D N w M u)
    (W : Window n m k d D g w u) (base : g<N+u) : Has n (2*k+d) G.red := by
  have f := o.data
  obtain ⟨a,b,x,y,l₁,l₂,ch⟩ := selectQ f.regions.ba f.regions.bv o.qc.1 f.num o.direct.1
    o.off f.common f.sub f.red f.loose W.margin
  exact f.second ch W.shift W.short W.big W.room W.margin (balances W).1
    W.positive base o.pairs (fun _ z => o.low _ ((f.ordinary.exacts _).mp z))
    (fun short => richOrdinary o.pc o.few o.two f.ordinary W.big f.small (by
       intro ke ue
       have away : ¬V (mate a) := by
         intro h
         have z := ch.backL h
         rw [ch.firstDirect (short ke ue)] at z
         exact List.not_mem_nil z
       obtain ⟨_,bound⟩ := o.direct.2
       obtain ⟨i,hi,_⟩ := bound a ⟨ch.left,away⟩
       omega))

end WildCycles.Finish
