import BalanceXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem spin_last (rf : Row X (j+1) f) (rg : Row U j g) (edges : Links G j f g)
    (hi : i<j) (touch : G.red (f j) (g i)) (free : ¬ Used f (j+1) a) :
    ∃F H, Row X (j+1) F ∧ Row U j H ∧ Links G j F H ∧ F 0=f 0 ∧ F j=f (i+1) ∧
       ¬Used F (j+1) a ∧ (∀v,Used g j v ↔ Used H j v) := by
  let F := reverseV f (i+1) (j+1)
  let H := reverseV g (i+1) j
  refine ⟨F,H,rf.reversal (by omega),rg.reversal (by omega),?_,?_,?_,reverse_free free (by omega),?_⟩
  · intro l hl
    by_cases earlier : l<i
    · simp only [F,H,reverseV,if_neg (show ¬(i+1≤l ∧ l<j+1) by omega),
        if_neg (show ¬(i+1≤l ∧ l<j) by omega),if_neg (show ¬(i+1≤l+1 ∧ l+1<j+1) by omega)]
      exact edges _ hl
    by_cases mid : l=i
    · subst l
      simp only [F,H,reverseV,if_neg (show ¬(i+1≤i ∧ i<j+1) by omega),
        if_neg (show ¬(i+1≤i ∧ i<j) by omega),if_pos (show i+1≤i+1 ∧ i+1<j+1 by omega),
        show i+1+(j+1)-1-(i+1)=j by omega]
      exact ⟨(edges i hi).1,G.rsymm _ _ touch⟩
    obtain ⟨p,q⟩ := edges (i+j-l) (by omega)
    simp only [F,H,reverseV,if_pos (show i+1≤l ∧ l<j+1 by omega),
      if_pos (show i+1≤l ∧ l<j by omega),if_pos (show i+1≤l+1 ∧ l+1<j+1 by omega),
      show i+1+(j+1)-1-l=i+j-l+1 by omega,show i+1+j-1-l=i+j-l by omega,
      show i+1+(j+1)-1-(l+1)=i+j-l by omega]
    exact ⟨G.rsymm _ _ q,G.rsymm _ _ p⟩
  · simp [F,reverseV]
  · unfold F reverseV;rw [if_pos (by omega),show i+1+(j+1)-1-j=i+1 by omega]
  intro v
  constructor
  · rintro ⟨l,hl,rfl⟩
    by_cases lt : l≤i
    · exact ⟨l,hl,by unfold H reverseV;rw [if_neg (by omega)]⟩
    exact ⟨i+j-l,by omega,by unfold H reverseV;rw [if_pos (by omega),show i+1+j-1-(i+j-l)=l by omega]⟩
  rintro ⟨l,hl,rfl⟩;unfold H reverseV;split <;> exact ⟨_,by omega,rfl⟩

theorem jam_all (rf : Row X (j+1) f) (rg : Row U j g) (edges : Links G j f g)
    (ha : X a) (free : ¬ Used f (j+1) a)
    (size : Picks (2*D) U) (cap : ∀u,X u → Covered D (Avoid G U u))
    (short : j<D) (bad : ∀u,X u → u≠f 0 → ¬AP G X U (j+1) (f 0) u)
    (hj : 0<j) :
    Picks D (Avoid G U a) ∧ (∀i,i<j → G.red a (g i) → j+1=D) ∧
    ∀u,Used f (j+1) u → u≠f 0 → Picks D (Avoid G U u) ∧
      (∀v,Used g j v → G.red u v) ∧ ∀v,U v → G.red u v → G.red a v → Used g j v := by
  have stop := bad a ha (fun e => free ⟨0,by omega,e.symm⟩)
  have st : ∀i, i<j → ¬AP G X U (j+1) (f 0) (f (i+1)) :=
    fun i hi => bad _ (rf.mem _ (by omega)) (fun e => by have := rf.inj (i+1) 0 (by omega) (by omega) e;omega)
  have fail : ¬AP G X U (j+1) (f 0) (f j) :=
    bad _ (rf.mem _ (by omega)) (fun e => by have := rf.inj j 0 (by omega) (by omega) e;omega)
  obtain ⟨tight,touch,hit,_⟩ := sharp_arrest rf rg edges ha free size cap short fail stop
  refine ⟨tight,hit,?_⟩
  rintro _ ⟨l,hl,rfl⟩ ne
  have pos : 0<l := Nat.pos_of_ne_zero (fun e => ne (by rw [e]))
  obtain ⟨F,H,rF,rH,es,stt,endF,unused,same⟩ := spin_last rf rg edges (show l-1<j by omega)
    (touch _ (by omega)) free
  rw [show l-1+1=l by omega] at endF
  have ban : ¬AP G X U (j+1) (F 0) (F j) := by rw [stt,endF];exact bad _ (rf.mem _ hl) ne
  have final : ¬AP G X U (j+1) (F 0) a := by rw [stt];exact stop
  obtain ⟨_,ap,_,ft⟩ := sharp_arrest rF rH es ha unused size cap short ban final
  rw [endF] at ft ap
  refine ⟨ft,?_,?_⟩
  · intro v h
    obtain ⟨t,ht,rfl⟩ := (same v).mp h
    exact ap _ ht
  intro v h r q
  apply Classical.byContradiction;intro no
  rw [←endF] at r
  exact final (direct_end rF rH es ha unused h (fun u => no ((same v).mpr u)) r q)
#print axioms Track.jam_all
end WildCycles.Track
