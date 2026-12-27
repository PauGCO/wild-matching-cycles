import BlockXI
set_option autoImplicit false
set_option maxHeartbeats 6200000
namespace WildCycles.Folds
open Split Critical Degree
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}

variable {I : Nat → Prop} {F : Nat → Nat → Prop}

def Tip (G : Game n) (A P : Nat → Prop) (x : Nat) :=
  A x ∧ ∃y,A y ∧ Trace G P x y

structure Forest (G : Game n) (U A : Nat → Prop) (g : Nat → Nat) (j r t : Nat)
    (I S : Nat → Prop) (F : Nat → Nat → Prop) : Prop where
  roots : Count (r-t) I
  pos : t<r
  within : ∀v,S v → U v
  includes : ∀a,A a → S a
  stable : Stable g j S
  paid : Count (r+t) (Paid g j S)
  paths : ∀i,I i → ∃x,Tip G A (F i) x
  disjoint : ∀i l,I i → I l → i≠l → Sep (F i) (F l)
  union : ∀v,S v ↔ ∃i,I i ∧ F i v

theorem initial (B : Units G U A g j) (ac : Count r A) (pos : 0<r) :
    Forest G U A g j r 0 A A (fun i v => v=i) := by
  refine ⟨ac,pos,B.inside,fun _ h => h,?_,?_,?_,?_,?_⟩
  · intro a h;rw [B.stays h];exact h
  · apply ac.equiv
    intro v;exact ⟨fun h => ⟨h,B.outside_back h⟩,And.left⟩
  · exact fun i hi => ⟨i,hi,i,hi,Trace.one (B.bd _ (B.inside _ hi))⟩
  · exact fun _ _ _ _ ne _ e t => ne (e.symm.trans t)
  intro v;exact ⟨fun h => ⟨v,h,rfl⟩,by rintro ⟨_,h,rfl⟩;exact h⟩

theorem two_roots (size : Count q I) (hi : I i) (hl : I l) (ne : i≠l) : 2≤q := by
  obtain ⟨f,h⟩ := size.2
  obtain ⟨a,ha,ia⟩ := h _ hi
  obtain ⟨b,hb,ib⟩ := h _ hl
  have ab : a≠b := by intro e;exact ne (ia.symm.trans ((congrArg f e).trans ib))
  omega

theorem Forest.merge (B : Units G U A g j) (H : Forest G U A g j r t I S F)
    (hi : I i) (hl : I l) (ne : i≠l) (a : Tip G A (F i) x) (b : Tip G A (F l) y)
    (hv : U v) (fr : ¬S v) (xv : G.red x v) (yv : G.red y (turn g j v)) :
    ∃I S F,Forest G U A g j r (t+1) I S F := by
  classical
  have two := two_roots H.roots hi hl ne
  let J := fun d => I d ∧ d≠l
  let N := fun d w => if d=i then (F i w ∨ Atom g j v w) ∨ F l w else F d w
  have mem : ∀d,I d → ∀w,F d w → S w := fun d h w y => (H.union _).2 ⟨d,h,y⟩
  have avoid := away_atom H.stable fr
  have roots : Count (r-(t+1)) J := by
    have sc : Count (1+(r-(t+1))) I := by rw [show 1+(r-(t+1))=r-t by omega];exact H.roots
    exact sc.split (Count.single l) (by rintro _ rfl;exact hl)
  have joined : ∃z,Tip G A (N i) z := by
    obtain ⟨_,a,aa,li⟩ := a
    obtain ⟨_,b,bb,rl⟩ := b
    have start := (Trace.back li).link (B.walk hv)
      (fun w h => avoid _ (mem _ hi w h)) xv
    have sep : Sep (fun w => F i w ∨ Atom g j v w) (F l) := by
      rintro w (h|h) p
      · exact H.disjoint _ _ hi hl ne w h p
      exact avoid w (mem _ hl w p) h
    refine ⟨a,aa,b,bb,?_⟩
    have endp := start.link rl sep (G.rsymm _ _ yv)
    exact endp.change (by intro w;unfold N;rw [if_pos rfl])
  have left : ∀d,J d → i≠d → Sep (N i) (N d) := by
    intro d hd id w
    unfold N
    rw [if_pos rfl,if_neg (Ne.symm id)]
    rintro ((h|h)|h) p
    · exact H.disjoint _ _ hi hd.1 id w h p
    · exact avoid w (mem _ hd.1 w p) h
    exact H.disjoint _ _ hl hd.1 hd.2.symm w h p
  refine ⟨J,fun w => S w ∨ Atom g j v w,N,roots,by omega,?_,
    fun _ h => .inl (H.includes _ h),stable_add H.stable (atom_stable _ _ _),?_,?_,?_,?_⟩
  · exact fun w h => h.elim (H.within _) (B.atom_inside hv w)
  · rw [←Nat.add_assoc]
    exact paid_add H.paid (B.unit_cost _) avoid
  · intro d hd
    by_cases id : d=i
    · subst d;exact joined
    have := H.paths d hd.1
    rwa [show N d=F d from funext (fun _ => if_neg id)]
  · intro d h hd hh neq
    by_cases a : d=i
    · subst d;exact left h hh neq
    by_cases b : h=i
    · subst h;exact (left d hd neq.symm).flip
    rw [show N d=F d by funext w;exact if_neg a,show N h=F h by funext w;exact if_neg b]
    exact H.disjoint d h hd.1 hh.1 neq
  intro w
  constructor
  · rintro (s|s)
    · obtain ⟨d,h,p⟩ := (H.union _).mp s
      by_cases endp : d=l
      · subst d;exact ⟨i,⟨hi,ne⟩,by unfold N;rw [if_pos rfl];exact .inr p⟩
      refine ⟨d,⟨h,endp⟩,?_⟩
      unfold N;split
      · next eq => subst d;exact .inl (.inl p)
      exact p
    exact ⟨i,⟨hi,ne⟩,by unfold N;rw [if_pos rfl];exact .inl (.inr s)⟩
  rintro ⟨d,h,p⟩
  unfold N at p
  split at p
  · rcases p with (p|p)|p
    · exact .inl (mem _ hi _ p)
    · exact .inr p
    exact .inl (mem _ hl _ p)
  exact .inl (mem _ h.1 _ p)

def Stopped (G : Game n) (U A : Nat → Prop) (g : Nat → Nat) (j : Nat)
    (I S : Nat → Prop) (F : Nat → Nat → Prop) : Prop :=
  ∀i l x y v,I i → I l → i≠l → Tip G A (F i) x → Tip G A (F l) y →
    U v → ¬S v → G.red x v → ¬G.red y (turn g j v)

theorem halt (B : Units G U A g j) (ac : Count r A) (pos : 0<r) :
    ∃t I S F,Forest G U A g j r t I S F ∧ Stopped G U A g j I S F := by
  suffices next : ∀w t,w+t=r → ∀I S F, Forest G U A g j r t I S F →
      ∃u J W Y,Forest G U A g j r u J W Y ∧ Stopped G U A g j J W Y from
    next r 0 rfl _ _ _ (initial B ac pos)
  intro w
  induction w with
  | zero =>
    intro t eq I S F H;have := H.pos;omega
  | succ w ih =>
    intro t eq I S F H
    by_cases stop : Stopped G U A g j I S F
    · exact ⟨_,_,_,_,H,stop⟩
    apply Classical.byContradiction;intro no
    apply stop
    intro i l x y v hi hl ne a b hv fr xv yv
    obtain ⟨J,W,Y,K⟩ := Forest.merge B H hi hl ne a b hv fr xv yv
    exact no (ih (t+1) (by omega) J W Y K)
#print axioms Folds.halt
end WildCycles.Folds
