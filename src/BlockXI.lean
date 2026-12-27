import FixedXI
set_option autoImplicit false
set_option maxHeartbeats 6200000
namespace WildCycles.Folds
open Split Critical Degree
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}

def Count (k : Nat) (P : Nat → Prop) := Picks k P ∧ Covered k P

theorem Count.single (a : Nat) : Count 1 (fun v => v=a) :=
  ⟨⟨fun _ => a,fun _ _ => rfl,by intro i j hi hj;omega⟩,one_cover _⟩

theorem Count.row (f : Nat → Nat) (r : Row P l f) : Count l (Used f l) :=
  ⟨⟨f,fun _ h => ⟨_,h,rfl⟩,r.inj⟩,used_cov f l⟩

theorem Count.equiv (a : Count k P) (h : ∀u,P u ↔ Q u) : Count k Q := by
  rwa [show Q=P from funext (fun u => propext (h u).symm)]

theorem Count.sum (a : Count i P) (b : Count j Q) (h : Sep P Q) :
    Count (i+j) (fun u => P u ∨ Q u) :=
  ⟨picks_join a.1 b.1 h (fun _ t => .inl t) (fun _ t => .inr t),a.2.add b.2⟩

theorem Count.split (all : Count (a+b) P) (part : Count a Q) (sub : ∀u,Q u → P u) :
    Count b (fun u => P u ∧ ¬Q u) := by
  refine ⟨drop_set all.1 part.2 (by omega),?_⟩
  apply (pick_or_cover _ _).resolve_left;intro over
  have large := picks_join (W:=P) part.1 over (fun _ h t => t.2 h) sub (fun _ h => h.1)
  obtain ⟨v,h,t⟩ := has_extra large all.2 (by omega)
  exact t h

theorem Count.closed (r : Count k P) (same : Count k Q) (sub : ∀u,P u → Q u) :
    ∀u,Q u → P u := fun _ h => all_if_full r.1 sub same.2 h

theorem Trace.back (t : Trace G P a b) : Trace G P b a := by
  obtain ⟨l,⟨len,f,row,bd,first,last,e⟩,cv⟩ := t
  refine ⟨l,⟨len,fun i => f (l-1-i),⟨fun i hi => row.mem _ (by omega),?_⟩,
    fun i hi => bd _ (by omega),by simpa only [Nat.sub_zero] using last,?_,?_⟩,cv⟩
  · intro i j hi hj eq
    have := row.inj (l-1-i) (l-1-j) (by omega) (by omega) eq;omega
  · dsimp only;rw [Nat.sub_self];exact first
  · intro i hi
    have t := e (l-1-(i+1)) (by omega)
    rw [show l-1-(i+1)+1=l-1-i by omega] at t
    exact G.rsymm _ _ t

def Double (g : Nat → Nat) (j v : Nat) := Used g j v ∨ Used g j (mate v)

open Classical in
noncomputable def turn (g : Nat → Nat) (j v : Nat) := if Double g j v then mate v else v

def Atom (g : Nat → Nat) (j v u : Nat) := u=v ∨ u=turn g j v
def Back (g : Nat → Nat) (j v : Nat) := Used g j (mate v)
def Paid (g : Nat → Nat) (j : Nat) (P : Nat → Prop) (v : Nat) := P v ∧ ¬Back g j v
def Stable (g : Nat → Nat) (j : Nat) (P : Nat → Prop) := ∀v,P v → P (turn g j v)

theorem twice (g : Nat → Nat) (j v : Nat) : turn g j (turn g j v)=v := by
  classical
  by_cases h : Double g j v
  · have t : Double g j (mate v) := by unfold Double;rw [mate_back];exact Or.symm h
    simp only [turn,if_pos h,if_pos t,mate_back]
  simp only [turn,if_neg h]

theorem turns (g : Nat → Nat) (j : Nat) {a b : Nat} (h : turn g j a=turn g j b) : a=b := by
  simpa only [twice] using congrArg (turn g j) h

theorem atom_same (g : Nat → Nat) (j v : Nat) : Atom g j v v := .inl rfl
theorem atom_next (g : Nat → Nat) (j v : Nat) : Atom g j v (turn g j v) := .inr rfl

theorem atom_symm (h : Atom g j x y) : Atom g j y x := by
  rcases h with rfl|rfl
  · exact .inl rfl
  exact .inr (twice _ _ _).symm

theorem atom_trans (h : Atom g j x y) (t : Atom g j y z) : Atom g j x z := by
  rcases t with rfl|rfl
  · exact h
  rcases h with rfl|rfl
  · exact .inr rfl
  exact .inl (twice _ _ _)

theorem atom_sep (e : ¬Atom g j x y) : Sep (Atom g j x) (Atom g j y) :=
  fun _ a b => e (atom_trans a (atom_symm b))

theorem atom_stable (g : Nat → Nat) (j v : Nat) : Stable g j (Atom g j v) :=
  fun _ h => atom_trans h (.inr rfl)

theorem stable_atom (s : Stable g j P) (hp : P x) (h : Atom g j x y) : P y := by
  rcases h with rfl|rfl
  · exact hp
  exact s _ hp

theorem away_atom (s : Stable g j P) (no : ¬P x) : Sep P (Atom g j x) :=
  fun _ h t => no (stable_atom s h (atom_symm t))

theorem stable_add (s : Stable g j P) (t : Stable g j Q) : Stable g j (fun v => P v ∨ Q v) :=
  fun v h => h.imp (s v) (t v)

theorem paid_add (s : Count a (Paid g j P)) (t : Count b (Paid g j Q)) (dis : Sep P Q) :
    Count (a+b) (Paid g j (fun u => P u ∨ Q u)) := by
  apply (s.sum t (fun _ h k => dis _ h.1 k.1)).equiv
  intro u;unfold Paid
  exact ⟨by rintro (h|h);exact ⟨.inl h.1,h.2⟩;exact ⟨.inr h.1,h.2⟩,
    by rintro ⟨h|h,t⟩;exact .inl ⟨h,t⟩;exact .inr ⟨h,t⟩⟩

structure Units (G : Game n) (U A : Nat → Prop) (g : Nat → Nat) (j : Nat) : Prop where
  bd : ∀u,U u → u<n
  inside : ∀a,A a → U a
  size : Row (fun v => U v ∧ U (mate v) ∧ ¬A v ∧ ¬A (mate v)) j g
  apart : ∀i l,i<j → l<j → g i≠mate (g l)

namespace Units
variable (B : Units G U A g j)
include B

theorem not_both (h : Used g j x) : ¬Back g j x := by
  obtain ⟨i,hi,rfl⟩ := h
  rintro ⟨l,hl,e⟩
  exact B.apart _ _ hl hi e

theorem inside_double (h : Double g j v) : U v ∧ ¬A v := by
  rcases h with ⟨i,hi,rfl⟩|⟨i,hi,e⟩
  · exact ⟨(B.size.mem _ hi).1,(B.size.mem _ hi).2.2.1⟩
  have t := B.size.mem _ hi
  rw [e,mate_back] at t
  exact ⟨t.2.1,t.2.2.2⟩

theorem move (h : Double g j v) : U (mate v) ∧ ¬A (mate v) := by
  apply B.inside_double
  unfold Double;rw [mate_back];exact Or.symm h

theorem outside_back (h : A v) : ¬Back g j v := fun t => (B.inside_double (.inr t)).2 h

theorem stays (h : A v) : turn g j v=v := by
  exact if_neg (fun t => (B.inside_double t).2 h)

theorem valid (h : U v) : U (turn g j v) := by
  unfold turn;split
  · exact (B.move (by assumption)).1
  exact h

theorem atom_inside (h : U v) : ∀u,Atom g j v u → U u :=
  fun _ t => stable_atom (g:=g) (j:=j) (fun _ q => B.valid q) h t

theorem unit_cost (v : Nat) : Count 1 (Paid g j (Atom g j v)) := by
  classical
  by_cases h : Back g j v
  · have eq : turn g j v=mate v := if_pos (.inr h)
    apply (Count.single (mate v)).equiv
    intro u;unfold Paid Atom;rw [eq]
    constructor
    · rintro rfl;exact ⟨.inr rfl,B.not_both h⟩
    rintro ⟨rfl|rfl,no⟩
    · exact False.elim (no h)
    rfl
  apply (Count.single v).equiv
  intro u;unfold Paid Atom
  constructor
  · rintro rfl;exact ⟨.inl rfl,h⟩
  rintro ⟨e|rfl,no⟩
  · exact e
  unfold turn at no ⊢
  split
  · next t => exact False.elim (no (by
      rw [if_pos t];unfold Back;rw [mate_back];exact (Or.resolve_right t h)))
  rfl

theorem walk (h : U v) : Trace G (Atom g j v) v (turn g j v) := by
  classical
  by_cases same : turn g j v=v
  · rw [same]
    apply (Trace.one (G:=G) (B.bd _ h)).change
    intro u;unfold Atom;rw [same];simp
  have e : turn g j v=mate v := if_pos (Classical.byContradiction (fun h => same (if_neg h)))
  have t := B.bd _ (B.valid h)
  have link := (G.pair (B.bd _ h) t (by rw [e];exact has_mate v)).1
  exact (Trace.one (B.bd _ h)).link (Trace.one t)
    (by rintro _ rfl q;exact same q.symm) link

theorem backs : Count j (Back g j) :=
  ⟨⟨fun i => mate (g i),fun i hi => ⟨i,hi,(mate_back _).symm⟩,
    fun i l hi hl e => B.size.inj _ _ hi hl (mate_inj e)⟩,
    ⟨fun i => mate (g i),by rintro u ⟨i,hi,e⟩;exact ⟨i,hi,by dsimp only;rw [e,mate_back]⟩⟩⟩

theorem raw (c : Count a (Paid g j S)) (all : ∀v,Back g j v → S v) : Count (a+j) S := by
  apply (c.sum B.backs (fun _ h t => h.2 t)).equiv
  intro v
  exact ⟨fun e => e.elim And.left (all _),fun h => by
    by_cases b : Back g j v
    · exact .inr b
    exact .inl ⟨h,b⟩⟩

end Units

#print axioms Folds.Units.walk
#print axioms Folds.Units.unit_cost
end WildCycles.Folds
