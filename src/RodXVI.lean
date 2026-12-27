import ResolveXVI
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace WildCycles.Finish
open Split
variable {n b c a j k i l u v x y z f g e t r w : Nat} {G : Game n}
  {p q s h : List Nat} {P V J : Nat → Prop} {E : Adj}

/-- The recorded path stops at a J-position. Its matched anchor is restored
only at realization. The vertex labels used here are actual game labels. -/
def Alt (G : Game n) (P V : Nat → Prop) (x y : Nat) :=
  G.red x y ∧ ((P x ∧ V y) ∨ (V x ∧ P y))

def Tip (P J : Nat → Prop) (x i : Nat) :=
  (P x ∧ i=0) ∨ (J x ∧ i=1)

theorem Tip.lim (h : Tip P J x i) : i≤1 := by unfold Tip at h;omega
theorem Tip.base (h : Tip P J x 0) : P x := by rcases h with a|a;exact a.1;omega
theorem Tip.cap (h : Tip P J x 1) : J x := by rcases h with a|a;omega;exact a.1

theorem alt_symm (G : Game n) (P V : Nat → Prop) : ∀u v,Alt G P V u v → Alt G P V v u := by
  rintro u v ⟨red,h|h⟩
  · exact ⟨G.rsymm _ _ red,.inr h.symm⟩
  exact ⟨G.rsymm _ _ red,.inl h.symm⟩

theorem Run.memR (t : Run E x p y) : y∈p := by
  induction t with
  | one => simp
  | push _ _ ih => exact List.mem_cons_of_mem _ ih

theorem Run.successor (t : Run E x p y) (eq : p=q++u::v::s) : E u v := by
  induction t generalizing q with
  | one => have := congrArg List.length eq;simp only [List.length_cons,List.length_append,List.length_nil] at this;omega
  | @push a b c r link walk ih =>
    cases q with
    | nil =>
      obtain ⟨_,rfl⟩ := walk.head
      simp only [List.nil_append,List.cons.injEq] at eq
      obtain ⟨rfl,rfl,_⟩ := eq
      exact link
    | cons h q =>
      exact ih (List.cons.inj eq).2

structure Rod (G : Game n) (P V J : Nat → Prop) (p : List Nat) (x y i j : Nat) : Prop where
  left : Tip P J x i
  right : Tip P J y j
  walk : Run (Alt G P V) x p y
  real : ∃u∈p,P u

theorem Rod.back (a0 : Rod G P V J p x y i j) :
    Rod G P V J p.reverse y x j i := by
  obtain ⟨u,h,k⟩ := a0.real
  exact ⟨a0.right,a0.left,a0.walk.turn (alt_symm G P V),u,by simpa using h,k⟩

theorem Rod.base (G : Game n) (V J : Nat → Prop) (px : P x) :
    Rod G P V J [x] x x 0 0 :=
  ⟨.inl ⟨px,rfl⟩,.inl ⟨px,rfl⟩,.one _,x,by simp,px⟩

theorem Rod.pin (t : Rod G P V J p x y 0 j) (vz : V z) (jz : J z)
    (red : G.red x z) : Rod G P V J (z::p) z y 1 j :=
  ⟨.inr ⟨jz,rfl⟩,t.right,.push ⟨G.rsymm _ _ red,.inr ⟨vz,t.left.base⟩⟩ t.walk,
   x,List.mem_cons_of_mem _ t.walk.memL,t.left.base⟩

theorem Rod.splice (t : Rod G P V J p x y 0 j) (a0 : Rod G P V J q u v 0 i)
    (vz : V z) (l : G.red x z) (r : G.red u z) :
    Rod G P V J (p.reverse++z::q) y v j i := by
  refine ⟨t.right,a0.right,?_,x,List.mem_append.mpr (.inl t.back.walk.memR),t.left.base⟩
  · exact t.back.walk.concat (x:=z) ⟨l,.inl ⟨t.left.base,vz⟩⟩
      (.push ⟨G.rsymm _ _ r,.inr ⟨vz,a0.left.base⟩⟩ a0.walk)

theorem Rod.unpin (t : Rod G P V J p x y 1 j) (sep : Sep P V)
    (inside : ∀z,J z → V z) : ∃q a,p=x::q ∧ Rod G P V J q a y 0 j := by
  have bad : ¬P x := fun b => sep x b (inside x t.left.cap)
  obtain ⟨z,hz,bz⟩ := t.real
  have run := t.walk
  cases run with
  | one =>
    simp at hz
    exact False.elim (bad (hz ▸ bz))
  | @push _ a _ q e g =>
    have pa := (e.2.resolve_left (fun h => bad h.1)).2
    exact ⟨q,a,rfl,.inl ⟨pa,rfl⟩,t.right,g,a,g.memL,pa⟩

theorem Rod.ne (t : Rod G P V J p x y 1 j) (nd : p.Nodup)
    (sep : Sep P V) (inside : ∀z,J z → V z) : x≠y := by
  obtain ⟨q,a,rfl,b⟩ := t.unpin sep inside
  exact fun h => (List.nodup_cons.mp nd).1 (h.symm ▸ b.walk.memR)

/-- N paths, a occupied sides, c doubly occupied paths. -/
inductive Crew (G : Game n) (P V J : Nat → Prop) : List Nat → Nat → Nat → Nat → Prop where
 | nil : Crew G P V J [] 0 0 0
 | push {p q x y i j b a c} : Rod G P V J p x y i j → Crew G P V J q b a c →
      Crew G P V J (p++q) (b+1) (a+i+j) (c+min i j)
 | perm {p q b a c} : Crew G P V J p b a c → p.Perm q → Crew G P V J q b a c

theorem Crew.limits (h : Crew G P V J p b a c) :
    2*c≤a ∧ a≤b+c ∧ c≤b := by
  induction h with
  | nil => simp
  | push rod _ ih => have := rod.left.lim;have := rod.right.lim;omega
  | perm _ _ ih => exact ih

theorem Crew.casesAt (h : Crew G P V J p b a c) (mem : u∈p) :
    ∃f g x y i j B D K,p.Perm (f++g) ∧ u∈f ∧ Rod G P V J f x y i j ∧
     Crew G P V J g B D K ∧ b=B+1 ∧ a=D+i+j ∧ c=K+min i j := by
  induction h with
  | nil => simp at mem
  | @push r l z t d e b a c rod crew ih =>
    rcases List.mem_append.mp mem with v|v
    · exact ⟨_,_,_,_,_,_,_,_,_,.refl _,v,rod,crew,rfl,rfl,rfl⟩
    obtain ⟨f,g,x,y,i,j,B,D,K,w,t0,h0,h1,q1,q2,q3⟩ := ih v
    exact ⟨f,r++g,_,_,_,_,_,_,_,(w.append_left r).trans (List.perm_append_comm_assoc _ _ _),
      t0,h0,.push rod h1,by omega,by omega,by omega⟩
  | perm _ e ih =>
    obtain ⟨_,_,_,_,_,_,_,_,_,w,t0,h0,h1,q1,q2,q3⟩ := ih (e.mem_iff.mpr mem)
    exact ⟨_,_,_,_,_,_,_,_,_,e.symm.trans w,t0,h0,h1,q1,q2,q3⟩

theorem Crew.extract (h : Crew G P V J p b a c)
    (yes : i=0 ∧ b+c>a ∨ i=1 ∧ 0<c) :
    ∃f g x y B D K,p.Perm (f++g) ∧ Rod G P V J f x y i i ∧
     Crew G P V J g B D K ∧ b=B+1 ∧ a=D+i+i ∧ c=K+i := by
  induction h with
  | nil => omega
  | @push r l z t d e b a c rod crew ih =>
    have := rod.left.lim;have := rod.right.lim
    by_cases same : d=i ∧ e=i
    · obtain ⟨rfl,rfl⟩ := same
      exact ⟨_,_,_,_,_,_,_,.refl _,rod,crew,rfl,rfl,by omega⟩
    obtain ⟨f,g,x,y,B,D,K,w,h0,h1,q1,q2,q3⟩ := ih (by omega)
    exact ⟨f,r++g,_,_,_,_,_,(w.append_left r).trans (List.perm_append_comm_assoc _ _ _),
      h0,.push rod h1,by omega,by omega,by omega⟩
  | perm _ e ih =>
    obtain ⟨_,_,_,_,_,_,_,w,h0,h1,q1,q2,q3⟩ := ih yes
    exact ⟨_,_,_,_,_,_,_,e.symm.trans w,h0,h1,q1,q2,q3⟩

#print axioms Finish.Rod.splice
#print axioms Finish.Rod.unpin
#print axioms Finish.Crew.casesAt
#print axioms Finish.Crew.extract
end WildCycles.Finish
