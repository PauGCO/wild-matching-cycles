import RotationXV
import Arcs
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace WildCycles.Finish
open Split

/-- Edges used for planning. Simplicity will exclude all equalities. -/
def Link {n : Nat} (G : Game n) (x y : Nat) : Prop := x ≠ y → G.red x y

structure Gate {n : Nat} (G : Game n) (A P : Nat → Prop) : Prop where
  clique : ∀{u v}, A u → A v → Link G u v
  common : ∀{u v}, A u → P v → Link G u v

variable {n k i j x y a b r m : Nat} {G : Game n} {p q t w : List Nat}
  {A P : Nat → Prop} {d s u v i' : Int} {E : Adj}

theorem flipLink (G : Game n) : ∀x y, Link G x y → Link G y x :=
  fun x y e ne => G.rsymm x y (e ne.symm)

def Side (A P : Nat → Prop) (x : Nat) (i : Int) : Prop :=
  (A x ∧ i=1) ∨ (P x ∧ i=0)

theorem Side.range (s : Side A P x i') : i'=0 ∨ i'=1 :=
  s.elim (fun h => .inr h.2) (fun h => .inl h.2)

theorem Gate.edge (H : Gate G A P) (l : Side A P x u) (r : Side A P y v)
    (ok : 1≤u+v) : Link G x y := by
  rcases l with ⟨l,rfl⟩|⟨l,rfl⟩ <;> rcases r with ⟨r,rfl⟩|⟨r,rfl⟩
  · exact H.clique l r
  · exact H.common l r
  · exact flipLink G _ _ (H.common r l)
  omega

/-- Each component carries its endpoint balance. Two anchor ends contribute
+1, an anchor and a free end contribute zero and two free ends contribute -1. -/
def Piece (G : Game n) (A P : Nat → Prop) (p : List Nat) (s : Int) : Prop :=
  ∃ x y u v l, Side A P x u ∧ Side A P y v ∧ Run (Link G) x l y ∧
        l.Perm p ∧ s=u+v-1

theorem Piece.orient (e : Piece G A P p s) :
    ∃ x y u v l, Side A P x u ∧ Side A P y v ∧ Run (Link G) x l y ∧
      l.Perm p ∧ s=u+v-1 ∧ u≤v := by
  obtain ⟨x,y,u,v,l,a,b,h,g,z⟩ := e
  by_cases le : u≤v
  · exact ⟨_,_,_,_,_,a,b,h,g,z,le⟩
  exact ⟨_,_,_,_,_,b,a,h.turn (flipLink G),(List.reverse_perm _).trans g,by omega,by omega⟩

theorem Piece.bound (e : Piece G A P p s) : -1≤s ∧ s≤1 := by
  obtain ⟨_,_,_,_,_,a,b,_,_,z⟩ := e
  have := a.range;have := b.range;omega

theorem Piece.swap (e : Piece G A P p s) (h : p.Perm q) : Piece G A P q s := by
  obtain ⟨_,_,_,_,_,a,b,run,perm,z⟩ := e
  exact ⟨_,_,_,_,_,a,b,run,perm.trans h,z⟩

/-- Placing one positive and one negative path together costs no balance. -/
theorem Piece.cancel (H : Gate G A P) (l : Piece G A P p s) (r : Piece G A P q d)
    (nz : s≠0) (ok : s+d=0) : Piece G A P (p++q) 0 := by
  obtain ⟨x,y,g,h,f,lx,ly,lr,lp,lv,lt⟩ := l.orient
  obtain ⟨a,b,c,e,t,ra,rb,rr,rp,rv,rt⟩ := r.orient
  have := lx.range;have := ly.range;have := ra.range;have := rb.range
  have walk := lr.concat (H.edge ly rb (by omega)) (rr.turn (flipLink G))
  exact ⟨_,_,_,_,_,lx,ra,walk,lp.append ((List.reverse_perm _).trans rp),by omega⟩

theorem Piece.together (H : Gate G A P) (l : Piece G A P p s) (r : Piece G A P q d)
    (pos : 0≤s) (also : 0≤d) : ∃k : Int,0≤k ∧ Piece G A P (p++q) k := by
  obtain ⟨x,y,g,h,f,lx,ly,lr,lp,lv,lt⟩ := l.orient
  obtain ⟨a,b,c,e,t,ra,rb,rr,rp,rv,rt⟩ := r.orient
  have := lx.range;have := ly.range;have := ra.range;have := rb.range
  exact ⟨g+e-1,by omega,_,_,_,_,_,lx,rb,lr.concat (H.edge ly ra (by omega)) rr,lp.append rp,rfl⟩

inductive Deck (G : Game n) (A P : Nat → Prop) : List Nat → Nat → Int → Prop where
  | empty : Deck G A P [] 0 0
  | put {p q k s d} : Piece G A P p s → Deck G A P q k d →
      Deck G A P (p++q) (k+1) (s+d)
  | perm {p q k s} : Deck G A P p k s → p.Perm q → Deck G A P q k s

theorem Deck.zero (t : Deck G A P p 0 s) : p=[] ∧ s=0 := by
  generalize eq : 0=k at t
  induction t with
  | empty => exact ⟨rfl,rfl⟩
  | put => omega
  | perm _ e ih =>
    obtain ⟨rfl,rfl⟩ := ih eq
    exact ⟨e.symm.eq_nil,rfl⟩

theorem Deck.take (t : Deck G A P p k s) (non : 0<k) :
    ∃q r u v,p.Perm (q++r) ∧ Piece G A P q u ∧ Deck G A P r (k-1) v ∧ s=u+v := by
  induction t with
  | empty => omega
  | put a b => exact ⟨_,_,_,_,.refl _,a,b,rfl⟩
  | perm _ e ih =>
    obtain ⟨_,_,_,_,h,a,b,g⟩ := ih non
    exact ⟨_,_,_,_,e.symm.trans h,a,b,g⟩

theorem Deck.signed (t : Deck G A P p k s) (pos : 0<s ∧ d=1 ∨ s<0 ∧ d= -1) :
    ∃q r,p.Perm (q++r) ∧ Piece G A P q d ∧ Deck G A P r (k-1) (s-d) := by
  induction t with
  | empty => omega
  | @put w v j a b h deck ih =>
    have := h.bound
    by_cases same : a=d
    · subst a
      exact ⟨_,_,.refl _,h,by rw [show d+b-d=b by omega];exact deck⟩
    obtain ⟨z,l,pe,yes,rest⟩ := ih (by omega)
    have sj : 0<j := by
      by_cases zero : j=0
      · subst j;have := deck.zero;omega
      omega
    refine ⟨z,w++l,?_,yes,?_⟩
    · exact (pe.append_left _).trans (List.perm_append_comm_assoc _ _ _)
    rw [show j+1-1=j-1+1 by omega,show a+b-d=a+(b-d) by omega]
    exact .put h rest
  | perm _ e ih =>
    obtain ⟨_,_,h,a,b⟩ := ih pos
    exact ⟨_,_,e.symm.trans h,a,b⟩

/-- Assemble the path system by repeatedly consuming opposite signs. -/
theorem Deck.thread (H : Gate G A P) (t : Deck G A P p k s) (non : 0<k)
    (room : 0≤s) : ∃d : Int,0≤d ∧ Piece G A P p d := by
  induction k generalizing p s with
  | zero => omega
  | succ k ih =>
    obtain ⟨q,r,u,v,e,a,b,z⟩ := t.take non
    change Deck G A P r k v at b
    by_cases none : k=0
    · subst k
      obtain ⟨rfl,rfl⟩ := b.zero
      rw [List.append_nil] at e
      exact ⟨u,by omega,a.swap e.symm⟩
    have := a.bound
    by_cases easy : 0≤u ∧ 0≤v
    · obtain ⟨_,hl,other⟩ := ih b (by omega) easy.2
      obtain ⟨d,hd,both⟩ := a.together H other easy.1 hl
      exact ⟨d,hd,both.swap e.symm⟩
    obtain ⟨y,w,f,c,rest⟩ := b.signed (d:= -u) (by omega)
    have reduced := Deck.put (a.cancel H c (by omega) (by omega)) rest
    rw [show k-1+1=k by omega,show 0+(v- -u)=s by omega] at reduced
    have goal : p.Perm ((q++y)++w) := by
      rw [List.append_assoc];exact e.trans (f.append_left q)
    exact ih (reduced.perm goal.symm) (by omega) room


theorem Run.memL (t : Run E x p y) : x∈p := by
  obtain ⟨_,rfl⟩ := t.head
  simp

theorem Run.toArc (t : Run (Link G) x p y) (nd : p.Nodup) (bd : ∀u∈p,u<n) :
    Arc G (fun u => u∈p) p.length x y := by
  induction t with
  | one x => exact Arc.one (bd x (by simp)) (by simp)
  | @push x a b p e w ih =>
    obtain ⟨dis,simp0⟩ := List.nodup_cons.mp nd
    have right := ih simp0 (fun u h => bd _ (List.mem_cons_of_mem _ h))
    have left := Arc.one (G:=G) (P:=fun u => u=x) (bd x (by simp)) rfl
    have walk := left.join right (by rintro _ rfl;exact dis) (e (fun h => dis (h.symm ▸ w.memL)))
    rw [Nat.add_comm] at walk
    simpa only [List.mem_cons,List.length_cons] using walk

theorem Deck.close (H : Gate G A P) (t : Deck G A P p k s)
    (room : 0≤s) (nod : p.Nodup) (bd : ∀u∈p,u<n) (big : 3≤p.length) :
    Has n p.length G.red := by
  have pos : 0<k := by
    by_cases zero : k=0
    · subst k;obtain ⟨rfl,_⟩ := t.zero;simp at big
    omega
  obtain ⟨d,hd,x,y,u,v,l,a,b,walk,pe,z⟩ := t.thread H pos room
  have len := pe.length_eq
  have arc := walk.toArc (pe.symm.nodup nod) (fun u h => bd _ (pe.mem_iff.mp h))
  rw [len] at arc
  have ne : y≠x := by
    obtain ⟨_,f,row,_,src,dst,_⟩ := arc
    intro e
    have eq := row.inj (p.length-1) 0 (by omega) (by omega) (dst.trans (e.trans src.symm))
    omega
  exact arc.close big (H.edge b a (by omega) ne)

#print axioms Finish.Piece.cancel
#print axioms Finish.Deck.signed
#print axioms Finish.Deck.thread
#print axioms Finish.Run.toArc
#print axioms Finish.Deck.close
end WildCycles.Finish
