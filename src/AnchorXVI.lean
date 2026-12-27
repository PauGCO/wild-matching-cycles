import CastXVI
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace WildCycles.Finish
open Split
variable {n b c a j k i l u v x y z f g e r w B m D : Nat} {G : Game n}
  {p q s h t : List Nat} {P V J Y A : Nat → Prop} {R : Adj}

structure FullList (A : Nat → Prop) (s : List Nat) (k : Nat) : Prop where
  length : s.length=k
  simple : s.Nodup
  exacts : ∀u,u∈s ↔ A u

theorem takeFull (pk : Picks k A) (cov : Covered k A) :
    ∃s,FullList A s k := by
  obtain ⟨s,e,nd,h⟩ := pickList pk
  refine ⟨s,e,nd,fun u => ⟨h _,?_⟩⟩
  intro a
  have work : Picks k (fun x => x∈s) := by
    rw [←e]
    exact ⟨fun i => s[i]?.getD 0,
      by intro i hi;simp [List.getElem?_eq_getElem hi],
      by intro i j hi hj;simp only [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some]
         intro eq
         apply Classical.byContradiction;intro ne
         rcases Nat.lt_or_gt_of_ne ne with lt|lt
         · exact List.pairwise_iff_getElem.mp nd i j hi hj lt eq
         exact List.pairwise_iff_getElem.mp nd j i hj hi lt eq.symm⟩
  exact exhaustPick work cov h (by omega) a

theorem removeSub (nd : t.Nodup) (sub : ∀x∈t,x∈s) :
    ∃l,s.Perm (t++l) := by
  induction t generalizing s with
  | nil => exact ⟨s,.refl _⟩
  | cons x t ih =>
    obtain ⟨l,h⟩ := ih (s:=s.erase x) (List.nodup_cons.mp nd).2 (by
      intro y hy
      have ne : y≠x := fun e => (List.nodup_cons.mp nd).1 (e ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (sub _ (.tail _ hy)))
    exact ⟨l,(List.perm_cons_erase (sub x (by simp))).trans (.cons _ h)⟩

theorem Used.split (h : Used A p t a) (al : FullList A s D) :
    ∃l,s.Perm (t++l) ∧ l.length+a=D ∧ (∀x∈l,A x) := by
  obtain ⟨l,pe⟩ := removeSub h.simple (s:=s) (fun _ z => (al.exacts _).mpr (h.labels _ z).1)
  have := pe.length_eq
  rw [al.length,List.length_append,h.length] at this
  exact ⟨l,pe,by omega,fun _ e => (al.exacts _).mp (pe.mem_iff.mpr (List.mem_append.mpr (.inr e)))⟩

theorem anchors (G : Game n) (P : Nat → Prop) (all : ∀x∈s,A x) :
    Lay G A P s s.length := by
  induction s with
  | nil => exact Lay.empty
  | cons x s ih =>
    have f := (ih (fun _ e => all _ (.tail _ e))).add (Piece.anchor G P (all x (by simp)))
    rw [show (↑(x::s).length:Int)=1+↑s.length by simp;omega]
    exact f

theorem finishPerm {l' : List Nat} (pe : s.Perm (t++l')) (p : List Nat) :
    (t++p++l').Perm (s++p) := by
  apply List.Perm.trans _ (pe.symm.append_right _)
  apply List.perm_iff_count.mpr;intro z;simp only [List.count_append];omega

theorem Crew.realize (f : Crew G P V J p b a c) (ma : MatchTo G J A)
    (nd : p.Nodup) (sep : Sep P V) (incl : ∀z,J z → V z) (al : FullList A s D) :
    Lay G A P (s++p) ((D:Int)-b) := by
  obtain ⟨t,h,g⟩ := f.place ma nd sep incl
  obtain ⟨l,pe,len,mem⟩ := h.split al
  rw [show (↑D:Int)-b=(↑a-↑b)+l.length by omega]
  exact (g.both (anchors G P mem)).move (finishPerm pe p)

theorem Lead.realize (f : Lead G P V J p b a c x j) (ma : MatchTo G J A)
    (nd : p.Nodup) (sep : Sep P V) (incl : ∀z,J z → V z) (al : FullList A s D) :
    Loose G A P (s++p) ((D:Int)-b) x := by
  obtain ⟨t,h,g⟩ := f.place ma nd sep incl
  obtain ⟨l,pe,len,mem⟩ := h.split al
  rw [show (↑D:Int)-b=(↑a-↑b)+l.length by omega]
  exact (g.collect (anchors G P mem)).move (finishPerm pe p)

theorem Receives.lower {d e : Int} (f : Receives G A P p d z) (le : e≤d) :
    Receives G A P p e z := by
  obtain ⟨_,_,_,_,_,_,h,g,r,b,t,l⟩ := f
  exact ⟨_,_,_,_,_,_,h,g,r,b,t,by omega⟩

theorem Crew.accept (f : Crew G P V J p b a c) (ma : MatchTo G J A)
    (nd : p.Nodup) (sep : Sep P V) (incl : ∀z,J z → V z) (al : FullList A s D)
    (abs : z∉p) (jz : J z) :
    Receives G A P (s++p) ((D:Int)-b-1) z := by
  obtain ⟨t,h,g⟩ := f.place ma nd sep incl
  obtain ⟨l,pe,len,mem⟩ := h.split al
  obtain ⟨am,red⟩ := ma.hit _ jz
  have extra := List.mem_append.mp (pe.mem_iff.mp ((al.exacts _).mpr am))
  have lm : mate z∈l := extra.resolve_left (by
    intro ht
    have := (h.labels _ ht).2
    rw [mate_back] at this
    exact abs this)
  have ll : (l.erase (mate z)).length+1=l.length := (List.perm_cons_erase lm).length_eq.symm
  have pack := g.both (anchors G P (s:=l.erase (mate z)) (fun _ e => mem _ (List.mem_of_mem_erase e)))
  rw [show (↑D:Int)-b-1=(↑a-↑b)+(l.erase (mate z)).length by omega]
  apply (Receives.anchor pack am red).move
  apply List.Perm.trans _ (finishPerm pe p)
  apply List.Perm.trans _ ((List.perm_cons_erase lm).symm.append_left _)
  apply List.perm_iff_count.mpr;intro w;simp only [List.count_append,List.count_cons];omega

#print axioms Finish.takeFull
#print axioms Finish.Crew.realize
#print axioms Finish.Lead.realize
#print axioms Finish.Crew.accept
end WildCycles.Finish
