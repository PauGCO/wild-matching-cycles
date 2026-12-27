import WMCore
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace WildCycles.Finish

/-- An ordered walk with specified endpoints, with the full vertex list.
Simplicity and disjointness are expressed by Nodup on the concatenated lists. -/
inductive Run (E : Adj) : Nat → List Nat → Nat → Prop where
  | one (x : Nat) : Run E x [x] x
  | push {x y z p} : E x y → Run E y p z → Run E x (x :: p) z

variable {E : Adj} {x y z a b t s β : Nat} {p q r : List Nat}

theorem Run.concat (h : Run E a p b) (l : E b x) (g : Run E x q y) :
    Run E a (p++q) y := by
  induction h with
  | one => exact .push l g
  | push e _ ih => exact .push e (ih l)

theorem Run.turn (sym : ∀u v,E u v → E v u) (h : Run E a p b) :
    Run E b p.reverse a := by
  induction h with
  | one => exact .one _
  | push e _ ih =>
    rw [List.reverse_cons]
    exact ih.concat (sym _ _ e) (.one _)

theorem Run.head (h : Run E a p b) : ∃l,p=a::l := by
  cases h <;> exact ⟨_,rfl⟩

theorem Run.cut (h : Run E a p b) (mem : y∈p) (ne : y≠b) :
    ∃l z r,p=l++y::z::r ∧ Run E a (l++[y]) y ∧ Run E z (z::r) b ∧ E y z := by
  induction h with
  | one => simp at mem;exact False.elim (ne mem)
  | @push x t s p link path ih =>
    rcases List.mem_cons.mp mem with e|e
    · subst y
      obtain ⟨l,rfl⟩ := path.head
      exact ⟨[],_,_,rfl,.one _,path,link⟩
    obtain ⟨l,z,r,rfl,left,right,edge⟩ := ih e ne
    exact ⟨x::l,z,r,rfl,.push link left,right,edge⟩

/-- When the free side and the requested vertex are on the same path,
cut on the far side of the requested vertex. The opposite endpoint is kept. -/
theorem expose_same (sym : ∀u v,E u v → E v u) (h : Run E β p b)
    (simple : p.Nodup) (mem : y∈p) (ne : y≠b)
    (reach : ∀l z r,p=l++y::z::r → E β z) :
    ∃q,Run E y q b ∧ q.Perm p ∧ q.Nodup := by
  obtain ⟨l,z,r,eq,left,right,_⟩ := h.cut mem ne
  have move := (left.turn sym).concat (reach _ _ _ eq) right
  have perm : ((l++[y]).reverse ++ (z::r)).Perm p := by
    rw [eq]
    simpa using (List.reverse_perm (l++[y])).append_right (z::r)
  exact ⟨_,move,perm,perm.symm.nodup simple⟩

/-- When the free side and the requested vertex are on different paths,
one path loses a suffix and the other acquires it. This includes a suffix
consisting of a connector and its assigned anchor. -/
theorem expose_other (h : Run E a p β) (g : Run E t q b)
    (simple : (p++q).Nodup) (mem : y∈q) (ne : y≠b)
    (reach : ∀l z r,q=l++y::z::r → E β z) :
    ∃u v,Run E a u b ∧ Run E t v y ∧ (u++v).Perm (p++q) ∧ (u++v).Nodup := by
  obtain ⟨l,z,r,eq,left,right,_⟩ := g.cut mem ne
  have move := h.concat (reach _ _ _ eq) right
  have perm : ((p++(z::r))++(l++[y])).Perm (p++q) := by
    rw [eq,List.append_assoc]
    have aux : ((z::r)++(l++[y])).Perm ((l++[y])++(z::r)) := List.perm_append_comm
    simpa using aux.append_left p
  exact ⟨_,_,move,left,perm,perm.symm.nodup simple⟩

#print axioms Finish.Run.concat
#print axioms Finish.Run.turn
#print axioms Finish.Run.cut
#print axioms Finish.expose_same
#print axioms Finish.expose_other
end WildCycles.Finish
