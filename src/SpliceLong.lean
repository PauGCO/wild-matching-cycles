import Splices
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace WildCycles.Split.Bridge
variable {n m k l i j p q a b z w D h r x y u v : Nat} {G : Game n}
    {P Q X U V A B W Y : Nat → Prop} {f : Nat → Nat}

theorem four (bd : ∀t,U t → t<n) (red : ∀u v,A u → A v → u≠v → G.red u v)
    (s : Suitable G U A W x y a z v) (t : Suitable G U A W y x a z w)
    (left : A (mate v)) (right : A (mate w)) (ne : v≠w) :
    Piece G U A W x y a z 2 := by
  obtain ⟨hv,hm,nv,fv,fm,va,vz,ma,mz,xv,_⟩ := s
  obtain ⟨hw,hl,nw,fw,fl,wa,wz,la,lz,yw,_⟩ := t
  let L := fun u => u=v ∨ u=mate v
  let R := fun u => u=w ∨ u=mate w
  let Y := fun u => L u ∨ R u
  have diff : mate v≠mate w := fun e => ne (mate_inj e)
  have sep : Sep L R := by
    intro u s t
    rcases s with e|e <;> rcases t with g|g
    · exact ne (e.symm.trans g)
    · exact nv ((g.symm.trans e) ▸ right)
    · exact nw ((e.symm.trans g) ▸ left)
    exact diff (e.symm.trans g)
  have A1 : Arc G L 2 v (mate v) := Arc.two (bd _ hv) (bd _ hm) (has_mate _).2
    (.inl rfl) (.inr rfl) (G.pair (bd _ hv) (bd _ hm) (has_mate _)).1
  have A2 : Arc G R 2 (mate w) w := Arc.two (bd _ hl) (bd _ hw) (has_mate _).2.symm
    (.inr rfl) (.inl rfl) (G.rsymm _ _ (G.pair (bd _ hw) (bd _ hl) (has_mate _)).1)
  have shape : ∀u,Y u → u=v ∨ u=mate v ∨ u=w ∨ u=mate w := by
    rintro u ((e|e)|e)
    · exact .inl e
    · exact .inr (.inl e)
    exact .inr (.inr e)
  refine ⟨Y,2,v,w,?_,?_,?_,?_,?_,?_,?_,?_,A1.join A2 sep (red _ _ left right diff),xv,G.rsymm _ _ yw⟩
  · intro u e;rcases shape _ e with eq|eq|eq|eq <;> subst u <;> assumption
  · intro u e;rcases shape _ e with eq|eq|eq|eq <;> subst u <;> assumption
  · intro e;rcases shape _ e with eq|eq|eq|eq
    · exact va eq.symm
    · exact ma eq.symm
    · exact wa eq.symm
    exact la eq.symm
  · intro e;rcases shape _ e with eq|eq|eq|eq
    · exact vz eq.symm
    · exact mz eq.symm
    · exact wz eq.symm
    exact lz eq.symm
  · apply restrict_cov ((one_cover v).add (one_cover w))
    rintro u ⟨bad,e|e⟩
    · rcases shape _ e with eq|eq|eq|eq
      · exact .inl eq
      · exact False.elim (bad (eq.symm ▸ left))
      · exact .inr eq
      exact False.elim (bad (eq.symm ▸ right))
    rcases shape _ e with eq|eq|eq|eq
    · exact False.elim (bad (by rw [←eq,mate_back] at left;exact left))
    · exact .inl (mate_inj eq)
    · exact False.elim (bad (by rw [←eq,mate_back] at right;exact right))
    exact .inr (mate_inj eq)
  · apply restrict_cov ((one_cover v).add (one_cover w))
    rintro u ⟨bad,e⟩
    rcases shape _ e with eq|eq|eq|eq
    · exact .inl eq
    · exact False.elim (bad (eq.symm ▸ left))
    · exact .inr eq
    exact False.elim (bad (eq.symm ▸ right))
  · refine ⟨fun i => if i=0 then mate v else mate w,?_,?_⟩
    · intro i _;dsimp only;split
      · exact ⟨left,.inl (.inr rfl)⟩
      exact ⟨right,.inr (.inr rfl)⟩
    intro i j hi hj e;dsimp only at e;split at e <;> split at e <;>
      first | omega | exact False.elim (diff e) | exact False.elim (diff e.symm)
  · apply restrict_cov ((one_cover (mate v)).add (one_cover (mate w)))
    rintro u ⟨au,e⟩
    rcases shape _ e with eq|eq|eq|eq
    · exact False.elim (nv (eq ▸ au))
    · exact .inl eq
    · exact False.elim (nw (eq ▸ au))
    exact .inr eq

theorem long (bd : ∀t,U t → t<n) (size : Picks m U) (cv : Covered D A)
    (ban : Covered (2*i+1) (Ban A W)) (miss : ∀x,X x → Covered D (fun t => U t ∧ ¬G.red x t))
    (mates : Covered k (fun t => U t ∧ ¬U (mate t))) (red : ∀u v,A u → A v → u≠v → G.red u v)
    (hx : X x) (hy : X y) (le : k+3*D+2*i+6≤m) (a z : Nat) (ha : A a) :
    Piece G U A W x y a z 2 := by
  obtain ⟨v,hv⟩ := first_at (options size cv ban miss mates hx hy le a z ha) (by decide)
  by_cases left : A (mate v)
  · obtain ⟨w,hw,ne⟩ := has_extra (options size cv ban miss mates hy hx le a z ha)
      (one_cover v) (by decide)
    by_cases right : A (mate w)
    · exact four bd red hv hw left right (Ne.symm ne)
    obtain ⟨h,hh,na,f,g,wa,wz,qa,qz,yw,xe⟩ := hw
    have swapped : Suitable G U A W x y a z (mate w) := by
      unfold Suitable;rw [mate_back];exact ⟨hh,h,right,g,f,qa,qz,wa,wz,xe,yw⟩
    exact matched bd swapped (by rwa [mate_back])
  exact matched bd hv left
end WildCycles.Split.Bridge
