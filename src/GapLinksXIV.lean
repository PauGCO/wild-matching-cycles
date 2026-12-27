import BookPairsXIV
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

def Ray (G : Game n) (A X : Nat → Prop) (x v y : Nat) :=
   X x ∧ (A y ∨ X y) ∧ x≠y ∧ G.red x v ∧ G.red y v

theorem pair_sees (h : CloseStart G c x i)
    (no : ¬ Has n (m+1) G.blue) (p : Later c.Out y) :
    (G.red y (c.v i) ∨ G.red (mate y) (c.v (step m (step m i)))) ∧
    (G.red (mate y) (c.v i) ∨ G.red y (c.v (step m (step m i)))) := by
  have E := (G.pair p.1.1 p.2.1.1 (has_mate y)).2
  have l := h.1.1;have r' := h.2.1
  constructor
  · rcases G.cover _ _ p.1.1 (c.bound _ l) (p.1.2 _ l) with t|b
    · exact .inl t
    exact .inr (G.otherwise p.2.1.1 (c.bound _ r') (p.2.1.2 _ r')
        (fun z => no (jump_pair p.1 p.2.1 (has_mate y).2 E l b z)))
  rcases G.cover _ _ p.2.1.1 (c.bound _ l) (p.2.1.2 _ l) with t|b
  · exact .inl t
  exact .inr (G.otherwise p.1.1 (c.bound _ r') (p.1.2 _ r')
       (fun z => no (jump_pair p.2.1 p.1 (has_mate y).2.symm (G.bsymm _ _ E) l b z)))

theorem local_link {t : Nat → Nat}
    (H : GapRow G c x r f) (R : Regions G A V c.Out D)
    (sv : ∀v,InTour c v ∧ G.blue x v → V v)
    (splitV : ∀v,V v → ¬V (mate v) → A (mate v) ∨ c.Out (mate v))
    (no : ¬ Has n (m+1) G.blue)
    (pairs : Row (Later c.Out) (r+j) g)
    (code : ∀i,blockedSide c f r V i → t i<j)
    (hi : i<r) :
    ∃p v q, spot c f i v ∧ Ray G A c.Out p v q ∧ Owner c f g t r j i p ∧ Owner c f g t r j i q := by
  have mem := H.row.mem i hi
  let a := c.v (f i)
  let b := tip c f i
  have L : spot c f i a := .inl rfl
  have T : spot c f i b := .inr rfl
  let own := Owner c f g t r j i
  let y := g i
  have p : Later c.Out y := pairs.mem _ (by omega)
  have st : slot r j t i i := ⟨by omega,.inl rfl⟩
  have m1 : own y := .inl ⟨i,st,.inl rfl⟩
  have m2 : own (mate y) := .inl ⟨i,st,.inr rfl⟩
  have easy : (∃v,spot c f i v ∧ G.red y v ∧ G.red (mate y) v) ∨
      ∀v,spot c f i v → ∃z,Group y z ∧ G.red z v := by
    obtain ⟨l,r'⟩ := pair_sees mem no p
    rcases l with l|l <;> rcases r' with h|h
    · exact .inl ⟨_,L,l,h⟩
    · right;rintro _ (rfl|rfl)
      · exact ⟨_,.inl rfl,l⟩
      exact ⟨_,.inl rfl,h⟩
    · right;rintro _ (rfl|rfl)
      · exact ⟨_,.inr rfl,h⟩
      exact ⟨_,.inr rfl,l⟩
    exact .inl ⟨_,T,h,l⟩
  rcases easy with ⟨v,hv,a1,a2⟩|all
  · exact ⟨_,v,_,hv,⟨p.1,.inr p.2.1,(has_mate y).2,a1,a2⟩,m1,m2⟩
  by_cases bad : blockedSide c f r V i
  · have lab := code _ bad
    let u := r+t i
    have hu : u<r+j := by unfold u; omega
    have pick := pairs.mem _ hu
    have z : ∃v z, spot c f i v ∧ Group (g u) z ∧ G.red z v := by
      rcases (pair_sees mem no pick).1 with l|l
      · exact ⟨_,_,L,.inl rfl,l⟩
      exact ⟨_,_,T,.inr rfl,l⟩
    obtain ⟨v,z,hv,gz,rz⟩ := z
    obtain ⟨w,gw,rw⟩ := all _ hv
    have ne : w≠z := by
      intro eq
      have l : y=g u := by
        have l1 := p.2.2;have l2 := pick.2.2
        have rel : ∀u y,Group u y → u/2=y/2 := by
          rintro u y (rfl|rfl)
          · rfl
          exact (has_mate _).1
        have e1 := rel _ _ gw;have e2 := rel _ _ gz
        unfold mate at l1 l2;split at l1 <;> split at l2 <;> omega
      have := pairs.inj i u (by omega) hu l
      unfold u at *;omega
    exact ⟨w,v,z,hv,⟨(group_out p gw).1,.inr (group_out pick gz).1,ne,rw,rz⟩,
      .inl ⟨i,st,gw⟩,.inl ⟨u,⟨hu,.inr ⟨rfl,lab⟩⟩,gz⟩⟩
  have ex : ∃v, spot c f i v ∧ ¬V (mate v) := by
    apply Classical.byContradiction;intro fail;apply bad
    exact ⟨hi,fun v h => Classical.byContradiction (fun e => fail ⟨v,h,e⟩)⟩
  obtain ⟨v,hv,off⟩ := ex
  obtain ⟨w,gw,rw⟩ := all _ hv
  have vv := sv _ (side_mem H hi hv)
  have endp := splitV _ vv off
  have bd := endp.elim (R.ba _) (R.bx _)
  have ne : w≠mate v := by
    intro e;have mt := (group_out p gw).2;rw [e,mate_back] at mt;exact R.vx _ vv mt
  exact ⟨w,v,mate v,hv,⟨(group_out p gw).1,endp,ne,rw,
    G.rsymm _ _ (G.pair (R.bv _ vv) bd (has_mate _)).1⟩,
    .inl ⟨i,st,gw⟩,.inr (by rw [mate_back];exact hv)⟩

#print axioms Track.local_link
end WildCycles.Track
