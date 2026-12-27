import ThreeXVI
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace WildCycles.Finish
open Split
variable {n b c a j k i l u v x y z f g e r w B m D : Nat} {G : Game n}
  {p q s h t : List Nat} {P V J Y A : Nat → Prop} {R : Adj}
variable {M α L v₀ H₀ N : Nat} {H Q X : Nat → Prop} {l₁ l₂ t₁ t₂ : List Nat} {d₀ : Int}
variable {C : Tour n m G.blue} {I : Nat → Prop} {d : Nat}
open Critical Degree Folds Track

theorem low17 (G : Game (target 15 17))
    (nr : ¬ Has (target 15 17) 15 G.red) (nb : ¬ Has (target 15 17) 17 G.blue)
    (C : Tour (target 15 17) (17-1) G.blue) (H : PairedRing (G:=G) C) :
    ∀y,C.Out y → Covered 5 (Mask G C y) := by
  intro y hy
  have cap := upper_five (s:=15) (t:=17) (by decide) (by decide)
    (by unfold Five Critical.Tie;omega) G nr nb C H
  obtain ⟨D,hi,top,att⟩ := largest C cap
  change D≤7 at hi
  by_cases sm : D≤5
  · exact (top y hy).weaken sm
  obtain ⟨x,hx,p⟩ := att.resolve_left (by omega)
  rcases (by omega : D=6 ∨ D=7) with rfl|rfl
  · have W : Window (target 15 17) (17-1) 5 5 6 1 4 1 := by constructor <;> decide
    obtain ⟨N,qc⟩ := numberQ W C x
    have := remainder W H top hx p nb nr qc
    omega
  have W : Window (target 15 17) (17-1) 5 5 7 2 2 1 := by constructor <;> decide
  obtain ⟨N,qc⟩ := numberQ W C x
  have := remainder W H top hx p nb nr qc
  have eq : N=1 := by omega
  subst N
  obtain ⟨_,_,_,_,_,_,_,o⟩ := prepareQ W H top hx p nb qc (by decide)
  have := o.pairs
  exact False.elim (nr (o.three W (by decide) (by omega) (by omega)))

theorem exact1517 : Exact 15 17 21 := by
  apply exact_of_upper (by decide : 3≤15) (by decide : 15≤17)
  refine lift_off (by decide) (by decide) exact1516.1 ?_
  apply dense_reduction (by decide) (by decide)
  intro _ G C H nb ⟨x,hx,p⟩
  apply Classical.byContradiction
  intro nr
  have cap := low17 G nr nb
  obtain ⟨D,hi,top,att⟩ := largest C (cap C H)
  have lo := count_le p (top _ hx)
  change 3≤D at lo
  obtain ⟨y,hy,r⟩ := att.resolve_left (by omega)
  rcases (by omega : D=3 ∨ D=4 ∨ D=5) with rfl|rfl|rfl
  · exact nr (new_test (s:=15) (t:=17) (D:=3) (by decide) (by decide) (by decide)
      G C H nb ⟨y,hy,r⟩ top)
  · exact nr (new_test (s:=15) (t:=17) (D:=4) (by decide) (by decide) (by decide)
      G C H nb ⟨y,hy,r⟩ top)
  exact nr (walk_peak (k:=5) H hy nb (by decide) r cap (by decide)
    (by decide) (by decide) (by decide))

theorem throughFifteen {s t : Nat} (hs : 3≤s) (ht : s≤t) (sm : s≤15) :
    Exact s t (answer s t) := by
  by_cases lo : s≤14
  · exact all_fourteen hs ht lo
  have e : s=15 := by omega
  subst s
  by_cases f : Five 15 t
  · unfold Five Critical.Tie at f
    rcases (by omega : t=16 ∨ t=17) with rfl|rfl
    · exact exact1516
    exact exact1517
  exact except_five hs ht f

theorem dichotomy {s t : Nat} (hs : 3≤s) (ht : s≤t) :
    Exact s t (answer s t) ∨ (16≤s ∧ Five s t ∧ Exact s t (answer s t+1)) := by
  by_cases lo : s≤15
  · exact .inl (throughFifteen hs ht lo)
  exact (sharp_dichotomy hs ht).imp_right (fun z => ⟨by omega,z.2⟩)

#check exact1517
#check throughFifteen
#print axioms Finish.low17
#print axioms Finish.exact1517
#print axioms Finish.throughFifteen
#print axioms Finish.dichotomy
end WildCycles.Finish
