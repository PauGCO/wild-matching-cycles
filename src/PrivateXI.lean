import ForestXI
set_option autoImplicit false
set_option maxHeartbeats 6200000
namespace WildCycles.Folds
open Split Critical Degree
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}

variable {I : Nat → Prop} {F : Nat → Nat → Prop}

theorem one_per (within : ∀v,P v → Double g j v)
    (unique : ∀v,P v → ¬P (turn g j v)) : Covered j P := by
  classical
  refine ⟨fun i => if P (g i) then g i else mate (g i),?_⟩
  intro v hv
  have dbl := within _ hv
  have ne : ¬P (mate v) := by
    have := unique _ hv
    rwa [show turn g j v=mate v from if_pos dbl] at this
  rcases dbl with ⟨i,hi,e⟩|⟨i,hi,e⟩
  · exact ⟨i,hi,by dsimp only;rw [e,if_pos hv]⟩
  exact ⟨i,hi,by dsimp only;rw [e,if_neg ne,mate_back]⟩

def Rival (G : Game n) (A I : Nat → Prop) (F : Nat → Nat → Prop) (i v : Nat) :=
  ∃l y,I l ∧ i≠l ∧ Tip G A (F l) y ∧ G.red y v

def OptionAt (G : Game n) (U A I S : Nat → Prop) (F : Nat → Nat → Prop)
    (g : Nat → Nat) (j i x y v : Nat) : Prop :=
  U v ∧ ¬S v ∧ G.red x v ∧ G.red y (turn g j v) ∧ ¬Rival G A I F i v

theorem private_sep (stop : Stopped G U A g j I S F) (hi : I i) (hl : I l) (ne : i≠l)
    (a : Tip G A (F i) x) (b : Tip G A (F l) y)
    (left : OptionAt G U A I S F g j i x z v)
    (right : OptionAt G U A I S F g j l y w u) :
    Sep (Atom g j v) (Atom g j u) := by
  apply atom_sep
  rintro (eq|eq)
  · exact left.2.2.2.2 ⟨_,_,hl,ne,b,eq ▸ right.2.2.1⟩
  exact stop _ _ _ _ _ hi hl ne a b left.1 left.2.1 left.2.2.1 (eq ▸ right.2.2.1)

/-- Except for a single lost choice from each double, every unspent
neighbour can be used privately by its current path. -/
theorem private_offers (B : Units G U A g j) (H : Forest G U A g j r t I S F)
    (stop : Stopped G U A g j I S F) (hi : I i) (a : Tip G A (F i) x)
    (rich : Picks h (fun v => U v ∧ x≠v ∧ G.red x v))
    (miss : Covered D (fun v => U v ∧ ¬G.red y v))
    (enough : r+t+j+D+p≤h+1) :
    ∃P,Picks p P ∧ (∀v,P v → OptionAt G U A I S F g j i x y v) ∧
        ∀v w,P v → P w → Atom g j v w → v=w := by
  let Z := fun v => U v ∧ ¬S v ∧ G.red x v
  let clash := Rival G A I F i
  have no : ∀v,Z v → clash v → ¬G.red x (turn g j v) := by
    rintro v ⟨hv,fr,_⟩ ⟨l,u,hl,ne,b,uv⟩
    exact stop _ _ _ _ _ hl hi ne.symm b a hv fr uv
  let lose := fun v => (Z v ∧ clash v) ∨ (Back g j v ∧ (S v ∨ (Z v ∧ Z (turn g j v))))
  have double : ∀v,lose v → Double g j v := by
    rintro v (⟨hv,c⟩|b)
    · apply Classical.byContradiction;intro e
      exact no _ hv c ((show turn g j v=v from if_neg e).symm ▸ hv.2.2)
    exact .inr b.1
  have unique : ∀v,lose v → ¬lose (turn g j v) := by
    intro v h w
    have eq : turn g j v=mate v := if_pos (double _ h)
    rcases h with ⟨hv,c⟩|⟨b,t⟩
    · have off := no _ hv c
      rcases w with ⟨hz,_⟩|⟨_,s|q⟩
      · exact off hz.2.2
      · exact hv.2.1 (by simpa only [twice] using H.stable _ s)
      exact off q.1.2.2
    rcases w with ⟨hw,c⟩|⟨b',_⟩
    · rcases t with s|⟨z,_⟩
      · exact hw.2.1 (H.stable _ s)
      have := no _ hw c
      rw [twice] at this
      exact this z.2.2
    exact B.not_both b (eq ▸ b')
  have bad := one_per double unique
  have xp : Paid g j S x := ⟨H.includes _ a.1,B.outside_back a.1⟩
  have excluded := ((H.paid.2.erase xp).add bad).add (miss.map (turn g j))
  let P := fun v => (U v ∧ G.red x v) ∧
      ¬((Paid g j S v ∨ lose v) ∨ (∃u,(U u ∧ ¬G.red y u) ∧ turn g j u=v))
  have use : ∀v,P v → Z v := by
    intro v hv
    refine ⟨hv.1.1,fun e => ?_,hv.1.2⟩
    by_cases b : Back g j v
    · exact hv.2 (.inl (.inr (.inr ⟨b,.inl e⟩)))
    exact hv.2 (.inl (.inl ⟨e,b⟩))
  refine ⟨P,?_,?_,?_⟩
  · have := H.pos
    apply picks_mono (drop_set (p:=p) rich excluded (by omega)) (Nat.le_refl _)
    rintro u ⟨⟨hu,ne,e⟩,tt⟩
    refine ⟨⟨hu,e⟩,fun hh => tt ?_⟩
    rcases hh with (g|g)|g
    · exact .inl (.inl ⟨g,ne.symm⟩)
    · exact .inl (.inr g)
    exact .inr g
  · intro v hv
    exact ⟨hv.1.1,(use _ hv).2.1,hv.1.2,Classical.byContradiction
      (fun h => hv.2 (.inr ⟨_,⟨B.valid hv.1.1,h⟩,twice _ _ _⟩)),
      fun c => hv.2 (.inl (.inr (.inl ⟨use _ hv,c⟩)))⟩
  intro v w hv hw eq
  rcases eq with e|rfl
  · exact e.symm
  have safe : ∀u,P u → P (turn g j u) → ¬Back g j u := by
    intro u a b back
    exact a.2 (.inl (.inr (.inr ⟨back,.inr ⟨use _ a,use _ b⟩⟩)))
  have off : ¬Double g j v := by
    intro dbl
    rcases (show Used g j v ∨ Back g j v from dbl) with r|l
    · have x := safe _ hw (by rwa [twice])
      have t : turn g j v=mate v := if_pos dbl
      rw [t] at x
      exact x (by unfold Back;rw [mate_back];exact r)
    exact safe _ hv hw l
  exact (show turn g j v=v from if_neg off).symm

#print axioms Folds.private_offers
end WildCycles.Folds
