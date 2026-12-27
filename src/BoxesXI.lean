import JamXI
set_option autoImplicit false
set_option maxHeartbeats 6200000
namespace WildCycles.Track
open Split Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}

variable {F : Nat → Prop} {e : Nat → Nat}

def Later (P : Nat → Prop) (v : Nat) := P v ∧ P (mate v) ∧ mate v<v

theorem boxes (h : Picks (k+1) P) (bd : ∀u,P u → u<2*k) :
    ∃v,Later P v := by
  obtain ⟨f,mem,inj⟩ := h
  have cv : Covered k (fun i => i<k) := (range _).2
  apply Classical.byContradiction;intro no
  have diff : ∀i l,i<k+1 → l<k+1 → f i/2=f l/2 → i=l := by
    intro i l hi hl eq
    by_cases same : f i=f l
    · exact inj _ _ hi hl same
    have e : mate (f i)=f l := mate_unique (has_mate _) ⟨eq,same⟩
    rcases Nat.lt_or_gt_of_ne same with sm|gt
    · exact False.elim (no ⟨f l,mem _ hl,by rw [←e,mate_back];exact mem _ hi,
        by rw [←e,mate_back,e];exact sm⟩)
    exact False.elim (no ⟨f i,mem _ hi,by rw [e];exact mem _ hl,by rwa [e]⟩)
  obtain ⟨i,hi,t⟩ := cv.escape (p:=k+1) (by omega) (fun i => f i/2) diff
  have := bd _ (mem _ hi)
  exact t (by omega)

theorem pair_stock (ac : Picks D A) (pc : Picks p P) (apart : Sep A P)
    (bd : ∀u,A u ∨ P u → u<2*k)
    (isolated : ∀a,A a → ¬(A (mate a) ∨ P (mate a)))
    (space : k+j≤D+p) : Picks j (Later P) := by
  by_cases zero : j=0
  · exact ⟨id,by intro i hi;omega,by intro i hi;omega⟩
  have all := picks_join (W:=fun u => A u ∨ P u) ac pc apart
    (fun _ z => .inl z) (fun _ z => .inr z)
  have pick := pick_or_cover (j-1) (Later P)
  rw [show j-1+1=j by omega] at pick
  apply pick.resolve_right;intro few
  obtain ⟨v,h,m,lt⟩ := boxes (k:=k) (drop_set all few (by omega)) (fun _ t => bd _ t.1)
  have u := h.1.resolve_left (fun f => isolated _ f m.1)
  have z := m.1.resolve_left (fun f => isolated _ f (by rw [mate_back];exact .inr u))
  exact h.2 ⟨u,z,lt⟩

end WildCycles.Track
