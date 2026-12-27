import Traverse
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace WildCycles.Split.DFS
variable {n l r L h k d p u i j m s B z : Nat} {G : Game n} {a x f : Nat → Nat}

theorem segment (S : State G l r a x) (hi : i+2 ≤ j) (hj : j < l)
    (edge : G.blue (a i) (a j)) : Has n (j+1-i) G.blue := by
  let f := fun b => a (i+b)
  refine ⟨⟨f,by omega,fun b hb => S.stack.mem _ (by omega),?_,?_⟩⟩
  · intro b t hb ht eq
    have := S.stack.inj (i+b) (i+t) (by omega) (by omega) eq;omega
  · intro b hb
    unfold f step
    split
    · rw [← Nat.add_assoc];exact S.adj _ (by omega)
    rw [Nat.add_zero,show i+b = j by omega]
    exact G.bsymm _ _ edge

theorem far (S : State G l r a x) (no : ¬Seed G m L) (length : 3≤m) (short : l≤L)
    (hi : i+m ≤ j+1) (hj : j<l) : G.red (a i) (a j) := by
  apply G.otherwise (S.stack.mem _ (by omega)) (S.stack.mem _ hj)
    (fun e => by have := S.stack.inj i j (by omega) hj e;omega)
  intro e;exact no ⟨_,by omega,by omega,segment S (by omega) hj e⟩

theorem pop_record (S : State G (l+1) r a x) (old : Record G (l+1) r B a x)
    (no : ¬Seed G m L) (length : 3≤m) (short : l+1≤L) (width : m≤B+2) :
    Record G l (r+1) B a (snocAt x r (a l)) := by
  intro j hj
  unfold snocAt;split
  · obtain ⟨p,hp,w⟩ := old j (by omega)
    exact ⟨min p l,by omega,fun i hi h => w i (by omega) (by omega)⟩
  exact ⟨l-B,by omega,fun i hi h => G.rsymm _ _ (far S no length short (by omega) (by omega))⟩

theorem pop (S : State G (l+1) r a x)
    (stopped : ∀z,Free n (l+1) r a x z → ¬G.blue (a l) z) :
    State G l (r+1) a (snocAt x r (a l)) := by
  let f := snocAt x r (a l)
  have old : ∀u,Free n l (r+1) a f u ↔ Free n (l+1) r a x u := by
    intro u;constructor
    · rintro ⟨b,h,g⟩
      refine ⟨b,fun e => h (used_snoc.mpr (.inl e)),?_⟩
      rintro ⟨i,hi,e⟩
      by_cases last : i=l
      · subst i;exact h (used_snoc.mpr (.inr e))
      exact g ⟨i,by omega,e⟩
    · rintro ⟨b,h,g⟩
      exact ⟨b,fun e => (used_snoc.mp e).elim h (fun t => g ⟨l,by omega,t⟩),
        by rintro ⟨i,hi,t⟩;exact g ⟨i,by omega,t⟩⟩
  have b := S.stack.mem l (by omega)
  have sv : Used a (l+1) (a l) := ⟨l,by omega,rfl⟩
  refine ⟨S.stack.first (by omega),snoc S.saved b (S.sep _ sv),?_,fun i hi => S.adj i (by omega),
    ?_,?_,?_⟩
  · rintro u ⟨i,hi,e⟩ h
    rcases used_snoc.mp h with t|t
    · exact S.sep _ ⟨i,by omega,e⟩ t
    have := S.stack.inj i l (by omega) (by omega) (e.trans t.symm);omega
  · intro u hu v hv
    have h := (old v).mp hv
    rcases used_snoc.mp hu with t|rfl
    · exact S.dead _ t _ h
    exact G.otherwise b h.1 (fun e => h.2.2 (e ▸ sv)) (stopped _ h)
  · intro v hv
    have h := (old v).mp hv
    rcases S.mirror _ h with good|⟨_,e⟩
    · exact .inl ((old _).mpr good)
    rw [show l+1-1=l by omega] at e
    have w := has_mate v
    rw [e] at w
    exact False.elim (stopped v h (G.bsymm _ _ (G.pair h.1 b w).2))
  · intro pos
    right
    rcases S.root (by omega) with ⟨e,_⟩|⟨_,e⟩|⟨t,h⟩
    · omega
    · by_cases eq : l=1
      · subst l;exact .inr ⟨used_snoc.mpr (.inr e.symm),by intro i hi h;omega⟩
      exact .inl ⟨by omega,e⟩
    exact .inr ⟨used_snoc.mpr (.inl t),fun i hi h' => h i hi (by omega)⟩

/-- All but at most one free vertex have a free partner. -/
theorem spare (S : State G l r a x) (room : l+r+3≤n) :
    ∃u v w,Free n l r a x u ∧ Free n l r a x v ∧ Free n l r a x w ∧
      u≠v ∧ u≠w ∧ v≠w ∧ G.red u w := by
  have many := free_stock (a:=a) (x:=x) (k:=3) room
  obtain ⟨u,hu,ne⟩ := has_extra many (one_cover (mate (a (l-1)))) (by decide)
  have hw := (S.mirror _ hu).resolve_right (fun g => ne (by rw [←g.2,mate_back]))
  obtain ⟨v,hv,fresh⟩ := has_extra many ((one_cover u).add (one_cover (mate u))) (by decide)
  exact ⟨u,v,mate u,hu,hv,hw,fun e => fresh (.inl e.symm),(has_mate _).2,
    fun e => fresh (.inr e),(G.pair hu.1 hw.1 (has_mate _)).1⟩

end WildCycles.Split.DFS
