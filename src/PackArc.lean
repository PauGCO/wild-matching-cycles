import Links
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace WildCycles.Split
variable {n m k l i j p a b z w D h : Nat} {G : Game n} {P Q X U V A : Nat → Prop}
    {f u v : Nat → Nat}

/-- Reserve the specified slots and fill all other positions from the clique.
The same reserved vertices can safely be included in the counting bound for
each other position because the completed row is injective. -/
theorem fill_packed (S : Pack G P V p j f u v) (stock : Picks h A) (sep : Sep A V)
    (len : p<h+j) :
    ∃g,Row (fun t => A t ∨ Used v j t) (h+j) g ∧
      (∀i,i<j → g (u i+1)=v i) ∧
      (∀i,i<h+j → ¬A (g i) → ∃b,b<j ∧ i=u b+1 ∧ g i=v b) := by
  let E := fun i => ∃b,b<j ∧ u b+1=i
  let R := fun i t => (A t ∨ Used v j t) ∧ ∀b,b<j → u b+1=i → t=v b
  have lab : ∀i,∃b,E i → b<j ∧ u b+1=i := by
    intro i;by_cases e : E i
    · obtain ⟨b,h⟩ := e;exact ⟨b,fun _ => h⟩
    exact ⟨0,fun h => False.elim (e h)⟩
  let index := fun i => Classical.choose (lab i)
  have ix : ∀i,E i → index i<j ∧ u (index i)+1=i := fun i => Classical.choose_spec (lab i)
  have good : ∀i,i<h+j → E i → R i (v (index i)) := by
    intro i _ e;have hit := ix i e
    refine ⟨.inr ⟨_,hit.1,rfl⟩,?_⟩
    intro b hb eq
    exact congrArg v (S.gaps.inj _ _ hit.1 hb (by omega))
  have distinct : ∀i l,i<h+j → l<h+j → E i → E l → v (index i)=v (index l) → i=l := by
    intro i l _ _ e g q
    have left := ix i e;have right := ix l g
    have eq := S.ways.inj _ _ left.1 right.1 q
    rw [eq] at left;omega
  have other : ∀i,i<h+j → ¬E i → Picks (h+j) (R i) := by
    intro i _ e
    have more : Picks j (Used v j) := ⟨v,fun b hb => ⟨b,hb,rfl⟩,S.ways.inj⟩
    apply picks_join stock more
    · rintro _ a ⟨b,hb,rfl⟩;exact sep _ a (S.ways.mem _ hb)
    · exact fun _ a => ⟨.inl a,fun b hb t => False.elim (e ⟨b,hb,t⟩)⟩
    exact fun _ a => ⟨.inr a,fun b hb t => False.elim (e ⟨b,hb,t⟩)⟩
  obtain ⟨g,rg,ok⟩ := finish_gaps R E (fun i => v (index i)) good distinct other
  have atSlot : ∀i,i<j → g (u i+1)=v i := by
    intro i hi;have := S.gaps.mem _ hi
    exact (ok _ (by omega : u i+1<h+j)).2 i hi rfl
  refine ⟨g,⟨fun i hi => (ok _ hi).1,rg.inj⟩,atSlot,?_⟩
  intro i hi bad
  obtain ⟨b,hb,eq⟩ := (ok _ hi).1.resolve_left bad
  have := S.gaps.mem b hb
  exact ⟨b,hb,rg.inj _ _ hi (by omega) (eq.symm.trans (atSlot b hb).symm),eq.symm⟩

theorem packed_arc (R : Regions G A V X D) (S : Pack G P V p j f u v)
    (ha : A a) (hb : A b) (px : ∀t,P t → X t) (len : p<D-2+j)
    (rich : ∀x,P x → ∀a,A a → G.red x a) :
    ∃s t,Arc G (fun z => ((A z ∧ z≠a ∧ z≠b) ∨ Used v j z) ∨ P z)
       (D-2+j+p) s t ∧ G.red b s ∧ G.red t a := by
  let C := fun z => A z ∧ z≠a ∧ z≠b
  have ok : 2≤D := by
    by_cases small : j≤p
    · omega
    have cov : Covered p (fun t => t<p) := ⟨id,fun t h => ⟨t,h,rfl⟩⟩
    obtain ⟨i,hi,miss⟩ := cov.escape (by omega : p<j) u S.gaps.inj
    have := S.gaps.mem i hi;omega
  have stock : Picks (D-2) C := by
    apply picks_mono (drop_set (p:=D-2) R.size ((one_cover a).add (one_cover b)) (by omega)) (Nat.le_refl _)
    exact fun _ t => ⟨t.1,fun e => t.2 (.inl e),fun e => t.2 (.inr e)⟩
  obtain ⟨g,rg,_,forced⟩ := fill_packed S stock (fun _ t => R.av _ t.1) len
  have outer : ∀i,i<D-2+j → (i=0 ∨ p≤i) → C (g i) := by
    intro i hi left;apply Classical.byContradiction;intro no
    obtain ⟨q,hq,e,_⟩ := forced i hi no
    have := S.gaps.mem q hq;omega
  have edges : ∀i,i<p → G.red (g i) (f i) ∧ G.red (f i) (g (i+1)) := by
    intro i hi
    constructor
    · by_cases c : C (g i)
      · exact G.rsymm _ _ (rich _ (S.row.mem _ hi) _ c.1)
      obtain ⟨q,hq,eq,t⟩ := forced i (by omega) c
      rw [t,eq];exact G.rsymm _ _ (S.edge q hq).2
    by_cases c : C (g (i+1))
    · exact rich _ (S.row.mem _ hi) _ c.1
    obtain ⟨q,hq,eq,t⟩ := forced (i+1) (by omega) c
    rw [t,show i=u q by omega];exact (S.edge q hq).1
  refine ⟨_,_,weave g f len rg S.row ?_ (fun _ h => R.bx _ (px _ h)) ?_ edges ?_,?_,?_⟩
  · rintro _ (t|⟨i,hi,rfl⟩)
    · exact R.ba _ t.1
    exact R.bv _ (S.ways.mem _ hi)
  · rintro _ (t|⟨i,hi,rfl⟩) h
    · exact R.ax _ t.1 (px _ h)
    exact R.vx _ (S.ways.mem _ hi) (px _ h)
  · intro i lo hi
    exact R.red _ _ (outer _ (by omega) (.inr lo)).1 (outer _ hi (.inr (by omega))).1
      (fun e => by have := rg.inj i (i+1) (by omega) hi e;omega)
  · have c := outer 0 (by omega) (.inl rfl)
    exact R.red _ _ hb c.1 (Ne.symm c.2.2)
  have c := outer (D-2+j-1) (by omega) (.inr (by omega))
  exact R.red _ _ c.1 ha c.2.1
end WildCycles.Split
