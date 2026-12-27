import MarkEndXVII
set_option autoImplicit false
set_option maxHeartbeats 6500000
namespace WildCycles.Finish
open Split Critical Degree Folds Track
variable {n b c a j k i l u v x y z f g e r w B m D d δ ρ σ T F M α L N : Nat} {G : Game n}
  {p q s h t o l₁ l₂ t₁ t₂ : List Nat} {P V J Y A H Q X U I Z : Nat → Prop} {R : Adj}
  {C : Tour n m G.blue} {d₀ d₁ : Int}

theorem pickedList (nd : p.Nodup) : Picks p.length (fun u => u∈p) := by
  exact ⟨fun i => p[i]?.getD 0,
    by intro i hi;simp [List.getElem?_eq_getElem hi],
    by intro i j hi hj;simp only [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some]
       intro eq;apply Classical.byContradiction;intro ne
       rcases Nat.lt_or_gt_of_ne ne with lt|lt
       · exact List.pairwise_iff_getElem.mp nd i j hi hj lt eq
       exact List.pairwise_iff_getElem.mp nd j i hj hi lt eq.symm⟩

theorem Prepared.plain (f0 : Prepared G C A P V Q H p q k D N w M u)
    (le : M≤D) :
    Picks (w+M) (fun v => V v ∧ ¬A (mate v)) := by
  have count : Count (M+(D-M)) A := by rw [Nat.add_sub_of_le le];exact f0.data.anchors
  have cap := (count.split f0.direct (fun _ z0 => z0.1)).2.map mate
  apply picks_mono (drop_set (p:=w+M) f0.vc.1 cap (by omega)) (by omega)
  exact fun v e => ⟨e.1,fun h => e.2 ⟨_,⟨h,fun w0 => w0.2 (by rw [mate_back];exact e.1)⟩,mate_back v⟩⟩

theorem Stage.must (st : Stage G P V (Plus J v) p t B b a c)
    (sep : Sep P V) (incl : ∀u,J u → V u) (ma : MatchTo G J Y)
    (guard : ∀u,Y u → ¬P (mate u)) (back : ∀u,V u → Y (mate u) → J u)
    (stock : Picks (B+1) (fun u => V u ∧ ¬J u)) (mem : v∈t) :
    ∀d,¬Crew G P V J (t++p) b a d := by
  intro d0 normal
  obtain ⟨l,h,_⟩ := normal.place ma st.simple sep incl
  have small : Picks a (fun u => u∈l) := by rw [←h.length];exact pickedList h.simple
  have job : ∀x∈l,mate x∈t ∧ J (mate x) := by
    intro x hx
    obtain ⟨y0,m⟩ := h.labels x hx
    have mt := (List.mem_append.mp m).resolve_right (fun k0 => guard _ y0 (st.ordinary _ k0))
    exact ⟨mt,back _ (st.positions _ mt) (by rwa [mate_back])⟩
  have pin : Picks a (fun u => u∈t ∧ J u) := by
    obtain ⟨f0,loc,inj⟩ := small
    exact ⟨fun i => mate (f0 i),fun _ hi => job _ (loc _ hi),
      fun i j hi hj e => inj _ _ hi hj (mate_inj e)⟩
  have enough := picks_join (W:=fun u => u∈t ∨ Plain V (Plus J v) t u)
    pin stock (fun _ j0 bad => bad.2 j0.2) (fun _ j0 => .inl j0.1) (by
      intro z0 hz
      by_cases h0 : z0∈t
      · exact .inl h0
      exact .inr ⟨hz.1,h0,fun j0 => j0.elim hz.2 (fun eq => h0 (eq.symm ▸ mem))⟩)
  have := numBound enough ((coverList t).add st.left) (fun _ h0 => h0)
  have := st.slack
  omega

/-- Only one local augmentation is needed. The fixed positions are kept. -/
def Stopped (G : Game n) (P V J : Nat → Prop) (p t : List Nat) (B : Nat) :=
   ∀z b a c,¬Stage G P V J p (z::t) B b a c

#print axioms Finish.Stage.must
end WildCycles.Finish
