import PathXI
set_option autoImplicit false
set_option maxHeartbeats 6200000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}

variable {F : Nat → Prop} {e : Nat → Nat}

variable {B : Nat}

def Loose (A V : Nat → Prop) (a b v : Nat) :=
  V v ∧ (¬A (mate v) ∨ mate v=a ∨ mate v=b)

theorem lock_count (ac : Count D A) (vc : Count (D+w) V)
    (mates : Covered q (fun u => A u ∧ ¬V (mate u))) (a b : Nat) :
    Covered (w+q+2) (Loose A V a b) := by
  apply (pick_or_cover _ _).resolve_left;intro over
  have tight : Picks (D-(q+2)) (fun v => V v ∧ ¬Loose A V a b v) := by
    by_cases small : D<q+2
    · exact ⟨id,by intro i hi;omega,by intro i hi;omega⟩
    obtain ⟨f,mem,inj⟩ := drop_set (p:=D-(q+2)) ac.1 (mates.add ((one_cover a).add
      (one_cover b))) (by omega)
    refine ⟨fun i => mate (f i),?_,fun i l hi hl h => inj _ _ hi hl (mate_inj h)⟩
    intro i hi;obtain ⟨ha,fr⟩ := mem _ hi
    refine ⟨Classical.byContradiction (fun h => fr (.inl ⟨ha,h⟩)),?_⟩
    rintro ⟨_,bad⟩;rw [mate_back] at bad
    exact fr (.inr (bad.resolve_left (fun h => h ha)))
  have count := count_le (picks_join over tight (fun _ x y => y.2 x)
    (fun _ x => x.1) (fun _ x => x.1)) vc.2
  omega

theorem arm_cov (R : Regions G A V X D) (arm : Arm G A V x a z i) :
    Covered (i-1) (fun v => V v ∧ v=z) := by
  rcases arm with ⟨ha,_,⟨rfl,rfl⟩|⟨rfl,_⟩⟩
  · exact ⟨id,by rintro _ ⟨h,rfl⟩;exact False.elim (R.av _ ha h)⟩
  exact restrict_cov (one_cover z) (fun _ t => t.2)

theorem build (R : Regions G A V X D) (ac : Count D A) (vc : Count (D+w) V)
    (mates : Covered q (fun u => A u ∧ ¬V (mate u))) (pc : Count p P) (px : ∀u,P u → X u)
    (left : Arm G A V x a z i) (right : Arm G A V y b u l) (ne : a≠b)
    (rich : ∀x,P x → ∀v,A v → G.red x v)
    (stock : ∀x,P x → Picks w (fun v => V v ∧ G.red x v))
    (lim : p<D) (large : 2≤D)
    (num : ∀s,s<j → s≤p ∧ s+2≤w-(i-1+(l-1)) ∧ w+q+2<(p-s)*(w-(i-1+(l-1))-s)+s) :
    ∃g,Row (fun v => V v ∧ ¬(v=z ∨ v=u)) j g ∧
      Arc G (fun v => (A v ∨ P v) ∨ Used g j v) (D+p+j) b a := by
  let W := fun v => V v ∧ ¬(v=z ∨ v=u)
  have ap : Sep A P := fun _ h t => R.ax _ h (px _ t)
  have C : Board G A P W (Loose A V a b) (D+p) p (w+q+2) (w-(i-1+(l-1))) a b := by
    refine ⟨ac.sum pc ap,?_,ap,lock_count ac vc mates a b,?_⟩
    · apply picks_mono pc.1 (Nat.le_refl _)
      intro v hv;refine ⟨hv,?_⟩
      by_cases small : w<i-1+(l-1)
      · exact ⟨id,by intro i hi;omega,by intro i hi;omega⟩
      have ban := (arm_cov R left).add (arm_cov R right)
      apply picks_mono (drop_set (p:=w-(i-1+(l-1))) (stock _ hv) ban (by omega)) (Nat.le_refl _)
      rintro t ⟨h,f⟩
      refine ⟨⟨h.1,?_⟩,h.2⟩
      rintro (e|e)
      · exact f (.inl ⟨h.1,e⟩)
      exact f (.inr ⟨h.1,e⟩)
    intro v h no
    have m : A (mate v) := Classical.byContradiction (fun e => no ⟨h.1,.inl e⟩)
    exact ⟨m,fun e => no ⟨h.1,.inr (.inl e)⟩,fun e => no ⟨h.1,.inr (.inr e)⟩,
      G.rsymm _ _ (G.pair (R.bv _ h.1) (R.ba _ m) (has_mate _)).1⟩
  have fit := grow C left.1 right.1 (base_fit ac.1 pc.1 ap left.1 right.1 ne large lim) num
  exact frame_arc fit (by omega) R.ba (fun _ t => R.bv _ t.1) (fun _ h => R.bx _ (px _ h))
    (fun _ h t => R.av _ h t.1) (fun _ h t => R.vx _ t.1 (px _ h)) R.red rich

#print axioms Track.build
end WildCycles.Track
