import ExtraXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

def PairedArms (G : Game n) (A V : Nat → Prop) (x y : Nat) :=
  ∃a b, a≠b ∧ Arm G A V x a (mate a) 2 ∧ Arm G A V y b (mate b) 2

def Supply (G : Game n) (A V : Nat → Prop) (y : Nat) :=
  Picks 2 (fun v => V v ∧ A (mate v) ∧ G.red y v)

theorem take_arms (R : Regions G A V X D) (s : Supply G A V x) (t : Supply G A V y) :
    PairedArms G A V x y := by
  obtain ⟨v,hv⟩ := first_at s (by omega)
  obtain ⟨u,hu,ne⟩ := has_extra t (one_cover v) (by omega)
  refine ⟨mate v,mate u,fun e => ne (mate_inj e.symm),?_,?_⟩
  · rw [mate_back]
    exact ⟨hv.2.1,hv.2.2,.inr ⟨rfl,hv.1,
      G.rsymm _ _ (G.pair (R.bv _ hv.1) (R.ba _ hv.2.1) (has_mate _)).1⟩⟩
  rw [mate_back]
  exact ⟨hu.2.1,hu.2.2,.inr ⟨rfl,hu.1,
    G.rsymm _ _ (G.pair (R.bv _ hu.1) (R.ba _ hu.2.1) (has_mate _)).1⟩⟩

theorem tap (hx : c.Out x) (no : ¬ Has n (m+1) G.blue) (hy : ExceptionalBase G c x y)
    (many : Picks D (Mask G c x))
    (pool : Covered h (Unclaimed (After G c x) (Rest c (After G c x)))) (room : h+2≤D) :
    Supply G (After G c x) (Rest c (After G c x)) y := by
  obtain ⟨f,mem,inj⟩ := many
  have t : Picks D (Contact G c x y) :=
    ⟨fun i => Hpos (J:=G) c (f i),fun _ h => common_H hx no hy (mem _ h),
      fun i j hi hj e => inj _ _ hi hj (H_injective (G:=G) (c:=c) (mem _ hi).1 (mem _ hj).1 e)⟩
  apply picks_mono (drop_set (p:=2) t pool (by omega)) (Nat.le_refl _)
  exact fun _ v => ⟨v.1.1,Classical.byContradiction (fun h => v.2 ⟨v.1.1,h⟩),v.1.2⟩

theorem empty_side (R : Regions G A V c.Out D)
    (no : ¬ Has n (m+1) G.blue) (hx : c.Out x) (many : Picks D (Mask G c x))
    (xc : Picks k c.Out) (room : (n+1)/2+1≤D+k)
    (enough : m+3≤3*D) (inring : ∀v,V v → InTour c v)
    (isolated : ∀a,A a → V (mate a))
    (clean : ∀y,c.Out y → Sep (Mask G c y) (Shifted m (Mask G c x))) :
    ∃y,c.Out y ∧ Supply G A V y := by
  have bd : ∀v,A v ∨ c.Out v → v<2*((n+1)/2) := by
    intro v h;have : v<n := h.elim (R.ba _) (fun t => t.1);omega
  have iso : ∀a,A a → ¬(A (mate a) ∨ c.Out (mate a)) := by
    intro a ha u
    exact u.elim (fun t => R.av _ t (isolated _ ha)) (R.vx _ (isolated _ ha))
  obtain ⟨y,⟨hy,hz,_⟩⟩ := first_at (pair_stock R.size xc R.ax bd iso room) (by omega)
  apply Classical.byContradiction;intro fail
  have high : ∀y,c.Out y → Picks (D-1) (Mask G c y) := by
    intro y out
    have low := (pick_or_cover 1 (fun v => V v ∧ A (mate v) ∧ G.red y v)).resolve_left
      (fun p => fail ⟨y,out,p⟩)
    obtain ⟨f,mem,inj⟩ := drop_set (p:=D-1) R.size (low.map mate) (by omega)
    have ex := fun i (h : i<D-1) => inring _ (isolated _ (mem _ h).1)
    let e := fun i => if h : i<D-1 then Classical.choose (ex i h) else 0
    have ok : ∀i,i<D-1 → e i<m ∧ c.v (e i)=mate (f i) := by
      intro i hi;unfold e;rw [dif_pos hi];exact Classical.choose_spec (ex _ hi)
    refine ⟨e,fun i h => ⟨(ok i h).1,?_⟩,?_⟩
    · have v := isolated _ (mem _ h).1
      rw [(ok _ h).2]
      apply (G.cover _ _ out.1 (R.bv _ v) (out.ne (inring _ v))).resolve_left
      intro red
      exact (mem _ h).2 ⟨_,⟨v,by rw [mate_back];exact (mem _ h).1,red⟩,mate_back _⟩
    intro i j hi hj eq
    exact inj _ _ hi hj (mate_inj (by rw [←(ok _ hi).2,←(ok _ hj).2,eq]))
  have := pair_capacity no hy hz hx (has_mate _) (clean _ hy) (clean _ hz)
    (high _ hy) (high _ hz) many
  omega

#print axioms Track.empty_side
end WildCycles.Track
