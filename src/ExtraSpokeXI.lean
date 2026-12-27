import QuotaTurnXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem stock_extra {E : Nat}
    (no : ¬ Has n (m+1) G.blue) (hx : c.Out x) (many : Picks D (Mask G c x))
    (top : ∀u,c.Out u → Covered D (Mask G c u))
    (ac : Count D A) (vc : Count (D+w) V) (ring : ∀v,V v → InTour c v)
    (pc : Count p P) (px : ∀y,P y → c.Out y)
    (clean : ∀y,P y → Sep (Mask G c y) (Shifted m (Mask G c x)))
    (ap : Sep A P) (iso : ∀a,A a → ¬P (mate a))
    (outside : Covered 1 (fun y => c.Out y ∧ ¬P y))
    (off : ∀a,A a → ¬V (mate a) → c.Out (mate a))
    (sz : Count (2*B) W) (mw : Mates W)
    (ec : Count E (Unclaimed A V)) (rich : w<E)
    (even : n%2=0) (short : m<3*D) (extra : 2*B<p) :
    ∃y,P y ∧ ¬W y ∧ Picks (w+1) (fun z => V z ∧ G.red y z) := by
  obtain ⟨a,ha,miss⟩ : ∃a,A a ∧ ¬V (mate a) := by
    apply Classical.byContradiction;intro none
    have low : Covered 0 (fun u => A u ∧ ¬V (mate u)) :=
      ⟨id,fun u t => False.elim (none ⟨u,t⟩)⟩
    obtain ⟨_,_,ub,cnt⟩ := free_count ac vc low
    have := count_le ec.1 cnt.2;omega
  have far : c.Out (mate a) ∧ ¬P (mate a) := ⟨off a ha miss,iso a ha⟩
  have nil := outside.erase far
  apply Classical.byContradiction;intro fail
  have weak : ∀y,P y → ¬W y → Picks D (Avoid G V y) := by
    intro y h hy
    have low := (pick_or_cover w (fun z => V z ∧ G.red y z)).resolve_left (fun q => fail ⟨y,h,hy,q⟩)
    exact picks_mono (drop_set (p:=D) vc.1 low (by omega)) (Nat.le_refl _)
      (fun _ z => ⟨z.1,fun t => z.2 ⟨z.1,t⟩⟩)
  have contacts : ∀y,P y → ¬W y → Picks D (Mask G c y) := by
    intro y h hy
    have pts := on_positions (c:=c) (P:=Avoid G V y) (fun _ t => ring _ t.1) (weak _ h hy)
    exact picks_mono pts (Nat.le_refl _) (fun _ t =>
       ⟨t.1,(G.cover _ _ (px _ h).1 (c.bound _ t.1) ((px _ h).2 _ t.1)).resolve_left t.2.2⟩)
  obtain ⟨y,h,hy⟩ := has_extra pc.1 sz.2 extra
  have out : c.Out (mate y) := by
    have bound := (px y h).1
    have gone := avoid_mate (px y h) ring (top y (px y h)) (weak y h hy)
    exact ⟨by unfold mate;split <;> omega,fun i hi e => gone ⟨i,hi,e.symm⟩⟩
  have mateP : P (mate y) := by
    apply Classical.byContradiction;intro bad
    have ne : mate y≠mate a := fun e => ap _ ha (mate_inj e ▸ h)
    obtain ⟨f,t⟩ := nil
    obtain ⟨i,hi,_⟩ := t _ ⟨⟨out,bad⟩,ne⟩;omega
  have bot := pair_capacity no (px y h) out hx (has_mate y) (clean _ h) (clean _ mateP)
    (contacts y h hy) (contacts _ mateP (fun g => hy (by rw [←mate_back y];exact mw _ g))) many
  omega
#print axioms Track.stock_extra
end WildCycles.Track
