import OneMateXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem one_tap {E : Nat}
    (R : Regions G A V X D) (ac : Count D A) (vc : Count (D+w) V) (xc : Count D X)
    (mates : Covered E (fun u => A u ∧ ¬V (mate u))) (tiny : E≤1) (hy : X y)
    (rich : ∀u,X u → u≠y → ∀v,A v → G.red u v)
    (miss : ∀u,X u → Covered D (Missing G A V u))
    (large : 5≤D) (rate : w+2=D)
    (stock : Picks (w+E) (fun v => V v ∧ G.red y v)) (low : ¬Supply G A V y)
    (some : ∃v,V v ∧ A (mate v) ∧ G.red y v) :
    Has n (3*D-2) G.red := by
  let P := fun u => X u ∧ u≠y
  have pc : Count (D-1) P := (show Count (1+(D-1)) X by
    rw [show 1+(D-1)=D by omega];exact xc).split (Count.single y) (by rintro _ rfl;exact hy)
  have contacts : ∀u,P u → Picks w (fun v => V v ∧ G.red u v) := by
    intro u h
    apply picks_mono (drop_set (p:=w) vc.1 (miss _ h.1) (by omega)) (Nat.le_refl _)
    exact fun _ t => ⟨t.1,Classical.byContradiction (fun u => t.2 ⟨.inr t.1,u⟩)⟩
  have bound : Covered 1 (fun u => A u ∧ ¬V (mate u)) := by
    obtain ⟨f,t⟩ := mates
    exact ⟨f,fun _ e => by obtain ⟨i,hi,e⟩ := t _ e;exact ⟨i,by omega,e⟩⟩
  have poor := (pick_or_cover 1 (fun v => V v ∧ A (mate v) ∧ G.red y v)).resolve_left low
  obtain ⟨e,_,lim,ec⟩ := free_count ac vc mates
  have one : Covered 1 (fun z => Unclaimed A V z ∧ ¬G.red y z) := by
    apply (pick_or_cover 1 _).resolve_left;intro two
    have left : Picks (w+E-1) (fun z => Unclaimed A V z ∧ G.red y z) := by
      apply picks_mono (drop_set (p:=w+E-1) stock poor (by omega)) (Nat.le_refl _)
      exact fun _ t => ⟨⟨t.1.1,fun h => t.2 ⟨t.1.1,h,t.1.2⟩⟩,t.1.2⟩
    have := count_le (picks_join left two (fun _ z h => h.2 z.2)
      (fun _ t => t.1) (fun _ t => t.1)) ec.2
    omega
  obtain ⟨z,hz,hb,hit⟩ := some
  have lost : Picks (D-2) (fun u => V u ∧ ¬G.red y u) := by
    apply picks_mono (drop_set (p:=D-2) vc.1 (ec.2.add poor) (by omega)) (Nat.le_refl _)
    rintro u ⟨h,free⟩
    have ok : A (mate u) := Classical.byContradiction (fun b => free (.inl ⟨h,b⟩))
    exact ⟨h,fun red => free (.inr ⟨h,ok,red⟩)⟩
  obtain ⟨a,ha,ne,red⟩ : ∃a,A a ∧ a≠mate z ∧ G.red y a := by
    apply Classical.byContradiction;intro no
    have none : Picks (D-1) (fun a => A a ∧ ¬G.red y a) := by
      apply picks_mono (drop_set (p:=D-1) ac.1 (one_cover (mate z)) (by omega)) (Nat.le_refl _)
      exact fun _ t => ⟨t.1,fun r => no ⟨_,t.1,t.2,r⟩⟩
    have := count_le (picks_join none lost (fun _ h t => R.av _ h.1 t.1)
       (fun _ t => ⟨.inl t.1,t.2⟩) (fun _ t => ⟨.inr t.1,t.2⟩)) (miss _ hy)
    omega
  have right : Arm G A V y (mate z) (mate (mate z)) 2 := by
    rw [mate_back];exact ⟨hb,hit,.inr ⟨rfl,hz,G.rsymm _ _ (G.pair (R.bv _ hz) (R.ba _ hb)
      (has_mate _)).1⟩⟩
  exact one_mate R ac vc bound pc (fun _ h => h.1) hy (fun t => t.2 rfl)
    ⟨ha,red,.inl ⟨rfl,rfl⟩⟩ right ne (fun u h => rich u h.1 h.2) contacts large rate one
#print axioms Track.one_tap
end WildCycles.Track
