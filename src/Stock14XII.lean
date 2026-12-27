import ListRingXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem stock14 (hx : c.Out x) (no : ¬ Has n (m+1) G.blue) (m14 : m=14) (n19 : n=19)
    (many : Picks 6 (Mask G c x)) (top : ∀u,c.Out u → Covered 6 (Mask G c u))
    (vc : Picks 8 (Rest c (After G c x))) (pc : Picks 4 P) (px : ∀u,P u → c.Out u)
    (clean : ∀u,P u → Sep (Mask G c u) (Shifted m (Mask G c x))) :
    ∃y,P y ∧ Picks 3 (Contact G c x y) := by
  apply Classical.byContradiction;intro noall
  let T := fun y => P y ∧ y≠18
  have tight : ∀y,T y → c.Out (mate y) ∧ Picks 6 (Mask G c y) := by
    intro y hy
    have low := (pick_or_cover 2 (Contact G c x y)).resolve_left (fun f => noall ⟨y,hy.1,f⟩)
    have oy := px y hy.1
    have lost : Picks 6 (Avoid G (Rest c (After G c x)) y) :=
      picks_mono (drop_set (p:=6) vc low (by decide)) (Nat.le_refl _)
        (fun _ z => ⟨z.1,fun t => z.2 ⟨z.1,t⟩⟩)
    have away := avoid_mate oy (fun _ h => h.1) (top _ oy) lost
    have pts := on_positions (c:=c) (P:=Avoid G (Rest c (After G c x)) y) (fun _ t => t.1.1) lost
    have bd := oy.1
    have ne := hy.2
    exact ⟨⟨by unfold mate;split <;> omega,fun i hi e => away ⟨i,hi,e.symm⟩⟩,
      picks_mono pts (Nat.le_refl _) (fun _ t =>
       ⟨t.1,(G.cover _ _ oy.1 (c.bound _ t.1) (oy.2 _ t.1)).resolve_left t.2.2⟩)⟩
  have three : Picks 3 T := drop_set pc (one_cover 18) (by decide)
  obtain ⟨f,mem,inj⟩ := three
  let M := fun y => T (mate y)
  have mates : Picks 3 M := ⟨fun i => mate (f i),by
    intro i hi;unfold M;rw [mate_back];exact mem _ hi,fun i j hi hj e => inj i j hi hj (mate_inj e)⟩
  have mx : ∀y,M y → c.Out y := by
    intro y my;have := (tight _ my).1;rwa [mate_back] at this
  have pair : ∃y,T y ∧ M y := by
    apply Classical.byContradiction;intro none
    have pool := picks_join (W:=c.Out) (show Picks 3 T from ⟨f,mem,inj⟩) mates
      (fun z p h => none ⟨z,p,h⟩) (fun _ h => px _ h.1) mx
    have := count_le pool (c.outside_cover (k:=5) (by omega));omega
  obtain ⟨y,hy,yy⟩ := pair
  have u := tight y hy
  have v := tight (mate y) yy
  have := pair_capacity no (px _ hy.1) u.1 hx (has_mate _) (clean _ hy.1)
     (clean _ yy.1) u.2 v.2 many
  omega

theorem extra14 (hx : c.Out x) (no : ¬ Has n (m+1) G.blue) (m14 : 13≤m ∧ m≤14)
    (many : Picks 6 (Mask G c x)) (vc : Picks (m-6) (Rest c (After G c x)))
    (clean : ∀u,c.Out u → Sep (Mask G c u) (Shifted m (Mask G c x)))
    (hy : c.Out y) (hz : c.Out (mate y)) :
    ∃u,c.Out u ∧ Picks 4 (Contact G c x u) := by
  apply Classical.byContradiction;intro fail
  have high : ∀u,c.Out u → Picks (m-9) (Mask G c u) := by
    intro u hu
    have low := (pick_or_cover 3 (Contact G c x u)).resolve_left (fun f => fail ⟨u,hu,f⟩)
    have lost : Picks (m-9) (Avoid G (Rest c (After G c x)) u) :=
      picks_mono (drop_set (p:=m-9) vc low (by omega)) (Nat.le_refl _)
        (fun _ z => ⟨z.1,fun t => z.2 ⟨z.1,t⟩⟩)
    have pts := on_positions (c:=c) (P:=Avoid G (Rest c (After G c x)) u) (fun _ t => t.1.1) lost
    exact picks_mono pts (Nat.le_refl _) (fun _ t =>
       ⟨t.1,(G.cover _ _ hu.1 (c.bound _ t.1) (hu.2 _ t.1)).resolve_left t.2.2⟩)
  have := pair_capacity no hy hz hx (has_mate _) (clean _ hy) (clean _ hz)
    (high _ hy) (high _ hz) many
  omega
#print axioms Track.stock14
#print axioms Track.extra14
end WildCycles.Track
