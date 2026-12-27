import CriticalChoices
import JamXI
import PairSpacing
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem trio
    (hx : c.Out x) (no : ¬ Has n (m+1) G.blue) (m10 : m=10) (n14 : n=14)
    (many : Picks 4 (Mask G c x)) (top : ∀u,c.Out u → Covered 4 (Mask G c u))
    (vc : Picks 6 (Rest c (After G c x))) (pc : Picks 3 P) (px : ∀u,P u → c.Out u) :
    ∃y,P y ∧ Picks 3 (Contact G c x y) := by
  apply Classical.byContradiction;intro noall
  have tight : ∀y,P y → c.Out (mate y) ∧ Sep (Mask G c y) (Shifted m (Mask G c x))
      ∧ Picks 4 (Mask G c y) := by
    intro y hy
    have oy := px y hy
    have small : Covered 2 (Contact G c x y) :=
      (pick_or_cover 2 _).resolve_left (fun h => noall ⟨y,hy,h⟩)
    let T := fun v => Rest c (After G c x) v ∧ ¬Contact G c x y v
    have four : Picks 4 T := drop_set vc small (by omega)
    have blue : ∀v,T v → Spoke G c y v := by
      intro v t
      exact ⟨t.1.1,(G.cover _ _ oy.1 t.1.1.bd (oy.ne t.1.1)).resolve_left
        (fun r => t.2 ⟨t.1,r⟩)⟩
    have exactT : ∀v,Spoke G c y v → T v := by
      intro v b
      apply Classical.byContradiction;intro off
      have sub : Covered (4-1) T :=
        restrict_cov ((spokes_cov c (top _ oy)).erase b) (fun u t => ⟨blue u t,fun e => off (e ▸ t)⟩)
      have := count_le four sub;omega
    have my : mate y<n := by have := oy.1;unfold mate;split <;> omega
    have pair := G.pair oy.1 my (has_mate _)
    refine ⟨⟨my,?_⟩,?_,?_⟩
    · intro i hi e
      have t := exactT _ ⟨⟨i,hi,e.symm⟩,pair.2⟩
      exact t.2 ⟨t.1,pair.1⟩
    · rintro _ u ⟨i,hi,rfl⟩
      exact (exactT _ ⟨⟨_,u.1,rfl⟩,u.2⟩).1.2 ⟨i,hi,rfl⟩
    apply (pick_or_cover 3 _).resolve_right;intro few
    have := count_le four (restrict_cov (spokes_cov c few) blue);omega
  obtain ⟨f,mem,inj⟩ := pc
  let M := fun y => P (mate y)
  have mates : Picks 3 M := ⟨fun i => mate (f i),by
    intro i hi;unfold M;rw [mate_back];exact mem _ hi,fun i j hi hj e => inj i j hi hj (mate_inj e)⟩
  have mx : ∀y,M y → c.Out y := by
    intro y my;have := (tight _ my).1;rwa [mate_back] at this
  have pair : ∃y,P y ∧ M y := by
    apply Classical.byContradiction;intro none
    have pool := picks_join (W:=c.Out) (show Picks 3 P from ⟨f,mem,inj⟩) mates
      (fun z p h => none ⟨z,p,h⟩) px mx
    have := count_le pool (c.outside_cover (k:=4) (by omega));omega
  obtain ⟨y,hy,yy⟩ := pair
  have u := tight y hy
  have v := tight (mate y) yy
  have := pair_capacity no (px _ hy) u.1 hx (has_mate _) u.2.1 v.2.1 u.2.2 v.2.2 many
  omega

end WildCycles.Track
