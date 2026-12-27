import SeparateXIV
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem spots_of_pairs (hx : c.Out x) (no : ¬ Has n (m+1) G.blue) (many : Picks D (Mask G c x))
    (top : ∀u,c.Out u → Covered D (Mask G c u))
    (only : ∀u y,c.Out u → c.Out y → ∀v,S v → G.red u v → G.red y v → u=y)
    (clean : ∀y,c.Out y → Sep (Mask G c y) (Shifted m (Mask G c x)))
    (sc : Picks D S) (sv : ∀v,S v → InTour c v)
    (lim : m+2≤3*D) (hy : c.Out y) (hz : c.Out z) (pair : Wild y z) :
    Picks 2 (classHit G S c.Out (y/2)) := by
  obtain ⟨p,hp,picks⟩ := measure (top _ hy)
  obtain ⟨q,hq,picks'⟩ := measure (top _ hz)
  have size := pair_capacity no hy hz hx pair (clean _ hy) (clean _ hz) picks.1 picks'.1 many
  have supply : ∀u i,c.Out u → Covered i (Mask G c u) →
      Picks (D-i) (fun v => S v ∧ G.red u v) := by
    intro u i out cov
    by_cases small : i≤D
    · refine picks_mono (drop_set (p:=D-i) sc (missed out cov) (by omega)) (Nat.le_refl _) ?_
      exact fun _ h => ⟨h.1,Classical.byContradiction (fun bad => h.2 ⟨sv _ h.1,bad⟩)⟩
    exact ⟨id,by intro i h;omega,by intro i j h;omega⟩
  have cnt : Picks (D-p+(D-q)) (classHit G S c.Out (y/2)) :=
    picks_join (supply _ _ hy picks.2) (supply _ _ hz picks'.2)
      (fun _ f t => pair.2 (only _ _ hy hz _ f.1 f.2 t.2))
      (fun _ h => ⟨h.1,y,hy,rfl,h.2⟩)
      (fun _ h => ⟨h.1,z,hz,pair.1.symm,h.2⟩)
  exact picks_mono cnt (by omega) (fun _ t => t)

theorem one_more_place (R : Regions G A V X D) (xc : Picks k X)
    (hk : 4≤k) (hd : 3≤D)
    (rich : ∀u,X u → ∀b,A b → G.red u b)
    (stock : Picks (k-2) W) (sub : ∀u,W u → V u)
    (shared : ∀u,X u → ∀b,W b → G.red u b)
    (sv : ∀u,S u → V u) (avoid : Sep S W) (sc : Covered D S)
    (ec : Covered (k-2) (Unclaimed A V))
    (single : ∀u,X u → ¬X (mate u) → ∃v,S v ∧ G.red u v)
    (double : (∀u y,X u → X y → ∀v,S v → G.red u v → G.red y v → u=y) →
      ∀u y,X u → X y → Wild u y → Picks 2 (classHit G S X (u/2))) :
    Has n (D+(2*k-1)) G.red := by
  apply Classical.byContradiction;intro bad
  have ban := fun v h x hx r => bad ∘ extra_circle R xc hk hd rich stock sub shared (sv v h) (avoid v h) (x:=x) hx r
  have only : ∀u y,X u → X y → ∀v,S v → G.red u v → G.red y v → u=y := by
    intro u y hu hy v hv r t
    exact Classical.byContradiction (fun ne => ban v hv u hu r (.inl ⟨y,hy,Ne.symm ne,t⟩))
  have spots := distinct_spots sc xc only single (double only)
  have bound : Covered (k-2) (fun v => S v ∧ ∃u,X u ∧ G.red u v) := by
    apply restrict_cov ec
    rintro v ⟨hv,u,hu,r⟩
    refine ⟨sv _ hv,fun ha => ban v hv u hu r (.inr ⟨mate v,ha,?_⟩)⟩
    exact G.rsymm _ _ (G.pair (R.bv _ (sv _ hv)) (R.ba _ ha) (has_mate v)).1
  have := count_le spots bound
  omega

#print axioms Track.one_more_place
end WildCycles.Track
