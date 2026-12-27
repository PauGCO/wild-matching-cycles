import BudgetXIII
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

def Support (G : Game n) (A V : Nat → Prop) (v : Nat) (h : Nat) : Prop :=
  Picks h (fun u => V u ∧ A (mate u) ∧ G.red v u)

theorem chain_boost (hx : c.Out x) (no : ¬ Has n (m+1) G.blue) (many : Picks D (Mask G c x))
    (top : ∀u,c.Out u → Covered D (Mask G c u))
    (R : Regions G A V c.Out D)
    (ac : Count D A) (vc : Count (D+w) V) (ring : ∀v,V v → InTour c v)
    (pc : Count (k-q) P) (px : ∀v,P v → c.Out v)
    (clean : ∀y,P y → Sep (Mask G c y) (Shifted m (Mask G c x)))
    (iso : ∀a,A a → ¬(A (mate a) ∨ P (mate a)))
    (ec : Covered (w+q) (Unclaimed A V)) (sz : n=m+k)
    (rate : m=2*D+w) (scale : k+u=w+2*r) (unit : u≤1)
    (space : y=0 ∨ (y+q+u≤r ∧ (D+w)/2+w+q+2*y≤D+w)) :
    Picks y (fun z => P z ∧ Support G A V z (2*y)) := by
  rcases space with rfl|⟨bo,goal⟩
  · exact ⟨id,by intro i hi;omega,by intro i j hi;omega⟩
  have ap : Sep A P := fun t h a => R.ax _ h (px _ a)
  have bd : ∀z,A z ∨ P z → z<2*((n+1)/2) := by
    intro z h
    have : z<n := h.elim (R.ba _) (fun t => (px _ t).1)
    omega
  have low := low_blue_choice hx no many top px clean
      (pair_stock (j:=y) ac.1 pc.1 ap bd iso (by omega)) rate
  refine picks_mono low (Nat.le_refl _) ?_
  rintro z ⟨hz,cap⟩
  have rem := (missed (px _ hz) cap).add ec
  refine ⟨hz,picks_mono (drop_set (p:=2*y) vc.1 rem (by omega)) (Nat.le_refl _) ?_⟩
  rintro v ⟨hv,out⟩
  exact ⟨hv,Classical.byContradiction (fun h => out (.inr ⟨hv,h⟩)),
      Classical.byContradiction (fun h => out (.inl ⟨ring _ hv,h⟩))⟩

theorem double_chain (hx : c.Out x) (no : ¬ Has n (m+1) G.blue) (many : Picks D (Mask G c x))
    (top : ∀u,c.Out u → Covered D (Mask G c u))
    (R : Regions G A V c.Out D)
    (ac : Count D A) (vc : Count (D+w) V) (ring : ∀v,V v → InTour c v)
    (pc : Count (k-q) P) (px : ∀v,P v → c.Out v)
    (clean : ∀y,P y → Sep (Mask G c y) (Shifted m (Mask G c x)))
    (iso : ∀a,A a → ¬(A (mate a) ∨ P (mate a)))
    (ec : Covered (w+q) (Unclaimed A V)) (sz : n=m+k)
    (rate : m=2*D+w) (scale : k+u=w+2*r) (unit : u≤1)
    (rich : ∀y,P y → ∀a,A a → G.red y a)
    (qc : Picks q Q) (qx : ∀v,Q v → c.Out v) (pq : Sep P Q)
    (stock : Picks D (fun v => V v ∧ ∀y,Q y → G.red y v))
    (large : 3≤D) (test : CanBuild k r D w u q) : Has n (D+(2*k-r)) G.red := by
  obtain ⟨p,t,y,tq,pk,lim,order,aa,sp⟩ := test
  obtain ⟨f,mem,inj⟩ := chain_boost hx no many top R ac vc ring pc px clean iso ec sz rate scale unit sp
  let Y := Used f y
  have yc : Count y Y := Count.row f (show Row (fun z => P z ∧ Support G A V z (2*y)) y f from ⟨mem,inj⟩)
  have ys : ∀z,Y z → P z ∧ Support G A V z (2*y) := by
    rintro z ⟨i,hi,rfl⟩;exact mem i hi
  have arms : Picks (2*(t+y)) (fun v => V v ∧ A (mate v) ∧ ∀x,Q x → G.red x v) := by
    refine picks_mono (drop_set (p:=2*(t+y)) stock ec (by omega)) (Nat.le_refl _) ?_
    rintro z ⟨⟨vz,red⟩,free⟩
    exact ⟨vz,Classical.byContradiction (fun h => free ⟨vz,h⟩),red⟩
  obtain ⟨a,b,ha,hb,ab,body⟩ := dual_arms R (drop_set (p:=p) pc.1 yc.2 (by omega))
    (fun z h => px _ h.1) (fun z h => rich _ h.1) (picks_mono qc tq (fun _ z => z)) qx
    (fun i h l => pq i h.1 l) arms yc.1 (fun z h => px _ (ys _ h).1)
    (fun z a b => a.2 b) (fun z a b => pq z (ys _ b).1 a) (fun z h => (ys _ h).2) lim
  rw [show D+p+3*(t+y)=D+(2*k-r) by omega] at body
  exact body.close (by omega) (R.red _ _ hb ha (ab (by omega)).symm)

#print axioms Track.chain_boost
#print axioms Track.double_chain
end WildCycles.Track
