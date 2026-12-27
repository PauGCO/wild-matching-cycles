import Thirteen
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace WildCycles.Critical
open Split
variable {n m i x y a b s t : Nat} {J : Game n}

def skipPair (x i : Nat) : Nat := if i/2 < x/2 then i else i+2

theorem skip_place (hx : x<n) (_hy : mate x<n) :
    Placement n (n-2) (skipPair x) ∧
    ∀ j, j<n-2 → x≠skipPair x j ∧ mate x≠skipPair x j := by
  unfold mate at *
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i hi;unfold skipPair;split <;> omega
  · intro i j _ _ e;unfold skipPair at e;split at e <;> split at e <;> omega
  · intro i j _ _;unfold Wild skipPair;split <;> split <;> omega
  intro j hj;unfold skipPair;split <;> split <;> omega

theorem pair_omission (below : Below n t s J.blue) (ht : 5≤t) (drop : cost (t-2) s + 2 ≤ n)
    (hx : x<n) (hy : mate x<n) :
    ∃U : Tour n (t-2) J.blue, U.Out x ∧ U.Out (mate x) := by
  obtain ⟨p,h⟩ := skip_place hx hy
  obtain ⟨c⟩ := below (t-2) (by omega) (by omega) (n-2) (by omega) (by omega) _ p
  let R : Tour n (t-2) J.blue :=
    ⟨fun i => skipPair x (c.v i),c.long,fun i hi => p.bound _ (c.bound _ hi),fun i j hi hj e =>
      c.simple _ _ hi hj (p.inj _ _ (c.bound _ hi) (c.bound _ hj) e),c.link⟩
  exact ⟨R,⟨hx,fun i hi => (h _ (c.bound i hi)).1⟩,hy,fun i hi => (h _ (c.bound i hi)).2⟩

theorem insert_pair (U : Tour n m J.blue) (hx : U.Out x) (hy : U.Out y)
    (ne : x≠y) (edge : J.blue x y) (hi : i<m)
    (left : J.blue x (U.v i)) (right : J.blue y (U.v (step m i))) :
    Has n (m+2) J.blue := by
  have hm := U.long
  let C := U.shift (step_lt hi)
  have last : C.v (m-1)=U.v i := by
    change U.v (rotateAt m (step m i) (m-1))=U.v i
    congr 1;unfold rotateAt step;split <;> split <;> omega
  have first : C.v 0=U.v (step m i) := by
    change U.v (rotateAt m (step m i) 0)=U.v (step m i)
    congr 1;unfold rotateAt step;split <;> (try split) <;> omega
  have body : Arc J.swap (InTour U) m (U.v (step m i)) (U.v i) := by
    refine ⟨by omega,C.v,⟨fun j hj => ⟨_,rot_lt (step_lt hi) hj,rfl⟩,C.simple⟩,C.bound,first,last,?_⟩
    intro j hj
    have e := C.link j (by omega)
    rw [show step m j=j+1 by exact if_pos hj] at e
    exact e
  have arm := Arc.two (G:=J.swap) (P:=U.Out) hx.1 hy.1 ne hx hy edge
  have sep : Sep (InTour U) U.Out := by
    rintro u ⟨j,hj,e⟩ out
    exact out.2 j hj e.symm
  exact (body.join arm sep (J.bsymm _ _ left)).close (by omega) right

/-- Mate edges are red, so the two endpoints have at least m+2 red
incidences in total when their blue double insertion is forbidden. -/
theorem sum_on_ring (U : Tour n m J.blue) (hx : U.Out x) (hy : U.Out y)
    (pair : Wild x y) (no : ¬ Has n (m+2) J.blue)
    (cx : Covered a (Neighbours n J.red x)) (cy : Covered b (Neighbours n J.red y)) :
    m+2≤a+b := by
  have h := J.pair hx.1 hy.1 pair
  have ea : Neighbours n J.red x y := ⟨hy.1,pair.2,h.1⟩
  have eb : Neighbours n J.red y x := ⟨hx.1,pair.2.symm,J.rsymm _ _ h.1⟩
  have ha : 0<a := by obtain ⟨_,w⟩ := cx;obtain ⟨_,lt,_⟩ := w _ ea;omega
  have hb : 0<b := by obtain ⟨_,w⟩ := cy;obtain ⟨_,lt,_⟩ := w _ eb;omega
  apply Nat.le_of_not_gt;intro bad
  have ring : Picks m (InTour U) := ⟨U.v,fun i hi => ⟨i,hi,rfl⟩,U.simple⟩
  obtain ⟨f,hf,inj⟩ := drop_set (p:=b) ring (cx.erase ea) (by omega)
  have hits : ∀j,j<b → ∃i,i<m ∧ U.v i=f j := fun j hj => (hf j hj).1
  let pos := fun j => if hj : j<b then Classical.choose (hits j hj) else 0
  have spec : ∀j,j<b → pos j<m ∧ U.v (pos j)=f j := by
    intro j hj;unfold pos;rw [dif_pos hj];exact Classical.choose_spec (hits j hj)
  let g := fun j => U.v (step m (pos j))
  have distinct : ∀i j,i<b → j<b → g i=g j → i=j := by
    intro i j hi hj e
    obtain ⟨li,vi⟩ := spec i hi
    obtain ⟨lj,vj⟩ := spec j hj
    have z := step_inj li lj (U.simple _ _ (step_lt li) (step_lt lj) e)
    exact inj i j hi hj (vi.symm.trans ((congrArg U.v z).trans vj))
  obtain ⟨j,hj,free⟩ := (cy.erase eb).escape (p:=b) (by omega) g distinct
  obtain ⟨lt,v⟩ := spec j hj
  apply no
  apply insert_pair U hx hy pair.2 h.2 lt
  · apply (J.cover x _ hx.1 (U.bound _ lt) (hx.2 _ lt)).resolve_left
    intro r
    have avoid := (hf j hj).2
    rw [←v] at avoid
    exact avoid ⟨⟨U.bound _ lt,hx.2 _ lt,r⟩,(hy.2 _ lt).symm⟩
  have z := step_lt lt
  exact (J.cover y _ hy.1 (U.bound _ z) (hy.2 _ z)).resolve_left
    (fun r => free ⟨⟨U.bound _ z,hy.2 _ z,r⟩,(hx.2 _ z).symm⟩)

theorem sum_drop (hs : 10≤s) (ht : s+3≤t) :
    cost (t-2) s + 2 ≤ target s t := by
  unfold cost answer target thirds
  split <;> (try split) <;> (try split) <;> omega

theorem wild_sum (hs : 10≤s) (ht : s+3≤t)
    {G : Game (target s t)} (bad : Obstruction s t G)
    (hx : x<target s t) (hy : mate x<target s t)
    (cx : Covered a (Neighbours (target s t) G.red x))
    (cy : Covered b (Neighbours (target s t) G.red (mate x))) : t≤a+b := by
  obtain ⟨U,hx,hy⟩ := pair_omission bad.blue (by omega) (sum_drop hs ht) hx hy
  have no : ¬ Has (target s t) (t-2+2) G.blue := by
    rw [show t-2+2=t by omega];exact bad.nb
  have := sum_on_ring U hx hy (has_mate x) no cx cy
  omega
end WildCycles.Critical
