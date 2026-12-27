import TopRingXIII
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

def CanProtect (k r D w u q M : Nat) :=
  q+r≤k ∧ w+M+2≤D ∧
   (k≤q+r+1 ∨ (k+q+2*u≤3*r+1 ∧ k+2*w+2*M<D+u+2*q))

theorem pair_return {M : Nat}
    (hx : c.Out x) (no : ¬ Has n (m+1) G.blue) (many : Picks D (Mask G c x))
    (top : ∀u,c.Out u → Covered D (Mask G c u))
    (R : Regions G A V c.Out D)
    (ac : Count D A) (vc : Count (D+w) V) (ring : ∀v,V v → InTour c v)
    (pc : Count (k-q) P) (px : ∀v,P v → c.Out v)
    (clean : ∀y,P y → Sep (Mask G c y) (Shifted m (Mask G c x)))
    (iso : ∀a,A a → ¬(A (mate a) ∨ P (mate a)))
    (Mle : M≤q) (mates : Covered M (fun a => A a ∧ ¬V (mate a)))
    (sz : n=m+k) (rate : m=2*D+w) (scale : k+u=w+2*r) (unit : u≤1)
    (rich : ∀y,P y → ∀a,A a → G.red y a)
    (qc : Picks q Q) (qx : ∀v,Q v → c.Out v) (pq : Sep P Q)
    (poor : ∀y z,Q y → Q z → y≠z → Common G V D y z)
    (sup : ∀y,Q y → Supply G A V y)
    (big : k≤D) (lg : 5≤D) (rq : 1≤q) (rr : 2≤r)
    (route : CanProtect k r D w u q M) : Has n (D+(2*k-r)) G.red := by
  obtain ⟨le,_,mode⟩ := route
  obtain ⟨f,mem,inj⟩ := qc
  obtain ⟨a,b,ab,al,br⟩ := take_arms R (sup _ (mem 0 (by omega))) (sup _ (mem (q-1) (by omega)))
  refine join_return R px qx pq rq (by omega) (by omega) ⟨mem,inj⟩ poor al br
    (fun h => ab (mate_inj h)) ?_
  by_cases short : k≤q+r+1
  · have stock : ∀v,P v → Picks w (fun z => V z ∧ G.red v z) := by
      intro v h
      refine picks_mono (drop_set (p:=w) vc.1 (missed (px _ h) (top _ (px _ h))) (by omega))
        (Nat.le_refl _) ?_
      exact fun _ z => ⟨z.1,Classical.byContradiction (fun u => z.2 ⟨ring _ z.1,u⟩)⟩
    exact plain_path R ac vc (mates.weaken Mle) pc px al br ab rich stock big lg rq (by omega) (by omega)
      (by omega) (by intro s j h l;omega)
  obtain ⟨count,room⟩ := mode.resolve_left short
  let j := k-(q+r+1)
  let B := r-(q+u)
  have ap : Sep A P := fun t h a => R.ax _ h (px _ a)
  have bd : ∀z,A z ∨ P z → z<2*((n+1)/2) := by
    intro z h
    have : z<n := h.elim (R.ba _) (fun t => (px _ t).1)
    omega
  have low := low_blue_choice hx no many top px clean
      (pair_stock (j:=B) ac.1 pc.1 ap bd iso (by unfold B;omega)) rate
  obtain ⟨E,_,eh,ec⟩ := free_count ac vc mates
  have fit := protected_return (j:=j) R ac vc pc px ring ec.2 al.1 br.1 ab
    (by omega) (by omega) low (by unfold j B;omega) (by unfold j;omega)
  obtain ⟨g,h,bg⟩ := frame_arc fit (by omega) R.ba (fun _ t => R.bv _ t.1)
    (fun _ t => R.bx _ (px _ t)) (fun _ h t => R.av _ h t.1)
    (fun _ h t => R.vx _ t.1 (px _ h)) R.red rich
  exact ⟨j,g,by unfold j;omega,h,by rw [show D+(2*k-r)-(2-1+(q+(q-1))+(2-1))=D+(k-q)+j by unfold j;omega];exact bg⟩

#print axioms Track.pair_return
end WildCycles.Track
