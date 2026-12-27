import BalancedXI
import ExactAnchorXI
import LongEndXI
import NoSplitXI
import PairedFreshXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem perfect_peak (hx : c.Out x) (no : ¬ Has n (m+1) G.blue) (width : n=4*D) (length : m=3*D)
    (many : Picks D (Mask G c x)) (cap : Cap G m D)
    (large : 4≤D) : Has n (3*D) G.red := by
  let A := After G c x
  let V := Rest c A
  have stop : Stuck G c := fun ⟨z,_⟩ => no ⟨z⟩
  have R := (regions_of c stop hx many).1
  have xs : Picks D c.Out := c.outsiders (by omega) (by omega)
  have xc : Covered D c.Out := c.outside_cover (by omega)
  have all : Picks m (InTour c) := ⟨c.v,fun i h => ⟨_,h,rfl⟩,c.simple⟩
  have ac : Covered D A := (cap c _ hx).map (fun i => c.v (step m i))
  have vs : Picks (2*D) V := drop_set all ac (by omega)
  obtain ⟨a,ha,ca,start⟩ := anchor_exact hx no width length many cap large vs
  have top : ∀u,c.Out u → Covered D (Avoid G V u) :=
    fun _ h => restrict_cov (missed h (cap c _ h)) (fun _ t => ⟨t.1.1,t.2⟩)
  let P := fun u => ∃b,A b ∧ a≠b ∧ G.red u b
  have ok : P x := by
    obtain ⟨b,hb,ne⟩ := has_extra R.size (one_cover a) (by omega)
    refine ⟨b,hb,Ne.symm ne,?_⟩
    obtain ⟨i,hi,rfl⟩ := hb
    exact G.otherwise hx.1 (c.bound _ (step_lt hi.1)) (hx.2 _ (step_lt hi.1)) (no_next c stop hx hi)
  have bound : ∀u,c.Out u → ¬P u → Covered (D-2) (Avoid G V u) := by
    intro u hu missedA
    obtain ⟨p,hp,np⟩ := has_extra R.size (one_cover a) (by omega)
    obtain ⟨q,hq,nq⟩ := has_extra R.size ((one_cover p).add (one_cover a)) (by omega)
    have h : ∀b,A b → b≠a → Spoke G c u b := by
      intro b hb e
      have t := in_after hb
      exact ⟨t,(G.cover _ _ hu.1 t.bd (hu.ne t)).resolve_left (fun r => missedA ⟨b,hb,e.symm,r⟩)⟩
    have bd := ((spokes_cov c (cap c _ hu)).erase (h _ hp np)).erase
      (x:=q) ⟨h _ hq (fun e => nq (.inr e)),fun e => nq (.inl e)⟩
    rw [show D-1-1=D-2 by omega] at bd
    apply restrict_cov bd
    intro v t
    exact ⟨⟨⟨t.1.1,(G.cover _ _ hu.1 t.1.1.bd (hu.ne t.1.1)).resolve_left t.2⟩,
      fun e => t.1.2 (e.symm ▸ hp)⟩,fun e => t.1.2 (e.symm ▸ hq)⟩
  apply Classical.byContradiction;intro nr
  have near := fun u (hu : c.Out u) => fork_common hx hu no width many (cap c) large vs nr
  have extra := fresh_from_pairs no width length (cap c) large vs (fun _ h => h.1)
  obtain ⟨y,⟨b,hb,ab,yb⟩,path⟩ := balance_path xc vs top large (R.ax _ ha) ca ok near start
    bound extra (fun _ h => h) hx xs xc (by omega)
  have res := long_end R (by omega) ha hb ab yb (.inr path)
  rw [show 2*D+D=3*D by omega] at res
  exact nr res
end WildCycles.Track
