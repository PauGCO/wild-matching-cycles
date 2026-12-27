import ExtraSpokeXI
import ExtraXI
import RescueXI
import SingleBonusXI
import SingleMiddleXI
import VacantXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem single_arms
    (no : ¬ Has n (m+1) G.blue) (ring : ∀v,V v → InTour c v)
    (R : Regions G A V c.Out D) (ac : Count D A) (vc : Count (D+w) V)
    (pc : Count (k-q) P) (px : ∀u,P u → c.Out u)
    (top : ∀u,c.Out u → Covered D (Mask G c u))
    (mates : Covered q (fun u => A u ∧ ¬V (mate u)))
    (ha : A a) (hb : A b) (ne : a≠b)
    (rich : ∀x,P x → ∀v,A v → G.red x v)
    (iso : ∀a,A a → ¬(A (mate a) ∨ P (mate a)))
    (scale : k+2=w+2*r) (rr : 2≤r)
    (hq : q=1) (lim : k≤D) (size : n=m+k) (mv : m=2*D+w)
    (slope : k+r≤D+3) (order : j+q+r+1=k) (pos : 0<j)
    (hx : c.Out x) (many : Picks D (Mask G c x))
    (clean : ∀y,P y → Sep (Mask G c y) (Shifted m (Mask G c x)))
    (outside : Covered 1 (fun y => c.Out y ∧ ¬P y))
    (off : ∀a,A a → ¬V (mate a) → c.Out (mate a)) :
    ∃g,Row (fun v => V v ∧ ¬(v=mate a ∨ v=mate b)) j g ∧
      Arc G (fun v => (A v ∨ P v) ∨ Used g j v) (D+(k-q)+j) b a := by
  have close : m<3*D := by omega
  let B := r-q+1
  have posB : 2≤B := by unfold B;omega
  have ap : Sep A P := fun _ h t => R.ax _ h (px _ t)
  have dense : m<3*(D+w-1-j) := by omega
  obtain ⟨E,low,high,ec⟩ := free_count ac vc mates
  have bd : ∀u,A u ∨ P u → u<2*((n+1)/2) := by
    intro v h
    have : v<n := h.elim (R.ba _) (fun t => (px _ t).1)
    omega
  have raw : ∀(W : Nat → Prop) t, Count (2*t) W → (∀v,W v → P v) →
       Picks (k-q-2*t) (fun x => P x ∧ ¬W x ∧ Picks w (fun v => V v ∧ G.red x v)) := by
    intro W t sz wp
    have pcost := count_le (picks_mono (Q:=P) sz.1 (Nat.le_refl _) wp) pc.2
    apply picks_mono (drop_set (p:=k-q-2*t) pc.1 sz.2 (by omega)) (Nat.le_refl _)
    rintro x ⟨h,hw⟩
    refine ⟨h,hw,?_⟩
    apply picks_mono (drop_set (p:=w) vc.1 (missed (px _ h) (top _ (px _ h))) (by omega)) (Nat.le_refl _)
    exact fun _ t => ⟨t.1,Classical.byContradiction (fun u => t.2 ⟨ring _ t.1,u⟩)⟩
  have eq : B=r-q+1 := rfl
  by_cases extra : Picks B (Later P)
  · obtain ⟨W,sz,mw,wp⟩ := reserve_pairs extra
    by_cases ww : 4≤w
    · exact single_bonus no ring R ac vc pc px ha hb ne sz mw wp rich ec.2 (by omega)
        (raw W _ sz wp) ww (by omega) (by omega) (by omega) (by omega)
        (fun e => stock_extra no hx many top ac vc ring pc px clean ap
          (fun a h t => iso a h (.inr t)) outside off sz mw ec e (by omega) close (by omega))
        (by omega) close dense
    refine guard_finish no ring R ac vc pc px ha hb sz mw wp rich
      (guard_start R ac pc px ec.2 ha hb ne (by omega) (by omega) mw wp (raw W _ sz wp) ?_) (by omega) dense
    intro i hi;omega
  by_cases middle : Picks (B-1) (Later P)
  · obtain ⟨W,sz,mw,wp⟩ := reserve_pairs middle
    have count : D+(k-q)+1=(n+1)/2+(B-1) := by unfold B;omega
    have more := extra_contacts ring R ac vc pc px top ec mw wp iso count
      (by rwa [show B-1+1=B by omega]) (by omega)
    by_cases ww : 3≤w
    · exact single_middle no ring R ac vc pc px ha hb ne sz mw wp rich ec.2 (by omega)
        (raw W _ sz wp) ww (by omega) (by omega) (by omega) (by omega) more
        (by omega) close dense
    refine guard_finish no ring R ac vc pc px ha hb sz mw wp rich
      (guard_start R ac pc px ec.2 ha hb ne (by omega) (by omega) mw wp (raw W _ sz wp) ?_) (by omega) dense
    intro i hi;omega
  have eq : B=r-q+1 := rfl
  have two : 2≤B := by
    by_cases small : B≤1
    · exact False.elim (middle ⟨id,by intro i hi;omega,by intro i hi l hl;omega⟩)
    omega
  have count : D+(k-q)=(n+1)/2+(B-2) := by omega
  have pairs := pair_stock (j:=B-2) ac.1 pc.1 ap bd iso (by omega)
  obtain ⟨W,sz,mw,wp⟩ := reserve_pairs pairs
  have stock := few_contacts ring R ac vc pc px top ec mw wp iso count
    (by rwa [show B-2+1=B-1 by omega])
  by_cases hard : 3≤B ∧ 2≤w
  · exact rescue no ring R ac vc pc px ha hb ne sz mw wp rich iso count
      (by rwa [show B-2+1=B-1 by omega]) ec.2 low stock hard.2 (by omega)
      (by omega) (by omega) (by omega) dense
  refine guard_finish no ring R ac vc pc px ha hb sz mw wp rich
    (guard_start R ac pc px ec.2 ha hb ne (by omega) (by omega) mw wp stock ?_) (by omega) dense
  intro i hi
  have t : i+2≤w+1-2 := by omega
  have big := Nat.mul_le_mul_left (E-i) (show 2≤w+1-2-i by omega)
  omega

end WildCycles.Track
