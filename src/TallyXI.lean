import ScreenXI
set_option autoImplicit false
set_option maxHeartbeats 6200000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}

variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}


theorem credit {U : Nat}
    (scale : k+U=w+2*r) (six : 6≤U) (rr : U≤r) (hq : 1≤q) (alpha : a≤2)
    (bj : B=r+3-(U+q)) (order : j+a+q+r=k+1) (inc : i<j-(B-1)) :
    i≤k-q-2*B ∧ i+2≤w-a ∧ w+q+2<(k-q-2*B-i)*(w-a-i)+i := by
  by_cases zero : B=0
  · have f := Nat.mul_le_mul_right (w-a-i) (show (1+(r-2)+a)+1≤k-q-2*B-i by omega)
    have big := Nat.mul_le_mul_left (r-2) (show 2≤w-a-i by omega)
    have extra := Nat.mul_le_mul_left a (show 1≤w-a-i by omega)
    rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.one_mul] at f
    omega
  have f := Nat.mul_le_mul_right (w-a-i) (show (U+q-5+a)+1≤k-q-2*B-i by omega)
  have big := Nat.mul_le_mul_left (U+q-5+a) (show 2≤w-a-i by omega)
  rw [Nat.add_mul,Nat.one_mul] at f
  omega

theorem packed {U : Nat}
    (no : ¬ Has n (m+1) G.blue) (ring : ∀v,V v → InTour c v)
    (R : Regions G A V c.Out D) (ac : Count D A) (vc : Count (D+w) V)
    (mates : Covered q (fun u => A u ∧ ¬V (mate u))) (pc : Picks (k-q) P)
    (px : ∀u,P u → c.Out u)
    (left : Arm G A V x a z i) (right : Arm G A V y b u l) (ne : a≠b)
    (rich : ∀x,P x → ∀v,A v → G.red x v)
    (stock : ∀x,P x → Picks w (fun v => V v ∧ G.red x v))
    (isolated : ∀a,A a → ¬(A (mate a) ∨ P (mate a)))
    (scale : k+U=w+2*r) (six : 6≤U) (rr : U≤r)
    (hq : 1≤q) (lim : k≤D) (size : n≤m+k+1) (pay : n+6≤m+k+U) (mv : m=2*D+w)
    (slope : k+r≤D+2*U+2) (order : j+(i-1+(l-1))+q+r=k+1)
    (pos : 0<j) :
    ∃g,Row (fun v => V v ∧ ¬(v=z ∨ v=u)) j g ∧
      Arc G (fun v => (A v ∨ P v) ∨ Used g j v) (D+(k-q)+j) b a := by
  let B := r+3-(U+q)
  let N := j-(B-1)
  let T := fun v => V v ∧ ¬(v=z ∨ v=u)
  have ap : Sep A P := fun _ h t => R.ax _ h (px _ t)
  have ii : i=1 ∨ i=2 := left.2.2.imp And.left And.left
  have ll : l=1 ∨ l=2 := right.2.2.imp And.left And.left
  have pairs : Picks B (Later P) := by
    by_cases zero : B=0
    · exact ⟨id,by intro i hi;omega,by intro i s hi hs;omega⟩
    have bd : ∀v,A v ∨ P v → v<2*((n+1)/2) := by
      intro v h
      have : v<n := h.elim (R.ba _) (fun t => (px _ t).1)
      omega
    exact pair_stock ac.1 pc ap bd isolated (by unfold B at *;omega)
  obtain ⟨W,sz,mw,wp⟩ := reserve_pairs pairs
  have num := fun s (hs : s<N) => credit scale six rr hq
    (by omega : i-1+(l-1)≤2) (show B=r+3-(U+q) from rfl) order hs
  have avail : 2*B≤k-q := by unfold B;omega
  obtain ⟨f,mem,inj⟩ := drop_set (p:=k-q-2*B) pc sz.2 (by omega)
  let Y := fun v => W v ∨ Used f (k-q-2*B) v
  have yp : ∀v,Y v → P v := by
    rintro v (h|⟨t,ht,rfl⟩)
    · exact wp _ h
    exact (mem _ ht).1
  have cy : Count (k-q) Y := by
    have sc := Count.row f (show Row (fun v => P v ∧ ¬W v) (k-q-2*B) f from ⟨mem,inj⟩)
    have val := sz.sum sc (by rintro _ h ⟨i,hi,rfl⟩;exact (mem _ hi).2 h)
    rwa [show 2*B+(k-q-2*B)=k-q by omega] at val
  have ay : Sep A Y := fun _ h y => ap _ h (yp _ y)
  have wy : ∀v,W v → Y v := fun _ h => .inl h
  have pre := prepare R ac vc mates cy (fun _ z => px _ (yp _ z)) left right ne
    (fun _ z => stock _ (yp _ z)) (by omega) (by omega) sz mw wy num
  have step : ∃F,Fit G A Y T F (D+(k-q)) j a b := by
    by_cases all : j=N
    · obtain ⟨f,e,g,F,H,ends,_⟩ := pre
      rw [all];exact ⟨F,f,e,g,H,ends⟩
    have pts : Picks (D+w-(i-1+(l-1))) T := by
      have ban := (arm_cov R left).add (arm_cov R right)
      apply picks_mono (drop_set (p:=D+w-(i-1+(l-1))) vc.1 ban (by omega)) (Nat.le_refl _)
      rintro v ⟨h,free⟩
      exact ⟨h,by rintro (e|e);exact free (.inl ⟨h,e⟩);exact free (.inr ⟨h,e⟩)⟩
    exact guarded no sz mw (fun _ z => px _ (wp _ z)) (ac.sum cy ay)
      (fun _ z t => ap _ z (wp _ t)) wy left.1 right.1 (fun _ h => ring _ h.1)
      pts (by omega) (by omega) (by unfold N at *;omega) (by unfold N;omega) pre
  obtain ⟨F,fit⟩ := step
  obtain ⟨g,rg,hh,e,row,rest⟩ := frame_arc fit (by omega) R.ba (fun _ t => R.bv _ t.1)
    (fun _ h => R.bx _ (px _ (yp _ h))) (fun _ h t => R.av _ h t.1)
    (fun _ h t => R.vx _ t.1 (px _ (yp _ h))) R.red (fun _ t => rich _ (yp _ t))
  exact ⟨g,rg,hh,e,row.mapPred (fun _ t => t.imp_left (fun h => h.imp_right (yp _))),rest⟩
#print axioms Track.packed
end WildCycles.Track
