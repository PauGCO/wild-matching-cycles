import HardXI
set_option autoImplicit false
set_option maxHeartbeats 6200000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}

variable {F : Nat → Prop} {e : Nat → Nat}

variable {B : Nat}

theorem pool_build (R : Regions G A V X D) (ac : Count D A)
    (pool : Covered B (Loose A V a b)) (pc : Count p P) (px : ∀u,P u → X u)
    (left : Arm G A V x a z i) (right : Arm G A V y b u l) (ne : a≠b)
    (rich : ∀x,P x → ∀v,A v → G.red x v)
    (stock : ∀x,P x → Picks w (fun v => V v ∧ G.red x v))
    (lim : p<D) (large : 2≤D)
    (num : ∀s,s<j → s≤p ∧ s+2≤w-(i-1+(l-1)) ∧ B<(p-s)*(w-(i-1+(l-1))-s)+s) :
    ∃g,Row (fun v => V v ∧ ¬(v=z ∨ v=u)) j g ∧
      Arc G (fun v => (A v ∨ P v) ∨ Used g j v) (D+p+j) b a := by
  let W := fun v => V v ∧ ¬(v=z ∨ v=u)
  have ap : Sep A P := fun _ h t => R.ax _ h (px _ t)
  have C : Board G A P W (Loose A V a b) (D+p) p (B) (w-(i-1+(l-1))) a b := by
    refine ⟨ac.sum pc ap,?_,ap,pool,?_⟩
    · apply picks_mono pc.1 (Nat.le_refl _)
      intro v hv;refine ⟨hv,?_⟩
      by_cases small : w<i-1+(l-1)
      · exact ⟨id,by intro i hi;omega,by intro i hi;omega⟩
      have ban := (arm_cov R left).add (arm_cov R right)
      apply picks_mono (drop_set (p:=w-(i-1+(l-1))) (stock _ hv) ban (by omega)) (Nat.le_refl _)
      rintro t ⟨h,f⟩
      refine ⟨⟨h.1,?_⟩,h.2⟩
      rintro (e|e)
      · exact f (.inl ⟨h.1,e⟩)
      exact f (.inr ⟨h.1,e⟩)
    intro v h no
    have m : A (mate v) := Classical.byContradiction (fun e => no ⟨h.1,.inl e⟩)
    exact ⟨m,fun e => no ⟨h.1,.inr (.inl e)⟩,fun e => no ⟨h.1,.inr (.inr e)⟩,
      G.rsymm _ _ (G.pair (R.bv _ h.1) (R.ba _ m) (has_mate _)).1⟩
  have fit := grow C left.1 right.1 (base_fit ac.1 pc.1 ap left.1 right.1 ne large lim) num
  exact frame_arc fit (by omega) R.ba (fun _ t => R.bv _ t.1) (fun _ h => R.bx _ (px _ h))
    (fun _ h t => R.av _ h t.1) (fun _ h t => R.vx _ t.1 (px _ h)) R.red rich

theorem pool_path (R : Regions G A V X D) (ac : Count D A)
    (pool : Covered B (Loose A V a b)) (pc : Count (k-q) P)
    (px : ∀u,P u → X u)
    (left : Arm G A V x a z i) (right : Arm G A V y b u l) (ne : a≠b)
    (rich : ∀x,P x → ∀v,A v → G.red x v)
    (stock : ∀x,P x → Picks w (fun v => V v ∧ G.red x v))
    (lim : k≤D) (large : 4≤D)
    (hq : 1≤q) (top : k+q≤2*k-r) (gr : 1≤r) (slope : k+2≤D+r) (gk : r<k)
    (work : ∀s j,j+(i-1+(l-1))+q+r=k+1 → s<j →
      s≤k-q ∧ s+2≤w-(i-1+(l-1)) ∧ B<(k-q-s)*(w-(i-1+(l-1))-s)+s) :
    ∃j g,j+q+1≤D ∧ Row (fun v => V v ∧ ¬(v=z ∨ v=u)) j g ∧
      Arc G (fun v => (A v ∨ P v) ∨ Used g j v)
        (D+(2*k-r)-(i-1+(q+(q-1))+(l-1))) b a := by
  have ii : i=1 ∨ i=2 := left.2.2.imp And.left And.left
  have ll : l=1 ∨ l=2 := right.2.2.imp And.left And.left
  let N := 2*k-r-(i-1+(q+(q-1))+(l-1))
  let p := min (k-q) N
  let j := N-p
  have le : p≤k-q := by unfold p;omega
  have lt : p<D := by unfold p;omega
  have eq : D+(2*k-r)-(i-1+(q+(q-1))+(l-1))=D+p+j := by unfold j p N;omega
  have num : ∀s,s<j → s≤p ∧ s+2≤w-(i-1+(l-1)) ∧ B<(p-s)*(w-(i-1+(l-1))-s)+s := by
    intro s hs
    have pp : p=k-q := by unfold j p at hs;unfold p;omega
    rw [pp]
    exact work _ _ (by unfold j N at *;omega) hs
  obtain ⟨f,mem,inj⟩ := picks_mono pc.1 le (fun _ z => z)
  have row : Row P p f := ⟨mem,inj⟩
  have sub : ∀v,Used f p v → P v := by rintro _ ⟨t,ht,rfl⟩;exact mem _ ht
  obtain ⟨g,rg,⟨h,e,re,t⟩⟩ := pool_build R ac pool (Count.row f row)
    (fun _ z => px _ (sub _ z)) left right ne (fun _ z => rich _ (sub _ z))
    (fun _ z => stock _ (sub _ z)) lt (by omega) num
  exact ⟨j,g,by unfold j p N;omega,rg,by rw [eq];exact ⟨h,e,re.mapPred
    (by rintro _ ((h|h)|h);exact .inl (.inl h);exact .inl (.inr (sub _ h));exact .inr h),t⟩⟩


def Edges (G : Game n) (A V Q : Nat → Prop) (q w r : Nat) :=
  ∃f a b z u i l B,Row Q q f ∧ a≠b ∧ z≠u ∧
    Arm G A V (f 0) a z i ∧ Arm G A V (f (q-1)) b u l ∧
    Covered B (Loose A V a b) ∧
      ((B≤w+q+1 ∧ 2≤r+(i-1+(l-1))) ∨ (B≤w+q+2 ∧ 3≤r+(i-1+(l-1))))

theorem small_cost (scale : k+4=w+2*r) (lo : 1≤r) (hi : r≤2)
    (rate : (B≤w+q+1 ∧ 2≤r+a) ∨ (B≤w+q+2 ∧ 3≤r+a))
    (alpha : a≤2) (pos : 1≤q) (order : j+a+q+r=k+1) (inc : i<j) :
    i≤k-q ∧ i+2≤w-a ∧ B<(k-q-i)*(w-a-i)+i := by
  have v : q+4≤w-a-i+r := by omega
  by_cases short : r+a=2
  · have := Nat.mul_le_mul_right (w-a-i) (show 2≤k-q-i by omega)
    omega
  have := Nat.mul_le_mul_right (w-a-i) (show 3≤k-q-i by omega)
  omega

theorem finish_border
    (R : Regions G A V X D) (ac : Count D A) (vc : Count (D+w) V)
    (xc : Count k X) (qc : Count q Q) (qx : ∀u,Q u → X u)
    (miss : ∀u,X u → Covered D (Missing G A V u))
    (lim : k≤D) (large : 4≤D)
    (scale : k+4=w+2*r) (lo : 1≤r) (hi : r≤2) (slope : k+2≤D+r)
    (pos : 1≤q) (small : q<k)
    (rich : ∀x,X x → ¬Q x → ∀v,A v → G.red x v)
    (poor : ∀x y,Q x → Q y → x≠y → Common G V D x y)
    (ends : Edges G A V Q q w r) : Has n (D+(2*k-r)) G.red := by
  let P := fun u => X u ∧ ¬Q u
  have px : ∀u,P u → X u := fun _ h => h.1
  have pq : Sep P Q := fun _ t p => t.2 p
  have good : ∀x,P x → ∀v,A v → G.red x v := fun _ h => rich _ h.1 h.2
  have fullP : Count (k-q) P := (show Count (q+(k-q)) X by
      rw [show q+(k-q)=k by omega];exact xc).split qc qx
  have stock : ∀x,P x → Picks w (fun v => V v ∧ G.red x v) := by
    intro x h
    apply picks_mono (drop_set (p:=w) vc.1 (miss _ h.1) (by omega)) (Nat.le_refl _)
    exact fun _ t => ⟨t.1,Classical.byContradiction (fun u => t.2 ⟨.inr t.1,u⟩)⟩
  obtain ⟨f,a,b,z,u,i,l,B,row,ab,zu,left,right,pool,rate⟩ := ends
  have ii : i=1 ∨ i=2 := left.2.2.imp And.left And.left
  have ll : l=1 ∨ l=2 := right.2.2.imp And.left And.left
  apply join_return R px qx pq pos (by omega : 2*q≤2*k-r+2) large row poor left right zu
  by_cases tall : k+q≤2*k-r
  · exact pool_path R ac pool fullP px left right ab good stock lim large pos tall lo slope
      (by omega) (fun _ _ ord inc => small_cost scale lo hi rate (by omega) pos ord inc)
  exact finish_body R (picks_mono fullP.1 (by omega) (fun _ t => t)) px left right ab good lim
    (by omega) (by omega) (by omega) small

#print axioms Track.finish_border
end WildCycles.Track
