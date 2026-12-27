import InnerXI
set_option autoImplicit false
set_option maxHeartbeats 6200000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}

variable {F : Nat → Prop} {e : Nat → Nat}


theorem join_return (R : Regions G A V X D) (px : ∀u,P u → X u)
    (qx : ∀u,Q u → X u) (pq : Sep P Q) (hq : 1≤q) (bound : 2*q≤2*k-r+2)
    (large : 4≤D)
    (row : Row Q q f) (poor : ∀x y,Q x → Q y → x≠y → Common G V D x y)
    (left : Arm G A V (f 0) a z i) (right : Arm G A V (f (q-1)) b u l) (zu : z≠u)
    (path : ∃j g,j+q+1≤D ∧ Row (fun v => V v ∧ ¬(v=z ∨ v=u)) j g ∧
      Arc G (fun v => (A v ∨ P v) ∨ Used g j v)
        (D+(2*k-r)-(i-1+(q+(q-1))+(l-1))) b a) : Has n (D+(2*k-r)) G.red := by
  obtain ⟨j,g,lt,rg,body⟩ := path
  let Y := fun v => V v ∧ ¬Used g j v
  have R' : Regions G A Y X D :=
    ⟨R.size,R.ba,fun _ t => R.bv _ t.1,R.bx,fun _ h t => R.av _ h t.1,R.ax,
      fun _ h => R.vx _ h.1,R.red⟩
  have spare : ∀x y,Q x → Q y → x≠y → Common G Y (q+1) x y := by
    intro x y hx hy ne
    apply picks_mono (drop_set (p:=q+1) (poor _ _ hx hy ne) (used_cov g j) (by omega)) (Nat.le_refl _)
    exact fun _ t => ⟨⟨t.1.1,t.2⟩,t.1.2⟩
  have left' : Arm G A Y (f 0) a z i := by
    rcases left with ⟨h,t,hg|⟨v,e,k⟩⟩
    · exact ⟨h,t,.inl hg⟩
    exact ⟨h,t,.inr ⟨v,⟨e,by rintro ⟨l,h,rfl⟩;exact (rg.mem _ h).2 (.inl rfl)⟩,k⟩⟩
  have right' : Arm G A Y (f (q-1)) b u l := by
    rcases right with ⟨h,t,hg|⟨v,e,k⟩⟩
    · exact ⟨h,t,.inl hg⟩
    exact ⟨h,t,.inr ⟨v,⟨e,by rintro ⟨l,h,rfl⟩;exact (rg.mem _ h).2 (.inr rfl)⟩,k⟩⟩
  obtain ⟨v,t,back,start,fin⟩ := side R' qx left' right' zu (outside_arc R' z u f row qx hq spare)
  have dis : Sep (fun v => (A v ∨ P v) ∨ Used g j v) (fun v => Q v ∨ Y v) := by
    rintro v ((h|h)|h) (t|t)
    · exact R.ax _ h (qx _ t)
    · exact R.av _ h t.1
    · exact pq _ h t
    · exact R.vx _ t.1 (px _ h)
    · obtain ⟨i,hi,rfl⟩ := h;exact R.vx _ (rg.mem _ hi).1 (qx _ t)
    exact t.2 h
  have ii : i=1 ∨ i=2 := left.2.2.imp And.left And.left
  have ll : l=1 ∨ l=2 := right.2.2.imp And.left And.left
  have eq : D+(2*k-r)-(i-1+(q+(q-1))+(l-1))+(i-1+(q+(q-1))+(l-1))=D+(2*k-r) := by omega
  have done := (body.join back dis start).close (by omega) fin
  rwa [eq] at done


theorem soft_cost {U : Nat}
    (scale : k+U=w+2*r) (four : 4≤U) (rr : U≤r) (alpha : a≤2)
    (easy : r+3≤U+q) (order : j+a+q+r=k+1) (inc : i<j) :
    i≤k-q ∧ i+2≤w-a ∧ w+q+2<(k-q-i)*(w-a-i)+i := by
  have vl : 3≤w-a-i := by omega
  have f := Nat.mul_le_mul_right (w-a-i) (show (1+(r-2)+a)+1≤k-q-i by omega)
  have big := Nat.mul_le_mul_left (r-2) (show 2≤w-a-i by omega)
  have extra := Nat.mul_le_mul_left a (show 1≤w-a-i by omega)
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.one_mul] at f
  omega

theorem plain_path (R : Regions G A V X D) (ac : Count D A) (vc : Count (D+w) V)
    (mates : Covered q (fun u => A u ∧ ¬V (mate u))) (pc : Count (k-q) P)
    (px : ∀u,P u → X u)
    (left : Arm G A V x a z i) (right : Arm G A V y b u l) (ne : a≠b)
    (rich : ∀x,P x → ∀v,A v → G.red x v)
    (stock : ∀x,P x → Picks w (fun v => V v ∧ G.red x v))
    (lim : k≤D) (large : 5≤D)
    (hq : 1≤q) (top : k+q≤2*k-r) (gr : 2≤r) (gk : r<k)
    (work : ∀s j,j+(i-1+(l-1))+q+r=k+1 → s<j →
      s≤k-q ∧ s+2≤w-(i-1+(l-1)) ∧ w+q+2<(k-q-s)*(w-(i-1+(l-1))-s)+s) :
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
  have num : ∀s,s<j → s≤p ∧ s+2≤w-(i-1+(l-1)) ∧ w+q+2<(p-s)*(w-(i-1+(l-1))-s)+s := by
    intro s hs
    have pp : p=k-q := by unfold j p at hs;unfold p;omega
    rw [pp]
    exact work _ _ (by unfold j N at *;omega) hs
  obtain ⟨f,mem,inj⟩ := picks_mono pc.1 le (fun _ z => z)
  have row : Row P p f := ⟨mem,inj⟩
  have sub : ∀v,Used f p v → P v := by rintro _ ⟨t,ht,rfl⟩;exact mem _ ht
  obtain ⟨g,rg,⟨h,e,re,t⟩⟩ := build R ac vc mates (Count.row f row)
    (fun _ z => px _ (sub _ z)) left right ne (fun _ z => rich _ (sub _ z))
    (fun _ z => stock _ (sub _ z)) lt (by omega) num
  exact ⟨j,g,by unfold j p N;omega,rg,by rw [eq];exact ⟨h,e,re.mapPred
    (by rintro _ ((h|h)|h);exact .inl (.inl h);exact .inl (.inr (sub _ h));exact .inr h),t⟩⟩

theorem paired_return {U : Nat}
    (no : ¬ Has n (m+1) G.blue) (ring : ∀v,V v → InTour c v)
    (R : Regions G A V c.Out D) (ac : Count D A) (vc : Count (D+w) V)
    (pc : Count (k-q) P) (px : ∀u,P u → c.Out u)
    (top : ∀u,c.Out u → Covered D (Mask G c u))
    (mates : Covered q (fun u => A u ∧ ¬V (mate u)))
    (rich : ∀x,P x → ∀v,A v → G.red x v)
    (stock : ∀x,P x → Picks w (fun v => V v ∧ G.red x v))
    (iso : ∀a,A a → ¬(A (mate a) ∨ P (mate a)))
    (scale : k+U=w+2*r) (four : 4≤U) (five : U≤5)
    (hq : 1≤q) (lim : k≤D) (size : n=m+k) (mv : m=2*D+w)
    (slope : k+r≤D+2) (need : U+q<r+3)
    (tall : k+q≤2*k-r) (rr : U≤r) (large : 5≤D)
    (left : Arm G A V x a (mate a) 2) (right : Arm G A V y b (mate b) 2) (ne : a≠b) :
    ∃j g,j+q+1≤D ∧ Row (fun v => V v ∧ ¬(v=mate a ∨ v=mate b)) j g ∧
      Arc G (fun v => (A v ∨ P v) ∨ Used g j v)
        (D+(2*k-r)-(2-1+(q+(q-1))+(2-1))) b a := by
  by_cases short : 2*k-r≤k+q+1
  · exact plain_path R ac vc mates pc px left right ne rich stock lim large hq tall (by omega)
      (by omega) (by intro s j h l;omega)
  let j := k-(q+r+1)
  obtain ⟨g,h,bg⟩ := double_arm (j:=j) no ring R ac vc pc px top mates left.1 right.1 ne
     rich iso scale four five hq lim size mv slope (by unfold j;omega) (by unfold j;omega) need
  exact ⟨j,g,by unfold j;omega,h,by rw [show D+(2*k-r)-(2-1+(q+(q-1))+(2-1))=D+(k-q)+j by unfold j;omega];exact bg⟩

#print axioms Track.paired_return
end WildCycles.Track
