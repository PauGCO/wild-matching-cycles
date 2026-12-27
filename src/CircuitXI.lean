import TallyXI
set_option autoImplicit false
set_option maxHeartbeats 6200000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}

variable {F : Nat → Prop} {e : Nat → Nat}


def StopSet (Q V : Nat → Prop) (z u t : Nat) :=
  Q t ∨ V t ∧ (t=z ∨ t=u)

theorem side (R : Regions G A V X D) (qx : ∀u,Q u → X u)
    (left : Arm G A V x a z i) (right : Arm G A V y b u l) (ne : z≠u)
    (path : Arc G (fun t => Q t ∨ (V t ∧ t≠z ∧ t≠u)) q x y) :
    ∃v w,Arc G (fun t => Q t ∨ V t) (i-1+q+(l-1)) v w ∧ G.red a v ∧ G.red w b := by
  let T := fun t => Q t ∨ (V t ∧ t≠u)
  have ex : ∃v,Arc G T (i-1+q) v y ∧ G.red a v := by
    rcases left with ⟨_,e,⟨rfl,rfl⟩|⟨rfl,h,d⟩⟩
    · rw [show 1-1+q=q by omega]
      obtain ⟨len,f,rf,w⟩ := path
      exact ⟨_,⟨len,f,rf.mapPred (by rintro _ (t|t);exact .inl t;exact .inr ⟨t.1,t.2.2⟩),w⟩,
        G.rsymm _ _ e⟩
    have away : Sep (fun v => v=z) (fun t => Q t ∨ (V t ∧ t≠z ∧ t≠u)) := by
      rintro _ rfl (t|t)
      · exact R.vx _ h (qx _ t)
      exact t.2.1 rfl
    obtain ⟨len,f,rf,w⟩ := (Arc.one (G:=G) (P:=fun v => v=z) (R.bv _ h) rfl).join path away
      (G.rsymm _ _ e)
    refine ⟨_,⟨len,f,rf.mapPred ?_,w⟩,d⟩
    rintro _ (rfl|t|t)
    · exact .inr ⟨h,ne⟩
    · exact .inl t
    exact .inr ⟨t.1,t.2.2⟩
  obtain ⟨v,p,first⟩ := ex
  rcases right with ⟨_,e,⟨rfl,rfl⟩|⟨rfl,h,d⟩⟩
  · obtain ⟨len,f,rf,w⟩ := p
    exact ⟨_,_,⟨len,f,rf.mapPred (by rintro _ (t|t);exact .inl t;exact .inr t.1),w⟩,first,e⟩
  have away : Sep T (fun v => v=u) := by
    rintro _ (t|t) eq
    · exact R.vx _ (eq.symm ▸ h) (qx _ t)
    exact t.2 eq
  obtain ⟨len,f,rf,w⟩ := p.join (Arc.one (G:=G) (P:=fun v => v=u) (R.bv _ h) rfl) away e
  refine ⟨_,_,⟨len,f,rf.mapPred ?_,w⟩,first,G.rsymm _ _ d⟩
  rintro _ ((t|t)|rfl)
  · exact .inl t
  · exact .inr t.1
  exact .inr h

def DistanceBand (G : Game n) (V X : Nat → Prop) (D w k r : Nat) :=
  ∃m U, ∃c : Tour n m G.blue, X=c.Out ∧ (∀v,V v → InTour c v) ∧ ¬Has n (m+1) G.blue ∧
    k+U=w+2*r ∧ 6≤U ∧ U≤r ∧ n≤m+k+1 ∧ n+6≤m+k+U ∧ m=2*D+w ∧ k+r≤D+2*U+2

def SecondWay (G : Game n) (A P V X : Nat → Prop) (D w k r : Nat) :=
  DistanceBand G V X D w k r ∧ ∀a,A a → ¬(A (mate a) ∨ P (mate a))

theorem make_body (R : Regions G A V X D) (ac : Count D A) (vc : Count (D+w) V)
    (mates : Covered q (fun u => A u ∧ ¬V (mate u))) (pc : Picks (k-q) P)
    (px : ∀u,P u → X u)
    (left : Arm G A V x a z i) (right : Arm G A V y b u l) (ne : a≠b)
    (rich : ∀x,P x → ∀v,A v → G.red x v)
    (stock : ∀x,P x → Picks w (fun v => V v ∧ G.red x v))
    (lim : k≤D) (large : 5≤D)
    (hq : 1≤q) (top : k+q≤2*k-r) (g3 : 3≤r ∨ (r=2 ∧ k+3≤w+r)) (gk : r<k) (surplus : k+1≤w+r ∨ SecondWay G A P V X D w k r) :
    ∃j g,j+q+1≤D ∧ Row (fun v => V v ∧ ¬(v=z ∨ v=u)) j g ∧
      Arc G (fun v => (A v ∨ P v) ∨ Used g j v)
        (D+(2*k-r)-(i-1+(q+(q-1))+(l-1))) b a := by
  have ii : i=1 ∨ i=2 := left.2.2.imp And.left And.left
  have ll : l=1 ∨ l=2 := right.2.2.imp And.left And.left
  let N := 2*k-r-(i-1+(q+(q-1))+(l-1))
  let p := min (k-q) N
  let j := N-p
  have le : p≤k-q := by unfold p;omega
  have lt : p<D := by omega
  have eq : D+(2*k-r)-(i-1+(q+(q-1))+(l-1))=D+p+j := by unfold j p N;omega
  by_cases work : 0<j ∧ ¬k+1≤w+r
  · obtain ⟨⟨m,U,c,ex,ring,no,scale,six,rr,size,pay,mv,slope⟩,iso⟩ :=
      surplus.resolve_left work.2
    subst X
    have pp : p=k-q := by have v := work.1;unfold j p at v;unfold p;omega
    have len : j+(i-1+(l-1))+q+r=k+1 := by
      have v := work.1;unfold j N at v ⊢;omega
    obtain ⟨g,rg,body⟩ := packed no ring R ac vc mates pc px left right ne rich stock iso
      scale six rr hq lim size pay mv slope len work.1
    rw [eq,pp]
    exact ⟨j,g,by omega,rg,body⟩
  have num : ∀s,s<j → s≤p ∧ s+2≤w-(i-1+(l-1)) ∧ w+q+2<(p-s)*(w-(i-1+(l-1))-s)+s := by
    intro s hs
    have pp : p=k-q := by unfold j p at hs;unfold p;omega
    rw [pp]
    apply cost_bound hq (by omega) g3 gk (by omega) (by unfold j p N at hs;omega)
    unfold j p N at hs;omega
  obtain ⟨f,mem,inj⟩ := picks_mono (Q:=P) pc le (fun _ z => z)
  have row : Row P p f := ⟨mem,inj⟩
  have sub : ∀v,Used f p v → P v := by rintro _ ⟨t,ht,rfl⟩;exact mem _ ht
  obtain ⟨g,rg,⟨h,e,re,t⟩⟩ := build R ac vc mates (Count.row f row)
    (fun _ h => px _ (sub _ h)) left right ne (fun _ h => rich _ (sub _ h))
    (fun _ h => stock _ (sub _ h)) lt (by omega) num
  rw [eq]
  refine ⟨j,g,by unfold j p N;omega,rg,h,e,re.mapPred ?_,t⟩
  rintro _ ((h|h)|h)
  · exact .inl (.inl h)
  · exact .inl (.inr (sub _ h))
  exact .inr h


theorem finish_body (R : Regions G A V X D) (pc : Picks (min (k-q) (2*k-r+1-2*q)) P)
    (px : ∀u,P u → X u)
    (left : Arm G A V x a z i) (right : Arm G A V y b u l) (ne : a≠b)
    (rich : ∀x,P x → ∀v,A v → G.red x v)
    (lim : k≤D) (large : 5≤D ∨ (4≤D ∧ 2*q≤2*k-r+1))
    (top : 2*k-r<k+q) (bound : 2*q≤2*k-r+2) (small : q<k) :
    ∃j g,j+q+1≤D ∧ Row (fun v => V v ∧ ¬(v=z ∨ v=u)) j g ∧
      Arc G (fun v => (A v ∨ P v) ∨ Used g j v)
        (D+(2*k-r)-(i-1+(q+(q-1))+(l-1))) b a := by
  have ii : i=1 ∨ i=2 := left.2.2.imp And.left And.left
  have ll : l=1 ∨ l=2 := right.2.2.imp And.left And.left
  let E := i-1+(q+(q-1))+(l-1)
  let p := 2*k-r-E
  let d := D+(2*k-r)-E-p
  have facts : 2≤d ∧ d≤D ∧ p<d ∧ p≤min (k-q) (2*k-r+1-2*q) ∧ D+(2*k-r)-E=d+p+0 := by
    unfold d p E;omega
  let W := fun v => V v ∧ ¬(v=z ∨ v=u)
  have fit : Fit G A P W (fun _ => False) (d+p) 0 a b :=
    base_fit (picks_mono R.size facts.2.1 (fun _ x => x))
      (picks_mono pc facts.2.2.2.1 (fun _ x => x)) (fun _ h t => R.ax _ h (px _ t))
      left.1 right.1 ne facts.1 facts.2.2.1
  obtain ⟨g,rg,S⟩ := frame_arc fit (by omega) R.ba (fun _ t => R.bv _ t.1)
     (fun _ h => R.bx _ (px _ h)) (fun _ h t => R.av _ h t.1)
     (fun _ h t => R.vx _ t.1 (px _ h)) R.red rich
  exact ⟨0,g,by omega,rg,by rw [←facts.2.2.2.2] at S;exact S⟩

theorem circuit (R : Regions G A V X D) (ac : Count D A) (vc : Count (D+w) V)
    (mates : k+q≤2*k-r → Covered q (fun u => A u ∧ ¬V (mate u)))
    (pc : Picks (min (k-q) (2*k-r+1-2*q)) P) (px : ∀u,P u → X u) (qx : ∀u,Q u → X u) (pq : Sep P Q)
    (rich : ∀x,P x → ∀v,A v → G.red x v)
    (stock : ∀x,P x → Picks w (fun v => V v ∧ G.red x v))
    (lim : k≤D) (large : 5≤D)
    (hq : 1≤q) (bound : 2*q≤2*k-r+2) (small : q<k)
    (g3 : 3≤r ∨ (r=2 ∧ k+3≤w+r)) (gk : r≤k) (surplus : k+q≤2*k-r → k+1≤w+r ∨ SecondWay G A P V X D w k r)
    (row : Row Q q f) (poor : ∀x y,Q x → Q y → x≠y → Common G V D x y)
    (ends : Anchors G A V (f 0) (f (q-1))) : Has n (D+(2*k-r)) G.red := by
  obtain ⟨a,b,z,u,i,l,ab,zu,left,right⟩ := ends
  have path : ∃j g,j+q+1≤D ∧ Row (fun v => V v ∧ ¬(v=z ∨ v=u)) j g ∧
      Arc G (fun v => (A v ∨ P v) ∨ Used g j v)
        (D+(2*k-r)-(i-1+(q+(q-1))+(l-1))) b a := by
    by_cases top : k+q≤2*k-r
    · exact make_body R ac vc (mates top) (picks_mono pc (by omega) (fun _ z => z)) px left right ab rich stock lim large hq top g3 (by omega) (surplus top)
    exact finish_body R pc px left right ab rich lim (.inl large) (by omega) bound small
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

#print axioms Track.circuit
end WildCycles.Track
