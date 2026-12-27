import EvenHighXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem var_join (R : Regions G A V X D) (px : ∀u,P u → X u)
    (qx : ∀u,Q u → X u) (pq : Sep P Q) (hq : 1≤q) (scale : p+q=k) (lim : k≤D)
    (large : 4≤D)
    (row : Row Q q f) (poor : ∀x y,Q x → Q y → x≠y → Common G V D x y)
    (left : Arm G (fun u => A u ∨ P u) V (f 0) a z i)
    (right : Arm G (fun u => A u ∨ P u) V (f (q-1)) b u l) (zu : z≠u)
    (rich : ∀x,P x → ∀v,A v → G.red x v)
    (fit : Fit G A P (fun v => V v ∧ ¬(v=z ∨ v=u)) F (D+p) j a b)
    (rr : 1≤r) (order : j+(i-1+(l-1))+r=p+1) : Has n (D+(2*k-r)) G.red := by
  obtain ⟨g,rg,body⟩ := frame_arc fit (by omega) R.ba (fun _ t => R.bv _ t.1)
    (fun _ h => R.bx _ (px _ h)) (fun _ h t => R.av _ h t.1)
    (fun _ h t => R.vx _ t.1 (px _ h)) R.red rich
  let Y := fun v => V v ∧ ¬Used g j v
  have Yx : Sep Y X := fun _ h => R.vx _ h.1
  have R' : Regions G A Y X D :=
    ⟨R.size,R.ba,fun _ t => R.bv _ t.1,R.bx,fun _ h t => R.av _ h t.1,R.ax,Yx,R.red⟩
  have av : Sep (fun v => A v ∨ P v) V := by
    rintro u (h|h) t
    · exact R.av _ h t
    exact R.vx _ t (px _ h)
  have cut : ∀ x a v i,Arm G (fun u => A u ∨ P u) V x a v i →
      Covered (i-1) (fun t => V t ∧ t=v) := by
    rintro _ _ v _ ⟨h,_,⟨rfl,rfl⟩|⟨rfl,_⟩⟩
    · exact ⟨id,by rintro _ ⟨t,rfl⟩;exact False.elim (av _ h t)⟩
    exact restrict_cov (one_cover v) (fun _ t => t.2)
  have ban := (used_cov g j).add ((cut _ _ _ _ left).add (cut _ _ _ _ right))
  let T := fun i v => (Y v ∧ v≠z ∧ v≠u) ∧ G.red (f i) v ∧ G.red (f (i+1)) v
  have stock : ∀t,t<q-1 → Picks (q-1) (T t) := by
    intro t ht
    have ne : f t≠f (t+1) := by
      intro e;have := row.inj t (t+1) (by omega) (by omega) e;omega
    have common := poor _ _ (row.mem t (by omega)) (row.mem (t+1) (by omega)) ne
    apply picks_mono (drop_set (p:=q-1) common ban (by omega)) (Nat.le_refl _)
    rintro v ⟨⟨hv,m⟩,free⟩
    exact ⟨⟨⟨hv,fun h => free (.inl h)⟩,fun e => free (.inr (.inl ⟨hv,e⟩)),
      fun e => free (.inr (.inr ⟨hv,e⟩))⟩,m⟩
  obtain ⟨v,rv,ok⟩ := finish_gaps (k:=q-1) T (fun _ => False) id
    (by intro i h bad;contradiction) (by intro i j hi hj bad;contradiction)
    (fun t h _ => stock _ h)
  have rowv : Row (fun v => Y v ∧ v≠z ∧ v≠u) (q-1) v :=
    ⟨fun _ h => (ok _ h).1,rv.inj⟩
  have path := weave f v (by omega : q-1<q) row rowv (fun _ h => R.bx _ (qx _ h))
    (fun _ h => R.bv _ h.1.1) (fun _ h t => Yx _ t.1 (qx _ h))
    (fun t ht => ⟨(ok t ht).2.1,G.rsymm _ _ (ok t ht).2.2⟩) (by intro t h q;omega)
  have left' : Arm G (fun u => A u ∨ P u) Y (f 0) a z i := by
    rcases left with ⟨h,t,hg|⟨v,e,k⟩⟩
    · exact ⟨h,t,.inl hg⟩
    exact ⟨h,t,.inr ⟨v,⟨e,by rintro ⟨l,h,rfl⟩;exact (rg.mem _ h).2 (.inl rfl)⟩,k⟩⟩
  have right' : Arm G (fun u => A u ∨ P u) Y (f (q-1)) b u l := by
    rcases right with ⟨h,t,hg|⟨v,e,k⟩⟩
    · exact ⟨h,t,.inl hg⟩
    exact ⟨h,t,.inr ⟨v,⟨e,by rintro ⟨l,h,rfl⟩;exact (rg.mem _ h).2 (.inr rfl)⟩,k⟩⟩
  obtain ⟨v,t,back,start,fin⟩ := open_side R' qx left' right' zu path
  have dis : Sep (fun v => (A v ∨ P v) ∨ Used g j v) (fun v => Q v ∨ Y v) := by
    rintro v ((h|h)|h) (t|t)
    · exact R.ax _ h (qx _ t)
    · exact R.av _ h t.1
    · exact pq _ h t
    · exact R.vx _ t.1 (px _ h)
    · obtain ⟨i,hi,rfl⟩ := h;exact R.vx _ (rg.mem _ hi).1 (qx _ t)
    exact t.2 h
  have done := (body.join back dis start).close (by omega) fin
  rwa [show D+p+j+(i-1+(q+(q-1))+(l-1))=D+(2*k-r) by omega] at done

#print axioms Track.var_join
end WildCycles.Track
