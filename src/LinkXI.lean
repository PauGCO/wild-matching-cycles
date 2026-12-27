import SharpXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

/-- If every outsider sees all anchors, a return through k-2 common neighbours is enough. -/
theorem full_link (R : Regions G A V X D) (xc : Picks k X)
    (hk : 4≤k) (lim : k≤D)
    (rich : ∀u,X u → ∀v,A v → G.red u v)
    (common : ∀x y,X x → X y → Common G V (k-2) x y) :
    Has n (D+(2*k-2)) G.red := by
  obtain ⟨x,hx⟩ := first_at xc (by omega)
  let Y := fun v => X v ∧ ¬v=x
  obtain ⟨f,mem,inj⟩ := drop_set (p:=k-1) xc (one_cover x) (by omega)
  have row : Row Y (k-1) f := ⟨mem,inj⟩
  let T := fun i v => V v ∧ G.red (f i) v ∧ G.red (f (i+1)) v
  obtain ⟨g,rg,ok⟩ := finish_gaps (k:=k-2) T (fun _ => False) id
    (by intro i h bad;contradiction) (by intro i j hi hj bad;contradiction)
    (fun i h _ => common _ _ (mem i (by omega)).1 (mem (i+1) (by omega)).1)
  have body := weave (G:=G) f g (by omega : k-2<k-1) row
    (show Row V (k-2) g from ⟨fun _ h => (ok _ h).1,rg.inj⟩)
    (fun _ h => R.bx _ h.1) R.bv (fun _ h t => R.vx _ t h.1)
    (fun _ h => ⟨(ok _ h).2.1,G.rsymm _ _ (ok _ h).2.2⟩) (by intro i h t;omega)
  obtain ⟨a,ma,ia⟩ := R.size
  have ra : Row A D a := ⟨ma,ia⟩
  have back := weave (G:=G) a (fun _ => x) (by omega : 1<D) ra
    (show Row (fun y => y=x) 1 (fun _ => x) from ⟨fun _ _ => rfl,by intro i j hi hj;omega⟩)
    R.ba (by rintro _ rfl;exact R.bx _ hx) (by rintro _ h rfl;exact R.ax _ h hx)
    (fun i hi => ⟨G.rsymm _ _ (rich _ hx _ (ma _ (by omega))),rich _ hx _ (ma (i+1) (by omega))⟩)
    (fun i _ h => R.red _ _ (ma _ (by omega)) (ma _ h)
      (by intro e;have := ia i (i+1) (by omega) h e;omega))
  have dis : Sep (fun v => Y v ∨ V v) (fun v => A v ∨ v=x) := by
    rintro _ (h|h) (t|rfl)
    · exact R.ax _ t h.1
    · exact h.2 rfl
    · exact R.av _ t h
    exact R.vx _ h hx
  have finish := (body.join back dis (rich _ (mem _ (by omega)).1 _ (ma _ (by omega)))).close
    (by omega) (G.rsymm _ _ (rich _ (mem _ (by omega)).1 _ (ma _ (by omega))))
  rwa [show k-1+(k-2)+(D+1)=D+(2*k-2) by omega] at finish

theorem plain_link (R : Regions G A V X D) (xc : Picks k X)
    (hk : 4≤k) (lim : k≤D) (kw : k=w+1)
    (rich : ∀u,X u → ∀v,A v → G.red u v)
    (ec : Covered (w+1) (Unclaimed A V))
    (stock : ∀x,X x → Picks w (fun v => V v ∧ G.red x v))
    (blank : ∀x,X x → ∀v,V v → G.red x v → ¬A (mate v)) :
    Has n (D+(2*k-2)) G.red := by
  apply full_link R xc hk lim rich
  intro x y hx hy
  let F := Unclaimed A V
  have sub : ∀u,X u → Picks w (fun v => F v ∧ G.red u v) :=
    fun u hu => picks_mono (stock _ hu) (Nat.le_refl _)
      (fun _ t => ⟨⟨t.1,blank _ hu _ t.1 t.2⟩,t.2⟩)
  have few : Covered 1 (fun v => F v ∧ ¬G.red y v) := by
    apply (pick_or_cover _ _).resolve_left;intro over
    have := count_le (picks_join over (sub _ hy) (fun _ t h => t.2 h.2)
      (fun _ t => t.1) (fun _ t => t.1)) ec
    omega
  apply picks_mono (drop_set (p:=k-2) (sub _ hx) few (by omega)) (Nat.le_refl _)
  exact fun _ t => ⟨t.1.1.1,t.1.2,Classical.byContradiction (fun h => t.2 ⟨t.1.1,h⟩)⟩

#print axioms Track.plain_link
end WildCycles.Track
