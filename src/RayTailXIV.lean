import RayPacksXIV
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem ray_tail (R : Regions G A V X D) (xc : Picks (w+u) X)
    (wc : Picks w W) (sub : ∀z,W z → V z)
    (rich : ∀x,X x → ∀a,A a → G.red x a)
    (all : ∀x,X x → ∀z,W z → G.red x z)
    (len : u<D) :
    ∃a b,(A a ∨ W a) ∧ A b ∧ Arc G (fun z => A z ∨ V z ∨ X z) (D+(w+u)+w) a b := by
  induction w generalizing W X V with
  | zero =>
    obtain ⟨f,mem,inj⟩ := R.size
    obtain ⟨g,gm,gi⟩ := (show Picks u X from by simpa using xc)
    have arc := weave (G:=G) f g len (show Row A D f from ⟨mem,inj⟩)
       (show Row X u g from ⟨gm,gi⟩) R.ba R.bx R.ax
       (fun i hi => ⟨G.rsymm _ _ (rich _ (gm _ hi) _ (mem _ (by omega))),
        rich _ (gm _ hi) _ (mem _ (by omega))⟩)
       (fun i _ hi => R.red _ _ (mem _ (by omega)) (mem _ hi)
         (fun e => by have := inj i (i+1) (by omega) hi e;omega))
    refine ⟨_,_,.inl (mem 0 (by omega)),mem (D-1) (by omega),?_⟩
    rw [show D+(0+u)+0=D+u by omega]
    exact widen_arc arc (fun _ z => z.imp_right Or.inr)
  | succ w ih =>
    obtain ⟨v,hv⟩ := first_at wc (by omega)
    obtain ⟨x,hx⟩ := first_at xc (by omega)
    let W' := fun i => W i ∧ i≠v
    let V' := fun i => V i ∧ i≠v
    let X' := fun i => X i ∧ i≠x
    have R' : Regions G A V' X' D :=
      ⟨R.size,R.ba,fun _ t => R.bv _ t.1,fun _ t => R.bx _ t.1,
       fun _ h t => R.av _ h t.1,fun _ h t => R.ax _ h t.1,fun _ h t => R.vx _ h.1 t.1,R.red⟩
    obtain ⟨a,b,ha,hb,body⟩ := ih R' (show Picks (w+u) X' from drop_set xc (one_cover x) (by omega))
      (show Picks w W' from drop_set wc (one_cover v) (by omega))
      (fun _ h => ⟨sub _ h.1,h.2⟩) (fun _ h => rich _ h.1) (fun _ h _ t => all _ h.1 _ t.1)
    have first : Arc G (fun i => i=v ∨ i=x) 2 v x :=
      Arc.two (R.bv _ (sub _ hv)) (R.bx _ hx) (R.vx.ne (sub _ hv) hx) (.inl rfl) (.inr rfl)
        (G.rsymm _ _ (all _ hx _ hv))
    have dis : Sep (fun i => i=v ∨ i=x) (fun i => A i ∨ V' i ∨ X' i) := by
      rintro _ (rfl|rfl) (t|t|t)
      · exact R.av _ t (sub _ hv)
      · exact t.2 rfl
      · exact R.vx _ (sub _ hv) t.1
      · exact R.ax _ t hx
      · exact R.vx _ t.1 hx
      exact t.2 rfl
    refine ⟨_,_,.inr hv,hb,?_⟩
    rw [show D+(w+1+u)+(w+1)=2+(D+(w+u)+w) by omega]
    apply widen_arc (first.join body dis (ha.elim (rich _ hx _) (fun t => all _ hx _ t.1)))
    rintro z ((rfl|rfl)|h|h|h)
    · exact .inr (.inl (sub _ hv))
    · exact .inr (.inr hx)
    · exact .inl h
    · exact .inr (.inl h.1)
    exact .inr (.inr h.1)

#print axioms Track.ray_tail
end WildCycles.Track
