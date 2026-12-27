import RayPieceXIV
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem ray_return {p v q : Nat → Nat} (R : Regions G A V X D) (xc : Picks k X)
    (wc : Picks w W) (sub : ∀z,W z → V z)
    (rich : ∀x,X x → ∀a,A a → G.red x a)
    (all : ∀x,X x → ∀z,W z → G.red x z)
    (Z : Rays G A V X r p v q) (dis : ∀i,i<r → ¬W (v i))
    (len : k=2*r+w+u) (room : 2*r+u<D) :
    ∃a b,(A a ∨ W a) ∧ A b ∧ (0<r → A a ∧ a≠b) ∧
      Arc G (fun z => A z ∨ V z ∨ X z) (D+k+w+r) a b := by
  induction r generalizing D k A V X with
  | zero =>
    have eq : k=w+u := by omega
    rw [eq] at xc ⊢
    obtain ⟨a,b,ha,hb,c⟩ := ray_tail R xc wc sub rich all (by omega)
    exact ⟨a,b,ha,hb,by intro h;omega,c⟩
  | succ r ih =>
    obtain ⟨a,b,y,ha,hb,ab,hy,xy,tr,clean⟩ := pads R xc (by omega) (by omega) Z
    let A' := fun i => A i ∧ ¬(i=a ∨ i=b)
    let V' := fun i => V i ∧ i≠v r
    let X' := fun i => X i ∧ ¬(i=p r ∨ i=y)
    have R' : Regions G A' V' X' (D-2) :=
      ⟨drop_set (p:=D-2) R.size ((one_cover a).add (one_cover b)) (by omega),
       fun i h => R.ba i h.1,fun i h => R.bv i h.1,fun i h => R.bx i h.1,
       fun i h l => R.av i h.1 l.1,fun i h l => R.ax i h.1 l.1,
       fun i h l => R.vx i h.1 l.1,fun _ _ h l => R.red _ _ h.1 l.1⟩
    have Z' : Rays G A' V' X' r p v q := by
      refine ⟨⟨?_,fun i h hi hh => Z.pool.inj i h (by omega) (by omega)⟩,?_,
        fun i h z hi hh => Z.sep i h z (by omega) (by omega)⟩
      · intro i hi
        exact ⟨Z.pool.mem _ (by omega),fun e => by
          have := Z.pool.inj i r (by omega) (by omega) e;omega⟩
      intro i hi
      obtain ⟨l,d,m,n'⟩ := clean _ hi
      obtain ⟨first,last,both⟩ := Z.ends i (by omega)
      refine ⟨⟨first,?_⟩,?_,both⟩
      · rintro (e|e)
        · have := Z.sep i r (p r) (by omega) (by omega) (.inl e.symm) (.inl rfl);omega
        exact m e
      rcases last with h|h
      · exact .inl ⟨h,fun o => o.elim l d⟩
      refine .inr ⟨h,?_⟩
      rintro (e|e)
      · have := Z.sep i r (p r) (by omega) (by omega) (.inr e.symm) (.inl rfl);omega
      exact n' e
    have wc' : ∀z,W z → V' z := fun _ h => ⟨sub _ h,fun e => dis r (by omega) (e ▸ h)⟩
    have xc' : Picks (k-2) X' := drop_set xc ((one_cover (p r)).add (one_cover y)) (by omega)
    obtain ⟨i,j,hi,hj,_,path⟩ := ih R' xc' wc' (fun _ h _ t => rich _ h.1 _ t.1)
      (fun _ h => all _ h.1) Z' (fun _ h => dis _ (by omega)) (by omega) (by omega)
    obtain ⟨hx,_,_,rx,rq⟩ := Z.ends r (by omega)
    have e : G.red y (v r) ∨ G.red a (v r) :=
      by rcases tr with h|h; · left; rwa [←h]
         right; rwa [←h]
    have first := ray_piece R rich ha hb ab hx hy xy (Z.pool.mem r (by omega)) rx e
    have sep : Sep (Piece A V X a b (v r) (p r) y) (fun z => A' z ∨ V' z ∨ X' z) := by
      rintro z (h|h|h) (t|t|t)
      · exact t.2 h.1
      · exact R.av _ h.2 t.1
      · exact R.ax _ h.2 t.1
      · exact R.av _ t.1 h.2
      · exact t.2 h.1
      · exact R.vx _ h.2 t.1
      · exact R.ax _ t.1 h.2
      · exact R.vx _ t.1 h.2
      exact t.2 h.1
    refine ⟨b,j,.inl hb,hj.1,fun _ => ⟨hb,fun e => hj.2 (.inr e.symm)⟩,?_⟩
    rw [show D+k+w+(r+1)=5+(D-2+(k-2)+w+r) by omega]
    apply widen_arc (first.join path sep (hi.elim (fun h => rich _ hx _ h.1) (all _ hx _)))
    rintro z ((h|h|h)|h|h|h)
    · exact .inl h.2
    · exact .inr (.inl h.2)
    · exact .inr (.inr h.2)
    · exact .inl h.1
    · exact .inr (.inl h.1)
    exact .inr (.inr h.1)

#print axioms Track.ray_return
end WildCycles.Track
