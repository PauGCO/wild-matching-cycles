import HeavyXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem walk_back (h : Arc G P k a b) : Arc G P k b a := by
  obtain ⟨len,f,rf,bd,fs,fe,link⟩ := h
  refine ⟨len,fun i => f (k-1-i),⟨fun _ h => rf.mem _ (by omega),?_⟩,
    fun _ h => bd _ (by omega),by simpa only [Nat.sub_zero] using fe,?_,?_⟩
  · intro i j hi hj e
    have := rf.inj (k-1-i) (k-1-j) (by omega) (by omega) e;omega
  · dsimp only;rw [Nat.sub_self];exact fs
  intro i hi
  have t := link (k-1-(i+1)) (by omega)
  rw [show k-1-(i+1)+1=k-1-i by omega] at t
  exact G.rsymm _ _ t

theorem long_end (R : Regions G A V X D) (large : 3≤D) (ha : A a) (hb : A b) (ab : a≠b)
    (xb : G.red x b)
    (path : AP G (fun u => X u ∨ u=a) V k x a ∨ AP G (fun u => X u ∨ u=a) V k a x) :
    Has n (2*k+D) G.red := by
  let T := fun u => X u ∨ u=a
  let U := fun u => A u ∧ u≠a
  have tv : Sep T V := by rintro _ (h|rfl) h';exact R.vx _ h' h;exact R.av _ ha h'
  have walk : ∀u v,AP G T V k u v → Arc G (fun t => T t ∨ V t) (k+1+k) u v := by
    rintro u v ⟨f,g,rf,rg,fx,fy,eq⟩
    have bt : ∀u,T u → u<n := by rintro _ (h|rfl);exact R.bx _ h;exact R.ba _ ha
    have W := weave f g (by omega) rf rg bt R.bv tv eq (by intro i hi hj;omega)
    rwa [fx,show k+1-1=k by omega,fy] at W
  have body : Arc G (fun t => T t ∨ V t) (k+1+k) x a :=
    path.elim (walk x a) (fun u => walk_back (walk a x u))
  have p : Picks (D-1) U := drop_set R.size (one_cover a) (by omega)
  obtain ⟨y,hy,ne⟩ := has_extra p (one_cover b) (by omega)
  obtain ⟨f,row,st,en⟩ := ends_row p (by omega) hy ⟨hb,ab.symm⟩ ne
  have tail : Arc G U (D-1) y b := by
    refine ⟨by omega,f,row,fun i h => R.ba _ (row.mem i h).1,st,en,?_⟩
    intro i hi
    exact R.red _ _ (row.mem _ (by omega)).1 (row.mem _ hi).1
      (fun e => by have := row.inj i (i+1) (by omega) hi e;omega)
  have sep : Sep (fun t => T t ∨ V t) U := by
    rintro _ ((h|rfl)|h) t
    · exact R.ax _ t.1 h
    · exact t.2 rfl
    exact R.av _ t.1 h
  have res := (body.join tail sep (R.red _ _ ha hy.1 hy.2.symm)).close
    (by omega) (G.rsymm _ _ xb)
  rwa [show k+1+k+(D-1)=2*k+D by omega] at res

theorem elite_end (R : Regions G A V c.Out D) (large : 3≤D)
    (xs : Picks k c.Out) (vs : Picks (2*D+1) V) (size : 2≤k) (bound : k≤D+1)
    (ins : ∀v,V v → InTour c v) (ina : ∀v,A v → InTour c v)
    (top : ∀u,c.Out u → Covered D (Mask G c u))
    (ha : A a) (cov : Covered D (Avoid G V a)) (hx : c.Out x)
    (rich : ∀v,A v → G.red x v) : Has n (2*k+D) G.red := by
  obtain ⟨b,hb,ba⟩ := has_extra R.size (one_cover a) (by omega)
  let T := fun u => c.Out u ∨ u=a
  have pick : Picks (k+1) T := picks_join xs (Count.single a).1
    (by rintro _ h rfl;exact R.ax _ ha h) (fun _ h => .inl h) (fun _ h => .inr h)
  have cap : ∀u,T u → Covered D (Avoid G V u) := by
    rintro u (hu|rfl)
    · exact restrict_cov (missed hu (top _ hu)) (fun _ h => ⟨ins _ h.1,h.2⟩)
    exact cov
  have spare : ∀u,T u → ¬G.red u b → ∃d,Covered d (Avoid G V u) ∧ D+d+2≤2*D+1 := by
    rintro u (hu|rfl) no
    · have h : Avoid G (InTour c) u b := ⟨ina _ hb,no⟩
      exact ⟨D-1,restrict_cov ((missed hu (top _ hu)).erase h)
        (fun _ t => ⟨⟨ins _ t.1,t.2⟩,fun e => R.av _ hb (e ▸ t.1)⟩),by omega⟩
    exact False.elim (no (R.red _ _ ha hb (Ne.symm ba)))
  obtain ⟨y,yb,path⟩ := one_end (k:=k) vs cap (by omega) (by omega) pick (by omega)
    (.inr rfl) (.inl hx) (fun e => R.ax _ ha (e.symm ▸ hx)) (rich _ hb) spare
  exact long_end R large ha hb (Ne.symm ba) yb (.inr path)

#print axioms Track.long_end
#print axioms Track.elite_end
end WildCycles.Track
