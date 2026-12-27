import Alternating
import Circular
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace WildCycles.Split
variable {n m k a b x y r M : Nat} {G : Game n} {P Q X U : Nat → Prop} {f g : Nat → Nat}

theorem even_close (size : Picks M U) (cap : ∀u,X u → Covered r (Avoid G U u))
    (pair : 2*r+3 ≤ M) (long : r+k ≤ M) (stock : Picks k X)
    (hk : 2 ≤ k) (bx : ∀u,X u → u<n) (bu : ∀u,U u → u<n) (sep : Sep X U) :
    Has n (2*k) G.red := by
  obtain ⟨x,y,hx,hy,xy⟩ := two_points stock hk
  obtain ⟨v,hv,xv,yv⟩ := first_at (overlap (k:=1) size (cap _ hx) (cap _ hy) (by omega)) (by decide)
  let V := fun t => U t ∧ t≠v
  have rest : Picks (M-1) V := drop_set size (one_cover v) (by omega)
  have cut : ∀u,X u → Covered r (Avoid G V u) :=
    fun u hu => restrict_cov (cap u hu) (fun _ z => ⟨z.1.1,z.2⟩)
  obtain ⟨f,g,rf,rg,fx,fy,edges⟩ := alternating_path (k:=k-1) rest cut (by omega) (by omega)
    (by rwa [show k-1+1=k by omega]) (by omega) hx hy xy
  have arc := weave (G:=G) f g (by omega) rf rg bx (fun u z => bu u z.1)
    (fun u z h => sep u z h.1) edges (by intro i hi h;omega)
  have atom : Arc G (fun u => u=v) 1 v v := Arc.one (bu _ hv) rfl
  have apart : Sep (fun u => X u ∨ V u) (fun u => u=v) := by
    rintro u (hu|hu) rfl
    · exact sep _ hu hv
    · exact hu.2 rfl
  have e : G.red (f (k-1+1-1)) v := by rw [Nat.add_sub_cancel,fy];exact yv
  have full := (arc.join atom apart e).close (by omega) (by rw [fx];exact G.rsymm _ _ xv)
  rwa [show k-1+1+(k-1)+1=2*k by omega] at full

theorem odd_close (size : Picks M U) (cap : ∀u,X u → Covered r (Avoid G U u))
    (pair : 2*r+2 ≤ M) (long : r+k ≤ M) (stock : Picks (k+1) X)
    (hk : 2 ≤ k) (bx : ∀u,X u → u<n) (bu : ∀u,U u → u<n) (sep : Sep X U)
    (red : ∃x y,X x ∧ X y ∧ x≠y ∧ G.red x y) : Has n (2*k+1) G.red := by
  obtain ⟨x,y,hx,hy,xy,edge⟩ := red
  obtain ⟨f,g,rf,rg,fx,fy,links⟩ := alternating_path size cap pair long stock (by omega) hx hy xy
  exact odd_ring hk rf rg sep bx bu links (by rw [fx,fy];exact G.rsymm _ _ edge)

theorem exterior_cycle {s : Nat} (hs : 7 ≤ s) (c : Tour n m G.blue)
    (nb : ¬ Has n (m+1) G.blue) (even : n%2=0)
    (lo : s+5≤m) (room : m+s/2+1 ≤ n) 
    (det : s%2=1 → (6 ≤ n-m ∧ m<4*(n-m)) ∨ (8 ≤ n-m ∧ m<5*(n-m)))
    (deg : ∀ x,c.Out x → Covered (halfCap s) (Mask G c x)) : Has n s G.red := by
  have size : Picks m (InTour c) := ⟨c.v,fun i hi => ⟨i,hi,rfl⟩,c.simple⟩
  have cap : ∀u,c.Out u → Covered (halfCap s) (Avoid G (InTour c) u) := by
    intro x hx
    apply restrict_cov ((deg x hx).map c.v)
    rintro v ⟨⟨i,hi,rfl⟩,h⟩
    exact ⟨i,⟨hi,(G.cover _ _ hx.1 (c.bound _ hi) (hx.2 _ hi)).resolve_left h⟩,rfl⟩
  have sep : Sep c.Out (InTour c) := fun _ h e => h.ne e rfl
  by_cases par : s%2=1
  · have edge : ∃x y,c.Out x ∧ c.Out y ∧ x≠y ∧ G.red x y := by
      rcases det par with h|h
      · exact circular_edge c nb even (q:=n-m) (w:=4) (by omega) (by decide) (by decide)
          (by omega) h.2 (by omega)
      · exact circular_edge c nb even (q:=n-m) (w:=5) (by omega) (by decide) (by decide)
          (by omega) h.2 (by omega)
    have red := odd_close (k:=s/2) size cap (by unfold halfCap;omega) (by unfold halfCap;omega)
      (c.outsiders (by omega) (by omega)) (by omega) (fun _ h => h.1) (fun _ h => h.bd) sep edge
    rwa [show 2*(s/2)+1=s by omega] at red
  · have red := even_close (k:=s/2) size cap (by unfold halfCap;omega) (by unfold halfCap;omega)
      (c.outsiders (by omega) (by omega)) (by omega) (fun _ h => h.1) (fun _ h => h.bd) sep
    rwa [show 2*(s/2)=s by omega] at red

end WildCycles.Split
