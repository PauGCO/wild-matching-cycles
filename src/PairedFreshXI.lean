import NoSplitXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem fresh_from_pairs (no : ¬ Has n (m+1) G.blue) (width : n=4*D) (length : m=3*D)
    (top : ∀u,c.Out u → Covered D (Mask G c u))
    (large : 4≤D) (vs : Picks (2*D) V) (sub : ∀v,V v → InTour c v) :
    FreshPair G c.Out V D := by
  intro j g late _ rigid
  have xs : Picks D c.Out := c.outsiders (by omega) (by omega)
  have matched : ∀u,c.Out u → c.Out (mate u) := by
    intro u hu
    have bd := hu.1
    have off := avoid_mate hu sub (top _ hu) (rigid u hu)
    exact ⟨by unfold mate;split <;> omega,fun i hi e => off ⟨_,hi,e.symm⟩⟩
  obtain ⟨a,ha⟩ := first_at xs (by omega)
  obtain ⟨b,hb,apart⟩ := has_extra xs ((one_cover a).add (one_cover (mate a))) (by omega)
  have sep : ∀u v,(u=a ∨ u=mate a) → (v=b ∨ v=mate b) → u≠v := by
    have ne : b≠a := fun h => apart (.inl h)
    have nm : b≠mate a := fun h => apart (.inr h)
    rintro u v (rfl|rfl) (rfl|rfl)
    · exact ne.symm
    · exact fun h => nm (by rw [h,mate_back])
    · exact nm.symm
    exact fun h => ne (mate_inj h.symm)
  have fresh : Picks (D+1) (fun v => V v ∧ ¬Used g j v) := drop_set vs (used_cov g j) (by omega)
  have p := on_positions (c:=c) (fun v h => sub v h.1) fresh
  obtain ⟨i,hi,x,y,hx,hy,xy,xv,yv⟩ := shared_red no ha (matched _ ha) hb (matched _ hb)
    (has_mate _) (has_mate _) sep p (fun _ q => q.1) (by omega)
  have member : ∀u,u=a ∨ u=mate a ∨ u=b ∨ u=mate b → c.Out u := by
    rintro u (rfl|rfl|rfl|rfl)
    · exact ha
    · exact matched _ ha
    · exact hb
    exact matched _ hb
  exact ⟨_,_,_,hi.2.1,hi.2.2,member x hx,member y hy,xy,xv,yv⟩

#print axioms Track.fresh_from_pairs
end WildCycles.Track
