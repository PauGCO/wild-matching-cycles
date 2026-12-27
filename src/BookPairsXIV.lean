import GapSitesXIV
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

def slot (r j : Nat) (t : Nat → Nat) (i a : Nat) :=
  a<r+j ∧ (a=i ∨ a=r+t i ∧ t i<j)
def Group (p z : Nat) := z=p ∨ z=mate p
def Owner (c : Tour n m G.blue) (f g t : Nat → Nat) (r j i z : Nat) :=
  (∃a,slot r j t i a ∧ Group (g a) z) ∨ spot c f i (mate z)

theorem grow_stock (H : GapRow G c x r f) (R : Regions G A V c.Out D)
    (sv : ∀v,InTour c v ∧ G.blue x v → V v)
    (ac : Picks D A) (xc : Picks k c.Out) (iso : ∀a,A a → V (mate a))
    (lim : (n+1)/2+r≤D+k)
    (pc : Picks j (blockedSide c f r V)) :
    Picks (r+j) (Later c.Out) := by
  obtain ⟨Q,hq,sub,good⟩ := half_reps (blocked_size H sv pc)
  have ex := picks_join (W:=fun u => A u ∨ Q u) ac hq (fun _ z h => R.av _ z (sub _ h).1)
    (fun _ h => .inl h) (fun _ h => .inr h)
  apply pair_stock (k:=(n+1)/2) ex xc _ _ _ (by omega)
  · rintro u (hu|hu) t
    · exact R.ax _ hu t
    exact R.vx _ (sub _ hu).1 t
  · intro u h
    have bd : u<n := h.elim (fun t => t.elim (R.ba _) (fun z => R.bv _ (sub _ z).1)) (R.bx _)
    omega
  rintro a (ha|ha) ((v|v)|v)
  · exact R.av _ v (iso _ ha)
  · have := (sub _ v).2;rw [mate_back] at this;exact R.av _ ha this
  · exact R.vx _ (iso _ ha) v
  · exact R.av _ v (sub _ ha).2
  · exact good _ ha v
  exact R.vx _ (sub _ ha).2 v

theorem code_bad (cov : Covered j P) : ∃ t : Nat → Nat,
    (∀i,P i → t i<j) ∧ (∀i h,t i<j → t i=t h → i=h) := by
  classical
  obtain ⟨f,mem⟩ := cov
  let t := fun i => if h : P i then Classical.choose (mem i h) else j
  have lab : ∀i,t i<j → f (t i)=i := by
    intro i hi;unfold t at *;split at hi
    · rename_i h;rw [dif_pos h];exact (Classical.choose_spec (mem _ h)).2
    omega
  refine ⟨t,?_,?_⟩
  · intro i hi;unfold t;rw [dif_pos hi];exact (Classical.choose_spec (mem _ hi)).1
  intro i h hi eq;exact (lab _ hi).symm.trans ((congrArg f eq).trans (lab _ (eq ▸ hi)))

theorem group_out (p : Later X x) (q : Group x y) : X y ∧ X (mate y) := by
  rcases q with rfl|rfl
  · exact ⟨p.1,p.2.1⟩
  exact ⟨p.2.1,by rw [mate_back];exact p.1⟩

theorem owner_unique {t : Nat → Nat} (H : GapRow G c x r f) (R : Regions G A V c.Out D)
    (sv : ∀v,InTour c v ∧ G.blue x v → V v)
    (pairs : Row (Later c.Out) (r+j) g) (ei : ∀i h,t i<j → t i=t h → i=h)
    (hi : i<r) (hh : h<r) (a : Owner c f g t r j i y)
    (b : Owner c f g t r j h y) : i=h := by
  rcases a with ⟨u,hu,gu⟩|u <;> rcases b with ⟨v,hv,gv⟩|v
  · have au := pairs.mem _ hu.1
    have av := pairs.mem _ hv.1
    have eq : g u=g v := by
      have l := au.2.2;have r' := av.2.2
      have rel : ∀u y, Group u y → u/2=y/2 := by
        rintro u y (rfl|rfl)
        · rfl
        exact (has_mate _).1
      have e := (rel _ _ gu).trans (rel _ _ gv).symm
      unfold mate at l r';split at l <;> split at r' <;> omega
    have same := pairs.inj _ _ hu.1 hv.1 eq
    rcases hu.2 with l|⟨l,le⟩ <;> rcases hv.2 with d|⟨d,de⟩ <;> first | omega | exact ei i h le (by omega)
  · exact False.elim (R.vx _ (sv _ (side_mem H hh v)) (group_out (pairs.mem _ hu.1) gu).2)
  · exact False.elim (R.vx _ (sv _ (side_mem H hi u)) (group_out (pairs.mem _ hv.1) gv).2)
  exact side_equal H hi hh u v

#print axioms Track.grow_stock
end WildCycles.Track
