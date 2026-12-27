import WideXI
set_option autoImplicit false
set_option maxHeartbeats 6200000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}

variable {F : Nat → Prop} {e : Nat → Nat}

/-- A paired ring with at most half the target length outside. -/
theorem late (hs : 11≤s) (H : PairedRing (G:=G) c)
    (size : n=m+q) (scale : 5*s+6≤3*n ∧ (13≤s ∨ 2*s≤n)) (minq : thirds s≤q) (maxq : q≤s/2)
    (nb : ¬ Has n (m+1) G.blue) (nr : ¬ Has n s G.red) : False := by
  let k := min q ((s-1)/2)
  let d := s-2*k
  have shape : 4≤k ∧ k≤q ∧ 1≤d ∧ d≤k ∧ 2*k+d=s := by
    unfold thirds at minq;unfold d k;omega
  obtain ⟨D,sml,top,w⟩ := largest c (half_bound (q:=q) (by omega : 10≤s) H (by omega) nb nr)
  have st : Stuck G c := fun ⟨z,_⟩ => nb ⟨z⟩
  apply nr;rw [←shape.2.2.2.2]
  by_cases low : D≤d
  · by_cases basic : 2*D+q+2*d≤m+3 ∧ 2*D+k+d≤m
    · exact sparse_subset c H size shape.2.1 (by omega) shape.2.2.2.1 top (by omega) (by omega)
    have tight : 2≤D ∧ 5≤k ∧ q=k ∧ k+2*d≤m ∧ 3*d+1≤m ∧ 2*D+d+3≤m ∧ D+k+d≤m := by
      unfold thirds at minq;unfold d k at *;omega
    obtain ⟨x,hx,p⟩ := w.resolve_left (by omega)
    by_cases small : 2*D≤d+1
    · exact low_cycle H hx nb p top (by omega) tight.2.1 small tight.1 (by omega) (by omega) (by omega)
    exact middle_cycle_free hx nb p top (by omega) (by omega) (by omega) (by omega)
      (by omega) low (by omega) (by omega)
  obtain ⟨x,hx,p⟩ := w.resolve_left (by omega)
  by_cases mid : 2*D+d+3≤m
  · apply middle_cycle c H st hx (by omega) (by omega) shape.2.2.1 (by omega) p top mid
    unfold thirds at minq;unfold d k at *;omega
  have half := half_ring c hx st p
  have num : k≤D ∧ 5≤D ∧ 3≤D-d ∧ D-d≤k ∧ 2*D+k+1≤m+(D-d) := by
    unfold thirds at minq;unfold d k at *;omega
  have sol := long_ring (r:=D-d) (k:=k) H hx nb p top (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) half
  rwa [show D+(2*k-(D-d))=2*k+d by omega] at sol

theorem early (hs : 11≤s) (ratio : 12*z+4≤s)
    (H : PairedRing (G:=G) c) (size : n=m+q) (sz : n+2*z=2*s)
    (minq : s/2+1≤q) (seed : s≤m+2*z+1)
    (nb : ¬ Has n (m+1) G.blue) (nr : ¬ Has n s G.red) : False := by
  obtain ⟨D,sml,top,w⟩ := largest c (half_bound (q:=q) (by omega : 10≤s) H (by omega) nb nr)
  apply nr
  by_cases close : 2*D+3≤m+s%2 ∧ D+s/2≤m
  · have all : ∀u,c.Out u → Covered D (Avoid G (InTour c) u) := fun _ h => missed h (top _ h)
    have ring : Picks m (InTour c) := ⟨c.v,fun i h => ⟨i,h,rfl⟩,c.simple⟩
    have sep : Sep c.Out (InTour c) := fun _ h e => h.ne e rfl
    by_cases par : s%2=1
    · have edge := circular_edge c nb (by omega) (q:=q) (w:=4) (by omega) (by decide)
        (by decide) (by omega) (by omega) (by omega)
      have red := odd_close (k:=s/2) ring all (by omega) (by omega)
        (c.outsiders (by omega) (by omega)) (by omega) (fun _ h => h.1) (fun _ h => h.bd) sep edge
      rwa [show 2*(s/2)+1=s by omega] at red
    have red := even_close (k:=s/2) ring all (by omega) (by omega)
      (c.outsiders (by omega) (by omega)) (by omega) (fun _ h => h.1) (fun _ h => h.bd) sep
    rwa [show 2*(s/2)=s by omega] at red
  obtain ⟨x,hx,p⟩ := w.resolve_left (by omega)
  have tight : 5≤D ∧ s-2*D+2≤D := by
    by_cases small : s<14
    · have zs : z=0 := by omega
      rcases (show s=11 ∨ s=12 ∨ s=13 by omega) with rfl|rfl|rfl <;> omega
    omega
  have budget : (s-z)+(s-2*D)+1≤D+q := by omega
  have sol := early_ring (h:=s-z) (j:=s-2*D) H hx nb p top size (by omega)
    (by omega) (by omega) (by omega) (by omega) budget
  rwa [show 2*D+(s-2*D)=s by omega] at sol

open Split.DFS
theorem initial_linear (hs : 11≤s) (ratio : 12*z+4≤s) (sz : n+2*z=2*s) (nr : ¬Has n s G.red) :
    DFS.Seed G ((s-(2*z+1))) ((s-(2*z+1))+s/2+s%2) := by
  apply Classical.byContradiction;intro no
  have forbid : Has n (2*(s/2)) G.red → Has n (2*(s/2)+1) G.red → False := by
    intro e o
    by_cases b : s%2=0
    · exact nr (by rwa [show 2*(s/2)=s by omega] at e)
    exact nr (by rwa [show 2*(s/2)+1=s by omega] at o)
  obtain ⟨a,r,x,S⟩ := generate (by omega) (by omega) forbid (by omega) (by omega) no (by omega)
  obtain ⟨f,H,red,far⟩ := first_edge S no (by omega) (by omega)
  apply nr
  by_cases b : s%2=0
  · have e := reach_even H (k:=s/2) (by omega) (by omega) (by omega) far
    rwa [show 2*(s/2)=s by omega] at e
  have o := reach_odd H (k:=s/2) (by omega) (by omega) (by omega) far red
  rwa [show 2*(s/2)+1=s by omega] at o

theorem scale_up (hs : 11≤s) (ratio : 12*z+4≤s) (sz : n+2*z=2*s)
    (nr : ¬ Has n s G.red) (seed : Has n m G.blue)
    (lo : s≤m+2*z+1) (mt : m≤t) (space : t-1+thirds s≤n) :
    Has n t G.blue := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases hit : m=t
    · subst t;exact seed
    obtain ⟨C⟩ := ih (t-1) (by omega) (by omega) (by omega)
    rw [←show t-1+1=t by omega]
    apply Classical.byContradiction;intro nb
    have H : PairedRing (G:=G) C := by
      intro i hi;have := C.bound _ hi;unfold mate;split <;> omega
    by_cases far : n-(t-1)≤s/2
    · exact late hs H (by omega : n=t-1+(n-(t-1))) (by omega) (by omega) far nb nr
    exact early hs ratio H (by omega : n=t-1+(n-(t-1))) sz (by omega) (by omega) nb nr

def line (s : Nat) := 2*s-2*((s-4)/12)+1-thirds s

theorem start_linear (hs : 11≤s) : Forces (target s (line s)) s (line s) := by
  have st : s<line s := by unfold line thirds;omega
  let z := (s-4)/12
  have width : target s (line s)+2*z=2*s := by
    unfold target line z thirds;split <;> omega
  intro J
  by_cases nr : Has (target s (line s)) s J.red
  · exact .inl nr
  have ratio : 12*z+4≤s := by unfold z;omega
  obtain ⟨m,lo,hi,seed⟩ := initial_linear hs ratio width nr
  exact .inr (scale_up hs ratio width nr seed (by omega)
    (by unfold line z thirds at *;omega) (by unfold line z thirds at *;omega))

theorem final_step (hs : 11≤s) (ht : line s≤t) : Extension s t := by
  have st : s<t := by unfold line thirds at ht;omega
  apply dense_reduction (by omega) (by omega)
  intro _ J C H no _
  apply Classical.byContradiction;intro nr
  have nb : ¬ Has (target s t) (t-1+1) J.blue := by rwa [show t-1+1=t by omega]
  have size : target s t=t-1+thirds s := by unfold target;split <;> omega
  exact late hs H size (by unfold line thirds at *;omega) (Nat.le_refl _) (by unfold thirds;omega) nb nr

theorem linear_row (hs : 11≤s) (ht : line s ≤ t) : Exact s t (t+thirds s-1) := by
  have st : s<line s := by unfold line thirds;omega
  have tar : target s t=t+thirds s-1 := by unfold target;split <;> omega
  rw [←tar]
  clear tar
  apply exact_of_upper (by omega) (by omega)
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases eq : t=line s
    · subst t;exact start_linear hs
    exact lift_off (by omega) (by omega) (ih (t-1) (by omega) (by omega))
      (final_step hs ht)

theorem example20 : Exact 20 32 38 := linear_row (by decide) (by decide)
theorem example100 : Exact 100 151 184 := linear_row (by decide) (by decide)
theorem prev100 : Exact 100 153 186 := linear_row (by decide) (by decide)
theorem example14 : Exact 14 24 28 := linear_row (by decide) (by decide)

#print axioms Track.late
#print axioms Track.early
#print axioms Track.linear_row
#print axioms Track.example20
#print axioms Track.example100
#print axioms Track.prev100
#print axioms Track.example14
end WildCycles.Track
