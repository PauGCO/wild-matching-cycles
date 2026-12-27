import FlanksXI
set_option autoImplicit false
set_option maxHeartbeats 6200000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}

variable {F : Nat → Prop} {e : Nat → Nat}

/-- At a failed extension, the matching allows a stronger cap at half the order. -/
theorem half_bound (hs : 10≤s) (H : PairedRing (G:=G) c)
    (out : m+q≤n) (nb : ¬ Has n (m+1) G.blue) (nr : ¬ Has n s G.red) :
    ∀z,c.Out z → Covered (max (s-q-1) ((s-1)/2)) (Mask G c z) := by
  obtain ⟨D,sml,top,w⟩ := largest c (adaptive_mask (by omega) nr c out nb)
  have lim : D≤max (s-q-1) ((s-1)/2) := by
    apply Nat.le_of_not_gt;intro bad
    obtain ⟨x,hx,p⟩ := w.resolve_left (by omega)
    have half := half_ring c hx (fun ⟨z,_⟩ => nb ⟨z⟩) p
    unfold adaptive halfCap at sml
    have sol := long_ring (r:=s-D) (k:=s-D) H hx nb p top (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) half
    rw [show D+(2*(s-D)-(s-D))=s by omega] at sol
    exact nr sol
  intro z hz
  obtain ⟨f,mem⟩ := top _ hz
  exact ⟨f,by intro i h;obtain ⟨j,hj,e⟩ := mem _ h;exact ⟨j,by omega,e⟩⟩

theorem growth (hs : 10≤s) (sz : n=2*s+2) (nr : ¬ Has n s G.red)
    (c : Tour n m G.blue) (lo : s+1≤m) (room : m+thirds s≤n) :
    Has n (m+1) G.blue := by
  apply Classical.byContradiction;intro nb
  have H : PairedRing (G:=G) c := by
    intro i hi;have := c.bound _ hi;unfold mate;split <;> omega
  let q := n-m
  have size : n=m+q := by unfold q;omega
  have cap := half_bound (q:=q) hs H (by omega) nb nr
  apply nr
  by_cases many : s/2+1≤q
  · have all : ∀u,c.Out u → Covered ((s-1)/2) (Avoid G (InTour c) u) := by
      rw [show max (s-q-1) ((s-1)/2)=(s-1)/2 by omega] at cap
      exact fun _ h => missed h (cap _ h)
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
  let k := min q ((s-1)/2)
  let d := s-2*k
  unfold thirds at room
  have num : 2≤k ∧ k≤q ∧ 1≤d ∧ d≤k ∧ 2*k+d=s := by unfold d k;omega
  obtain ⟨D,sml,top,w⟩ := largest c cap
  rw [←num.2.2.2.2]
  by_cases low : D≤d
  · apply sparse_subset c H size num.2.1 num.1 num.2.2.2.1 top
    · unfold d k at *;omega
    · unfold d k at *;omega
  obtain ⟨x,hx,p⟩ := w.resolve_left (by omega)
  have stop : Stuck G c := fun ⟨u,_⟩ => nb ⟨u⟩
  apply middle_cycle c H stop hx (by omega) num.1 num.2.2.1 (by omega) p top
  · unfold d k at *;omega
  · unfold d k at *;omega

open Split.DFS
theorem initial (hs : 9≤s) (sz : n=2*s+2) (nr : ¬Has n s G.red) :
    DFS.Seed G (s+1) (s+1+s/2+s%2) := by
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

def bound (s : Nat) := 2*s+3-thirds s
theorem extend_path (hs : 10≤s) (sz : n=2*s+2) (no : ¬ Has n s G.red)
    (seed : Has n m G.blue) (lo : s+1 ≤ m) (mt : m≤t)
    (space : t-1+thirds s ≤ n) : Has n t G.blue := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases hit : m=t
    · subst t;exact seed
    obtain ⟨c⟩ := ih (t-1) (by omega) (by omega) (by omega)
    have d := growth hs sz no c (by omega) space
    rwa [show t-1+1=t by omega] at d

theorem start (hs : 10≤s) : Forces (target s (bound s)) s (bound s) := by
  have st : s<bound s := by unfold bound thirds;omega
  have eq : target s (bound s)=2*s+2 := by
    unfold target
    rw [if_neg (by omega : ¬(s=bound s ∧ s%3=0))]
    unfold bound thirds;omega
  rw [eq]
  intro G
  by_cases nr : Has (2*s+2) s G.red
  · exact .inl nr
  obtain ⟨m,lo,hi,seed⟩ := initial (by omega) rfl nr
  exact .inr (extend_path hs rfl nr seed lo
    (by unfold bound thirds;omega) (by unfold bound thirds;omega))

theorem row (hs : 10≤s) (ht : bound s ≤ t) :
    Exact s t (t+thirds s-1) := by
  have st : s<bound s := by unfold bound thirds;omega
  have step : cutIX s≤bound s := by unfold cutIX bound halfCap thirds;omega
  have tar : target s t=t+thirds s-1 := by unfold target;split <;> omega
  rw [←tar]
  clear tar
  apply exact_of_upper (by omega) (by omega)
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases eq : t=bound s
    · subst t;exact start hs
    exact lift_off (by omega) (by omega) (ih (t-1) (by omega) (by omega))
      (final_growth (by omega) (by omega) (by omega))


#print axioms Track.half_bound
#print axioms Track.growth
#print axioms Track.row
end WildCycles.Track
