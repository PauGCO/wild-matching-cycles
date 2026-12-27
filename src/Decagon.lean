import Overlap
import FanFour
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Split.Next
open Eight Degree Track Folds
variable {n m x y z u j : Nat} {G : Game n} {c : Tour n m G.blue}

/-- An independent set and its translate occupy twice as many positions. -/
private theorem doubleCount {S : Nat → Prop} (bd : ∀i,S i → i<m)
    (sep : ∀i,S i → ¬ S (step m i)) {d : Nat} (h : Picks d S) :
    Picks (d+d) (fun i => S i ∨ (∃j,S j ∧ step m j=i)) := by
  let T := fun i => ∃j,S j ∧ step m j=i
  have right : Picks d T := by
    obtain ⟨f,hf,inj⟩ := h
    exact ⟨fun i => step m (f i),fun i hi => ⟨_,hf i hi,rfl⟩,
      fun i j hi hj e => inj i j hi hj (step_inj (bd _ (hf i hi)) (bd _ (hf j hj)) e)⟩
  exact picks_join h right (by rintro i hi ⟨j,hj,rfl⟩;exact sep j hj hi)
    (fun _ => .inl) (fun _ => .inr)

/-- Five independent positions in a decagon alternate. We give both the
    saturation statement and its two-step version. -/
private theorem alternate {S : Nat → Prop} (bd : ∀i,S i → i<10) (many : Picks 5 S)
    (sep : ∀i,S i → ¬ S (step 10 i)) :
    Covered 5 S ∧ (∀i,i<10 → ¬ S (step 10 i) → S i) ∧ (∀i,S i → S (step 10 (step 10 i))) := by
  let T := fun i => ∃j,S j ∧ step 10 j=i
  have full : ∀{d}, Picks d S → Picks (d+d) (fun i => S i ∨ T i) := fun h => doubleCount bd sep h
  have lim : Covered 10 (fun i => i<10) := ⟨id,fun i h => ⟨i,h,rfl⟩⟩
  have sub : ∀i,S i ∨ T i → i<10 := by
    rintro i (h|⟨j,hj,rfl⟩)
    · exact bd i h
    exact step_lt (bd _ hj)
  have back (i) (hi : i<10) (off : ¬S (step 10 i)) : S i := by
    obtain ⟨j,hj,e⟩ := (all_if_full (full many) sub lim (step_lt hi)).resolve_left off
    rwa [←step_inj (bd _ hj) hi e]
  refine ⟨(pick_or_cover 5 _).resolve_left ?_,back,?_⟩
  · intro extra
    exact (by decide : ¬12≤10) (count_le (picks_mono (full extra) (Nat.le_refl _) sub) lim)
  intro i hi
  exact Classical.byContradiction (fun h => sep _ hi (back _ (step_lt (bd _ hi)) h))

private theorem align {S : Nat → Prop} (closed : ∀i,S i → S (step 10 (step 10 i)))
    (hj : j<10) (sj : S j) :
    ∃r,r<10 ∧ rotateAt 10 r 8=j ∧
      ∀i,i<8 → i%2=0 → S (rotateAt 10 r i) ∧ rotateAt 10 r i≠j := by
  let r := step 10 (step 10 j)
  have hr : r<10 := step_lt (step_lt hj)
  have last : rotateAt 10 r 8 = j := by unfold r step rotateAt;repeat' first | omega | split
  have odd (i) (hi : i<8) (h : i%2=0) : S (rotateAt 10 r i) := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases zero : i=0
      · subst i
        rw [show rotateAt 10 r 0=r by simp [rotateAt,hr]]
        exact closed _ sj
      rw [show i=step 10 (step 10 (i-2)) by unfold step;repeat' first | omega | split,
        rot_step hr (step_lt (by omega)),rot_step hr (by omega)]
      exact closed _ (ih (i-2) (by omega) (by omega) (by omega))
  refine ⟨r,hr,last,fun i hi h => ⟨odd i hi h,?_⟩⟩
  intro e
  unfold rotateAt at e last
  split at e <;> split at last <;> omega

/-- If the hub sees 0,2,4,6 and another outsider sees 8, the latter
    cannot have a blue edge to any odd position. -/
private theorem redOdds {C : Tour n 10 G.blue} (no : ¬Has n 11 G.blue)
    (hx : C.Out x) (hy : C.Out y) (xy : x≠y)
    (even : ∀i,i<8 → i%2=0 → G.blue x (C.v i)) (at8 : G.blue y (C.v 8)) :
    ∀i,i<10 → i%2=1 → G.red y (C.v i) := by
  intro i hi odd
  apply G.otherwise hy.1 (C.bound i hi) (hy.2 _ hi)
  by_cases last : i=9
  · subst i
    exact no_next C (fun ⟨d,_⟩ => no ⟨d⟩) hy (i:=8) ⟨by decide,at8⟩
  intro b
  rw [show i=step 10 (i-1) by unfold step;split <;> omega] at b
  exact no_cross C no hx hy xy (i:=i-1) (j:=6) ⟨by omega,even _ (by omega) (by omega)⟩
    ⟨by decide,even _ (by decide) (by decide)⟩ b at8

private theorem fanAgainst (C : Tour n 10 G.blue) (H : PairedRing (G:=G) C)
    (nr : ¬Has n 9 G.red) (no : ¬Has n 11 G.blue) (size : n=10+3)
    (hx : C.Out x) (hy : C.Out y) (hz : C.Out z) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (ym : mate y<n) (even : ∀i,i<8 → i%2=0 → G.blue x (C.v i))
    (other : ¬G.blue x (C.v 8) → G.blue y (C.v 8) ∧ G.blue z (C.v 8)) : False := by
  obtain ⟨P,loop,blue,rx,ry,rz⟩ := Ring.relay C H size hx hy hz xy xz yz ym nr no
  have b (i) (h : i<8) (e : i%2=0) : P.b 10 i := blue _ (by omega) (even _ h e)
  by_cases yes : G.blue x (C.v 8)
  · apply Ring.G10.Fan.impossible (P:=P)
    refine ⟨loop,?_⟩
    intro i h
    by_cases last : i=8
    · subst i;exact P.bs (blue _ (by decide) yes)
    exact P.bs (b _ (by omega) h.2)
  obtain ⟨by8,bz8⟩ := other yes
  exact Ring.G10.fanFour P loop (b 0 (by decide) (by decide)) (b 2 (by decide) (by decide))
    (b 4 (by decide) (by decide)) (b 6 (by decide) (by decide))
    (rx 8 (by decide) (G.otherwise hx.1 (C.bound _ (by decide)) (hx.2 _ (by decide)) yes))
    (fun i h e => ry i h (redOdds no hx hy xy even by8 i h e))
    (fun i h e => rz i h (redOdds no hx hz xz even bz8 i h e))

private theorem preclude (c : Tour n 10 G.blue) (H : PairedRing (G:=G) c)
    (nr : ¬Has n 9 G.red) (no : ¬Has n 11 G.blue) (size : n=10+3)
    (hx : c.Out x) (hy : c.Out y) (hz : c.Out z) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    {r : Nat} (hr : r<10)
    (even : ∀i,i<8 → i%2=0 → G.blue x (c.v (rotateAt 10 r i)))
    (other : ¬G.blue x (c.v (rotateAt 10 r 8)) →
      G.blue y (c.v (rotateAt 10 r 8)) ∧ G.blue z (c.v (rotateAt 10 r 8))) : False := by
  let C := c.shift hr
  have hh : PairedRing (G:=G) C := fun _ h => H _ (rot_lt hr h)
  have out {a} (h : c.Out a) : C.Out a := ⟨h.1,fun _ l => h.2 _ (rot_lt hr l)⟩
  by_cases ym : mate y<n
  · exact fanAgainst C hh nr no size (out hx) (out hy) (out hz) xy xz yz ym even other
  have zm : mate z<n := by
    have := hy.1
    have := hz.1
    unfold mate at *
    split at ym <;> split <;> omega
  exact fanAgainst C hh nr no size (out hx) (out hz) (out hy) xz xy yz.symm zm even
    (fun h => (other h).symm)

theorem fiveImpossible (c : Tour n m G.blue) (H : PairedRing (G:=G) c)
    (nr : ¬Has n 9 G.red) (no : ¬Has n (m+1) G.blue) (size : n=m+3) (len : m=10)
    (hx : c.Out x) (many : Picks 5 (Mask G c x)) : False := by
  subst m
  have closed := (alternate (S:=Mask G c x) (fun _ h => h.1) many
    (fun _ h a => no_next c (fun ⟨d,_⟩ => no ⟨d⟩) hx h a.2)).2.2
  obtain ⟨j,hj⟩ := first_at many (by decide)
  obtain ⟨r,hr,last,even⟩ := align closed hj.1 hj
  obtain ⟨y,z,⟨hy,yx⟩,⟨hz,zx⟩,yz⟩ := two_points
    (drop_set (p:=2) (c.outsiders (k:=3) (by decide) (by omega)) (one_cover x) (by decide)) (by decide)
  exact preclude c H nr no size hx hy hz (Ne.symm yx) (Ne.symm zx) yz hr
    (fun i h e => (even i h e).1.2) (fun bad => False.elim (bad (by rw [last];exact hj.2)))

/-- If at most one ring vertex is shared, all other vertices of the rest set
    form an independent set. Two consecutive ones would both see at least
    two outsiders in blue and so permit insertion of a common outsider. -/
theorem spare (c : Tour n m G.blue) (H : PairedRing (G:=G) c)
    (nr : ¬Has n 9 G.red) (no : ¬Has n (m+1) G.blue) (size : n=m+3) (len : 10≤m)
    (hx : c.Out x) (hy : c.Out y) (hz : c.Out z) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (many : Picks 4 (Mask G c x)) (top : ∀u,c.Out u → Covered 4 (Mask G c u)) :
    Spare G (Rest c (After G c x)) x y z := by
  intro u
  apply Classical.byContradiction
  intro bad
  let V := Rest c (After G c x)
  let S := fun i => i<m ∧ V (c.v i) ∧ c.v i ≠ u
  have bd (i) (hi : S i) : i<m := hi.1
  have stock : Picks (m-5) S := by
    have av : Covered 4 (After G c x) := (top _ hx).map (fun i => c.v (step m i))
    have full : Picks m (InTour c) := ⟨c.v,fun i hi => ⟨i,hi,rfl⟩,c.simple⟩
    have chosen := drop_set (p:=m-5) full (av.add (one_cover u)) (by omega)
    have pos := on_positions (fun _ h => h.1) chosen
    exact picks_mono pos (Nat.le_refl _) (fun _ h =>
      ⟨h.1,⟨h.2.1,fun e => h.2.2 (.inl e)⟩,fun e => h.2.2 (.inr e)⟩)
  have two (i) (hi : S i) :
      (G.blue x (c.v i) ∧ G.blue y (c.v i)) ∨
      (G.blue x (c.v i) ∧ G.blue z (c.v i)) ∨
      (G.blue y (c.v i) ∧ G.blue z (c.v i)) := by
    have edge {w} (h : c.Out w) := G.cover _ _ h.1 (c.bound i hi.1) (h.2 i hi.1)
    have fail : ¬ ((G.red x (c.v i) ∧ G.red y (c.v i)) ∨
        (G.red x (c.v i) ∧ G.red z (c.v i)) ∨ (G.red y (c.v i) ∧ G.red z (c.v i))) := by
      intro missed
      refine bad ⟨_,hi.2.2,hi.2.1,?_⟩
      rcases missed with a|a|a
      · exact .inl ⟨G.rsymm _ _ a.1,G.rsymm _ _ a.2⟩
      · exact .inr (.inl ⟨G.rsymm _ _ a.1,G.rsymm _ _ a.2⟩)
      exact .inr (.inr ⟨G.rsymm _ _ a.1,G.rsymm _ _ a.2⟩)
    rcases edge hx with a|b
    · exact .inr (.inr ⟨(edge hy).resolve_left (fun e => fail (.inl ⟨a,e⟩)),
        (edge hz).resolve_left (fun e => fail (.inr (.inl ⟨a,e⟩)))⟩)
    rcases edge hy with e|f
    · exact .inr (.inl ⟨b,(edge hz).resolve_left (fun h => fail (.inr (.inr ⟨e,h⟩)))⟩)
    exact .inl ⟨b,f⟩
  have sep (i) (hi : S i) (next : S (step m i)) : False := by
    have deny {w} (h : c.Out w) (a : G.blue w (c.v i)) : ¬G.blue w (c.v (step m i)) :=
      no_next c (fun ⟨d,_⟩ => no ⟨d⟩) h ⟨hi.1,a⟩
    rcases two i hi with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;>
      rcases two _ next with ⟨d,e⟩|⟨d,e⟩|⟨d,e⟩ <;>
      first | apply deny hx <;> assumption | apply deny hy <;> assumption | apply deny hz <;> assumption
  have eq : m=10 := by
    have pool : Covered m (fun i => i<m) := ⟨id,fun i h => ⟨i,h,rfl⟩⟩
    have bound := count_le (picks_mono (doubleCount bd sep stock) (Nat.le_refl _)
      (by rintro i (h|⟨j,h,rfl⟩);exact bd _ h;exact step_lt (bd _ h))) pool
    omega
  subst m
  obtain ⟨bound,back,closed⟩ := alternate bd stock sep
  obtain ⟨j,sj,gap⟩ := has_extra stock (top _ hx) (by decide)
  have sub (i) (h : Mask G c x i) : S i ∧ i≠j := by
    refine ⟨back i h.1 (fun t => t.2.1.2 ⟨i,h,rfl⟩),?_⟩
    rintro rfl; exact gap h
  obtain ⟨r,hr,last,even⟩ := align closed sj.1 sj
  apply preclude c H nr no size hx hy hz xy xz yz hr
  · intro i h e
    exact (all_if_full many sub (bound.erase sj) (even i h e)).2
  rw [last]
  intro off
  rcases two j sj with a|a|a
  · exact False.elim (off a.1)
  · exact False.elim (off a.1)
  exact a
end WildCycles.Split.Next
