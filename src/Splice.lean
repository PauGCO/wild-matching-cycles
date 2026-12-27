import Isolated
import Overlap
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace WildCycles.Track
open Split Degree Folds
variable {n m a b x y z u v : Nat} {G : Game n} {c : Tour n m G.blue}
variable {U W : Nat → Prop} {f : Nat → Nat}

/-- A common red neighbour in the unused part of the ring. -/
def Joint (G : Game n) (U : Nat → Prop) (x y u : Nat) :=
  U u ∧ G.red u x ∧ G.red u y

theorem Joint.flip (h : Joint G U x y u) : Joint G U y x u := ⟨h.1,h.2.2,h.2.1⟩

/-- Splice a four-vertex path to an alternating path through three outsiders. -/
theorem splice (body : Arc G W 4 a b) (inside : ∀u,W u → InTour c u)
    (room : ∀u,U u → InTour c u ∧ ¬W u)
    (hx : c.Out x) (hy : c.Out y) (hz : c.Out z) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (xa : G.red x a) (by' : G.red b y)
    (l : Joint G U x z u) (r : Joint G U z y v) (uv : u≠v) : Has n 9 G.red := by
  let g := v3 y z x
  let h := fun i : Nat => if i=0 then v else u
  have rg : Row c.Out 3 g := by
    have lab : ∀i,i<3 → i=0 ∨ i=1 ∨ i=2 := by intros;omega
    constructor
    · intro i hi;rcases lab i hi with rfl|rfl|rfl <;> first | exact hy | exact hz | exact hx
    intro i j hi hj e
    rcases lab i hi with rfl|rfl|rfl <;> rcases lab j hj with rfl|rfl|rfl <;>
      first | rfl | exact False.elim (xy e) | exact False.elim (xz e) |
      exact False.elim (yz e) | exact False.elim (xy e.symm) | exact False.elim (xz e.symm) |
      exact False.elim (yz e.symm)
  have rh : Row U 2 h := by
    constructor
    · intro i _;unfold h;split;exact r.1;exact l.1
    intro i j hi hj e
    unfold h at e
    split at e <;> split at e <;> first | omega | exact False.elim (uv e) | exact False.elim (uv e.symm)
  have gaps : ∀i,i<2 → G.red (g i) (h i) ∧ G.red (h i) (g (i+1)) := by
    intro i hi
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact ⟨G.rsymm _ _ r.2.2,r.2.1⟩
    exact ⟨G.rsymm _ _ l.2.2,l.2.1⟩
  have alt := weave g h (by decide) rg rh (fun _ t => t.1) (fun _ t => (room _ t).1.bd)
    (fun _ o w => o.ne (room _ w).1 rfl) gaps (by intros;omega)
  have sep : Sep W (fun w => c.Out w ∨ U w) := by
    rintro w hw (o|h)
    · exact o.ne (inside _ hw) rfl
    exact (room _ h).2 hw
  exact (body.join alt sep by').close (by decide) xa

/-- The six positions outside the path suffice. A missing edge on the
path spends one unit of the same bound as a missing edge outside it.
The only obstruction left to the alternating splice is an isolated
outsider in the graph of common red neighbours. -/
theorem six_positions (body : Arc G W 4 a b) (inside : ∀u,W u → InTour c u)
    (room : ∀u,U u → InTour c u ∧ ¬W u) (size : Picks 6 U)
    (top : ∀u,c.Out u → Covered 3 (Mask G c u))
    (hx : c.Out x) (hy : c.Out y) (hz : c.Out z) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (xa : G.red x a) (by' : G.red b y)
    (isolated : ∀{i j k}, c.Out i → c.Out j → c.Out k → i≠j → i≠k → j≠k →
      (∀v,U v → G.red k v → ¬G.red i v ∧ ¬G.red j v) → Has n 9 G.red) : Has n 9 G.red := by
  obtain ⟨ha,hb,ab⟩ : W a ∧ W b ∧ a≠b := by
    obtain ⟨_,f,r,_,rfl,rfl,_⟩ := body
    exact ⟨r.mem _ (by decide),r.mem _ (by decide),fun e =>
      absurd (r.inj 0 3 (by decide) (by decide) e) (by decide)⟩
  have cap : ∀i,c.Out i → Covered 3 (Avoid G U i) :=
    fun i hi => restrict_cov (missed hi (top _ hi)) (fun _ h => ⟨(room _ h.1).1,h.2⟩)
  have miss : ∀i,c.Out i → Covered 3 (Missing G W U i) := by
    intro i hi
    apply restrict_cov (missed hi (top _ hi))
    exact fun _ h => ⟨h.1.elim (inside _) (fun t => (room _ t).1),h.2⟩
  have disjoint : ∀{i j k}, c.Out i → c.Out j → c.Out k → i≠j → i≠k → j≠k →
      (¬∃t,Joint G U i j t) → Has n 9 G.red := by
    intro i j k hi hj hk ij ik jk none
    have ample : ∀{l r v},c.Out l → c.Out r → W v → (¬∃t,Joint G U l r t) → G.red l v := by
      intro l r v hl hr hv empty
      apply Classical.byContradiction
      intro lack
      have small : Covered 2 (Avoid G U l) :=
        restrict_cov ((missed hl (top _ hl)).erase (x:=v) ⟨inside _ hv,lack⟩)
          (fun t h => ⟨⟨(room _ h.1).1,h.2⟩,fun e => (room _ h.1).2 (e.symm ▸ hv)⟩)
      obtain ⟨w,hw,wl,wr⟩ := first_at (Eight.red_overlap (m:=1) size small (cap _ hr) (by decide)) (by decide)
      exact empty ⟨w,hw,wl,wr⟩
    by_cases left : ∃u,Joint G U i k u
    case neg =>
      exact isolated hj hk hi jk ij.symm ik.symm fun t h r =>
        ⟨fun q => none ⟨t,h,G.rsymm _ _ r,G.rsymm _ _ q⟩,
         fun q => left ⟨t,h,G.rsymm _ _ r,G.rsymm _ _ q⟩⟩
    by_cases right : ∃v,Joint G U k j v
    case neg =>
      exact isolated hi hk hj ik ij jk.symm fun t h r =>
        ⟨fun q => none ⟨t,h,G.rsymm _ _ q,G.rsymm _ _ r⟩,
         fun q => right ⟨t,h,G.rsymm _ _ q,G.rsymm _ _ r⟩⟩
    obtain ⟨u,l⟩ := left
    obtain ⟨v,r⟩ := right
    have ia := ample hi hj ha none
    have jb := ample hj hi hb (by rintro ⟨t,h⟩;exact none ⟨t,h.flip⟩)
    exact splice body inside room hi hj hk ij ik jk ia (G.rsymm _ _ jb) l r
      (by rintro rfl;exact none ⟨_,l.1,l.2.1,r.2.2⟩)
  by_cases left : ∃u,Joint G U x z u
  case neg => exact disjoint hx hz hy xz xy yz.symm left
  by_cases right : ∃v,Joint G U z y v
  case neg => exact disjoint hz hy hx yz.symm xz.symm xy.symm right
  obtain ⟨u,l⟩ := left
  obtain ⟨v,r⟩ := right
  by_cases diff : u≠v
  · exact splice body inside room hx hy hz xy xz yz xa by' l r diff
  have eq : u=v := Classical.byContradiction diff
  subst v
  obtain ⟨v,vu,hv,p|q|s⟩ := Eight.shared3 size miss hx hy hz u
  · by_cases za : G.red z a
    · exact splice body inside room hz hy hx yz.symm xz.symm xy.symm za by' l.flip
        (v:=v) ⟨hv,p⟩ vu.symm
    by_cases bz : G.red b z
    · exact splice body inside room hx hz hy xz xy yz.symm xa bz
        (u:=v) ⟨hv,p⟩ r.flip vu
    have small : Covered 1 (Avoid G U z) := by
      apply restrict_cov (((missed hz (top _ hz)).erase (x:=a) ⟨inside _ ha,za⟩).erase
        (x:=b) ⟨⟨inside _ hb,fun e => bz (G.rsymm _ _ e)⟩,ab.symm⟩)
      exact fun _ h => ⟨⟨⟨(room _ h.1).1,h.2⟩,fun e => (room _ h.1).2 (e.symm ▸ ha)⟩,
        fun e => (room _ h.1).2 (e.symm ▸ hb)⟩
    obtain ⟨w,h,ne⟩ := has_extra (Eight.red_overlap (m:=2) size (cap _ hx) small (by decide))
      (one_cover u) (by decide)
    exact splice body inside room hx hy hz xy xz yz xa by' (u:=w) h r ne
  · exact splice body inside room hx hy hz xy xz yz xa by' (u:=v) ⟨hv,q⟩ r vu
  exact splice body inside room hx hy hz xy xz yz xa by' l (v:=v) ⟨hv,s.2,s.1⟩ vu.symm

theorem close_three (sz : n=m+3) (len : 10≤m) (H : PairedRing (G:=G) c)
    (top : ∀u,c.Out u → Covered 3 (Mask G c u))
    (hx : c.Out x) (hy : c.Out y) (xy : x≠y)
    (path : Arc G (InTour c) 4 a b) (xa : G.red x a) (by' : G.red b y) : Has n 9 G.red := by
  obtain ⟨z,hz,xz,yz⟩ := Eight.third (c.outsiders (k:=3) (by decide) (by omega)) (by decide) x y
  obtain ⟨len4,f,row,bound,start,last,link⟩ := path
  have body : Arc G (Used f 4) 4 a b :=
    ⟨len4,f,⟨fun i hi => ⟨_,hi,rfl⟩,row.inj⟩,bound,start,last,link⟩
  have ring : Picks m (InTour c) := ⟨c.v,fun i hi => ⟨_,hi,rfl⟩,c.simple⟩
  apply six_positions body (by rintro _ ⟨i,h,rfl⟩;exact row.mem _ h)
    (fun _ h => h) (drop_set ring (used_cov f 4) (by omega)) top hx hy hz xy xz yz xa by'
  intro i j k hi hj hk ij ik jk off
  exact split_finish sz len H top hi hj hk ij ik jk row link (fun v h e => off v ⟨h,e⟩)
end WildCycles.Track
