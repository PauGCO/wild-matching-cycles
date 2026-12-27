import NextPaths
import EightCases
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace WildCycles.Split.Next
open Eight
variable {n k D m a b c d e u v w x y z : Nat} {G : Game n} {P Q X A V : Nat → Prop}
variable (R : Regions G A V X D) (hx : X x) (hy : X y) (hz : X z)
    (xy : x≠y) (xz : x≠z) (yz : y≠z) (rx : ∀v,A v → G.red v x)
    (rz : ∀v,A v → G.red v z)
include R hx hy hz xy xz yz rx rz

theorem bridge3 (eq : D=4) (hu : V u) (hv : V v) (uv : u≠v)
    (ux : G.red u x) (uy : G.red u y) (vy : G.red v y) (vz : G.red v z) :
    Has n 9 G.red := by
  obtain ⟨a,b,ha,hb,ab⟩ := two_points R.size (by omega)
  obtain ⟨c,hc,ac,bc⟩ := third R.size (by omega) a b
  exact linkY R (by omega) ha hb hc hu hv hx hy hz ab ac bc uv xy xz yz (rx _ ha) (rz _ hb) ux uy vy vz

theorem hit3 (eq : D=4) (size : Picks 8 V) (miss : ∀j,X j → Covered D (Missing G A V j))
    (light : Covered 3 (fun u => V u ∧ ¬G.red y u)) : Has n 9 G.red := by
  subst D
  obtain ⟨u,hu,ux,uy⟩ := first_at (red_overlap (m:=1) size (cost (miss _ hx)) light (by decide)) (by decide)
  by_cases direct : ∃a,A a ∧ G.red a y
  · obtain ⟨a,ha,ay⟩ := direct
    obtain ⟨v,hv,vy,vz⟩ := first_at (red_overlap (m:=1) size light (cost (miss _ hz)) (by decide)) (by decide)
    by_cases ne : u≠v
    · exact bridge3 R hx hy hz xy xz yz rx rz rfl hu hv ne ux uy vy vz
    have h : u=v := Classical.byContradiction ne
    subst v
    obtain ⟨v,vu,hv,⟨vx,vy'⟩|⟨vx,vz'⟩|⟨vy',vz'⟩⟩ := shareNext size miss hx hy hz u
    · exact bridge3 R hx hy hz xy xz yz rx rz rfl hv hu vu vx vy' vy vz
    · obtain ⟨b,hb,ba⟩ := has_extra R.size (one_cover a) (by decide)
      obtain ⟨c,hc,ac,bc⟩ := third R.size (by decide) a b
      exact linkX R (by omega) ha hb hc hu hv hx hy hz (Ne.symm ba) ac bc vu.symm xy xz yz ay (rz _ hb) ux uy vx vz'
    exact bridge3 R hx hy hz xy xz yz rx rz rfl hu hv vu.symm ux uy vy' vz'
  have all : Covered 0 (fun u => V u ∧ ¬G.red y u) := by
    have p : Picks 4 (fun a => A a ∧ Missing G A V y a) :=
      picks_mono R.size (Nat.le_refl _) (fun a t => ⟨t,.inl t,fun h => direct ⟨a,t,G.rsymm _ _ h⟩⟩)
    exact restrict_cov (budget (miss _ hy) p R.av) (fun _ h => ⟨h.1,.inr h.1,h.2⟩)
  obtain ⟨v,⟨hv,vy,vz⟩,vu⟩ :=
    has_extra (red_overlap (m:=2) size all (cost (miss _ hz)) (by decide)) (one_cover u) (by decide)
  exact bridge3 R hx hy hz xy xz yz rx rz rfl hu hv (Ne.symm vu) ux uy vy vz

theorem full3 (eq : D=4) (size : Picks 8 V) (miss : ∀j,X j → Covered D (Missing G A V j))
    (pool : ∀a,A a → V (mate a)) (ry : ∀v,A v → G.red v y) : Has n 9 G.red := by
  subst D
  by_cases iy : Contact G A V y
  · exact one_indirect R (by decide) hx hy hz xy xz yz rx rz iy miss
      (fun a h => .inl (pool _ h)) (fun _ => size)
  by_cases ix : Contact G A V x
  · exact one_indirect R (by decide) hy hx hz xy.symm yz xz ry rz ix miss
      (fun a h => .inl (pool _ h)) (fun _ => size)
  by_cases iz : Contact G A V z
  · exact one_indirect R (by decide) hx hz hy xz xy yz.symm rx ry iz miss
      (fun a h => .inl (pool _ h)) (fun _ => size)
  obtain ⟨J,many,few,inside,lab⟩ := mates (V:=V) (A:=A) (k:=4)
    (picks_mono R.size (Nat.le_refl _) (fun a h => ⟨h,pool _ h⟩))
  have vv := drop_set (p:=3) size few (by decide)
  have mx := no_touch (miss _ hx) ix J inside many lab
  have my := no_touch (miss _ hy) iy J inside many lab
  have mz := no_touch (miss _ hz) iz J inside many lab
  obtain ⟨u,hu,ux,uy⟩ := first_at (red_overlap (m:=1) vv mx my (by decide)) (by decide)
  obtain ⟨v,⟨hv,vy,vz⟩,vu⟩ :=
    has_extra (red_overlap (m:=2) vv my mz (by decide)) (one_cover u) (by decide)
  exact bridge3 R hx hy hz xy xz yz rx rz rfl hu.1 hv.1 (Ne.symm vu) ux uy vy vz

theorem extra4 (eq : D=5) (good : Picks 3 (fun a => A a ∧ G.red a y))
    (ind : Contact G A V x) : Has n 9 G.red := by
  obtain ⟨a,ha,hu,ux⟩ := ind
  obtain ⟨b,c,⟨⟨hb,byy⟩,ba⟩,⟨⟨hc,cy⟩,ca⟩,bc⟩ :=
    two_points (drop_set (p:=2) good (one_cover a) (by decide)) (by decide)
  obtain ⟨d,hd,ad,bd,cd⟩ := fourth R.size (by omega) a b c
  have au := (G.pair (R.ba _ ha) (R.bv _ hu) (has_mate _)).1
  exact otherV R (by omega) ha hb hc hd hu hx hy hz (Ne.symm ba) (Ne.symm ca) ad bc bd cd xy xz yz au (rx _ hb) byy cy (rz _ hc) (rz _ hd) ux

theorem case4 (eq : D=5) (size : Picks 6 V) (miss : ∀j,X j → Covered D (Missing G A V j))
    (pool : ∀a,A a → V (mate a) ∨ mate a=y) (iy : ¬Contact G A V y) : Has n 9 G.red := by
  subst D
  have stock : Picks 4 (fun a => A a ∧ V (mate a)) := by
    apply picks_mono (drop_set (p:=4) R.size (one_cover (mate y)) (by decide)) (Nat.le_refl _)
    rintro a ⟨h,q⟩
    exact ⟨h,(pool _ h).resolve_right (fun e => q (mate_inj (e.trans (mate_back _).symm)))⟩
  obtain ⟨J,many,few,inside,lab⟩ := mates stock
  have bad : ∀u,J u → Missing G A V y u := by
    intro u h;obtain ⟨a,ha,e⟩ := lab _ h;subst u
    exact ⟨.inr (inside _ h),fun t => iy ⟨a,ha,inside _ h,G.rsymm _ _ t⟩⟩
  have cm := budget (V:=A) (miss _ hy)
    (picks_mono (Q:=fun u => J u ∧ Missing G A V y u) many (Nat.le_refl _)
      (fun u t => ⟨t,bad _ t⟩)) (fun u j h => R.av _ h (inside _ j))
  have good : Picks 3 (fun a => A a ∧ G.red a y) := by
    apply picks_mono (drop_set (p:=3) R.size cm (by decide)) (Nat.le_refl _)
    rintro a ⟨h,t⟩
    exact ⟨h,G.rsymm _ _ (Classical.byContradiction (fun g => t ⟨h,.inl h,g⟩))⟩
  by_cases ix : Contact G A V x
  · exact extra4 R hx hy hz xy xz yz rx rz rfl good ix
  by_cases iz : Contact G A V z
  · exact extra4 R hz hy hx yz.symm xz.symm xy.symm rz rx rfl good iz
  have small := drop_set (p:=2) size few (by decide)
  let W := fun j => j=x ∨ j=y ∨ j=z
  have cap : ∀j,W j → Covered 1 (fun u => (V u ∧ ¬J u) ∧ ¬G.red j u) := by
    rintro _ (rfl|rfl|rfl)
    · exact no_touch (miss _ hx) ix J inside many lab
    · exact no_touch (miss _ hy) iy J inside many lab
    · exact no_touch (miss _ hz) iz J inside many lab
  obtain ⟨a,b,⟨ha,ay⟩,⟨hb,byy⟩,ab⟩ := two_points good (by decide)
  obtain ⟨c,hc,ac,bc⟩ := third R.size (by decide) a b
  obtain ⟨d,hd,ad,bd,cd⟩ := fourth R.size (by decide) a b c
  obtain ⟨v,⟨hv,_⟩,⟨vx,vy⟩|⟨vx,vz⟩|⟨vy,vz⟩⟩ :=
    common2 small cap (x:=x) (y:=y) (z:=z) (.inl rfl) (.inr (.inl rfl)) (.inr (.inr rfl))
  · exact directXY R (by omega) ha hb hc hd hv hx hy hz ab ac ad bc bd cd xy xz yz ay (rx _ hb) (rz _ hb) (rz _ hc) vx vy
  · exact useXZ R (by omega) ha hb hc hd hv hx hy hz ab ac ad bc bd cd xy xz yz ay (rx _ hb) byy (rz _ hc) vx vz
  · exact directYZ R (by omega) ha hb hc hd hv hx hy hz ab ac ad bc bd cd xy xz yz ay (rx _ hb) (rz _ hb) (rx _ hc) vy vz

end WildCycles.Split.Next
