import NextWalks
import EightCases
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace WildCycles.Split.Next
open Eight
variable {n k D m a b c d e u v w x y z : Nat} {G : Game n} {P Q X A V : Nat → Prop}
theorem shared (vv : Picks 7 V)
    (miss : ∀u,X u → Covered 4 (Missing G A V u)) (hx : X x) (hy : X y) (hz : X z) :
    ∃v,V v ∧ ((G.red v x ∧ G.red v y) ∨ (G.red v x ∧ G.red v z) ∨
      (G.red v y ∧ G.red v z)) := by
  obtain ⟨f,hf,inj⟩ := vv
  let L := Used f 7
  let N := fun t v => L v ∧ G.red v t
  have inside : ∀v,L v → V v := by rintro _ ⟨i,hi,rfl⟩;exact hf _ hi
  have stock : Picks 7 L := ⟨f,fun i hi => ⟨i,hi,rfl⟩,inj⟩
  have two : ∀u,X u → Picks 3 (N u) := by
    intro u hu
    apply picks_mono (drop_set (p:=3) stock (miss u hu) (by decide)) (Nat.le_refl _)
    rintro v ⟨h,g⟩
    exact ⟨h,G.rsymm _ _ (Classical.byContradiction (fun e => g ⟨.inr (inside _ h),e⟩))⟩
  apply Classical.byContradiction
  intro no
  have a : Sep (N x) (N y) := fun v h g => no ⟨v,inside _ h.1,.inl ⟨h.2,g.2⟩⟩
  have b : Sep (fun v => N x v ∨ N y v) (N z) := by
    rintro v (h|h) g
    · exact no ⟨v,inside _ h.1,.inr (.inl ⟨h.2,g.2⟩)⟩
    · exact no ⟨v,inside _ h.1,.inr (.inr ⟨h.2,g.2⟩)⟩
  have p := picks_join (W:=fun v => N x v ∨ N y v) (two _ hx) (two _ hy) a
    (fun _ h => .inl h) (fun _ h => .inr h)
  have excess := picks_join (W:=L) p (two _ hz) b
    (fun _ h => h.elim And.left And.left) (fun _ h => h.1)
  obtain ⟨v,h,g⟩ := has_extra excess (used_cov f 7) (by decide)
  exact g h

theorem shareNext (size : Picks 8 V) (miss : ∀j,X j → Covered 4 (Missing G A V j))
    (hx : X x) (hy : X y) (hz : X z) (u : Nat) :
    ∃v, v≠u ∧ Share G V x y z v := by
  let W := fun v => V v ∧ v≠u
  have cap : ∀j,X j → Covered 4 (Missing G A W j) := by
    intro j h
    apply restrict_cov (miss _ h)
    exact fun _ t => ⟨t.1.imp_right And.left,t.2⟩
  obtain ⟨v,⟨hv,ne⟩,s⟩ := shared (drop_set size (one_cover u) (by decide)) cap hx hy hz
  exact ⟨v,ne,hv,s⟩

variable (R : Regions G A V X D) (big : 4≤D)
    (hx : X x) (hy : X y) (hz : X z) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (rx : ∀v,A v → G.red v x)
include R big hx hy hz xy xz yz rx

theorem two_poor (ends : Anchors G A V y z) (common : Common G V 3 y z)
    (tight : D=4 → ∀b, A b → G.red b z →
      ∃u,V u ∧ G.red u x ∧ G.red u y) : Has n 9 G.red := by
  obtain ⟨a,b,u,w,i,j,ab,uw,⟨ha,yu,e⟩,⟨hb,zw,f⟩⟩ := ends
  obtain ⟨c,hc,ac,bc⟩ := third R.size (by omega) a b
  obtain ⟨v,⟨hv,yv,zv⟩,away⟩ := has_extra common ((one_cover u).add (one_cover w)) (by decide)
  have uv : u≠v := fun h => away (.inl h.symm)
  have vw : v≠w := fun h => away (.inr h)
  have uy := G.rsymm _ _ yu
  have wz := G.rsymm _ _ zw
  have vy := G.rsymm _ _ yv
  have vz := G.rsymm _ _ zv
  rcases e with ⟨_,rfl⟩|⟨_,hu,au⟩ <;> rcases f with ⟨_,rfl⟩|⟨_,hw,bw⟩
  · by_cases eq : D=4
    · obtain ⟨u,hu,ux,uy'⟩ := tight eq w hb wz
      obtain ⟨v',⟨hv',yv',zv'⟩,diff⟩ := has_extra common (one_cover u) (by decide)
      exact linkY R (by omega) ha hb hc hu hv' hx hy hz ab ac bc (Ne.symm diff) xy xz yz
        (rx _ ha) wz ux uy' (G.rsymm _ _ yv') (G.rsymm _ _ zv')
    obtain ⟨d,hd,ad,bd,cd⟩ := fourth R.size (by omega) u w c
    exact bothDirect R (by omega) ha hb hc hd hv hx hy hz ab ac ad bc bd cd xy xz yz uy (rx _ hb) wz (rx _ hc) vy vz
  · exact oneRight R (by omega) ha hb hc hv hw hx hy hz ab ac bc vw xy xz yz uy bw (rx _ hb) (rx _ hc) vy vz wz
  · exact oneLeft R (by omega) ha hb hc hu hv hx hy hz ab ac bc uv xy xz yz au (rx _ hb) wz (rx _ hc) uy vy vz
  · exact bothLong R (by omega) rx ha hb hu hv hw hx hy hz ab uv uw vw xy xz yz au (rx _ ha) bw (rx _ hb) uy vy vz wz

variable (rz : ∀v,A v → G.red v z)
include rz

theorem one_indirect (ind : Contact G A V y)
    (miss : ∀v,X v → Covered D (Missing G A V v))
    (pool : ∀a,A a → V (mate a) ∨ mate a=y)
    (small : D=4 → Picks 8 V) : Has n 9 G.red := by
  obtain ⟨a,ha,hu,uy⟩ := ind
  have au := (G.pair (R.ba _ ha) (R.bv _ hu) (has_mate _)).1
  obtain ⟨b,⟨hb,by'⟩,ba⟩ := Seven.avoid R (by omega) hy (miss _ hy) (b:=a) (fun a h _ => pool a h)
  have ab := Ne.symm ba
  obtain ⟨c,hc,ac,bc⟩ := third R.size (by omega) a b
  rcases by' with t|⟨hw,yw⟩
  · have byy := G.rsymm _ _ t
    by_cases eq : D=4
    · obtain ⟨v,vu,hv,⟨vx,vy⟩|⟨vx,vz⟩|⟨vy,vz⟩⟩ :=
        shareNext (small eq) (by rwa [eq] at miss) hx hy hz (mate a)
      · exact startXY R (by omega) ha hb hc hu hv hx hy hz ab ac bc vu.symm xy xz yz au (rx _ hb) (rz _ hb) (rz _ hc) uy vx vy
      · exact startXZ R (by omega) ha hb hc hu hv hx hy hz ab ac bc vu.symm xy xz yz au (rx _ hb) byy (rz _ hc) uy vx vz
      · exact startYZ R (by omega) ha hb hc hu hv hx hy hz ab ac bc vu.symm xy xz yz au (rx _ hb) (rz _ hb) (rx _ hc) uy vy vz
    obtain ⟨d,hd,ad,bd,cd⟩ := fourth R.size (by omega) a b c
    exact oneV R (by omega) ha hb hc hd hu hx hy hz ab ac ad bc bd cd xy xz yz au (rx _ hb) byy (rx _ hc) (rz _ hc) (rz _ hd) uy
  · have uw : mate a ≠ mate b := fun e => ab (mate_inj e)
    have bw := (G.pair (R.ba _ hb) (R.bv _ hw) (has_mate _)).1
    have wy := G.rsymm _ _ yw
    exact twoV R (by omega) rx ha hb hc hu hw hx hy hz ab ac bc uw xy xz yz au (rz _ ha) bw (rx _ hb) (rx _ hc) (rz _ hc) uy wy

theorem long_direct (big5 : 6≤D)
    (no : ¬Contact G A V y)
    (miss : ∀v,X v → Covered D (Missing G A V v))
    (pool : ∀a,A a → V (mate a) ∨ mate a=y) : Has n 9 G.red := by
  obtain ⟨a,⟨ha,ar⟩,_⟩ := Seven.avoid R (by omega) hy (miss _ hy) (b:=n) (fun a h _ => pool a h)
  obtain ⟨b,⟨hb,br⟩,ba⟩ := Seven.avoid R (by omega) hy (miss _ hy) (b:=a) (fun a h _ => pool a h)
  have ay := G.rsymm _ _ (ar.resolve_right (fun h => no ⟨a,ha,h.1,G.rsymm _ _ h.2⟩))
  have byy := G.rsymm _ _ (br.resolve_right (fun h => no ⟨b,hb,h.1,G.rsymm _ _ h.2⟩))
  have ab := Ne.symm ba
  obtain ⟨c,hc,ac,bc⟩ := third R.size (by omega) a b
  obtain ⟨d,hd,ad,bd,cd⟩ := fourth R.size (by omega) a b c
  obtain ⟨e,he,h⟩ := has_extra R.size
    ((((one_cover a).add (one_cover b)).add (one_cover c)).add (one_cover d)) (by omega)
  have ae : a≠e := fun f => h (.inl (.inl (.inl f.symm)))
  have be : b≠e := fun f => h (.inl (.inl (.inr f.symm)))
  have ce : c≠e := fun f => h (.inl (.inr f.symm))
  have de : d≠e := fun f => h (.inr f.symm)
  exact wide R (by omega) ha hb hc hd he hx hy hz ab ac ad ae bc bd be cd ce de xy xz yz ay (rx _ hb) byy (rx _ hc) (rz _ hc) (rz _ hd)
end WildCycles.Split.Next
