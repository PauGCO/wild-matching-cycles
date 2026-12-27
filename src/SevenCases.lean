import SevenWalks
import Turn
import SevenAccess
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace WildCycles.Split.Seven
variable {n k D m a b c d u v w x y z : Nat} {G : Game n} {P Q X A V : Nat → Prop}

theorem shared (vv : Picks 5 V)
    (miss : ∀u,X u → Covered 3 (Missing G A V u)) (hx : X x) (hy : X y) (hz : X z) :
    ∃v,V v ∧ ((G.red v x ∧ G.red v y) ∨ (G.red v x ∧ G.red v z) ∨
      (G.red v y ∧ G.red v z)) := by
  obtain ⟨f,hf,inj⟩ := vv
  let L := Used f 5
  let N := fun t v => L v ∧ G.red v t
  have inside : ∀v,L v → V v := by rintro _ ⟨i,hi,rfl⟩;exact hf _ hi
  have stock : Picks 5 L := ⟨f,fun i hi => ⟨i,hi,rfl⟩,inj⟩
  have two : ∀u,X u → Picks 2 (N u) := by
    intro u hu
    apply picks_mono (drop_set (p:=2) stock (miss u hu) (by decide)) (Nat.le_refl _)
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
  obtain ⟨v,h,g⟩ := has_extra excess (used_cov f 5) (by decide)
  exact g h

variable (R : Regions G A V X D) (big : 3≤D)
    (hx : X x) (hy : X y) (hz : X z) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (rx : ∀v,A v → G.red v x)
include R big hx hy hz xy xz yz rx

theorem two_poor (ends : Anchors G A V y z) (common : Common G V 3 y z) : Has n 7 G.red := by
  obtain ⟨a,b,u,w,i,j,ab,uw,⟨ha,yu,e⟩,⟨hb,zw,f⟩⟩ := ends
  obtain ⟨c,hc,miss⟩ := has_extra R.size ((one_cover a).add (one_cover b)) (by omega)
  have ac : a≠c := fun g => miss (.inl g.symm)
  have bc : b≠c := fun g => miss (.inr g.symm)
  obtain ⟨v,⟨hv,yv,zv⟩,away⟩ := has_extra common ((one_cover u).add (one_cover w)) (by decide)
  have uv : u≠v := fun h => away (.inl h.symm)
  have vw : v≠w := fun h => away (.inr h)
  have uy := G.rsymm _ _ yu
  have wz := G.rsymm _ _ zw
  have vy := G.rsymm _ _ yv
  have vz := G.rsymm _ _ zv
  rcases e with ⟨_,rfl⟩|⟨_,hu,au⟩ <;> rcases f with ⟨_,rfl⟩|⟨_,hw,bw⟩
  · exact doubleDirect R ha hb hc hv hx hy hz ab ac bc xy xz yz uy (rx _ hb) wz (rx _ hc) vy vz
  · exact rightLong R ha hb hv hw hx hy hz ab vw xy xz yz (rx _ ha) uy bw (rx _ hb) vy vz wz
  · exact leftLong R ha hb hu hv hx hy hz ab uv xy xz yz au (rx _ ha) (rx _ hb) wz uy vy vz
  · exact twoLong R ha hb hu hv hw hy hz ab uv uw vw yz au bw uy vy vz wz

theorem two_rich (rz : ∀v,A v → G.red v z) (ends : Anchors G A V y y)
    (small : D=3 → ∃v,V v ∧ ((G.red v x ∧ G.red v y) ∨
      (G.red v x ∧ G.red v z) ∨ (G.red v y ∧ G.red v z))) : Has n 7 G.red := by
  obtain ⟨a,b,u,w,i,j,ab,uw,⟨ha,yu,e⟩,⟨hb,yw,f⟩⟩ := ends
  obtain ⟨c,hc,miss⟩ := has_extra R.size ((one_cover a).add (one_cover b)) (by omega)
  have ac : a≠c := fun g => miss (.inl g.symm)
  have bc : b≠c := fun g => miss (.inr g.symm)
  have uy := G.rsymm _ _ yu
  have wy := G.rsymm _ _ yw
  rcases e with ⟨_,rfl⟩|⟨_,hu,au⟩ <;> rcases f with ⟨_,rfl⟩|⟨_,hw,bw⟩
  · by_cases eq : D=3
    · obtain ⟨v,hv,⟨vx,vy⟩|⟨vx,vz⟩|⟨vy,vz⟩⟩ := small eq
      · exact sharedXY R ha hb hc hv hx hy hz ab ac bc xy xz yz uy (rz _ ha) (rz _ hb) (rx _ hc) vx vy
      · exact sharedXZ R ha hb hc hv hx hy hz ab ac bc xy xz yz uy (rx _ hb) wy (rz _ hc) vx vz
      · exact sharedYZ R ha hb hc hv hx hy hz ab ac bc xy xz yz (rx _ ha) uy (rx _ hb) (rz _ hc) vy vz
    obtain ⟨d,hd,g⟩ := has_extra R.size (((one_cover u).add (one_cover w)).add (one_cover c)) (by omega)
    exact wide R ha hb hc hd hx hy hz ab ac (fun e => g (.inl (.inl e.symm))) bc
      (fun e => g (.inl (.inr e.symm))) (fun e => g (.inr e.symm)) xy xz yz
      uy (rx _ hb) wy (rx _ hc) (rz _ hc) (rz _ hd)
  · exact oneRight R ha hb hc hw hx hy hz ab ac bc xy xz yz uy (rz _ ha) bw (rx _ hb)
      (rx _ hc) (rz _ hc) wy
  · exact oneLeft R ha hb hc hu hx hy hz ab ac bc xy xz yz au (rz _ ha) (rx _ hb) wy
      (rx _ hc) (rz _ hc) uy
  · exact oneBoth R ha hb hc hu hw hx hy ab ac bc uw xy au bw (rx _ hb) (rx _ hc) uy wy
end WildCycles.Split.Seven
