import Overlap
import NextWalks
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace WildCycles.Split.Next
open Eight
variable {n k D m a b c d e u v w x y z : Nat} {G : Game n} {P Q X A V : Nat → Prop}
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
    (small : D=4 → Spare G V x y z) : Has n 9 G.red := by
  obtain ⟨a,ha,hu,uy⟩ := ind
  have au := (G.pair (R.ba _ ha) (R.bv _ hu) (has_mate _)).1
  obtain ⟨b,⟨hb,by'⟩,ba⟩ := Seven.avoid R (by omega) hy (miss _ hy) (b:=a) (fun a h _ => pool a h)
  have ab := Ne.symm ba
  obtain ⟨c,hc,ac,bc⟩ := third R.size (by omega) a b
  rcases by' with t|⟨hw,yw⟩
  · have byy := G.rsymm _ _ t
    by_cases eq : D=4
    · obtain ⟨v,vu,hv,⟨vx,vy⟩|⟨vx,vz⟩|⟨vy,vz⟩⟩ :=
        small eq (mate a)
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
