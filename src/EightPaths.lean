import EightWalks
import SevenAccess
import SevenCases
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace WildCycles.Split.Eight
variable {n k D m a b c d e u v w x y z : Nat} {G : Game n} {P Q X A V : Nat → Prop}

theorem third (size : Picks D A) (big : 3≤D) (a b : Nat) :
    ∃ c,A c ∧ a≠c ∧ b≠c := by
  obtain ⟨c,hc,g⟩ := has_extra size ((one_cover a).add (one_cover b)) (by omega)
  exact ⟨c,hc,fun l => g (.inl l.symm),fun l => g (.inr l.symm)⟩

theorem fourth (size : Picks D A) (big : 4≤D) (a b c : Nat) :
    ∃ d,A d ∧ a≠d ∧ b≠d ∧ c≠d := by
  obtain ⟨d,hd,g⟩ := has_extra size (((one_cover a).add (one_cover b)).add (one_cover c)) (by omega)
  exact ⟨d,hd,fun l => g (.inl (.inl l.symm)),fun l => g (.inl (.inr l.symm)),
    fun l => g (.inr l.symm)⟩

def Contact (G : Game n) (A V : Nat → Prop) (y : Nat) :=
  ∃a,A a ∧ V (mate a) ∧ G.red (mate a) y

def Share (G : Game n) (V : Nat → Prop) (x y z v : Nat) :=
  V v ∧ ((G.red v x ∧ G.red v y) ∨ (G.red v x ∧ G.red v z) ∨ (G.red v y ∧ G.red v z))

theorem shared3 (size : Picks 6 V) (miss : ∀j,X j → Covered 3 (Missing G A V j))
    (hx : X x) (hy : X y) (hz : X z) (u : Nat) :
    ∃v, v≠u ∧ Share G V x y z v := by
  let W := fun v => V v ∧ v≠u
  have cap : ∀j,X j → Covered 3 (Missing G A W j) := by
    intro j h
    apply restrict_cov (miss _ h)
    exact fun _ t => ⟨t.1.imp_right And.left,t.2⟩
  obtain ⟨v,⟨hv,ne⟩,s⟩ := Seven.shared (drop_set size (one_cover u) (by decide)) cap hx hy hz
  exact ⟨v,ne,hv,s⟩

theorem red_overlap (size : Picks k V)
    (cx : Covered a (fun u => V u ∧ ¬G.red x u)) (cy : Covered b (fun u => V u ∧ ¬G.red y u))
    (le : a+b+m≤k) : Picks m (fun u => V u ∧ G.red u x ∧ G.red u y) := by
  apply picks_mono (drop_set (p:=m) size (cx.add cy) le) (Nat.le_refl _)
  rintro v ⟨hv,h⟩
  exact ⟨hv,G.rsymm _ _ (Classical.byContradiction (fun g => h (.inl ⟨hv,g⟩))),
    G.rsymm _ _ (Classical.byContradiction (fun g => h (.inr ⟨hv,g⟩)))⟩

theorem cost (cm : Covered D (Missing G A V x)) :
    Covered D (fun u => V u ∧ ¬G.red x u) :=
  restrict_cov cm (fun _ t => ⟨.inr t.1,t.2⟩)

theorem clean (cx : Covered D (Missing G A V x))
    (J : Nat → Prop) (inside : ∀u,J u → V u) (lost : Picks k J)
    (bad : ∀u,J u → ¬G.red u x) :
    Covered (D-k) (fun u => (V u ∧ ¬J u) ∧ ¬G.red x u) := by
  have p : Picks k (fun u => J u ∧ Missing G A V x u) :=
    picks_mono lost (Nat.le_refl _) (fun u t => ⟨t,.inr (inside _ t),fun h => bad u t (G.rsymm _ _ h)⟩)
  have lim := budget (V:=fun u => V u ∧ ¬J u) cx p (fun _ j q => q.2 j)
  exact restrict_cov lim (fun _ h => ⟨h.1,.inr h.1.1,h.2⟩)

variable (R : Regions G A V X D) (big : 3≤D)
    (hx : X x) (hy : X y) (hz : X z) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (rx : ∀v,A v → G.red v x)
include R big hx hy hz xy xz yz rx

theorem two_poor (ends : Anchors G A V y z) (common : Common G V 3 y z)
    (tight : D=3 → ∀b, A b → G.red b z →
      ∃u,V u ∧ G.red u x ∧ G.red u y) : Has n 8 G.red := by
  obtain ⟨a,b,u,w,i,j,ab,uw,⟨ha,yu,e⟩,⟨hb,zw,f⟩⟩ := ends
  obtain ⟨c,hc,ac,bc⟩ := third R.size big a b
  obtain ⟨v,⟨hv,yv,zv⟩,away⟩ := has_extra common ((one_cover u).add (one_cover w)) (by decide)
  have uv : u≠v := fun h => away (.inl h.symm)
  have vw : v≠w := fun h => away (.inr h)
  have uy := G.rsymm _ _ yu
  have wz := G.rsymm _ _ zw
  have vy := G.rsymm _ _ yv
  have vz := G.rsymm _ _ zv
  rcases e with ⟨_,rfl⟩|⟨_,hu,au⟩ <;> rcases f with ⟨_,rfl⟩|⟨_,hw,bw⟩
  · by_cases eq : D=3
    · obtain ⟨u,hu,ux,uy'⟩ := tight eq w hb wz
      obtain ⟨v',⟨hv',yv',zv'⟩,diff⟩ := has_extra common (one_cover u) (by decide)
      exact linkY R ha hb hc hu hv' hx hy hz ab ac bc (Ne.symm diff) xy xz yz
        (rx _ ha) wz ux uy' (G.rsymm _ _ yv') (G.rsymm _ _ zv')
    obtain ⟨d,hd,ad,bd,cd⟩ := fourth R.size (by omega) u w c
    exact bothDirect R ha hb hc hd hv hx hy hz ab ac ad bc bd cd xy xz yz uy (rx _ hb) wz (rx _ hc) vy vz
  · exact oneRight R ha hb hc hv hw hx hy hz ab ac bc vw xy xz yz uy bw (rx _ hb) (rx _ hc) vy vz wz
  · exact oneLeft R ha hb hc hu hv hx hy hz ab ac bc uv xy xz yz au (rx _ hb) wz (rx _ hc) uy vy vz
  · exact bothLong R ha hb hu hv hw hx hy hz ab uv uw vw xy xz yz au (rx _ ha) bw (rx _ hb) uy vy vz wz

variable (rz : ∀v,A v → G.red v z)
include rz

theorem one_indirect (ind : Contact G A V y)
    (miss : ∀v,X v → Covered D (Missing G A V v))
    (pool : ∀a,A a → V (mate a) ∨ mate a=y)
    (small : D=3 → Picks 6 V) : Has n 8 G.red := by
  obtain ⟨a,ha,hu,uy⟩ := ind
  have au := (G.pair (R.ba _ ha) (R.bv _ hu) (has_mate _)).1
  obtain ⟨b,⟨hb,by'⟩,ba⟩ := Seven.avoid R big hy (miss _ hy) (b:=a) (fun a h _ => pool a h)
  have ab := Ne.symm ba
  obtain ⟨c,hc,ac,bc⟩ := third R.size big a b
  rcases by' with t|⟨hw,yw⟩
  · have byy := G.rsymm _ _ t
    by_cases eq : D=3
    · obtain ⟨v,vu,hv,⟨vx,vy⟩|⟨vx,vz⟩|⟨vy,vz⟩⟩ :=
        shared3 (small eq) (by rwa [eq] at miss) hx hy hz (mate a)
      · exact startXY R ha hb hc hu hv hx hy hz ab ac bc vu.symm xy xz yz au (rx _ hb) (rz _ hb) (rz _ hc) uy vx vy
      · exact startXZ R ha hb hc hu hv hx hy hz ab ac bc vu.symm xy xz yz au (rx _ hb) byy (rz _ hc) uy vx vz
      · exact startYZ R ha hb hc hu hv hx hy hz ab ac bc vu.symm xy xz yz au (rx _ hb) (rz _ hb) (rx _ hc) uy vy vz
    obtain ⟨d,hd,ad,bd,cd⟩ := fourth R.size (by omega) a b c
    exact oneV R ha hb hc hd hu hx hy hz ab ac ad bc bd cd xy xz yz au (rx _ hb) byy (rx _ hc) (rz _ hc) (rz _ hd) uy
  · have uw : mate a ≠ mate b := fun e => ab (mate_inj e)
    have bw := (G.pair (R.ba _ hb) (R.bv _ hw) (has_mate _)).1
    have wy := G.rsymm _ _ yw
    exact twoV R ha hb hc hu hw hx hy hz ab ac bc uw xy xz yz au (rz _ ha) bw (rx _ hb) (rx _ hc) (rz _ hc) uy wy

theorem long_direct (big5 : 5≤D)
    (no : ¬Contact G A V y)
    (miss : ∀v,X v → Covered D (Missing G A V v))
    (pool : ∀a,A a → V (mate a) ∨ mate a=y) : Has n 8 G.red := by
  obtain ⟨a,⟨ha,ar⟩,_⟩ := Seven.avoid R big hy (miss _ hy) (b:=n) (fun a h _ => pool a h)
  obtain ⟨b,⟨hb,br⟩,ba⟩ := Seven.avoid R big hy (miss _ hy) (b:=a) (fun a h _ => pool a h)
  have ay := G.rsymm _ _ (ar.resolve_right (fun h => no ⟨a,ha,h.1,G.rsymm _ _ h.2⟩))
  have byy := G.rsymm _ _ (br.resolve_right (fun h => no ⟨b,hb,h.1,G.rsymm _ _ h.2⟩))
  have ab := Ne.symm ba
  obtain ⟨c,hc,ac,bc⟩ := third R.size big a b
  obtain ⟨d,hd,ad,bd,cd⟩ := fourth R.size (by omega) a b c
  obtain ⟨e,he,h⟩ := has_extra R.size
    ((((one_cover a).add (one_cover b)).add (one_cover c)).add (one_cover d)) (by omega)
  have ae : a≠e := fun f => h (.inl (.inl (.inl f.symm)))
  have be : b≠e := fun f => h (.inl (.inl (.inr f.symm)))
  have ce : c≠e := fun f => h (.inl (.inr f.symm))
  have de : d≠e := fun f => h (.inr f.symm)
  exact wide R ha hb hc hd he hx hy hz ab ac ad ae bc bd be cd ce de xy xz yz ay (rx _ hb) byy (rx _ hc) (rz _ hc) (rz _ hd)
end WildCycles.Split.Eight
