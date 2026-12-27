import Assembly
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace WildCycles.Split.Seven
variable {n k D m a b c d u v w x y z : Nat} {G : Game n} {P Q X A V : Nat → Prop}

theorem walk7 (a b c d e f g : Nat)
    (bounds : a<n ∧ b<n ∧ c<n ∧ d<n ∧ e<n ∧ f<n ∧ g<n)
    (simple : a≠b ∧ a≠c ∧ a≠d ∧ a≠e ∧ a≠f ∧ a≠g ∧ b≠c ∧ b≠d ∧ b≠e ∧ b≠f ∧ b≠g ∧ c≠d ∧ c≠e ∧ c≠f ∧ c≠g ∧ d≠e ∧ d≠f ∧ d≠g ∧ e≠f ∧ e≠g ∧ f≠g)
    (edges : G.red a b ∧ G.red b c ∧ G.red c d ∧ G.red d e ∧ G.red e f ∧ G.red f g ∧ G.red g a) : Has n 7 G.red := by
  obtain ⟨e0,e1,e2,e3,e4,e5,e6⟩ := edges
  refine cyc7 a b c d e f g ?_ e0 e1 e2 e3 e4 e5 e6
  simp only [legal,List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
  intro i hi
  have lab : ∀j,j<7 → j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by intro j h;omega
  obtain ⟨ba,bb,bc,bd,be,bf,bg⟩ := bounds
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20⟩ := simple
  constructor
  · rcases lab _ hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [v7] <;> first | assumption | exact Ne.symm (by assumption)
  · intro j hj
    rcases lab _ hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases lab _ hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [v7] <;> first | assumption | exact Ne.symm (by assumption)

theorem doubleDirect (R : Regions G A V X D)
    (ha : A a) (hb : A b) (hc : A c) (hv : V v) (hx : X x) (hy : X y) (hz : X z)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (eay : G.red a y) (ebx : G.red b x) (ebz : G.red b z) (ecx : G.red c x) (evy : G.red v y) (evz : G.red v z) :
    Has n 7 G.red := by
  exact walk7 a y v z b x c
    ⟨R.ba _ ha,R.bx _ hy,R.bv _ hv,R.bx _ hz,R.ba _ hb,R.bx _ hx,R.ba _ hc⟩
    ⟨(R.ax.ne ha hy),(R.av.ne ha hv),(R.ax.ne ha hz),ab,(R.ax.ne ha hx),ac,(Ne.symm (R.vx.ne hv hy)),yz,(Ne.symm (R.ax.ne hb hy)),(Ne.symm xy),(Ne.symm (R.ax.ne hc hy)),(R.vx.ne hv hz),(Ne.symm (R.av.ne hb hv)),(R.vx.ne hv hx),(Ne.symm (R.av.ne hc hv)),(Ne.symm (R.ax.ne hb hz)),(Ne.symm xz),(Ne.symm (R.ax.ne hc hz)),(R.ax.ne hb hx),bc,(Ne.symm (R.ax.ne hc hx))⟩
    ⟨eay,(G.rsymm _ _ evy),evz,(G.rsymm _ _ ebz),ebx,(G.rsymm _ _ ecx),(G.rsymm _ _ (R.red _ _ ha hc ac))⟩

theorem rightLong (R : Regions G A V X D)
    (ha : A a) (hb : A b) (hv : V v) (hw : V w) (hx : X x) (hy : X y) (hz : X z)
    (ab : a≠b) (vw : v≠w) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (eax : G.red a x) (eay : G.red a y) (ebw : G.red b w) (ebx : G.red b x) (evy : G.red v y) (evz : G.red v z) (ewz : G.red w z) :
    Has n 7 G.red := by
  exact walk7 a y v z w b x
    ⟨R.ba _ ha,R.bx _ hy,R.bv _ hv,R.bx _ hz,R.bv _ hw,R.ba _ hb,R.bx _ hx⟩
    ⟨(R.ax.ne ha hy),(R.av.ne ha hv),(R.ax.ne ha hz),(R.av.ne ha hw),ab,(R.ax.ne ha hx),(Ne.symm (R.vx.ne hv hy)),yz,(Ne.symm (R.vx.ne hw hy)),(Ne.symm (R.ax.ne hb hy)),(Ne.symm xy),(R.vx.ne hv hz),vw,(Ne.symm (R.av.ne hb hv)),(R.vx.ne hv hx),(Ne.symm (R.vx.ne hw hz)),(Ne.symm (R.ax.ne hb hz)),(Ne.symm xz),(Ne.symm (R.av.ne hb hw)),(R.vx.ne hw hx),(R.ax.ne hb hx)⟩
    ⟨eay,(G.rsymm _ _ evy),evz,(G.rsymm _ _ ewz),(G.rsymm _ _ ebw),ebx,(G.rsymm _ _ eax)⟩

theorem leftLong (R : Regions G A V X D)
    (ha : A a) (hb : A b) (hu : V u) (hv : V v) (hx : X x) (hy : X y) (hz : X z)
    (ab : a≠b) (uv : u≠v) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (eau : G.red a u) (eax : G.red a x) (ebx : G.red b x) (ebz : G.red b z) (euy : G.red u y) (evy : G.red v y) (evz : G.red v z) :
    Has n 7 G.red := by
  exact walk7 a u y v z b x
    ⟨R.ba _ ha,R.bv _ hu,R.bx _ hy,R.bv _ hv,R.bx _ hz,R.ba _ hb,R.bx _ hx⟩
    ⟨(R.av.ne ha hu),(R.ax.ne ha hy),(R.av.ne ha hv),(R.ax.ne ha hz),ab,(R.ax.ne ha hx),(R.vx.ne hu hy),uv,(R.vx.ne hu hz),(Ne.symm (R.av.ne hb hu)),(R.vx.ne hu hx),(Ne.symm (R.vx.ne hv hy)),yz,(Ne.symm (R.ax.ne hb hy)),(Ne.symm xy),(R.vx.ne hv hz),(Ne.symm (R.av.ne hb hv)),(R.vx.ne hv hx),(Ne.symm (R.ax.ne hb hz)),(Ne.symm xz),(R.ax.ne hb hx)⟩
    ⟨eau,euy,(G.rsymm _ _ evy),evz,(G.rsymm _ _ ebz),ebx,(G.rsymm _ _ eax)⟩

theorem twoLong (R : Regions G A V X D)
    (ha : A a) (hb : A b) (hu : V u) (hv : V v) (hw : V w) (hy : X y) (hz : X z)
    (ab : a≠b) (uv : u≠v) (uw : u≠w) (vw : v≠w) (yz : y≠z)
    (eau : G.red a u) (ebw : G.red b w) (euy : G.red u y) (evy : G.red v y) (evz : G.red v z) (ewz : G.red w z) :
    Has n 7 G.red := by
  exact walk7 a u y v z w b
    ⟨R.ba _ ha,R.bv _ hu,R.bx _ hy,R.bv _ hv,R.bx _ hz,R.bv _ hw,R.ba _ hb⟩
    ⟨(R.av.ne ha hu),(R.ax.ne ha hy),(R.av.ne ha hv),(R.ax.ne ha hz),(R.av.ne ha hw),ab,(R.vx.ne hu hy),uv,(R.vx.ne hu hz),uw,(Ne.symm (R.av.ne hb hu)),(Ne.symm (R.vx.ne hv hy)),yz,(Ne.symm (R.vx.ne hw hy)),(Ne.symm (R.ax.ne hb hy)),(R.vx.ne hv hz),vw,(Ne.symm (R.av.ne hb hv)),(Ne.symm (R.vx.ne hw hz)),(Ne.symm (R.ax.ne hb hz)),(Ne.symm (R.av.ne hb hw))⟩
    ⟨eau,euy,(G.rsymm _ _ evy),evz,(G.rsymm _ _ ewz),(G.rsymm _ _ ebw),(G.rsymm _ _ (R.red _ _ ha hb ab))⟩

theorem wide (R : Regions G A V X D)
    (ha : A a) (hb : A b) (hc : A c) (hd : A d) (hx : X x) (hy : X y) (hz : X z)
    (ab : a≠b) (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d) (cd : c≠d) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (eay : G.red a y) (ebx : G.red b x) (eby : G.red b y) (ecx : G.red c x) (ecz : G.red c z) (edz : G.red d z) :
    Has n 7 G.red := by
  exact walk7 a y b x c z d
    ⟨R.ba _ ha,R.bx _ hy,R.ba _ hb,R.bx _ hx,R.ba _ hc,R.bx _ hz,R.ba _ hd⟩
    ⟨(R.ax.ne ha hy),ab,(R.ax.ne ha hx),ac,(R.ax.ne ha hz),ad,(Ne.symm (R.ax.ne hb hy)),(Ne.symm xy),(Ne.symm (R.ax.ne hc hy)),yz,(Ne.symm (R.ax.ne hd hy)),(R.ax.ne hb hx),bc,(R.ax.ne hb hz),bd,(Ne.symm (R.ax.ne hc hx)),xz,(Ne.symm (R.ax.ne hd hx)),(R.ax.ne hc hz),cd,(Ne.symm (R.ax.ne hd hz))⟩
    ⟨eay,(G.rsymm _ _ eby),ebx,(G.rsymm _ _ ecx),ecz,(G.rsymm _ _ edz),(G.rsymm _ _ (R.red _ _ ha hd ad))⟩

theorem oneRight (R : Regions G A V X D)
    (ha : A a) (hb : A b) (hc : A c) (hw : V w) (hx : X x) (hy : X y) (hz : X z)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (eay : G.red a y) (eaz : G.red a z) (ebw : G.red b w) (ebx : G.red b x) (ecx : G.red c x) (ecz : G.red c z) (ewy : G.red w y) :
    Has n 7 G.red := by
  exact walk7 a y w b x c z
    ⟨R.ba _ ha,R.bx _ hy,R.bv _ hw,R.ba _ hb,R.bx _ hx,R.ba _ hc,R.bx _ hz⟩
    ⟨(R.ax.ne ha hy),(R.av.ne ha hw),ab,(R.ax.ne ha hx),ac,(R.ax.ne ha hz),(Ne.symm (R.vx.ne hw hy)),(Ne.symm (R.ax.ne hb hy)),(Ne.symm xy),(Ne.symm (R.ax.ne hc hy)),yz,(Ne.symm (R.av.ne hb hw)),(R.vx.ne hw hx),(Ne.symm (R.av.ne hc hw)),(R.vx.ne hw hz),(R.ax.ne hb hx),bc,(R.ax.ne hb hz),(Ne.symm (R.ax.ne hc hx)),xz,(R.ax.ne hc hz)⟩
    ⟨eay,(G.rsymm _ _ ewy),(G.rsymm _ _ ebw),ebx,(G.rsymm _ _ ecx),ecz,(G.rsymm _ _ eaz)⟩

theorem oneLeft (R : Regions G A V X D)
    (ha : A a) (hb : A b) (hc : A c) (hu : V u) (hx : X x) (hy : X y) (hz : X z)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (eau : G.red a u) (eaz : G.red a z) (ebx : G.red b x) (eby : G.red b y) (ecx : G.red c x) (ecz : G.red c z) (euy : G.red u y) :
    Has n 7 G.red := by
  exact walk7 a u y b x c z
    ⟨R.ba _ ha,R.bv _ hu,R.bx _ hy,R.ba _ hb,R.bx _ hx,R.ba _ hc,R.bx _ hz⟩
    ⟨(R.av.ne ha hu),(R.ax.ne ha hy),ab,(R.ax.ne ha hx),ac,(R.ax.ne ha hz),(R.vx.ne hu hy),(Ne.symm (R.av.ne hb hu)),(R.vx.ne hu hx),(Ne.symm (R.av.ne hc hu)),(R.vx.ne hu hz),(Ne.symm (R.ax.ne hb hy)),(Ne.symm xy),(Ne.symm (R.ax.ne hc hy)),yz,(R.ax.ne hb hx),bc,(R.ax.ne hb hz),(Ne.symm (R.ax.ne hc hx)),xz,(R.ax.ne hc hz)⟩
    ⟨eau,euy,(G.rsymm _ _ eby),ebx,(G.rsymm _ _ ecx),ecz,(G.rsymm _ _ eaz)⟩

theorem oneBoth (R : Regions G A V X D)
    (ha : A a) (hb : A b) (hc : A c) (hu : V u) (hw : V w) (hx : X x) (hy : X y)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) (uw : u≠w) (xy : x≠y)
    (eau : G.red a u) (ebw : G.red b w) (ebx : G.red b x) (ecx : G.red c x) (euy : G.red u y) (ewy : G.red w y) :
    Has n 7 G.red := by
  exact walk7 a u y w b x c
    ⟨R.ba _ ha,R.bv _ hu,R.bx _ hy,R.bv _ hw,R.ba _ hb,R.bx _ hx,R.ba _ hc⟩
    ⟨(R.av.ne ha hu),(R.ax.ne ha hy),(R.av.ne ha hw),ab,(R.ax.ne ha hx),ac,(R.vx.ne hu hy),uw,(Ne.symm (R.av.ne hb hu)),(R.vx.ne hu hx),(Ne.symm (R.av.ne hc hu)),(Ne.symm (R.vx.ne hw hy)),(Ne.symm (R.ax.ne hb hy)),(Ne.symm xy),(Ne.symm (R.ax.ne hc hy)),(Ne.symm (R.av.ne hb hw)),(R.vx.ne hw hx),(Ne.symm (R.av.ne hc hw)),(R.ax.ne hb hx),bc,(Ne.symm (R.ax.ne hc hx))⟩
    ⟨eau,euy,(G.rsymm _ _ ewy),(G.rsymm _ _ ebw),ebx,(G.rsymm _ _ ecx),(G.rsymm _ _ (R.red _ _ ha hc ac))⟩

theorem sharedXZ (R : Regions G A V X D)
    (ha : A a) (hb : A b) (hc : A c) (hv : V v) (hx : X x) (hy : X y) (hz : X z)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (eay : G.red a y) (ebx : G.red b x) (eby : G.red b y) (ecz : G.red c z) (evx : G.red v x) (evz : G.red v z) :
    Has n 7 G.red := by
  exact walk7 a y b x v z c
    ⟨R.ba _ ha,R.bx _ hy,R.ba _ hb,R.bx _ hx,R.bv _ hv,R.bx _ hz,R.ba _ hc⟩
    ⟨(R.ax.ne ha hy),ab,(R.ax.ne ha hx),(R.av.ne ha hv),(R.ax.ne ha hz),ac,(Ne.symm (R.ax.ne hb hy)),(Ne.symm xy),(Ne.symm (R.vx.ne hv hy)),yz,(Ne.symm (R.ax.ne hc hy)),(R.ax.ne hb hx),(R.av.ne hb hv),(R.ax.ne hb hz),bc,(Ne.symm (R.vx.ne hv hx)),xz,(Ne.symm (R.ax.ne hc hx)),(R.vx.ne hv hz),(Ne.symm (R.av.ne hc hv)),(Ne.symm (R.ax.ne hc hz))⟩
    ⟨eay,(G.rsymm _ _ eby),ebx,(G.rsymm _ _ evx),evz,(G.rsymm _ _ ecz),(G.rsymm _ _ (R.red _ _ ha hc ac))⟩

theorem sharedXY (R : Regions G A V X D)
    (ha : A a) (hb : A b) (hc : A c) (hv : V v) (hx : X x) (hy : X y) (hz : X z)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (eay : G.red a y) (eaz : G.red a z) (ebz : G.red b z) (ecx : G.red c x) (evx : G.red v x) (evy : G.red v y) :
    Has n 7 G.red := by
  exact walk7 v y a z b c x
    ⟨R.bv _ hv,R.bx _ hy,R.ba _ ha,R.bx _ hz,R.ba _ hb,R.ba _ hc,R.bx _ hx⟩
    ⟨(R.vx.ne hv hy),(Ne.symm (R.av.ne ha hv)),(R.vx.ne hv hz),(Ne.symm (R.av.ne hb hv)),(Ne.symm (R.av.ne hc hv)),(R.vx.ne hv hx),(Ne.symm (R.ax.ne ha hy)),yz,(Ne.symm (R.ax.ne hb hy)),(Ne.symm (R.ax.ne hc hy)),(Ne.symm xy),(R.ax.ne ha hz),ab,ac,(R.ax.ne ha hx),(Ne.symm (R.ax.ne hb hz)),(Ne.symm (R.ax.ne hc hz)),(Ne.symm xz),bc,(R.ax.ne hb hx),(R.ax.ne hc hx)⟩
    ⟨evy,(G.rsymm _ _ eay),eaz,(G.rsymm _ _ ebz),(R.red _ _ hb hc bc),ecx,(G.rsymm _ _ evx)⟩

theorem sharedYZ (R : Regions G A V X D)
    (ha : A a) (hb : A b) (hc : A c) (hv : V v) (hx : X x) (hy : X y) (hz : X z)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (eax : G.red a x) (eay : G.red a y) (ebx : G.red b x) (ecz : G.red c z) (evy : G.red v y) (evz : G.red v z) :
    Has n 7 G.red := by
  exact walk7 v y a x b c z
    ⟨R.bv _ hv,R.bx _ hy,R.ba _ ha,R.bx _ hx,R.ba _ hb,R.ba _ hc,R.bx _ hz⟩
    ⟨(R.vx.ne hv hy),(Ne.symm (R.av.ne ha hv)),(R.vx.ne hv hx),(Ne.symm (R.av.ne hb hv)),(Ne.symm (R.av.ne hc hv)),(R.vx.ne hv hz),(Ne.symm (R.ax.ne ha hy)),(Ne.symm xy),(Ne.symm (R.ax.ne hb hy)),(Ne.symm (R.ax.ne hc hy)),yz,(R.ax.ne ha hx),ab,ac,(R.ax.ne ha hz),(Ne.symm (R.ax.ne hb hx)),(Ne.symm (R.ax.ne hc hx)),xz,bc,(R.ax.ne hb hz),(R.ax.ne hc hz)⟩
    ⟨evy,(G.rsymm _ _ eay),eax,(G.rsymm _ _ ebx),(R.red _ _ hb hc bc),ecz,(G.rsymm _ _ evz)⟩

end WildCycles.Split.Seven
