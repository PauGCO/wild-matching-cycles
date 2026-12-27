import High
import WMSmall
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace WildCycles.Split.Next
variable {n k D m a b c d e u v w x y z : Nat} {G : Game n} {P Q X A V : Nat → Prop}

theorem walk9 (a b c d e f g h i : Nat)
    (bounds : a<n ∧ b<n ∧ c<n ∧ d<n ∧ e<n ∧ f<n ∧ g<n ∧ h<n ∧ i<n)
    (simple : a≠b ∧ a≠c ∧ a≠d ∧ a≠e ∧ a≠f ∧ a≠g ∧ a≠h ∧ a≠i ∧ b≠c ∧ b≠d ∧ b≠e ∧ b≠f ∧ b≠g ∧ b≠h ∧ b≠i ∧ c≠d ∧ c≠e ∧ c≠f ∧ c≠g ∧ c≠h ∧ c≠i ∧ d≠e ∧ d≠f ∧ d≠g ∧ d≠h ∧ d≠i ∧ e≠f ∧ e≠g ∧ e≠h ∧ e≠i ∧ f≠g ∧ f≠h ∧ f≠i ∧ g≠h ∧ g≠i ∧ h≠i)
    (edges : G.red a b ∧ G.red b c ∧ G.red c d ∧ G.red d e ∧ G.red e f ∧ G.red f g ∧ G.red g h ∧ G.red h i ∧ G.red i a) : Has n 9 G.red := by
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8⟩ := edges
  refine cyc9 a b c d e f g h i ?_ e0 e1 e2 e3 e4 e5 e6 e7 e8
  simp only [legal,List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
  intro j hj
  have lab : ∀j,j<9 → j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by intro j h;omega
  obtain ⟨ba,bb,bc,bd,be,bf,bg,bh,bi⟩ := bounds
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35⟩ := simple
  constructor
  · rcases lab _ hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [v9] <;> first | assumption | exact Ne.symm (by assumption)
  · intro l hl
    rcases lab _ hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases lab _ hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [v9] <;> first | assumption | exact Ne.symm (by assumption)

theorem bothDirect (R : Regions G A V X D) (size : 5≤D)
    (ha : A a) (hb : A b) (hc : A c) (hd : A d) (hv : V v) (hx : X x) (hy : X y) (hz : X z)
    (ab : a≠b) (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d) (cd : c≠d) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (eay : G.red a y) (ebx : G.red b x) (ebz : G.red b z) (ecx : G.red c x) (evy : G.red v y) (evz : G.red v z) :
    Has n 9 G.red := by
  obtain ⟨f,hf,miss⟩ := has_extra R.size ((((one_cover a).add (one_cover b)).add (one_cover c)).add (one_cover d)) (by omega)
  have af : a≠f := fun e => miss (.inl (.inl (.inl e.symm)))
  have bf : b≠f := fun e => miss (.inl (.inl (.inr e.symm)))
  have cf : c≠f := fun e => miss (.inl (.inr e.symm))
  have df : d≠f := fun e => miss (.inr e.symm)
  exact walk9 a y v z b x c f d
    ⟨R.ba _ ha,R.bx _ hy,R.bv _ hv,R.bx _ hz,R.ba _ hb,R.bx _ hx,R.ba _ hc,R.ba _ hf,R.ba _ hd⟩
    ⟨(R.ax.ne ha hy),(R.av.ne ha hv),(R.ax.ne ha hz),ab,(R.ax.ne ha hx),ac,af,ad,(Ne.symm (R.vx.ne hv hy)),yz,(Ne.symm (R.ax.ne hb hy)),(Ne.symm xy),(Ne.symm (R.ax.ne hc hy)),(Ne.symm (R.ax.ne hf hy)),(Ne.symm (R.ax.ne hd hy)),(R.vx.ne hv hz),(Ne.symm (R.av.ne hb hv)),(R.vx.ne hv hx),(Ne.symm (R.av.ne hc hv)),(Ne.symm (R.av.ne hf hv)),(Ne.symm (R.av.ne hd hv)),(Ne.symm (R.ax.ne hb hz)),(Ne.symm xz),(Ne.symm (R.ax.ne hc hz)),(Ne.symm (R.ax.ne hf hz)),(Ne.symm (R.ax.ne hd hz)),(R.ax.ne hb hx),bc,bf,bd,(Ne.symm (R.ax.ne hc hx)),(Ne.symm (R.ax.ne hf hx)),(Ne.symm (R.ax.ne hd hx)),cf,cd,(Ne.symm df)⟩
    ⟨eay,(G.rsymm _ _ evy),evz,(G.rsymm _ _ ebz),ebx,(G.rsymm _ _ ecx),(R.red _ _ hc hf cf),(G.rsymm _ _ (R.red _ _ hd hf df)),(G.rsymm _ _ (R.red _ _ ha hd ad))⟩

theorem oneRight (R : Regions G A V X D) (size : 4≤D)
    (ha : A a) (hb : A b) (hc : A c) (hv : V v) (hw : V w) (hx : X x) (hy : X y) (hz : X z)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) (vw : v≠w) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (eay : G.red a y) (ebw : G.red b w) (ebx : G.red b x) (ecx : G.red c x) (evy : G.red v y) (evz : G.red v z) (ewz : G.red w z) :
    Has n 9 G.red := by
  obtain ⟨f,hf,miss⟩ := has_extra R.size (((one_cover a).add (one_cover b)).add (one_cover c)) (by omega)
  have af : a≠f := fun e => miss (.inl (.inl e.symm))
  have bf : b≠f := fun e => miss (.inl (.inr e.symm))
  have cf : c≠f := fun e => miss (.inr e.symm)
  exact walk9 a y v z w b x c f
    ⟨R.ba _ ha,R.bx _ hy,R.bv _ hv,R.bx _ hz,R.bv _ hw,R.ba _ hb,R.bx _ hx,R.ba _ hc,R.ba _ hf⟩
    ⟨(R.ax.ne ha hy),(R.av.ne ha hv),(R.ax.ne ha hz),(R.av.ne ha hw),ab,(R.ax.ne ha hx),ac,af,(Ne.symm (R.vx.ne hv hy)),yz,(Ne.symm (R.vx.ne hw hy)),(Ne.symm (R.ax.ne hb hy)),(Ne.symm xy),(Ne.symm (R.ax.ne hc hy)),(Ne.symm (R.ax.ne hf hy)),(R.vx.ne hv hz),vw,(Ne.symm (R.av.ne hb hv)),(R.vx.ne hv hx),(Ne.symm (R.av.ne hc hv)),(Ne.symm (R.av.ne hf hv)),(Ne.symm (R.vx.ne hw hz)),(Ne.symm (R.ax.ne hb hz)),(Ne.symm xz),(Ne.symm (R.ax.ne hc hz)),(Ne.symm (R.ax.ne hf hz)),(Ne.symm (R.av.ne hb hw)),(R.vx.ne hw hx),(Ne.symm (R.av.ne hc hw)),(Ne.symm (R.av.ne hf hw)),(R.ax.ne hb hx),bc,bf,(Ne.symm (R.ax.ne hc hx)),(Ne.symm (R.ax.ne hf hx)),cf⟩
    ⟨eay,(G.rsymm _ _ evy),evz,(G.rsymm _ _ ewz),(G.rsymm _ _ ebw),ebx,(G.rsymm _ _ ecx),(R.red _ _ hc hf cf),(G.rsymm _ _ (R.red _ _ ha hf af))⟩

theorem oneLeft (R : Regions G A V X D) (size : 4≤D)
    (ha : A a) (hb : A b) (hc : A c) (hu : V u) (hv : V v) (hx : X x) (hy : X y) (hz : X z)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) (uv : u≠v) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (eau : G.red a u) (ebx : G.red b x) (ebz : G.red b z) (ecx : G.red c x) (euy : G.red u y) (evy : G.red v y) (evz : G.red v z) :
    Has n 9 G.red := by
  obtain ⟨f,hf,miss⟩ := has_extra R.size (((one_cover a).add (one_cover b)).add (one_cover c)) (by omega)
  have af : a≠f := fun e => miss (.inl (.inl e.symm))
  have bf : b≠f := fun e => miss (.inl (.inr e.symm))
  have cf : c≠f := fun e => miss (.inr e.symm)
  exact walk9 a u y v z b x c f
    ⟨R.ba _ ha,R.bv _ hu,R.bx _ hy,R.bv _ hv,R.bx _ hz,R.ba _ hb,R.bx _ hx,R.ba _ hc,R.ba _ hf⟩
    ⟨(R.av.ne ha hu),(R.ax.ne ha hy),(R.av.ne ha hv),(R.ax.ne ha hz),ab,(R.ax.ne ha hx),ac,af,(R.vx.ne hu hy),uv,(R.vx.ne hu hz),(Ne.symm (R.av.ne hb hu)),(R.vx.ne hu hx),(Ne.symm (R.av.ne hc hu)),(Ne.symm (R.av.ne hf hu)),(Ne.symm (R.vx.ne hv hy)),yz,(Ne.symm (R.ax.ne hb hy)),(Ne.symm xy),(Ne.symm (R.ax.ne hc hy)),(Ne.symm (R.ax.ne hf hy)),(R.vx.ne hv hz),(Ne.symm (R.av.ne hb hv)),(R.vx.ne hv hx),(Ne.symm (R.av.ne hc hv)),(Ne.symm (R.av.ne hf hv)),(Ne.symm (R.ax.ne hb hz)),(Ne.symm xz),(Ne.symm (R.ax.ne hc hz)),(Ne.symm (R.ax.ne hf hz)),(R.ax.ne hb hx),bc,bf,(Ne.symm (R.ax.ne hc hx)),(Ne.symm (R.ax.ne hf hx)),cf⟩
    ⟨eau,euy,(G.rsymm _ _ evy),evz,(G.rsymm _ _ ebz),ebx,(G.rsymm _ _ ecx),(R.red _ _ hc hf cf),(G.rsymm _ _ (R.red _ _ ha hf af))⟩

theorem bothLong (R : Regions G A V X D) (size : 3≤D) (rx : ∀v,A v → G.red v x)
    (ha : A a) (hb : A b) (hu : V u) (hv : V v) (hw : V w) (hx : X x) (hy : X y) (hz : X z)
    (ab : a≠b) (uv : u≠v) (uw : u≠w) (vw : v≠w) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (eau : G.red a u) (eax : G.red a x) (ebw : G.red b w) (_ebx : G.red b x) (euy : G.red u y) (evy : G.red v y) (evz : G.red v z) (ewz : G.red w z) :
    Has n 9 G.red := by
  obtain ⟨f,hf,miss⟩ := has_extra R.size ((one_cover a).add (one_cover b)) (by omega)
  have af : a≠f := fun e => miss (.inl e.symm)
  have bf : b≠f := fun e => miss (.inr e.symm)
  exact walk9 a u y v z w b f x
    ⟨R.ba _ ha,R.bv _ hu,R.bx _ hy,R.bv _ hv,R.bx _ hz,R.bv _ hw,R.ba _ hb,R.ba _ hf,R.bx _ hx⟩
    ⟨(R.av.ne ha hu),(R.ax.ne ha hy),(R.av.ne ha hv),(R.ax.ne ha hz),(R.av.ne ha hw),ab,af,(R.ax.ne ha hx),(R.vx.ne hu hy),uv,(R.vx.ne hu hz),uw,(Ne.symm (R.av.ne hb hu)),(Ne.symm (R.av.ne hf hu)),(R.vx.ne hu hx),(Ne.symm (R.vx.ne hv hy)),yz,(Ne.symm (R.vx.ne hw hy)),(Ne.symm (R.ax.ne hb hy)),(Ne.symm (R.ax.ne hf hy)),(Ne.symm xy),(R.vx.ne hv hz),vw,(Ne.symm (R.av.ne hb hv)),(Ne.symm (R.av.ne hf hv)),(R.vx.ne hv hx),(Ne.symm (R.vx.ne hw hz)),(Ne.symm (R.ax.ne hb hz)),(Ne.symm (R.ax.ne hf hz)),(Ne.symm xz),(Ne.symm (R.av.ne hb hw)),(Ne.symm (R.av.ne hf hw)),(R.vx.ne hw hx),bf,(R.ax.ne hb hx),(R.ax.ne hf hx)⟩
    ⟨eau,euy,(G.rsymm _ _ evy),evz,(G.rsymm _ _ ewz),(G.rsymm _ _ ebw),(R.red _ _ hb hf bf),(rx _ hf),(G.rsymm _ _ eax)⟩

theorem wide (R : Regions G A V X D) (size : 6≤D)
    (ha : A a) (hb : A b) (hc : A c) (hd : A d) (he : A e) (hx : X x) (hy : X y) (hz : X z)
    (ab : a≠b) (ac : a≠c) (ad : a≠d) (ae : a≠e) (bc : b≠c) (bd : b≠d) (be : b≠e) (cd : c≠d) (ce : c≠e) (de : d≠e) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (eay : G.red a y) (ebx : G.red b x) (eby : G.red b y) (ecx : G.red c x) (ecz : G.red c z) (edz : G.red d z) :
    Has n 9 G.red := by
  obtain ⟨f,hf,miss⟩ := has_extra R.size (((((one_cover a).add (one_cover b)).add (one_cover c)).add (one_cover d)).add (one_cover e)) (by omega)
  have af : a≠f := fun e => miss (.inl (.inl (.inl (.inl e.symm))))
  have bf : b≠f := fun e => miss (.inl (.inl (.inl (.inr e.symm))))
  have cf : c≠f := fun e => miss (.inl (.inl (.inr e.symm)))
  have df : d≠f := fun e => miss (.inl (.inr e.symm))
  have ef : e≠f := fun e => miss (.inr e.symm)
  exact walk9 a y b x c z d f e
    ⟨R.ba _ ha,R.bx _ hy,R.ba _ hb,R.bx _ hx,R.ba _ hc,R.bx _ hz,R.ba _ hd,R.ba _ hf,R.ba _ he⟩
    ⟨(R.ax.ne ha hy),ab,(R.ax.ne ha hx),ac,(R.ax.ne ha hz),ad,af,ae,(Ne.symm (R.ax.ne hb hy)),(Ne.symm xy),(Ne.symm (R.ax.ne hc hy)),yz,(Ne.symm (R.ax.ne hd hy)),(Ne.symm (R.ax.ne hf hy)),(Ne.symm (R.ax.ne he hy)),(R.ax.ne hb hx),bc,(R.ax.ne hb hz),bd,bf,be,(Ne.symm (R.ax.ne hc hx)),xz,(Ne.symm (R.ax.ne hd hx)),(Ne.symm (R.ax.ne hf hx)),(Ne.symm (R.ax.ne he hx)),(R.ax.ne hc hz),cd,cf,ce,(Ne.symm (R.ax.ne hd hz)),(Ne.symm (R.ax.ne hf hz)),(Ne.symm (R.ax.ne he hz)),df,de,(Ne.symm ef)⟩
    ⟨eay,(G.rsymm _ _ eby),ebx,(G.rsymm _ _ ecx),ecz,(G.rsymm _ _ edz),(R.red _ _ hd hf df),(G.rsymm _ _ (R.red _ _ he hf ef)),(G.rsymm _ _ (R.red _ _ ha he ae))⟩

theorem oneV (R : Regions G A V X D) (size : 5≤D)
    (ha : A a) (hb : A b) (hc : A c) (hd : A d) (hu : V u) (hx : X x) (hy : X y) (hz : X z)
    (ab : a≠b) (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d) (cd : c≠d) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (eau : G.red a u) (ebx : G.red b x) (eby : G.red b y) (ecx : G.red c x) (ecz : G.red c z) (edz : G.red d z) (euy : G.red u y) :
    Has n 9 G.red := by
  obtain ⟨f,hf,miss⟩ := has_extra R.size ((((one_cover a).add (one_cover b)).add (one_cover c)).add (one_cover d)) (by omega)
  have af : a≠f := fun e => miss (.inl (.inl (.inl e.symm)))
  have bf : b≠f := fun e => miss (.inl (.inl (.inr e.symm)))
  have cf : c≠f := fun e => miss (.inl (.inr e.symm))
  have df : d≠f := fun e => miss (.inr e.symm)
  exact walk9 a u y b x c z d f
    ⟨R.ba _ ha,R.bv _ hu,R.bx _ hy,R.ba _ hb,R.bx _ hx,R.ba _ hc,R.bx _ hz,R.ba _ hd,R.ba _ hf⟩
    ⟨(R.av.ne ha hu),(R.ax.ne ha hy),ab,(R.ax.ne ha hx),ac,(R.ax.ne ha hz),ad,af,(R.vx.ne hu hy),(Ne.symm (R.av.ne hb hu)),(R.vx.ne hu hx),(Ne.symm (R.av.ne hc hu)),(R.vx.ne hu hz),(Ne.symm (R.av.ne hd hu)),(Ne.symm (R.av.ne hf hu)),(Ne.symm (R.ax.ne hb hy)),(Ne.symm xy),(Ne.symm (R.ax.ne hc hy)),yz,(Ne.symm (R.ax.ne hd hy)),(Ne.symm (R.ax.ne hf hy)),(R.ax.ne hb hx),bc,(R.ax.ne hb hz),bd,bf,(Ne.symm (R.ax.ne hc hx)),xz,(Ne.symm (R.ax.ne hd hx)),(Ne.symm (R.ax.ne hf hx)),(R.ax.ne hc hz),cd,cf,(Ne.symm (R.ax.ne hd hz)),(Ne.symm (R.ax.ne hf hz)),df⟩
    ⟨eau,euy,(G.rsymm _ _ eby),ebx,(G.rsymm _ _ ecx),ecz,(G.rsymm _ _ edz),(R.red _ _ hd hf df),(G.rsymm _ _ (R.red _ _ ha hf af))⟩

theorem twoV (R : Regions G A V X D) (size : 4≤D) (rx : ∀v,A v → G.red v x)
    (ha : A a) (hb : A b) (hc : A c) (hu : V u) (hw : V w) (hx : X x) (hy : X y) (hz : X z)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) (uw : u≠w) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (eau : G.red a u) (eaz : G.red a z) (ebw : G.red b w) (_ebx : G.red b x) (ecx : G.red c x) (ecz : G.red c z) (euy : G.red u y) (ewy : G.red w y) :
    Has n 9 G.red := by
  obtain ⟨f,hf,miss⟩ := has_extra R.size (((one_cover a).add (one_cover b)).add (one_cover c)) (by omega)
  have af : a≠f := fun e => miss (.inl (.inl e.symm))
  have bf : b≠f := fun e => miss (.inl (.inr e.symm))
  have cf : c≠f := fun e => miss (.inr e.symm)
  exact walk9 a u y w b f x c z
    ⟨R.ba _ ha,R.bv _ hu,R.bx _ hy,R.bv _ hw,R.ba _ hb,R.ba _ hf,R.bx _ hx,R.ba _ hc,R.bx _ hz⟩
    ⟨(R.av.ne ha hu),(R.ax.ne ha hy),(R.av.ne ha hw),ab,af,(R.ax.ne ha hx),ac,(R.ax.ne ha hz),(R.vx.ne hu hy),uw,(Ne.symm (R.av.ne hb hu)),(Ne.symm (R.av.ne hf hu)),(R.vx.ne hu hx),(Ne.symm (R.av.ne hc hu)),(R.vx.ne hu hz),(Ne.symm (R.vx.ne hw hy)),(Ne.symm (R.ax.ne hb hy)),(Ne.symm (R.ax.ne hf hy)),(Ne.symm xy),(Ne.symm (R.ax.ne hc hy)),yz,(Ne.symm (R.av.ne hb hw)),(Ne.symm (R.av.ne hf hw)),(R.vx.ne hw hx),(Ne.symm (R.av.ne hc hw)),(R.vx.ne hw hz),bf,(R.ax.ne hb hx),bc,(R.ax.ne hb hz),(R.ax.ne hf hx),(Ne.symm cf),(R.ax.ne hf hz),(Ne.symm (R.ax.ne hc hx)),xz,(R.ax.ne hc hz)⟩
    ⟨eau,euy,(G.rsymm _ _ ewy),(G.rsymm _ _ ebw),(R.red _ _ hb hf bf),(rx _ hf),(G.rsymm _ _ ecx),ecz,(G.rsymm _ _ eaz)⟩

theorem otherV (R : Regions G A V X D) (size : 5≤D)
    (ha : A a) (hb : A b) (hc : A c) (hd : A d) (hu : V u) (hx : X x) (hy : X y) (hz : X z)
    (ab : a≠b) (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d) (cd : c≠d) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (eau : G.red a u) (ebx : G.red b x) (eby : G.red b y) (ecy : G.red c y) (ecz : G.red c z) (edz : G.red d z) (eux : G.red u x) :
    Has n 9 G.red := by
  obtain ⟨f,hf,miss⟩ := has_extra R.size ((((one_cover a).add (one_cover b)).add (one_cover c)).add (one_cover d)) (by omega)
  have af : a≠f := fun e => miss (.inl (.inl (.inl e.symm)))
  have bf : b≠f := fun e => miss (.inl (.inl (.inr e.symm)))
  have cf : c≠f := fun e => miss (.inl (.inr e.symm))
  have df : d≠f := fun e => miss (.inr e.symm)
  exact walk9 a u x b y c z d f
    ⟨R.ba _ ha,R.bv _ hu,R.bx _ hx,R.ba _ hb,R.bx _ hy,R.ba _ hc,R.bx _ hz,R.ba _ hd,R.ba _ hf⟩
    ⟨(R.av.ne ha hu),(R.ax.ne ha hx),ab,(R.ax.ne ha hy),ac,(R.ax.ne ha hz),ad,af,(R.vx.ne hu hx),(Ne.symm (R.av.ne hb hu)),(R.vx.ne hu hy),(Ne.symm (R.av.ne hc hu)),(R.vx.ne hu hz),(Ne.symm (R.av.ne hd hu)),(Ne.symm (R.av.ne hf hu)),(Ne.symm (R.ax.ne hb hx)),xy,(Ne.symm (R.ax.ne hc hx)),xz,(Ne.symm (R.ax.ne hd hx)),(Ne.symm (R.ax.ne hf hx)),(R.ax.ne hb hy),bc,(R.ax.ne hb hz),bd,bf,(Ne.symm (R.ax.ne hc hy)),yz,(Ne.symm (R.ax.ne hd hy)),(Ne.symm (R.ax.ne hf hy)),(R.ax.ne hc hz),cd,cf,(Ne.symm (R.ax.ne hd hz)),(Ne.symm (R.ax.ne hf hz)),df⟩
    ⟨eau,eux,(G.rsymm _ _ ebx),eby,(G.rsymm _ _ ecy),ecz,(G.rsymm _ _ edz),(R.red _ _ hd hf df),(G.rsymm _ _ (R.red _ _ ha hf af))⟩

theorem useXZ (R : Regions G A V X D) (size : 5≤D)
    (ha : A a) (hb : A b) (hc : A c) (hd : A d) (hv : V v) (hx : X x) (hy : X y) (hz : X z)
    (ab : a≠b) (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d) (cd : c≠d) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (eay : G.red a y) (ebx : G.red b x) (eby : G.red b y) (ecz : G.red c z) (evx : G.red v x) (evz : G.red v z) :
    Has n 9 G.red := by
  obtain ⟨f,hf,miss⟩ := has_extra R.size ((((one_cover a).add (one_cover b)).add (one_cover c)).add (one_cover d)) (by omega)
  have af : a≠f := fun e => miss (.inl (.inl (.inl e.symm)))
  have bf : b≠f := fun e => miss (.inl (.inl (.inr e.symm)))
  have cf : c≠f := fun e => miss (.inl (.inr e.symm))
  have df : d≠f := fun e => miss (.inr e.symm)
  exact walk9 a y b x v z c f d
    ⟨R.ba _ ha,R.bx _ hy,R.ba _ hb,R.bx _ hx,R.bv _ hv,R.bx _ hz,R.ba _ hc,R.ba _ hf,R.ba _ hd⟩
    ⟨(R.ax.ne ha hy),ab,(R.ax.ne ha hx),(R.av.ne ha hv),(R.ax.ne ha hz),ac,af,ad,(Ne.symm (R.ax.ne hb hy)),(Ne.symm xy),(Ne.symm (R.vx.ne hv hy)),yz,(Ne.symm (R.ax.ne hc hy)),(Ne.symm (R.ax.ne hf hy)),(Ne.symm (R.ax.ne hd hy)),(R.ax.ne hb hx),(R.av.ne hb hv),(R.ax.ne hb hz),bc,bf,bd,(Ne.symm (R.vx.ne hv hx)),xz,(Ne.symm (R.ax.ne hc hx)),(Ne.symm (R.ax.ne hf hx)),(Ne.symm (R.ax.ne hd hx)),(R.vx.ne hv hz),(Ne.symm (R.av.ne hc hv)),(Ne.symm (R.av.ne hf hv)),(Ne.symm (R.av.ne hd hv)),(Ne.symm (R.ax.ne hc hz)),(Ne.symm (R.ax.ne hf hz)),(Ne.symm (R.ax.ne hd hz)),cf,cd,(Ne.symm df)⟩
    ⟨eay,(G.rsymm _ _ eby),ebx,(G.rsymm _ _ evx),evz,(G.rsymm _ _ ecz),(R.red _ _ hc hf cf),(G.rsymm _ _ (R.red _ _ hd hf df)),(G.rsymm _ _ (R.red _ _ ha hd ad))⟩

theorem startXY (R : Regions G A V X D) (size : 4≤D)
    (ha : A a) (hb : A b) (hc : A c) (hu : V u) (hv : V v) (hx : X x) (hy : X y) (hz : X z)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) (uv : u≠v) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (eau : G.red a u) (ebx : G.red b x) (ebz : G.red b z) (ecz : G.red c z) (euy : G.red u y) (evx : G.red v x) (evy : G.red v y) :
    Has n 9 G.red := by
  obtain ⟨f,hf,miss⟩ := has_extra R.size (((one_cover a).add (one_cover b)).add (one_cover c)) (by omega)
  have af : a≠f := fun e => miss (.inl (.inl e.symm))
  have bf : b≠f := fun e => miss (.inl (.inr e.symm))
  have cf : c≠f := fun e => miss (.inr e.symm)
  exact walk9 a u y v x b z c f
    ⟨R.ba _ ha,R.bv _ hu,R.bx _ hy,R.bv _ hv,R.bx _ hx,R.ba _ hb,R.bx _ hz,R.ba _ hc,R.ba _ hf⟩
    ⟨(R.av.ne ha hu),(R.ax.ne ha hy),(R.av.ne ha hv),(R.ax.ne ha hx),ab,(R.ax.ne ha hz),ac,af,(R.vx.ne hu hy),uv,(R.vx.ne hu hx),(Ne.symm (R.av.ne hb hu)),(R.vx.ne hu hz),(Ne.symm (R.av.ne hc hu)),(Ne.symm (R.av.ne hf hu)),(Ne.symm (R.vx.ne hv hy)),(Ne.symm xy),(Ne.symm (R.ax.ne hb hy)),yz,(Ne.symm (R.ax.ne hc hy)),(Ne.symm (R.ax.ne hf hy)),(R.vx.ne hv hx),(Ne.symm (R.av.ne hb hv)),(R.vx.ne hv hz),(Ne.symm (R.av.ne hc hv)),(Ne.symm (R.av.ne hf hv)),(Ne.symm (R.ax.ne hb hx)),xz,(Ne.symm (R.ax.ne hc hx)),(Ne.symm (R.ax.ne hf hx)),(R.ax.ne hb hz),bc,bf,(Ne.symm (R.ax.ne hc hz)),(Ne.symm (R.ax.ne hf hz)),cf⟩
    ⟨eau,euy,(G.rsymm _ _ evy),evx,(G.rsymm _ _ ebx),ebz,(G.rsymm _ _ ecz),(R.red _ _ hc hf cf),(G.rsymm _ _ (R.red _ _ ha hf af))⟩

theorem startYZ (R : Regions G A V X D) (size : 4≤D)
    (ha : A a) (hb : A b) (hc : A c) (hu : V u) (hv : V v) (hx : X x) (hy : X y) (hz : X z)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) (uv : u≠v) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (eau : G.red a u) (ebx : G.red b x) (ebz : G.red b z) (ecx : G.red c x) (euy : G.red u y) (evy : G.red v y) (evz : G.red v z) :
    Has n 9 G.red := by
  obtain ⟨f,hf,miss⟩ := has_extra R.size (((one_cover a).add (one_cover b)).add (one_cover c)) (by omega)
  have af : a≠f := fun e => miss (.inl (.inl e.symm))
  have bf : b≠f := fun e => miss (.inl (.inr e.symm))
  have cf : c≠f := fun e => miss (.inr e.symm)
  exact walk9 a u y v z b x c f
    ⟨R.ba _ ha,R.bv _ hu,R.bx _ hy,R.bv _ hv,R.bx _ hz,R.ba _ hb,R.bx _ hx,R.ba _ hc,R.ba _ hf⟩
    ⟨(R.av.ne ha hu),(R.ax.ne ha hy),(R.av.ne ha hv),(R.ax.ne ha hz),ab,(R.ax.ne ha hx),ac,af,(R.vx.ne hu hy),uv,(R.vx.ne hu hz),(Ne.symm (R.av.ne hb hu)),(R.vx.ne hu hx),(Ne.symm (R.av.ne hc hu)),(Ne.symm (R.av.ne hf hu)),(Ne.symm (R.vx.ne hv hy)),yz,(Ne.symm (R.ax.ne hb hy)),(Ne.symm xy),(Ne.symm (R.ax.ne hc hy)),(Ne.symm (R.ax.ne hf hy)),(R.vx.ne hv hz),(Ne.symm (R.av.ne hb hv)),(R.vx.ne hv hx),(Ne.symm (R.av.ne hc hv)),(Ne.symm (R.av.ne hf hv)),(Ne.symm (R.ax.ne hb hz)),(Ne.symm xz),(Ne.symm (R.ax.ne hc hz)),(Ne.symm (R.ax.ne hf hz)),(R.ax.ne hb hx),bc,bf,(Ne.symm (R.ax.ne hc hx)),(Ne.symm (R.ax.ne hf hx)),cf⟩
    ⟨eau,euy,(G.rsymm _ _ evy),evz,(G.rsymm _ _ ebz),ebx,(G.rsymm _ _ ecx),(R.red _ _ hc hf cf),(G.rsymm _ _ (R.red _ _ ha hf af))⟩

theorem startXZ (R : Regions G A V X D) (size : 4≤D)
    (ha : A a) (hb : A b) (hc : A c) (hu : V u) (hv : V v) (hx : X x) (hy : X y) (hz : X z)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) (uv : u≠v) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (eau : G.red a u) (ebx : G.red b x) (eby : G.red b y) (ecz : G.red c z) (euy : G.red u y) (evx : G.red v x) (evz : G.red v z) :
    Has n 9 G.red := by
  obtain ⟨f,hf,miss⟩ := has_extra R.size (((one_cover a).add (one_cover b)).add (one_cover c)) (by omega)
  have af : a≠f := fun e => miss (.inl (.inl e.symm))
  have bf : b≠f := fun e => miss (.inl (.inr e.symm))
  have cf : c≠f := fun e => miss (.inr e.symm)
  exact walk9 a u y b x v z c f
    ⟨R.ba _ ha,R.bv _ hu,R.bx _ hy,R.ba _ hb,R.bx _ hx,R.bv _ hv,R.bx _ hz,R.ba _ hc,R.ba _ hf⟩
    ⟨(R.av.ne ha hu),(R.ax.ne ha hy),ab,(R.ax.ne ha hx),(R.av.ne ha hv),(R.ax.ne ha hz),ac,af,(R.vx.ne hu hy),(Ne.symm (R.av.ne hb hu)),(R.vx.ne hu hx),uv,(R.vx.ne hu hz),(Ne.symm (R.av.ne hc hu)),(Ne.symm (R.av.ne hf hu)),(Ne.symm (R.ax.ne hb hy)),(Ne.symm xy),(Ne.symm (R.vx.ne hv hy)),yz,(Ne.symm (R.ax.ne hc hy)),(Ne.symm (R.ax.ne hf hy)),(R.ax.ne hb hx),(R.av.ne hb hv),(R.ax.ne hb hz),bc,bf,(Ne.symm (R.vx.ne hv hx)),xz,(Ne.symm (R.ax.ne hc hx)),(Ne.symm (R.ax.ne hf hx)),(R.vx.ne hv hz),(Ne.symm (R.av.ne hc hv)),(Ne.symm (R.av.ne hf hv)),(Ne.symm (R.ax.ne hc hz)),(Ne.symm (R.ax.ne hf hz)),cf⟩
    ⟨eau,euy,(G.rsymm _ _ eby),ebx,(G.rsymm _ _ evx),evz,(G.rsymm _ _ ecz),(R.red _ _ hc hf cf),(G.rsymm _ _ (R.red _ _ ha hf af))⟩

theorem linkY (R : Regions G A V X D) (size : 4≤D)
    (ha : A a) (hb : A b) (hc : A c) (hu : V u) (hv : V v) (hx : X x) (hy : X y) (hz : X z)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) (uv : u≠v) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (eax : G.red a x) (ebz : G.red b z) (eux : G.red u x) (euy : G.red u y) (evy : G.red v y) (evz : G.red v z) :
    Has n 9 G.red := by
  obtain ⟨f,hf,miss⟩ := has_extra R.size (((one_cover a).add (one_cover b)).add (one_cover c)) (by omega)
  have af : a≠f := fun e => miss (.inl (.inl e.symm))
  have bf : b≠f := fun e => miss (.inl (.inr e.symm))
  have cf : c≠f := fun e => miss (.inr e.symm)
  exact walk9 a x u y v z b f c
    ⟨R.ba _ ha,R.bx _ hx,R.bv _ hu,R.bx _ hy,R.bv _ hv,R.bx _ hz,R.ba _ hb,R.ba _ hf,R.ba _ hc⟩
    ⟨(R.ax.ne ha hx),(R.av.ne ha hu),(R.ax.ne ha hy),(R.av.ne ha hv),(R.ax.ne ha hz),ab,af,ac,(Ne.symm (R.vx.ne hu hx)),xy,(Ne.symm (R.vx.ne hv hx)),xz,(Ne.symm (R.ax.ne hb hx)),(Ne.symm (R.ax.ne hf hx)),(Ne.symm (R.ax.ne hc hx)),(R.vx.ne hu hy),uv,(R.vx.ne hu hz),(Ne.symm (R.av.ne hb hu)),(Ne.symm (R.av.ne hf hu)),(Ne.symm (R.av.ne hc hu)),(Ne.symm (R.vx.ne hv hy)),yz,(Ne.symm (R.ax.ne hb hy)),(Ne.symm (R.ax.ne hf hy)),(Ne.symm (R.ax.ne hc hy)),(R.vx.ne hv hz),(Ne.symm (R.av.ne hb hv)),(Ne.symm (R.av.ne hf hv)),(Ne.symm (R.av.ne hc hv)),(Ne.symm (R.ax.ne hb hz)),(Ne.symm (R.ax.ne hf hz)),(Ne.symm (R.ax.ne hc hz)),bf,bc,(Ne.symm cf)⟩
    ⟨eax,(G.rsymm _ _ eux),euy,(G.rsymm _ _ evy),evz,(G.rsymm _ _ ebz),(R.red _ _ hb hf bf),(G.rsymm _ _ (R.red _ _ hc hf cf)),(G.rsymm _ _ (R.red _ _ ha hc ac))⟩

theorem linkX (R : Regions G A V X D) (size : 4≤D)
    (ha : A a) (hb : A b) (hc : A c) (hu : V u) (hv : V v) (hx : X x) (hy : X y) (hz : X z)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) (uv : u≠v) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (eay : G.red a y) (ebz : G.red b z) (eux : G.red u x) (euy : G.red u y) (evx : G.red v x) (evz : G.red v z) :
    Has n 9 G.red := by
  obtain ⟨f,hf,miss⟩ := has_extra R.size (((one_cover a).add (one_cover b)).add (one_cover c)) (by omega)
  have af : a≠f := fun e => miss (.inl (.inl e.symm))
  have bf : b≠f := fun e => miss (.inl (.inr e.symm))
  have cf : c≠f := fun e => miss (.inr e.symm)
  exact walk9 a y u x v z b f c
    ⟨R.ba _ ha,R.bx _ hy,R.bv _ hu,R.bx _ hx,R.bv _ hv,R.bx _ hz,R.ba _ hb,R.ba _ hf,R.ba _ hc⟩
    ⟨(R.ax.ne ha hy),(R.av.ne ha hu),(R.ax.ne ha hx),(R.av.ne ha hv),(R.ax.ne ha hz),ab,af,ac,(Ne.symm (R.vx.ne hu hy)),(Ne.symm xy),(Ne.symm (R.vx.ne hv hy)),yz,(Ne.symm (R.ax.ne hb hy)),(Ne.symm (R.ax.ne hf hy)),(Ne.symm (R.ax.ne hc hy)),(R.vx.ne hu hx),uv,(R.vx.ne hu hz),(Ne.symm (R.av.ne hb hu)),(Ne.symm (R.av.ne hf hu)),(Ne.symm (R.av.ne hc hu)),(Ne.symm (R.vx.ne hv hx)),xz,(Ne.symm (R.ax.ne hb hx)),(Ne.symm (R.ax.ne hf hx)),(Ne.symm (R.ax.ne hc hx)),(R.vx.ne hv hz),(Ne.symm (R.av.ne hb hv)),(Ne.symm (R.av.ne hf hv)),(Ne.symm (R.av.ne hc hv)),(Ne.symm (R.ax.ne hb hz)),(Ne.symm (R.ax.ne hf hz)),(Ne.symm (R.ax.ne hc hz)),bf,bc,(Ne.symm cf)⟩
    ⟨eay,(G.rsymm _ _ euy),eux,(G.rsymm _ _ evx),evz,(G.rsymm _ _ ebz),(R.red _ _ hb hf bf),(G.rsymm _ _ (R.red _ _ hc hf cf)),(G.rsymm _ _ (R.red _ _ ha hc ac))⟩

theorem linkZ (R : Regions G A V X D) (size : 4≤D)
    (ha : A a) (hb : A b) (hc : A c) (hu : V u) (hv : V v) (hx : X x) (hy : X y) (hz : X z)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) (uv : u≠v) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (eay : G.red a y) (ebx : G.red b x) (euy : G.red u y) (euz : G.red u z) (evx : G.red v x) (evz : G.red v z) :
    Has n 9 G.red := by
  obtain ⟨f,hf,miss⟩ := has_extra R.size (((one_cover a).add (one_cover b)).add (one_cover c)) (by omega)
  have af : a≠f := fun e => miss (.inl (.inl e.symm))
  have bf : b≠f := fun e => miss (.inl (.inr e.symm))
  have cf : c≠f := fun e => miss (.inr e.symm)
  exact walk9 a y u z v x b f c
    ⟨R.ba _ ha,R.bx _ hy,R.bv _ hu,R.bx _ hz,R.bv _ hv,R.bx _ hx,R.ba _ hb,R.ba _ hf,R.ba _ hc⟩
    ⟨(R.ax.ne ha hy),(R.av.ne ha hu),(R.ax.ne ha hz),(R.av.ne ha hv),(R.ax.ne ha hx),ab,af,ac,(Ne.symm (R.vx.ne hu hy)),yz,(Ne.symm (R.vx.ne hv hy)),(Ne.symm xy),(Ne.symm (R.ax.ne hb hy)),(Ne.symm (R.ax.ne hf hy)),(Ne.symm (R.ax.ne hc hy)),(R.vx.ne hu hz),uv,(R.vx.ne hu hx),(Ne.symm (R.av.ne hb hu)),(Ne.symm (R.av.ne hf hu)),(Ne.symm (R.av.ne hc hu)),(Ne.symm (R.vx.ne hv hz)),(Ne.symm xz),(Ne.symm (R.ax.ne hb hz)),(Ne.symm (R.ax.ne hf hz)),(Ne.symm (R.ax.ne hc hz)),(R.vx.ne hv hx),(Ne.symm (R.av.ne hb hv)),(Ne.symm (R.av.ne hf hv)),(Ne.symm (R.av.ne hc hv)),(Ne.symm (R.ax.ne hb hx)),(Ne.symm (R.ax.ne hf hx)),(Ne.symm (R.ax.ne hc hx)),bf,bc,(Ne.symm cf)⟩
    ⟨eay,(G.rsymm _ _ euy),euz,(G.rsymm _ _ evz),evx,(G.rsymm _ _ ebx),(R.red _ _ hb hf bf),(G.rsymm _ _ (R.red _ _ hc hf cf)),(G.rsymm _ _ (R.red _ _ ha hc ac))⟩

theorem directXY (R : Regions G A V X D) (size : 5≤D)
    (ha : A a) (hb : A b) (hc : A c) (hd : A d) (hv : V v) (hx : X x) (hy : X y) (hz : X z)
    (ab : a≠b) (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d) (cd : c≠d) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (eay : G.red a y) (ebx : G.red b x) (ebz : G.red b z) (ecz : G.red c z) (evx : G.red v x) (evy : G.red v y) :
    Has n 9 G.red := by
  obtain ⟨f,hf,miss⟩ := has_extra R.size ((((one_cover a).add (one_cover b)).add (one_cover c)).add (one_cover d)) (by omega)
  have af : a≠f := fun e => miss (.inl (.inl (.inl e.symm)))
  have bf : b≠f := fun e => miss (.inl (.inl (.inr e.symm)))
  have cf : c≠f := fun e => miss (.inl (.inr e.symm))
  have df : d≠f := fun e => miss (.inr e.symm)
  exact walk9 a y v x b z c f d
    ⟨R.ba _ ha,R.bx _ hy,R.bv _ hv,R.bx _ hx,R.ba _ hb,R.bx _ hz,R.ba _ hc,R.ba _ hf,R.ba _ hd⟩
    ⟨(R.ax.ne ha hy),(R.av.ne ha hv),(R.ax.ne ha hx),ab,(R.ax.ne ha hz),ac,af,ad,(Ne.symm (R.vx.ne hv hy)),(Ne.symm xy),(Ne.symm (R.ax.ne hb hy)),yz,(Ne.symm (R.ax.ne hc hy)),(Ne.symm (R.ax.ne hf hy)),(Ne.symm (R.ax.ne hd hy)),(R.vx.ne hv hx),(Ne.symm (R.av.ne hb hv)),(R.vx.ne hv hz),(Ne.symm (R.av.ne hc hv)),(Ne.symm (R.av.ne hf hv)),(Ne.symm (R.av.ne hd hv)),(Ne.symm (R.ax.ne hb hx)),xz,(Ne.symm (R.ax.ne hc hx)),(Ne.symm (R.ax.ne hf hx)),(Ne.symm (R.ax.ne hd hx)),(R.ax.ne hb hz),bc,bf,bd,(Ne.symm (R.ax.ne hc hz)),(Ne.symm (R.ax.ne hf hz)),(Ne.symm (R.ax.ne hd hz)),cf,cd,(Ne.symm df)⟩
    ⟨eay,(G.rsymm _ _ evy),evx,(G.rsymm _ _ ebx),ebz,(G.rsymm _ _ ecz),(R.red _ _ hc hf cf),(G.rsymm _ _ (R.red _ _ hd hf df)),(G.rsymm _ _ (R.red _ _ ha hd ad))⟩

theorem directYZ (R : Regions G A V X D) (size : 5≤D)
    (ha : A a) (hb : A b) (hc : A c) (hd : A d) (hv : V v) (hx : X x) (hy : X y) (hz : X z)
    (ab : a≠b) (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d) (cd : c≠d) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (eay : G.red a y) (ebx : G.red b x) (ebz : G.red b z) (ecx : G.red c x) (evy : G.red v y) (evz : G.red v z) :
    Has n 9 G.red := by
  obtain ⟨f,hf,miss⟩ := has_extra R.size ((((one_cover a).add (one_cover b)).add (one_cover c)).add (one_cover d)) (by omega)
  have af : a≠f := fun e => miss (.inl (.inl (.inl e.symm)))
  have bf : b≠f := fun e => miss (.inl (.inl (.inr e.symm)))
  have cf : c≠f := fun e => miss (.inl (.inr e.symm))
  have df : d≠f := fun e => miss (.inr e.symm)
  exact walk9 a y v z b x c f d
    ⟨R.ba _ ha,R.bx _ hy,R.bv _ hv,R.bx _ hz,R.ba _ hb,R.bx _ hx,R.ba _ hc,R.ba _ hf,R.ba _ hd⟩
    ⟨(R.ax.ne ha hy),(R.av.ne ha hv),(R.ax.ne ha hz),ab,(R.ax.ne ha hx),ac,af,ad,(Ne.symm (R.vx.ne hv hy)),yz,(Ne.symm (R.ax.ne hb hy)),(Ne.symm xy),(Ne.symm (R.ax.ne hc hy)),(Ne.symm (R.ax.ne hf hy)),(Ne.symm (R.ax.ne hd hy)),(R.vx.ne hv hz),(Ne.symm (R.av.ne hb hv)),(R.vx.ne hv hx),(Ne.symm (R.av.ne hc hv)),(Ne.symm (R.av.ne hf hv)),(Ne.symm (R.av.ne hd hv)),(Ne.symm (R.ax.ne hb hz)),(Ne.symm xz),(Ne.symm (R.ax.ne hc hz)),(Ne.symm (R.ax.ne hf hz)),(Ne.symm (R.ax.ne hd hz)),(R.ax.ne hb hx),bc,bf,bd,(Ne.symm (R.ax.ne hc hx)),(Ne.symm (R.ax.ne hf hx)),(Ne.symm (R.ax.ne hd hx)),cf,cd,(Ne.symm df)⟩
    ⟨eay,(G.rsymm _ _ evy),evz,(G.rsymm _ _ ebz),ebx,(G.rsymm _ _ ecx),(R.red _ _ hc hf cf),(G.rsymm _ _ (R.red _ _ hd hf df)),(G.rsymm _ _ (R.red _ _ ha hd ad))⟩

end WildCycles.Split.Next
