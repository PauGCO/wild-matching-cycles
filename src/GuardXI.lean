import BoxesXI
import ClosePair
set_option autoImplicit false
set_option maxHeartbeats 6200000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}

variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}


def Mates (W : Nat → Prop) := ∀x,W x → W (mate x)

theorem reserve_pairs (z : Picks B (Later P)) :
    ∃W,Count (2*B) W ∧ Mates W ∧ ∀v,W v → P v := by
  obtain ⟨f,mem,inj⟩ := z
  let g := fun i => mate (f i)
  have size := Count.row f (show Row (Later P) B f from ⟨mem,inj⟩)
  have second := Count.row g (show Row P B g from
    ⟨fun i h => (mem i h).2.1,fun i j a b y => inj _ _ a b (mate_inj y)⟩)
  have sep : Sep (Used f B) (Used g B) := by
    rintro _ ⟨i,hi,rfl⟩ ⟨j,hj,e⟩
    have := (mem i hi).2.2
    unfold g at e;rw [←e,mate_back] at this
    have := (mem j hj).2.2
    omega
  rw [show 2*B=B+B by omega]
  refine ⟨_,size.sum second sep,?_,?_⟩
  · rintro x (⟨i,h,rfl⟩|⟨i,h,rfl⟩)
    · exact .inr ⟨i,h,rfl⟩
    exact .inl ⟨i,h,by unfold g;rw [mate_back]⟩
  rintro x (⟨i,h,rfl⟩|⟨i,h,rfl⟩)
  · exact (mem _ h).1
  exact (mem _ h).2.1

theorem two_pairs (sz : Count (2*B) W) (mw : Mates W)
    (sub : ∀u,Y u → W u) (big : Picks (B+2) Y) :
    ∃x y,Y x ∧ Y (mate x) ∧ Y y ∧ Y (mate y) ∧ y≠x ∧ y≠mate x := by
  obtain ⟨f,m,i⟩ := big
  have p := Count.row f (show Row Y (B+2) f from ⟨m,i⟩)
  have incl : ∀z,Used f (B+2) z → Y z := by rintro z ⟨l,h,rfl⟩;exact m l h
  have ub := count_le (picks_mono (Q:=W) p.1 (Nat.le_refl _) (fun _ z => sub _ (incl _ z))) sz.2
  have sz' : Count (B+2+(B-2)) W := by rw [show B+2+(B-2)=2*B by omega];exact sz
  have bad := (sz'.split p (fun _ z => sub _ (incl _ z))).2
  have stock : Picks 4 (fun v => Y v ∧ Y (mate v)) := by
    apply picks_mono (drop_set (p:=4) sz.1 (bad.add (bad.map mate)) (by omega)) (Nat.le_refl _)
    rintro v ⟨hv,free⟩
    refine ⟨incl _ (Classical.byContradiction (fun h => free (.inl ⟨hv,h⟩))),incl _ ?_⟩
    exact Classical.byContradiction (fun h => free (.inr ⟨mate v,⟨mw _ hv,h⟩,mate_back v⟩))
  obtain ⟨x,hx⟩ := first_at stock (by omega)
  obtain ⟨y,hy,off⟩ := has_extra stock ((one_cover x).add (one_cover (mate x))) (by omega)
  exact ⟨x,y,hx.1,hx.2,hy.1,hy.2,fun e => off (.inl e),fun e => off (.inr e)⟩

theorem shared (no : ¬ Has n (m+1) G.blue) (sz : Count (2*B) W)
    (mw : Mates W) (wx : ∀v,W v → c.Out v)
    (sub : ∀u,Y u → W u) (big : Picks (B+2) Y)
    (ring : ∀v,V v → InTour c v) (stock : Picks h V) (dense : m<3*h) :
    ∃u v z, Y u ∧ Y v ∧ u≠v ∧ V z ∧ G.red u z ∧ G.red v z := by
  obtain ⟨x,y,hx,hx',hy,hy',yx,yn⟩ := two_pairs sz mw sub big
  have away : ∀u v,(u=x ∨ u=mate x) → (v=y ∨ v=mate y) → u≠v := by
    rintro u v (rfl|rfl) (rfl|rfl) e
    · exact yx e.symm
    · exact yn (by rw [e,mate_back])
    · exact yn e.symm
    exact yx (mate_inj e.symm)
  obtain ⟨f,mem,inj⟩ := stock
  let get := fun i (a : i<h) => ring _ (mem i a)
  let r := fun i => if a : i<h then Classical.choose (get i a) else 0
  have ok : ∀i,i<h → r i<m ∧ c.v (r i)=f i := by
    intro i hi;unfold r;rw [dif_pos hi];exact Classical.choose_spec (get _ hi)
  have pick : Picks h (fun i => i<m ∧ V (c.v i)) := by
    refine ⟨r,fun i a => ⟨(ok i a).1,by rw [(ok i a).2];exact mem _ a⟩,?_⟩
    intro i j a b eq
    exact inj _ _ a b (by rw [←(ok i a).2,←(ok j b).2,eq])
  have out := fun u (h : Y u) => wx _ (sub _ h)
  obtain ⟨i,hi,u,v,uu,vv,d,ru,rv⟩ := shared_red no (out _ hx) (out _ hx') (out _ hy)
    (out _ hy') (has_mate x) (has_mate y) away pick (fun _ t => t.1) dense
  have yes : ∀u,u=x ∨ u=mate x ∨ u=y ∨ u=mate y → Y u := by
    rintro u (rfl|rfl|rfl|rfl) <;> assumption
  exact ⟨u,v,c.v i,yes u uu,yes v vv,d,hi.2,ru,rv⟩


def Guard (G : Game n) (A P V W : Nat → Prop) (L N i a b : Nat) :=
  ∃f e g F,Frame G A P V F L i f e g ∧ Ends f L a b ∧
    ∀j,j<N → ¬W (f (e j)) ∧ ¬W (f (e j+1))

theorem guarded (no : ¬ Has n (m+1) G.blue) (sz : Count (2*B) W)
    (mw : Mates W) (wx : ∀v,W v → c.Out v)
    (full : Count L (fun v => A v ∨ P v)) (aw : Sep A W)
    (wp : ∀v,W v → P v) (ha : A a) (hb : A b)
    (ring : ∀v,V v → InTour c v) (stock : Picks h V) (dense : m<3*(h+1-j))
    (cap : j<h+1) (lim : j<N+B) (le : N≤j)
    (base : Guard G A P V W L N N a b) :
      ∃F,Fit G A P V F L j a b := by
  suffices grow : ∀i,N≤i → i≤j → Guard G A P V W L N i a b by
    obtain ⟨f,e,g,F,H,ends,_⟩ := grow j le (by omega)
    exact ⟨F,f,e,g,H,ends⟩
  intro i
  induction i with
  | zero => intro l _;rwa [show 0=N by omega]
  | succ i ih =>
    intro ni ij
    by_cases start : N=i+1
    · rwa [←start]
    obtain ⟨f,e,g,F,H,ends,save⟩ := ih (by omega) (by omega)
    let Y := fun v => W v ∧ ∃t,Ready A f e L i t ∧ f t=v
    have sources := preimage H.S.row full sz.1 (fun _ h => .inr (wp _ h))
    have cover : Covered (i-N) (fun t => ∃l,l<i ∧ N≤l ∧ e l=t) := by
      refine ⟨fun l => e (l+N),?_⟩
      rintro _ ⟨l,hl,lo,rfl⟩
      exact ⟨l-N,by omega,by dsimp only;rw [show l-N+N=l by omega]⟩
    have big : Picks (B+2) Y := by
      obtain ⟨r,mem,inj⟩ := drop_set (p:=B+2) sources cover (by omega)
      refine ⟨fun u => f (r u),?_,?_⟩
      · intro u hu
        obtain ⟨⟨lt,w⟩,free⟩ := mem _ hu
        have off := fun z => aw _ z w
        refine ⟨w,_,⟨?_,?_,off⟩,rfl⟩
        · have ne : r u≠L-1 := by
            intro eq;apply off;rw [eq];rcases ends with t|t
            · rwa [t.2]
            rwa [t.2]
          omega
        rintro ⟨l,hl,t⟩
        by_cases low : l<N
        · exact (save l low).1 (by rwa [t])
        exact free ⟨l,hl,by omega,t⟩
      intro u v hu hv eq
      exact inj _ _ hu hv (H.S.row.inj _ _ (mem _ hu).1.1 (mem _ hv).1.1 eq)
    obtain ⟨x,y,z,⟨_,u,ru,rfl⟩,⟨_,v,rv,rfl⟩,ne,⟨hz,free⟩,xz,yz⟩ :=
      shared no sz mw wx (fun _ h => h.1) big (fun _ h => ring _ h.1)
        (drop_set (p:=h+1-j) stock (used_cov g i) (by omega)) dense
    let T := fun w => F w ∨ ¬Used g i w
    have G' : Frame G A P V T L i f e g := by
      refine ⟨H.S,H.bare,?_⟩
      intro o ho
      have t := H.paid o ho
      exact ⟨t.1,t.2.1,fun v => t.2.2.mp (v.resolve_right (fun k => k ⟨o,ho,rfl⟩)),
        fun v => .inl (t.2.2.mpr v)⟩
    have turn : ∀d l,d<l → Ready A f e L i d → Ready A f e L i l →
        G.red (f d) z → G.red (f l) z → Guard G A P V W L N (i+1) a b := by
      intro d l lt rd rl dz lz
      have yes : Allowed A T (f d) z (f l) :=
        ⟨fun a => False.elim (rd.2.2 a),fun a => False.elim (rl.2.2 a),
          fun _ => ⟨rd.2.2,rl.2.2⟩,fun _ => .inr free⟩
      obtain ⟨r,s,t,h1,h2,h3,keeps⟩ := pivot G' lt rl.1 rd.2.1 rl.2.1
        hz free dz lz yes (.inl rd.2.2)
      refine ⟨r,s,t,T,h1,by unfold Ends;rw [h2,h3];exact ends,?_⟩
      intro o ho
      rcases keeps o (by omega) with ⟨l,r⟩|⟨l,r⟩
      · rw [l,r];exact save _ ho
      rw [l,r];exact (save _ ho).symm
    rcases Nat.lt_trichotomy u v with lt|eq|lt
    · exact turn u v lt ru rv xz yz
    · exact False.elim (ne (congrArg f eq))
    exact turn v u lt rv ru yz xz

#print axioms Track.guarded
end WildCycles.Track
