import ExposeXI
set_option autoImplicit false
set_option maxHeartbeats 6200000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}

variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}



def Allow (W : Nat → Prop) (N j x y : Nat) :=
   (¬W x ∨ ¬W y) ∧ (j+1<N → ¬W x ∧ ¬W y)

theorem Allow.symm (h : Allow W N j x y) : Allow W N j y x :=
  ⟨h.1.symm,fun z => (h.2 z).symm⟩

def Supported (G : Game n) (A P V W : Nat → Prop) (L N i a b : Nat) :=
  ∃f e g F,Frame G A P V F L i f e g ∧ Ends f L a b ∧
    ∀j,j<N → Allow W N j (f (e j)) (f (e j+1))

theorem face_left (H : Supported G A P V W L N i a b) (le : N≤i) :
  ∃f e g F,Frame G A P V F L i f e g ∧ Ends f L a b ∧
    (∀j,j<N → Allow W N j (f (e j)) (f (e j+1))) ∧ (∀j,j<N → ¬W (f (e j))) := by
  obtain ⟨f,e,g,F,t,ends,save⟩ := H
  by_cases yes : ∀j,j<N → ¬W (f (e j))
  · exact ⟨_,_,_,_,t,ends,save,yes⟩
  have other : ∀j,j<N → ¬W (f (e j+1)) := by
    intro j lt
    by_cases small : j+1<N
    · exact ((save _ lt).2 small).2
    exact (save _ lt).1.resolve_left (by
      intro q;apply yes;intro z hz
      by_cases endp : z=j
      · rwa [endp]
      exact ((save _ hz).2 (by omega)).1)
  refine ⟨_,_,_,_,rev t,turn_ends ends,?_,?_⟩
  · intro j lt
    have := t.S.gaps.mem j (by omega)
    rw [show L-1-(L-2-e j)=e j+1 by omega,show L-1-(L-2-e j+1)=e j by omega]
    exact (save j lt).symm
  intro j lt
  have := t.S.gaps.mem j (by omega)
  rw [show L-1-(L-2-e j)=e j+1 by omega]
  exact other _ lt

theorem guarded_extra (no : ¬ Has n (m+1) G.blue) (sz : Count (2*B) W)
    (mw : Mates W) (wx : ∀v,W v → c.Out v)
    (full : Count L (fun v => A v ∨ P v)) (aw : Sep A W)
    (wp : ∀v,W v → P v) (ha : A a) (hb : A b)
    (ring : ∀v,V v → InTour c v) (stock : Picks h V) (dense : m<3*(h+1-j))
    (cap : j<h+1) (lim : j<N+B) (le : N≤j)
    (base : Supported G A P V W L N N a b) :
      ∃F,Fit G A P V F L j a b := by
  suffices grow : ∀i,N≤i → i≤j → Supported G A P V W L N i a b by
    obtain ⟨f,e,g,F,H,ends,_⟩ := grow j le (by omega)
    exact ⟨F,f,e,g,H,ends⟩
  intro i
  induction i with
  | zero => intro l _;rwa [show 0=N by omega]
  | succ i ih =>
    intro ni ij
    by_cases start : N=i+1
    · rwa [←start]
    obtain ⟨f,e,g,F,H,ends,save,front⟩ := face_left (ih (by omega) (by omega)) (by omega)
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
        · exact front l low (by rwa [t])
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
        G.red (f d) z → G.red (f l) z → Supported G A P V W L N (i+1) a b := by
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

#print axioms Track.guarded_extra
end WildCycles.Track
