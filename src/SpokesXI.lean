import LedgerXI
import PairSpacing
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

def Unclaimed (A V : Nat → Prop) (v : Nat) := V v ∧ ¬A (mate v)

theorem free_count (ac : Count D A) (vc : Count (D+w) V)
    (mates : Covered q (fun u => A u ∧ ¬V (mate u))) :
    ∃E,w≤E ∧ E≤w+q ∧ Count E (Unclaimed A V) := by
  obtain ⟨E,_,ec⟩ := measure (restrict_cov vc.2 (Q:=Unclaimed A V) (fun _ z => z.1))
  have low : Picks w (Unclaimed A V) := by
    apply picks_mono (drop_set (p:=w) vc.1 (ac.2.map mate) (by omega)) (Nat.le_refl _)
    exact fun _ t => ⟨t.1,fun v => t.2 ⟨_,v,mate_back _⟩⟩
  have tight : Picks (D-q) (fun v => V v ∧ A (mate v)) := by
    by_cases small : D<q
    · exact ⟨id,by intro i hi;omega,by intro i j hi hj;omega⟩
    obtain ⟨f,mem,inj⟩ := drop_set (p:=D-q) ac.1 mates (by omega)
    refine ⟨fun i => mate (f i),fun i hi => ⟨?_,by rw [mate_back];exact (mem _ hi).1⟩,
      fun i j a b h => inj _ _ a b (mate_inj h)⟩
    exact Classical.byContradiction (fun h => (mem _ hi).2 ⟨(mem _ hi).1,h⟩)
  have := count_le (picks_join tight ec.1 (fun _ t h => h.2 t.2) (fun _ z => z.1)
    (fun _ z => z.1)) vc.2
  exact ⟨E,count_le low ec.2,by omega,ec⟩

/-- Equality in the pair count leaves no empty matching box, including the last singleton. -/
theorem occupied (ac : Picks D A) (pc : Picks p P) (ap : Sep A P)
    (bd : ∀u,A u ∨ P u → u<2*h)
    (iso : ∀a,A a → ¬(A (mate a) ∨ P (mate a)))
    (order : D+p=h+B) (few : ¬Picks (B+1) (Later P)) (hv : v<2*h)
    (va : ¬A v) (vp : ¬P v) (vm : ¬A (mate v)) : P (mate v) := by
  have cv := (pick_or_cover B (Later P)).resolve_left few
  have all := picks_join (W:=fun u => A u ∨ P u) ac pc ap
    (fun _ z => .inl z) (fun _ z => .inr z)
  have Y := drop_set (p:=h) all cv (by omega)
  have ne : ∀u,(A u ∨ P u) → u≠v := by rintro _ a rfl;exact a.elim va vp
  apply Classical.byContradiction;intro absent
  obtain ⟨u,hu,mu,lt⟩ := boxes (k:=h)
    (picks_join (W:=fun u => ((A u ∨ P u) ∧ ¬ Later P u) ∨ u=v) Y (Count.single v).1 (fun _ z => ne _ z.1) (fun _ => Or.inl) (fun _ => Or.inr))
    (by rintro _ (t|rfl);exact bd _ t.1;exact hv)
  rcases hu with hu|rfl
  · rcases mu with mu|me
    · have hp := hu.1.resolve_left (fun f => iso _ f mu.1)
      have hm := mu.1.resolve_left (fun f => iso _ f (by rw [mate_back];exact .inr hp))
      exact hu.2 ⟨hp,hm,lt⟩
    rw [←me,mate_back] at vm absent
    exact hu.1.elim vm absent
  rcases mu with mu|eq
  · exact mu.1.elim vm absent
  omega

theorem better (vc : Count (D+w) V) (hx : c.Out x)
    (ring : ∀v,V v → InTour c v) (top : Covered D (Mask G c x))
    (h : V (mate x)) : Picks (w+1) (fun v => V v ∧ G.red x v) := by
  obtain ⟨i,hi,eq⟩ := ring _ h
  have a := G.pair hx.1 (by rw [←eq];exact c.bound _ hi) (has_mate x)
  have mask : Mask G c x i := ⟨hi,by rw [eq];exact a.2⟩
  have pos := count_le (picks_mono (Q:=Mask G c x) (Count.single i).1
    (Nat.le_refl _) (by rintro _ rfl;exact mask)) top
  apply picks_mono (drop_set (p:=w+1) vc.1 ((top.erase mask).map c.v) (by omega)) (Nat.le_refl _)
  rintro v ⟨hv,off⟩
  refine ⟨hv,Classical.byContradiction ?_⟩
  intro bad
  obtain ⟨l,hl,rfl⟩ := ring _ hv
  refine off ⟨_,⟨⟨hl,(G.cover _ _ hx.1 (c.bound _ hl) (hx.2 _ hl)).resolve_left bad⟩,?_⟩,rfl⟩
  rintro rfl;rw [eq] at bad;exact bad a.1


theorem guard_start {E t : Nat}
    (R : Regions G A V c.Out D) (ac : Count D A) (pc : Count p P) (px : ∀u,P u → c.Out u)
    (ec : Covered E (Unclaimed A V)) (ha : A a) (hb : A b) (ne : a≠b)
    (lim : p<D) (large : 2≤D)
    (mw : Mates W) (wp : ∀v,W v → P v)
    (stock : Picks t (fun x => P x ∧ ¬W x ∧ Picks h (fun v => V v ∧ G.red x v)))
    (num : ∀i,i<N → i≤t ∧ i+2≤h-2 ∧ E<(t-i)*(h-2-i)+i) :
    Guard G A P (fun v => V v ∧ ¬(v=mate a ∨ v=mate b)) W (D+p) N N a b := by
  let T := fun v => V v ∧ ¬(v=mate a ∨ v=mate b)
  have ap : Sep A P := fun _ h t => R.ax _ h (px _ t)
  have vw : Sep V W := fun _ h t => R.vx _ h (px _ (wp _ t))
  have C : Board (Paint G W) A P T (Unclaimed A V) (D+p) t E (h-2) a b := by
    refine ⟨ac.sum pc ap,?_,ap,ec,?_⟩
    · apply picks_mono stock (Nat.le_refl _)
      rintro x ⟨hx,hw,rich⟩
      refine ⟨hx,?_⟩
      by_cases small : h<2
      · exact ⟨id,by intro i hi;omega,by intro i l hi hl;omega⟩
      apply picks_mono (drop_set (p:=h-2) rich ((one_cover (mate a)).add
        (one_cover (mate b))) (by omega)) (Nat.le_refl _)
      exact fun _ t => ⟨⟨t.1.1,t.2⟩,t.1.2,.inl ⟨hw,vw _ t.1.1⟩⟩
    intro v h no
    have mv : A (mate v) := Classical.byContradiction (fun e => no ⟨h.1,e⟩)
    exact ⟨mv,fun e => h.2 (.inl (by rw [←e,mate_back])),fun e => h.2 (.inr (by rw [←e,mate_back])),
      (Paint G W).rsymm _ _ ((Paint G W).pair (R.bv _ h.1) (R.ba _ mv) (has_mate _)).1⟩
  have fit := grow C ha hb (base_fit ac.1 pc.1 ap ha hb ne large lim) num
  exact unpaint fit mw (fun _ h => vw _ h.1)

#print axioms Track.occupied
#print axioms Track.guard_start
end WildCycles.Track
