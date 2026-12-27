import EndXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}
variable {B N : Nat} {Y Z : Nat → Prop}
theorem offers_ready (C : Board G A P V F L p B h a b) (H : Frame G A P V F L j f e g)
    (ends : Ends f L a b) (ha : A a) (hb : A b)
    (cost : Covered u (Cost A f e j)) :
    Picks (p-u) (fun i => Ready A f e L j i ∧ Picks (h-j) (Offer G V f g j i)) := by
  have sources := preimage H.S.row C.size C.stock (fun _ t => Or.inr t.1)
  let T := fun i => Ready A f e L j i ∧ Picks h (fun v => V v ∧ G.red (f i) v)
  have ready : Picks (p-u) T := by
    by_cases small : p<u
    · exact ⟨id,by intro i hi;omega,by intro i hi;omega⟩
    apply picks_mono (drop_set (p:=p-u) sources (cost.map e) (by omega)) (Nat.le_refl _)
    rintro i ⟨⟨hi,v⟩,no⟩
    have off := fun z => C.apart _ z v.1
    refine ⟨⟨?_,?_,off⟩,v.2⟩
    · have ne : i≠L-1 := by
        intro eq;apply off;rw [eq];rcases ends with t|t
        · rwa [t.2]
        rwa [t.2]
      omega
    rintro ⟨l,hl,rfl⟩;exact no ⟨_,⟨hl,off⟩,rfl⟩
  have offers : ∀i,T i → Picks (h-j) (Offer G V f g j i) := by
    intro i hi
    have red := hi.2
    by_cases small : h<j
    · exact ⟨id,by intro i hi;omega,by intro i hi;omega⟩
    exact picks_mono (drop_set (p:=h-j) red (used_cov g j) (by omega)) (Nat.le_refl _)
      (fun _ t => ⟨t.1.1,t.1.2,t.2⟩)
  exact picks_mono ready (Nat.le_refl _) (fun _ z => ⟨z.1,offers _ z⟩)

theorem disjoint_offers (C : Board G A P V F L p B h a b) (H : Frame G A P V F L j f e g)
    (ends : Ends f L a b) (bad : ¬Fit G A P V F L (j+1) a b)
    : ∀i l,Ready A f e L j i → Ready A f e L j l → i≠l →
      Sep (Offer G V f g j i) (Offer G V f g j l) := by
    intro i l hi hl ne v x y
    have free := open_only C H ends bad hi x
    exact incompatible H ends bad hi hl.1 hl.2.1 ne x
      ⟨fun h => False.elim (hi.2.2 h),fun h => False.elim (hl.2.2 h),
        ⟨fun _ => ⟨hi.2.2,hl.2.2⟩,fun _ => free⟩⟩ y.2.1

theorem twice_ready (C : Board G A P V F L p B h a b) (H : Frame G A P V F L j f e g)
    (ends : Ends f L a b) (ha : A a) (hb : A b) (bad : ¬Fit G A P V F L (j+1) a b)
    (small : Board G A P V F L q B (h+1) a b)
    (ht : h=j+1)
    (cost : Covered u (Cost A f e j)) (paid : Picks w (fun l => l<j ∧ F (g l))) :
    (p-u)+(q-u)+w≤B := by
  classical
  have one := offers_ready C H ends ha hb cost
  have two := offers_ready small H ends ha hb cost
  rw [show h-j=1 by omega] at one
  rw [show h+1-j=2 by omega] at two
  let ofr := Offer G V f g j
  let first := fun i => if h : ∃v, ofr i v then Classical.choose h else 0
  have fst : ∀i,(∃v,ofr i v) → ofr i (first i) := by
    intro i hi;unfold first;rw [dif_pos hi];exact Classical.choose_spec hi
  have dis := disjoint_offers C H ends bad
  let U := fun v => ∃i, Ready A f e L j i ∧ ofr i v ∧ v=first i
  let T := fun v => ∃i, Ready A f e L j i ∧ ofr i v ∧ v≠first i
  have firsts : Picks (p-u) U := by
    obtain ⟨r,mem,inj⟩ := one
    have link := fun i h => fst _ (first_at (mem i h).2 (by decide))
    refine ⟨fun i => first (r i),fun i hi => ⟨_,(mem i hi).1,link i hi,rfl⟩,?_⟩
    intro i l hi hl eq
    change first (r i)=first (r l) at eq
    apply inj _ _ hi hl
    exact Classical.byContradiction (fun z => dis _ _ (mem _ hi).1 (mem _ hl).1 z _
      (link _ hi) (eq.symm ▸ link _ hl))
  have extra : Picks (q-u) T := by
    obtain ⟨r,mem,inj⟩ := two
    have pick := fun i h => has_extra (mem i h).2 (one_cover (first (r i))) (by decide)
    let extra := fun i => if h : i<q-u then Classical.choose (pick i h) else 0
    have good : ∀i,i<q-u → ofr (r i) (extra i) ∧ extra i≠first (r i) := by
      intro i hi;unfold extra;rw [dif_pos hi];exact Classical.choose_spec (pick i hi)
    refine ⟨extra,fun i hi => ⟨_,(mem i hi).1,good i hi⟩,?_⟩
    intro i l hi hl eq;apply inj _ _ hi hl
    exact Classical.byContradiction (fun z => dis _ _ (mem _ hi).1 (mem _ hl).1 z _
      (good _ hi).1 (eq.symm ▸ (good _ hl).1))
  have stock : Picks ((p-u)+(q-u)) (fun v => F v ∧ ¬Used g j v) := by
    apply picks_join firsts extra
    · rintro _ ⟨i,hi,x,l⟩ ⟨k,hk,y,t⟩
      exact dis _ _ hi hk (by rintro rfl;exact t l) _ x y
    · rintro _ ⟨i,hi,x,_⟩;exact ⟨open_only C H ends bad hi x,x.2.2⟩
    rintro _ ⟨i,hi,x,_⟩;exact ⟨open_only C H ends bad hi x,x.2.2⟩
  have old : Picks w (fun v => F v ∧ Used g j v) := by
    obtain ⟨l,mem,inj⟩ := paid
    exact ⟨fun i => g (l i),fun i hi => ⟨(mem _ hi).2,_,(mem i hi).1,rfl⟩,
      fun i z hi hz h => inj _ _ hi hz (H.S.ways.inj _ _ (mem _ hi).1 (mem _ hz).1 h)⟩
  exact count_le (picks_join stock old (fun _ l r => l.2 r.2) (fun _ t => t.1) (fun _ t => t.1)) C.pool

theorem mixed_jam (C : Board G A P V F L p B h a b) (H : Frame G A P V F L j f e g)
    (ends : Ends f L a b) (ha : A a) (hb : A b) (bad : ¬Fit G A P V F L (j+1) a b)
    (small : Board G A P V F L q B (h+1) a b)
    (ht : h=j+1) : p+q≤B+j := by
  obtain ⟨u,lim,cu⟩ := measure (restrict_cov (range j).2 (Q:=Cost A f e j) (fun _ t => t.1))
  let Y := fun l => l<j ∧ F (g l)
  obtain ⟨w,_,wc⟩ := measure (restrict_cov (range j).2 (Q:=Y) (fun _ t => t.1))
  have rest := (show Count (u+(j-u)) (fun i => i<j) from by
    rw [show u+(j-u)=j by omega];exact range _).split cu (fun _ t => t.1)
  have cv : Covered (j-u+w) (Cost A (fun i => f (L-1-i)) (fun l => L-2-e l) j) := by
    apply restrict_cov (rest.2.add wc.2)
    rintro i ⟨hi,off⟩
    have t : e i+1<L := H.S.gaps.mem _ hi
    dsimp only at off
    rw [show L-1-(L-2-e i)=e i+1 by omega] at off
    by_cases left : Cost A f e j i
    · exact .inr ⟨hi,(H.paid i hi).2.2.mpr ⟨left.2,off⟩⟩
    exact .inl ⟨hi,left⟩
  have flip : Ends (fun i => f (L-1-i)) L a b := by
    unfold Ends;dsimp only;rw [Nat.sub_zero,Nat.sub_self]
    exact ends.symm.imp And.symm And.symm
  have l := twice_ready C H ends ha hb bad small ht cu.2 wc.1
  have z := twice_ready C (rev H) flip ha hb bad small ht cv wc.1
  omega

#print axioms Track.mixed_jam
end WildCycles.Track
