import TieSmallXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem tied_gap (size : Count m U) (out : Picks k X) (pos : 2≤k) (hd : 1≤D)
    (cap : ∀u,X u → Covered D (Avoid G U u))
    (room : L+2*D≤m+1)
    (exactNumbers : m=10 ∧ k=4 ∧ D=2) (noRed : ¬ Has n 11 G.red)
    (bd : ∀u,U u → u<n) (bx : ∀u,X u → u<n) (away : Sep X U)
    (inside : (¬∃u,X u ∧ Covered (D-1) (Avoid G U u)) → ∀v,U v → U (mate v)) :
    ∃f,Row X k f ∧ Common G U L (f (k-1)) (f 0) ∧
      (Covered (D-1) (Avoid G U (f 0)) ∨ ∀v,U v → U (mate v)) := by
  have make : ∀a b,X a → X b → a≠b →
      Covered (2*D-1) (fun v => Avoid G U a v ∨ Avoid G U b v) →
      (Covered (D-1) (Avoid G U a) ∨ ∀v,U v → U (mate v)) →
      ∃f,Row X k f ∧ Common G U L (f (k-1)) (f 0) ∧
        (Covered (D-1) (Avoid G U (f 0)) ∨ ∀v,U v → U (mate v)) := by
    intro a b ha hb ne cv opt
    obtain ⟨f,rf,l,r⟩ := ends_row out pos ha hb ne
    refine ⟨f,rf,?_,by rwa [l]⟩
    rw [l,r]
    apply picks_mono (drop_set (p:=L) size.1 cv (by omega)) (Nat.le_refl _)
    rintro u ⟨hu,no⟩
    exact ⟨hu,Classical.byContradiction (fun h => no (.inr ⟨hu,h⟩)),
      Classical.byContradiction (fun h => no (.inl ⟨hu,h⟩))⟩
  by_cases some : ∃u,X u ∧ Covered (D-1) (Avoid G U u)
  · obtain ⟨a,ha,cv⟩ := some
    obtain ⟨b,hb,ne⟩ := has_extra out (one_cover a) (by omega)
    apply make a b ha hb (Ne.symm ne) _ (.inl cv)
    rw [show 2*D-1=D-1+D by omega]
    exact cv.add (cap _ hb)
  have all := inside some
  by_cases easy : L+2*D≤m
  · obtain ⟨a,b,ha,hb,ne⟩ := two_points out pos
    obtain ⟨f,rf,l,r⟩ := ends_row out pos ha hb ne
    exact ⟨f,rf,overlap size.1 (cap _ (rf.mem _ (by omega))) (cap _ (rf.mem _ (by omega)))
      (by omega),.inr all⟩
  have large : ∀u,X u → Picks D (Avoid G U u) := by
    intro u hu
    have := (pick_or_cover (D-1) (Avoid G U u)).resolve_right (fun cv => some ⟨_,hu,cv⟩)
    rwa [show D-1+1=D by omega] at this
  apply Classical.byContradiction;intro no
  have dis : ∀u v,X u → X v → u≠v → Sep (Avoid G U u) (Avoid G U v) := by
    intro u v hu hv ne w a b
    apply no
    apply make _ _ hu hv ne _ (.inr all)
    rw [show 2*D-1=D+(D-1) by omega]
    apply restrict_cov ((cap _ hu).add ((cap _ hv).erase b))
    rintro z (h|h)
    · exact .inl h
    by_cases e : z=w
    · exact .inl (e.symm ▸ a)
    exact .inr ⟨h,e⟩
  obtain ⟨rfl,rfl,rfl⟩ := exactNumbers
  obtain ⟨f,mem,inj⟩ := out
  exact noRed (unique_end f G (fun _ h => bx _ (mem _ h)) inj
    (fun _ h v t e => away _ (mem _ h) (e.symm ▸ t)) size.1 bd all
    (fun _ h => cap _ (mem _ h)) (large _ (mem 3 (by decide)))
    (fun i j hi hj ne => dis _ _ (mem _ hi) (mem _ hj) (fun e => ne (inj i j hi hj e))))

theorem low_four (H : PairedRing (G:=G) c) (hx : c.Out x)
    (no : ¬ Has n (m+1) G.blue) (p : Picks D (Mask G c x))
    (top : ∀u,c.Out u → Covered D (Mask G c u))
    (size : n=m+k) (hk : 4≤k) (low : 2*D≤d+1) (two : 2≤D)
    (le : d≤k) (width : k+2*d≤m) (order : 2*k+d≤m+1) :
    Has n (2*k+d) G.red := by
  let r := D-1
  let j := d-2*r
  have pos : 0<r := by unfold r;omega
  have eq : d=2*r+j := by unfold j r;omega
  have room : r+j<k := by unfold j r;omega
  have num : k+2*D+2*(r+j)≤m+3 := by unfold j r;omega
  have sizeU : Count m (InTour c) :=
    ⟨⟨c.v,fun i hi => ⟨i,hi,rfl⟩,c.simple⟩,c.v,fun _ h => h⟩
  have stock := c.outsiders (k:=k) (by omega) (by omega)
  have miss := fun u (h : c.Out u) => missed h (top _ h)
  apply Classical.byContradiction;intro nr
  have join : ∃f,Row c.Out k f ∧ Common G (InTour c) (k+d) (f (k-1)) (f 0) ∧
      (Covered (D-1) (Avoid G (InTour c) (f 0)) ∨ ∀v,InTour c v → InTour c (mate v)) := by
    by_cases small : m=10 ∧ k=4 ∧ D=2
    · have value : 2*k+d=11 := by omega
      exact tied_gap sizeU stock (by omega) (by omega) miss (by omega) small
        (by rwa [←value]) (fun _ h => h.bd) (fun _ h => h.1)
        (fun _ h t => h.ne t rfl) (save_if_internal H top)
    apply last_gap sizeU stock (by omega) (by omega) miss (by omega) _ (save_if_internal H top)
    have balance : m<k+d+2*D → m%2=0 → m<k*D := by
      intro tight parity
      have kb : 6≤k := by omega
      have db : 3≤D := by omega
      have b := Nat.mul_le_mul_right (D-1) (show 2≤k-4 by omega)
      rw [Nat.sub_mul,Nat.mul_sub] at b
      have v := Nat.mul_le_mul_left k (show 1≤D by omega)
      have a := Nat.mul_le_mul_left 4 (show 1≤D by omega)
      rw [Nat.mul_sub] at b
      omega
    exact balance
  obtain ⟨f,rf,last,save⟩ := join
  obtain ⟨A,ac,inside,high⟩ := high_set hx no p two
  obtain ⟨g,B,bk⟩ := reserve H size top rf ac inside (by omega) room num
  have cap := fun i (h : i<k) => miss _ (rf.mem _ h)
  have en := power (d:=d) high inside cap save (by omega) (by omega)
  apply nr
  rw [eq] at en last ⊢
  rw [←Nat.add_assoc] at last
  exact folded_cycle B ac pos en (fun _ h => h.1) (fun _ h t => h.ne t rfl)
    rf cap sizeU.1 (by omega) room bk last


#print axioms Track.low_four
end WildCycles.Track
