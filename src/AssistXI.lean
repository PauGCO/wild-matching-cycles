import AllowXI
set_option autoImplicit false
set_option maxHeartbeats 6200000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}

variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}


theorem new_pivot (H : Frame G A P V F L j f e g)
    (ab : a<b) (bp : b+1<L) (openA : ¬Used e j a) (openB : ¬Used e j b)
    (hz : V z) (free : ¬Used g j z) (az : G.red (f a) z) (bz : G.red (f b) z)
    (adm : Allowed A F (f a) z (f b)) (fresh : ¬A (f a) ∨ ¬A (f b)) :
    ∃r s t,Frame G A P V F L (j+1) r s t ∧ r 0=f 0 ∧ r (L-1)=f (L-1) ∧
        (r (s j)=f a ∧ r (s j+1)=f b) ∧
        ∀i,i<j → (r (s i)=f (e i) ∧ r (s i+1)=f (e i+1)) ∨
          (r (s i)=f (e i+1) ∧ r (s i+1)=f (e i)) := by
  let r := reverseV f (a+1) (b+1)
  let s := fun i => shiftGap a b (e i)
  have old : ∀i,i<j → e i≠a ∧ e i≠b ∧ e i+1<L :=
    fun i hi => ⟨fun h => openA ⟨_,hi,h⟩,fun h => openB ⟨_,hi,h⟩,H.S.gaps.mem _ hi⟩
  have move : Row (fun t => t+1<L) j s := by
    constructor
    · intro i hi;have := old i hi
      unfold s shiftGap;split <;> omega
    intro i l hi hl h
    have one := old i hi;have two := old l hl
    apply H.S.gaps.inj _ _ hi hl
    unfold s shiftGap at h
    split at h <;> split at h <;> omega
  have avail : ¬Used s j a := by
    rintro ⟨i,hi,h⟩
    have := old i hi;unfold s shiftGap at h;split at h <;> omega
  let u := insertV s j a
  let v := insertV g j z
  have keeps : ∀i,i<j → (r (s i)=f (e i) ∧ r (s i+1)=f (e i+1)) ∨
          (r (s i)=f (e i+1) ∧ r (s i+1)=f (e i)) := by
      intro i lt
      have oldi := old _ lt
      by_cases inner : a<e i ∧ e i<b
      · have h1 : r (s i)=f (e i+1) := by
          unfold r s shiftGap reverseV
          rw [if_pos inner,if_pos (by omega),show a+1+(b+1)-1-(a+b-e i)=e i+1 by omega]
        have h2 : r (s i+1)=f (e i) := by
          unfold r s shiftGap reverseV
          rw [if_pos inner,if_pos (by omega),show a+1+(b+1)-1-(a+b-e i+1)=e i by omega]
        exact .inr ⟨h1,h2⟩
      have h1 : r (s i)=f (e i) := by
        unfold r s shiftGap reverseV;rw [if_neg inner,if_neg (by omega)]
      have h2 : r (s i+1)=f (e i+1) := by
        unfold r s shiftGap reverseV;rw [if_neg inner,if_neg (by omega)]
      exact .inl ⟨h1,h2⟩
  have lifted : ∀i,i<j+1 → (G.red (r (u i)) (v i) ∧ G.red (r (u i+1)) (v i)) ∧
      Allowed A F (r (u i)) (v i) (r (u i+1)) := by
    intro i hi
    by_cases lt : i<j
    · rw [show u i=s i by unfold u insertV;rw [if_pos lt],
        show v i=g i by unfold v insertV;rw [if_pos lt]]
      rcases keeps i lt with ⟨h1,h2⟩|⟨h1,h2⟩
      · rw [h1,h2];exact ⟨H.S.edge i lt,H.paid i lt⟩
      rw [h1,h2];exact ⟨(H.S.edge i lt).symm,(H.paid i lt).flip⟩
    rw [show i=j by omega,show u j=a by simp [u,insertV],show v j=z by simp [v,insertV]]
    unfold r reverseV
    rw [if_neg (by omega : ¬(a+1≤a ∧ a<b+1)),if_pos (by omega),
      show a+1+(b+1)-1-(a+1)=b by omega]
    exact ⟨⟨az,bz⟩,adm⟩
  refine ⟨r,u,v,⟨⟨H.S.row.reversal (by omega),move.insertV (by omega) (by omega) avail,
      H.S.ways.insertV (by omega) hz free,fun i h => (lifted i h).1⟩,?_,fun i h => (lifted i h).2⟩,
      by unfold r reverseV;rw [if_neg (by omega)],by unfold r reverseV;rw [if_neg (by omega)],
      by rw [show u j=a by simp [u,insertV]]
         unfold r reverseV
         rw [if_neg (by omega : ¬(a+1≤a ∧ a<b+1)),if_pos (by omega),
          show a+1+(b+1)-1-(a+1)=b by omega]
         exact ⟨rfl,rfl⟩,
      by intro i hi;rw [show u i=s i by unfold u insertV;rw [if_pos hi]];exact keeps i hi⟩
  intro i hi op
  have ne : i≠a := by rintro rfl;exact op ⟨j,by omega,by simp [u,insertV]⟩
  have clear : ¬Used e j (shiftGap a b i) := by
    rintro ⟨l,hl,h⟩
    apply op;refine ⟨l,by omega,?_⟩
    rw [show u l=s l by unfold u insertV;rw [if_pos hl]]
    unfold s;rw [h];unfold shiftGap;split <;> (try split) <;> omega
  by_cases right : i=b
  · subst i
    have eq1 : r b=f (a+1) := by unfold r reverseV;rw [if_pos (by omega),show a+1+(b+1)-1-b=a+1 by omega]
    have eq2 : r (b+1)=f (b+1) := by unfold r reverseV;rw [if_neg (by omega)]
    rw [eq1,eq2]
    exact fresh.imp (fun h => (H.bare _ (by omega) openA).resolve_left h)
      (fun h => (H.bare _ bp openB).resolve_left h)
  by_cases mid : a<i ∧ i<b
  · rw [shiftGap,if_pos mid] at clear
    have old := H.bare _ (by omega) clear
    unfold r reverseV
    rw [if_pos (by omega),if_pos (by omega),show a+1+(b+1)-1-i=a+b-i+1 by omega,
      show a+1+(b+1)-1-(i+1)=a+b-i by omega]
    exact old.symm
  rw [shiftGap,if_neg mid] at clear
  unfold r reverseV;rw [if_neg (by omega),if_neg (by omega)]
  exact H.bare _ hi clear


theorem touch (no : ¬ Has n (m+1) G.blue) (mw : Mates W) (wx : ∀v,W v → c.Out v)
    (some : ∃u,W u)
    (ring : ∀v,V v → InTour c v) (stock : Picks h V) (dense : m<3*h) :
    ∃u z, W u ∧ V z ∧ G.red u z := by
  obtain ⟨x,hx⟩ := some
  have mx := mw x hx
  obtain ⟨f,mem,inj⟩ := stock
  let get := fun i (a : i<h) => ring _ (mem i a)
  let r := fun i => if a : i<h then Classical.choose (get i a) else 0
  have ok : ∀i,i<h → r i<m ∧ c.v (r i)=f i := by
    intro i hi;unfold r;rw [dif_pos hi];exact Classical.choose_spec (get _ hi)
  have pick : Picks h (fun i => i<m ∧ V (c.v i)) := by
    refine ⟨r,fun i a => ⟨(ok i a).1,by rw [(ok i a).2];exact mem _ a⟩,?_⟩
    intro i j a b eq
    exact inj _ _ a b (by rw [←(ok i a).2,←(ok j b).2,eq])
  obtain ⟨i,hi,close⟩ := close_positions pick (fun _ t => t.1) dense
  by_cases red : G.red x (c.v i)
  · exact ⟨x,_,hx,hi.2,red⟩
  by_cases red2 : G.red (mate x) (c.v i)
  · exact ⟨_,_,mx,hi.2,red2⟩
  have bx := (G.cover _ _ (wx _ hx).1 (c.bound _ hi.1) ((wx _ hx).2 i hi.1)).resolve_left red
  have by2 := (G.cover _ _ (wx _ mx).1 (c.bound _ hi.1) ((wx _ mx).2 i hi.1)).resolve_left red2
  rcases close with h|h
  · exact ⟨x,_,hx,h.2,(both_next no (wx _ hx) (wx _ mx) (has_mate _) hi.1 bx by2 (.inl rfl)).1⟩
  exact ⟨x,_,hx,h.2,(both_next no (wx _ hx) (wx _ mx) (has_mate _) hi.1 bx by2 (.inr rfl)).1⟩

theorem assist (H : Frame G A P V F L j f e g) (ends : Ends f L a b)
    (save : ∀l,l<j → ¬W (f (e l)) ∧ ¬W (f (e l+1)))
    (hi : Ready A f e L j i) (hl : l+1<L) (op : ¬Used e j l)
    (ne : i≠l) (hv : Offer G V f g j i v)
    (ok : Allowed A F (f i) v (f l)) (red : G.red (f l) v) (clear : ¬W (f l)) :
    Supported G A P V W L (j+1) (j+1) a b := by
  suffices yes : ∃r s t,Frame G A P V F L (j+1) r s t ∧ r 0=f 0 ∧ r (L-1)=f (L-1) ∧
        (¬W (r (s j)) ∨ ¬W (r (s j+1))) ∧
        ∀o,o<j → (r (s o)=f (e o) ∧ r (s o+1)=f (e o+1)) ∨
          (r (s o)=f (e o+1) ∧ r (s o+1)=f (e o)) by
    obtain ⟨r,s,t,h1,h2,h3,z,keeps⟩ := yes
    refine ⟨r,s,t,F,h1,by unfold Ends;rw [h2,h3];exact ends,?_⟩
    intro o ho
    by_cases same : o=j
    · subst o;exact ⟨z,by intro h;omega⟩
    have old := save o (by omega)
    rcases keeps o (by omega) with ⟨l,r⟩|⟨l,r⟩
    · rw [l,r];exact ⟨.inl old.1,fun _ => old⟩
    rw [l,r];exact ⟨.inl old.2,fun _ => old.symm⟩
  rcases Nat.lt_or_gt_of_ne ne with lt|lt
  · obtain ⟨r,s,t,w,y,z,eq,rest⟩ := new_pivot H lt hl hi.2.1 op hv.1 hv.2.2 hv.2.1 red ok (.inl hi.2.2)
    exact ⟨r,s,t,w,y,z,.inr (by rwa [eq.2]),rest⟩
  obtain ⟨r,s,t,w,y,z,eq,rest⟩ := new_pivot H lt hi.1 op hi.2.1 hv.1 hv.2.2 red hv.2.1 ok.flip (.inr hi.2.2)
  exact ⟨r,s,t,w,y,z,.inl (by rwa [eq.1]),rest⟩

#print axioms Track.touch
#print axioms Track.assist
end WildCycles.Track
