import PivotXI
set_option autoImplicit false
set_option maxHeartbeats 6200000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}

variable {F : Nat → Prop} {e : Nat → Nat}

theorem count_le (h : Picks p P) (c : Covered q P) : p≤q := by
  apply Nat.le_of_not_gt;intro lt
  obtain ⟨_,u,f⟩ := has_extra h c lt
  exact f u

theorem measure (c : Covered q P) : ∃h,h≤q ∧ Count h P := by
  obtain ⟨h,lt,p,u⟩ := upto P q
  exact ⟨h,lt,p,u.elim (fun e => e.symm ▸ c) id⟩

theorem range (j : Nat) : Count j (fun i => i<j) :=
  ⟨⟨id,fun _ h => h,fun _ _ _ _ h => h⟩,id,fun i h => ⟨i,h,rfl⟩⟩

theorem preimage {M : Nat → Prop} (rf : Row M L f) (size : Count L M)
    (pick : Picks p P) (sub : ∀u,P u → M u) : Picks p (fun i => i<L ∧ P (f i)) := by
  obtain ⟨g,mem,inj⟩ := pick
  have full := (Count.row f rf).closed size (by rintro _ ⟨i,h,rfl⟩;exact rf.mem _ h)
  have ex := fun i (h : i<p) => full _ (sub _ (mem _ h))
  let v := fun i => if h : i<p then Classical.choose (ex i h) else 0
  have ok : ∀i,i<p → v i<L ∧ f (v i)=g i := by
    intro i hi;unfold v;rw [dif_pos hi];exact Classical.choose_spec (ex _ hi)
  refine ⟨v,fun i h => ⟨(ok _ h).1,by rw [(ok _ h).2];exact mem _ h⟩,?_⟩
  intro i l hi hl eq
  exact inj i l hi hl (by rw [←(ok _ hi).2,←(ok _ hl).2,eq])

structure Board (G : Game n) (A P V F : Nat → Prop) (L p B h a b : Nat) : Prop where
  size : Count L (fun v => A v ∨ P v)
  stock : Picks p (fun u => P u ∧ Picks h (fun v => V v ∧ G.red u v))
  apart : Sep A P
  pool : Covered B F
  locked : ∀v,V v → ¬F v → A (mate v) ∧ mate v≠a ∧ mate v≠b ∧ G.red (mate v) v

variable {B : Nat}

def Ends (f : Nat → Nat) (L a b : Nat) :=
  (f 0=a ∧ f (L-1)=b) ∨ (f 0=b ∧ f (L-1)=a)

def Fit (G : Game n) (A P V F : Nat → Prop) (L j a b : Nat) :=
  ∃f e g,Frame G A P V F L j f e g ∧ Ends f L a b

def Cost (A : Nat → Prop) (f e : Nat → Nat) (j i : Nat) :=
  i<j ∧ ¬A (f (e i))

def Offer (G : Game n) (V : Nat → Prop) (f g : Nat → Nat) (j i v : Nat) :=
  V v ∧ G.red (f i) v ∧ ¬Used g j v

theorem incompatible (H : Frame G A P V F L j f e g)
    (ends : Ends f L a b) (bad : ¬Fit G A P V F L (j+1) a b)
    (hi : Ready A f e L j i) (hl : l+1<L) (op : ¬Used e j l)
    (ne : i≠l) (hv : Offer G V f g j i v)
    (ok : Allowed A F (f i) v (f l)) (red : G.red (f l) v) : False := by
  have yes : ∃r s t,Frame G A P V F L (j+1) r s t ∧ r 0=f 0 ∧ r (L-1)=f (L-1) := by
    rcases Nat.lt_or_gt_of_ne ne with lt|lt
    · obtain ⟨r,s,t,w,y,z,_⟩ := pivot H lt hl hi.2.1 op hv.1 hv.2.2 hv.2.1 red ok (.inl hi.2.2)
      exact ⟨r,s,t,w,y,z⟩
    obtain ⟨r,s,t,w,y,z,_⟩ := pivot H lt hi.1 op hi.2.1 hv.1 hv.2.2 red hv.2.1 ok.flip (.inr hi.2.2)
    exact ⟨r,s,t,w,y,z⟩
  obtain ⟨r,s,t,z,x,y⟩ := yes
  exact bad ⟨r,s,t,z,by unfold Ends;rw [x,y];exact ends⟩

theorem open_only (C : Board G A P V F L p B h a b) (H : Frame G A P V F L j f e g)
    (ends : Ends f L a b) (bad : ¬Fit G A P V F L (j+1) a b)
    (hi : Ready A f e L j i) (hv : Offer G V f g j i v) : F v := by
  apply Classical.byContradiction;intro lock
  obtain ⟨u,va,vb,red⟩ := C.locked _ hv.1 lock
  have all := (Count.row f H.S.row).closed C.size (by rintro _ ⟨l,h,rfl⟩;exact H.S.row.mem _ h)
  obtain ⟨l,hl,eql⟩ := all (mate v) (.inl u)
  have last : l+1<L := by
    by_cases w : l=L-1
    · rw [w] at eql;rcases ends with w|w
      · exact False.elim (vb (eql.symm.trans w.2))
      exact False.elim (va (eql.symm.trans w.2))
    omega
  have al : A (f l) := eql.symm ▸ u
  have op : ¬Used e j l := by
    rintro ⟨x,hx,rfl⟩
    exact hv.2.2 ⟨_,hx,mate_inj (((H.paid x hx).1 al).trans eql)⟩
  have ok : Allowed A F (f i) v (f l) :=
    ⟨fun t => False.elim (hi.2.2 t),fun _ => eql.symm,
      ⟨fun t => False.elim (lock t),fun t => False.elim (t.2 al)⟩⟩
  exact incompatible H ends bad hi last op (fun w => hi.2.2 (w.symm ▸ al)) hv ok (eql.symm ▸ red)


theorem one_direction (C : Board G A P V F L p B h a b) (H : Frame G A P V F L j f e g)
    (ends : Ends f L a b) (ha : A a) (hb : A b) (bad : ¬Fit G A P V F L (j+1) a b)
    (cost : Covered u (Cost A f e j)) (paid : Picks w (fun l => l<j ∧ F (g l))) :
    (p-u)*(h-j)+w≤B := by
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
  have dis : ∀i l,Ready A f e L j i → Ready A f e L j l → i≠l →
      Sep (Offer G V f g j i) (Offer G V f g j l) := by
    intro i l hi hl ne v x y
    have free := open_only C H ends bad hi x
    exact incompatible H ends bad hi hl.1 hl.2.1 ne x
      ⟨fun h => False.elim (hi.2.2 h),fun h => False.elim (hl.2.2 h),
        ⟨fun _ => ⟨hi.2.2,hl.2.2⟩,fun _ => free⟩⟩ y.2.1
  have stock : Picks ((p-u)*(h-j)) (fun v => F v ∧ ¬Used g j v) :=
    distinct_supply ready _ offers (fun _ _ h t => dis _ _ h.1 t.1) (fun _ h _ a => ⟨open_only C H ends bad h.1 a,a.2.2⟩)
  have old : Picks w (fun v => F v ∧ Used g j v) := by
    obtain ⟨l,mem,inj⟩ := paid
    exact ⟨fun i => g (l i),fun i hi => ⟨(mem _ hi).2,_,(mem i hi).1,rfl⟩,
      fun i z hi hz h => inj _ _ hi hz (H.S.ways.inj _ _ (mem _ hi).1 (mem _ hz).1 h)⟩
  exact count_le (picks_join stock old (fun _ l r => l.2 r.2) (fun _ t => t.1) (fun _ t => t.1)) C.pool

theorem jam (C : Board G A P V F L p B h a b) (H : Frame G A P V F L j f e g)
    (ends : Ends f L a b) (ha : A a) (hb : A b) (bad : ¬Fit G A P V F L (j+1) a b)
    (pj : j≤p) (slack : j+2≤h) : (p-j)*(h-j)+j≤B := by
  obtain ⟨u,lim,q⟩ := measure (restrict_cov (range j).2 (Q:=Cost A f e j) (fun _ t => t.1))
  let Y := fun l => l<j ∧ F (g l)
  obtain ⟨w,_,wc⟩ := measure (restrict_cov (range j).2 (Q:=Y) (fun _ t => t.1))
  have rest := (show Count (u+(j-u)) (fun i => i<j) from by
    rw [show u+(j-u)=j by omega];exact range _).split q (fun _ t => t.1)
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
  have l := one_direction C H ends ha hb bad q.2 wc.1
  have z := one_direction C (rev H) flip ha hb bad cv wc.1
  have mx := Nat.mul_le_mul_right (h-j)
    (show 2*(p-j)+(j-w)≤(p-u)+(p-(j-u+w)) by omega)
  have mn := Nat.mul_le_mul_left (j-w) (show 2≤h-j by omega)
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc] at mx
  omega

#print axioms Track.jam
end WildCycles.Track
