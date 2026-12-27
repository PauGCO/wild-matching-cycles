import TurnXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}


theorem from_first (C : Board G A P V F L p B h a b)
    (H : Frame G A P V F L j f e g) (start : f 0=a) (last : f (L-1)=b)
    (ha : A a) (blocked : ¬Opened G A P V F L j b y)
    (hz : V z) (free : ¬Used g j z) (red : G.red y z) : F z := by
  apply Classical.byContradiction;intro lock
  obtain ⟨u,va,vb,hit⟩ := C.locked _ hz lock
  have all := (Count.row f H.S.row).closed C.size (by rintro _ ⟨l,h,rfl⟩;exact H.S.row.mem _ h)
  obtain ⟨l,hl,eql⟩ := all (mate z) (.inl u)
  have room : l+1<L := by
    by_cases w : l=L-1
    · rw [w] at eql;exact False.elim (vb (eql.symm.trans last))
    omega
  have al : A (f l) := eql.symm ▸ u
  have op : ¬Used e j l := by
    rintro ⟨x,hx,rfl⟩
    exact free ⟨_,hx,mate_inj (((H.paid x hx).1 al).trans eql)⟩
  have fit := rotate_first H (by rwa [start]) room op free
  rw [last,eql] at fit
  exact blocked ⟨_,_,.inl u,hz,red,hit,fit⟩

theorem terminal_bound (C : Board G A P V F L p B h a b)
    (H : Frame G A P V F L j f e g) (start : f 0=a) (last : f (L-1)=b)
    (ha : A a) (hb : A b) (bad : ¬Fit G A P V F L (j+1) a b)
    (ticket : t=0 ∨ (Picks (t+j) (fun v => V v ∧ G.red y v) ∧ ¬Opened G A P V F L j b y))
    (cost : Covered u (Cost A f e j)) (paid : Picks w (fun l => l<j ∧ F (g l))) :
    (p-u)*(h-j)+t+w≤B := by
  have ends : Ends f L a b := .inl ⟨start,last⟩
  rcases ticket with rfl|⟨rich,blocked⟩
  · rw [Nat.add_zero];exact one_direction C H ends ha hb bad cost paid
  have keys : Picks t (fun v => V v ∧ G.red y v ∧ ¬Used g j v) :=
    picks_mono (drop_set (p:=t) rich (used_cov g j) (by omega)) (Nat.le_refl _)
      (fun _ z => ⟨z.1.1,z.1.2,z.2⟩)
  have dis := disjoint_offers C H ends bad
  have ready := offers_ready C H ends ha hb cost
  have stock : Picks ((p-u)*(h-j)) (fun v => (F v ∧ ¬Used g j v) ∧ ¬G.red y v) := by
    apply distinct_supply ready (Offer G V f g j) (fun _ h => h.2) (fun _ _ h t => dis _ _ h.1 t.1)
    intro l hl z hz
    refine ⟨⟨open_only C H ends bad hl.1 hz,hz.2.2⟩,?_⟩
    intro hit
    have fit := rotate_first H (by rwa [start]) hl.1.1 hl.1.2.1 hz.2.2
    rw [last] at fit
    exact blocked ⟨_,_,H.S.row.mem l (by have := hl.1.1;omega),hz.1,hit,hz.2.1,fit⟩
  have both : Picks ((p-u)*(h-j)+t) (fun v => F v ∧ ¬Used g j v) :=
    picks_join stock keys (fun _ a b => a.2 b.2.1) (fun _ t => t.1)
      (fun _ t => ⟨from_first C H start last ha blocked t.1 t.2.2 t.2.1,t.2.2⟩)
  have old : Picks w (fun v => F v ∧ Used g j v) := by
    obtain ⟨l,mem,inj⟩ := paid
    exact ⟨fun i => g (l i),fun i hi => ⟨(mem _ hi).2,_,(mem i hi).1,rfl⟩,
      fun i z hi hz h => inj _ _ hi hz (H.S.ways.inj _ _ (mem _ hi).1 (mem _ hz).1 h)⟩
  exact count_le (picks_join both old (fun _ l r => l.2 r.2) (fun _ t => t.1) (fun _ t => t.1)) C.pool


theorem terminal_jam (C : Board G A P V F L p B h a b)
    (H : Frame G A P V F L j f e g) (start : f 0=a) (last : f (L-1)=b)
    (ha : A a) (hb : A b) (bad : ¬Fit G A P V F L (j+1) a b)
    (left : t=0 ∨ (Picks (t+j) (fun v => V v ∧ G.red x v) ∧ ¬Opened G A P V F L j b x))
    (right : s=0 ∨ (Picks (s+j) (fun v => V v ∧ G.red y v) ∧ ¬Opened G A P V F L j a y))
    (pj : j≤p) (slack : j+2≤h) : 2*((p-j)*(h-j)+j)+t+s≤2*B := by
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
  have C' : Board G A P V F L p B h b a := by
    refine ⟨C.size,C.stock,C.apart,C.pool,?_⟩
    intro v hv no
    obtain ⟨z,q,r,s⟩ := C.locked _ hv no;exact ⟨z,r,q,s⟩
  have back : ¬Fit G A P V F L (j+1) b a := by
    rintro ⟨r,s,t,h,u⟩;exact bad ⟨r,s,t,h,u.symm⟩
  have l := terminal_bound C H start last ha hb bad left q.2 wc.1
  have z := terminal_bound C' (rev H) (by simpa only [Nat.sub_zero] using last)
    (by simpa only [Nat.sub_self] using start) hb ha back right cv wc.1
  have mx := Nat.mul_le_mul_right (h-j)
    (show 2*(p-j)+(j-w)≤(p-u)+(p-(j-u+w)) by omega)
  have mn := Nat.mul_le_mul_left (j-w) (show 2≤h-j by omega)
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc] at mx
  omega

#print axioms Track.terminal_jam
end WildCycles.Track
