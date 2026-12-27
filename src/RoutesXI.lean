import PrivateXI
set_option autoImplicit false
set_option maxHeartbeats 6200000
namespace WildCycles.Folds
open Split Critical Degree
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}

variable {I : Nat → Prop} {F N : Nat → Nat → Prop} {e : Nat → Nat}

def Supply (G : Game n) (U A : Nat → Prop) (f : Nat → Nat) (k d : Nat) :=
  ∀x,A x → ∀i,i<k → ∃h b,Picks h (fun v => U v ∧ x≠v ∧ G.red x v) ∧
    Covered b (fun v => U v ∧ ¬G.red (f i) v) ∧ d+b+(if i=0 then 1 else 0)≤h+1

def Span (G : Game n) (P : Nat → Prop) (a b : Nat) :=
  ∃x y,Trace G P x y ∧ G.red a x ∧ G.red b y

def Route (G : Game n) (U A I S : Nat → Prop) (F : Nat → Nat → Prop)
    (g : Nat → Nat) (j i a b : Nat) (P : Nat → Prop) :=
  (∀v,P v → ∃x z,Tip G A (F i) x ∧ ∃u,OptionAt G U A I S F g j i x z u ∧ Atom g j u v) ∧
  Stable g j P ∧ Count 2 (Paid g j P) ∧ Span G (fun v => F i v ∨ P v) a b

theorem make_route (B : Units G U A g j) (H : Forest G U A g j r t I S F)
    (stop : Stopped G U A g j I S F) (hi : I i) (en : Supply G U A f k (2*r+j))
    (hl : l<r-t) (lim : r<k) :
    ∃P,Route G U A I S F g j i (f l) (f (l+1)) P := by
  obtain ⟨x,ax,y,ay,tr⟩ := H.paths i hi
  have a : Tip G A (F i) x := ⟨ax,y,ay,tr⟩
  have b : Tip G A (F i) y := ⟨ay,x,ax,Trace.back tr⟩
  obtain ⟨_,_,rich,miss,num⟩ := en x ax l (by omega)
  obtain ⟨_,_,rich',miss',num'⟩ := en y ay (l+1) (by omega)
  obtain ⟨P,ps,po,pu⟩ := private_offers (p:=2) B H stop hi a rich miss (by split at num <;> omega)
  obtain ⟨Q,qs,qo,_⟩ := private_offers (p:=1) B H stop hi b rich' miss' (by omega)
  obtain ⟨w,hw⟩ := first_at qs (by omega)
  obtain ⟨v,hv,free⟩ : ∃v,P v ∧ ¬Atom g j v w := by
    obtain ⟨v,u,hv,hu,ne⟩ := two_points ps (by omega)
    by_cases h : Atom g j v w
    · exact ⟨u,hu,fun e => ne (pu _ _ hv hu (atom_trans h (atom_symm e)))⟩
    exact ⟨v,hv,h⟩
  have vv := po _ hv
  have ww := qo _ hw
  have dis := atom_sep free
  let T := fun u => Atom g j v u ∨ Atom g j w u
  have ins : ∀u,F i u → S u := fun u h => (H.union _).2 ⟨i,hi,h⟩
  have av := away_atom H.stable vv.2.1
  have aw := away_atom H.stable ww.2.1
  have xtr := (Trace.back (B.walk vv.1)).link tr
    (fun u h t => av _ (ins _ t) h) (G.rsymm _ _ vv.2.2.1)
  have last : Sep (fun u => Atom g j v u ∨ F i u) (Atom g j w) := by
    rintro u (e|e) h
    · exact dis _ e h
    exact aw _ (ins _ e) h
  have both := xtr.link (B.walk ww.1) last ww.2.2.1
  refine ⟨T,?_,stable_add (atom_stable _ _ _) (atom_stable _ _ _),
    paid_add (B.unit_cost _) (B.unit_cost _) dis,_,_,?_,vv.2.2.2.1,ww.2.2.2.1⟩
  · rintro u (e|e)
    · exact ⟨_,_,a,_,vv,e⟩
    exact ⟨_,_,b,_,ww,e⟩
  apply both.change
  intro u;unfold T
  simp only [or_left_comm,or_comm]

def Many (N : Nat → Nat → Prop) (l v : Nat) := ∃i,i<l ∧ N i v

theorem many_step (N : Nat → Nat → Prop) (l : Nat) :
    Many N (l+1) = fun v => Many N l v ∨ N l v := by
  funext v;apply propext
  constructor
  · rintro ⟨i,hi,h⟩
    by_cases e : i=l
    · exact .inr (e ▸ h)
    exact .inl ⟨i,by omega,h⟩
  rintro (⟨i,hi,h⟩|h)
  · exact ⟨i,by omega,h⟩
  exact ⟨l,by omega,h⟩

theorem size_many (dis : ∀i l,i<q → l<q → i≠l → Sep (N i) (N l))
    (cost : ∀i,i<q → Count b (Paid g j (N i))) :
    Count (b*q) (Paid g j (Many N q)) := by
  induction q with
  | zero =>
    exact ⟨⟨id,by intro i hi;omega,by intro i hi;omega⟩,id,by rintro _ ⟨⟨i,h,_⟩,_⟩;omega⟩
  | succ q ih =>
    rw [many_step,Nat.mul_succ]
    apply paid_add (ih (fun _ _ h t => dis _ _ (by omega) (by omega))
      (fun _ h => cost _ (by omega))) (cost q (by omega))
    rintro u ⟨i,h,t⟩
    exact dis i q (by omega) (by omega) (by omega) u t


def PrefixPath (G : Game n) (U : Nat → Prop) (g : Nat → Nat) (j : Nat)
    (f : Nat → Nat) (q b : Nat) (P : Nat → Prop) :=
  (∀v,P v → U v) ∧ Stable g j P ∧ Count b (Paid g j P) ∧
  Trace G (fun v => Used f (q+1) v ∨ P v) (f 0) (f q)

theorem run_spans (bx : ∀u,X u → u<n) (sep : Sep X U) (rf : Row X k f) (lim : q<k)
    (inside : ∀i,i<q → ∀v,N i v → U v)
    (paths : ∀i,i<q → Span G (N i) (f i) (f (i+1)))
    (dis : ∀i l,i<q → l<q → i≠l → Sep (N i) (N l)) :
    Trace G (fun v => Used f (q+1) v ∨ Many N q v) (f 0) (f q) := by
  induction q with
  | zero =>
    apply (Trace.one (G:=G) (bx _ (rf.mem _ lim))).change
    intro v
    refine ⟨fun h => .inl ⟨0,by omega,h.symm⟩,?_⟩
    rintro (⟨i,hi,e⟩|⟨i,hi,_⟩)
    · rwa [show i=0 by omega,eq_comm] at e
    omega
  | succ q ih =>
    have prev := ih (by omega) (fun i h => inside i (by omega))
      (fun i h => paths i (by omega)) (fun i l h p => dis i l (by omega) (by omega))
    obtain ⟨x,y,p,l,r⟩ := paths q (by omega)
    have away : Sep (fun v => Used f (q+1) v ∨ Many N q v) (N q) := by
      rintro u (⟨i,h,rfl⟩|⟨i,h,e⟩) t
      · exact sep _ (rf.mem _ (by omega)) (inside q (by omega) _ t)
      exact dis i q (by omega) (by omega) (by omega) _ e t
    have last : Sep (fun v => (Used f (q+1) v ∨ Many N q v) ∨ N q v)
        (fun v => v=f (q+1)) := by
      rintro u h rfl
      rcases h with (⟨i,hi,e⟩|⟨i,hi,e⟩)|e
      · have := rf.inj i _ (by omega) lim e;omega
      · exact sep _ (rf.mem _ lim) (inside i (by omega) _ e)
      exact sep _ (rf.mem _ lim) (inside q (by omega) _ e)
    have all := (prev.link p away l).link (Trace.one (bx _ (rf.mem _ lim))) last (G.rsymm _ _ r)
    rw [many_step]
    apply all.change
    intro v;constructor
    · rintro (((⟨i,h,e⟩|e)|e)|e)
      · exact .inl ⟨i,by omega,e⟩
      · exact .inr (.inl e)
      · exact .inr (.inr e)
      exact .inl ⟨q+1,by omega,e.symm⟩
    rintro (⟨i,h,e⟩|e|e)
    · by_cases eq : i=q+1
      · exact .inr (eq ▸ e.symm)
      exact .inl (.inl (.inl ⟨i,by omega,e⟩))
    · exact .inl (.inl (.inr e))
    exact .inl (.inr e)

theorem best_paths (B : Units G U A g j) (ac : Count r A) (pos : 0<r)
    (en : Supply G U A f k (2*r+j)) (lim : r<k)
    (bx : ∀u,X u → u<n) (sep : Sep X U) (rf : Row X k f) :
    ∃q P,q≤r ∧ PrefixPath G U g j f q (2*r+q) P := by
  obtain ⟨t,I,S,F,H,stop⟩ := halt B ac pos
  let q := r-t
  obtain ⟨e,mem,inj⟩ := H.roots.1
  have full : ∀v,I v → Used e q v :=
    (Count.row e (show Row I q e from ⟨mem,inj⟩)).closed H.roots
      (by rintro _ ⟨i,h,rfl⟩;exact mem i h)
  have ex := fun i (h : i<q) => make_route B H stop (mem i h) en h lim
  let N := fun i => if h : i<q then Classical.choose (ex i h) else fun _ => False
  have ok : ∀i,i<q → Route G U A I S F g j (e i) (f i) (f (i+1)) (N i) := by
    intro i hi;unfold N;rw [dif_pos hi];exact Classical.choose_spec (ex _ hi)
  have safe : ∀i,i<q → ∀v,N i v → U v ∧ ¬S v := by
    intro i hi v hv
    obtain ⟨_,_,_,_,o,a⟩ := (ok _ hi).1 _ hv
    exact ⟨B.atom_inside o.1 _ a,fun h => away_atom H.stable o.2.1 _ h a⟩
  have dis : ∀i l,i<q → l<q → i≠l → Sep (N i) (N l) := by
    intro i l hi hl ne v a b
    obtain ⟨_,_,x,_,u,c⟩ := (ok _ hi).1 _ a
    obtain ⟨_,_,y,_,w,d⟩ := (ok _ hl).1 _ b
    exact private_sep stop (mem _ hi) (mem _ hl) (fun h => ne (inj _ _ hi hl h)) x y u w v c d
  have cost := size_many dis (fun i h => (ok i h).2.2.1)
  have sub : ∀i,i<q → ∀v,F (e i) v → S v :=
    fun i hi v a => (H.union _).2 ⟨_,mem _ hi,a⟩
  let T := fun i v => F (e i) v ∨ N i v
  have dv : ∀i l,i<q → l<q → i≠l → Sep (T i) (T l) := by
    rintro i l hi hl ne v (u|u) (w|w)
    · exact H.disjoint _ _ (mem _ hi) (mem _ hl) (fun h => ne (inj _ _ hi hl h)) _ u w
    · exact (safe _ hl _ w).2 (sub _ hi _ u)
    · exact (safe _ hi _ u).2 (sub _ hl _ w)
    exact dis i l hi hl ne _ u w
  have ins : ∀i,i<q → ∀v,T i v → U v :=
    fun i h v a => a.elim (fun t => H.within _ (sub i h v t)) (fun t => (safe i h v t).1)
  have long := run_spans bx sep rf (by unfold q;omega) ins (fun i h => (ok _ h).2.2.2) dv
  have apart : Sep S (Many N q) := by
    rintro v hv ⟨i,h,e⟩;exact (safe _ h _ e).2 hv
  refine ⟨q,fun v => S v ∨ Many N q v,by unfold q;omega,?_,stable_add H.stable ?_,?_,?_⟩
  · rintro v (h|⟨i,h,e⟩)
    · exact H.within _ h
    exact (safe _ h _ e).1
  · rintro v ⟨i,h,e⟩;exact ⟨_,h,(ok _ h).2.1 _ e⟩
  · rw [show 2*r+q=r+t+2*q by have := H.pos;unfold q;omega]
    exact paid_add H.paid cost apart
  apply long.change
  intro v;apply or_congr_right
  constructor
  · rintro ⟨i,h,e|e⟩
    · exact .inl (sub _ h _ e)
    exact .inr ⟨_,h,e⟩
  rintro (s|⟨i,h,w⟩)
  · obtain ⟨l,hl,e⟩ := (H.union _).1 s
    obtain ⟨i,h,rfl⟩ := full _ hl
    exact ⟨_,h,.inl e⟩
  exact ⟨_,h,.inr w⟩

#print axioms Folds.best_paths
end WildCycles.Folds
