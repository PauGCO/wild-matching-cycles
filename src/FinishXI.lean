import RoutesXI
set_option autoImplicit false
set_option maxHeartbeats 6200000
namespace WildCycles.Folds
open Split Critical Degree
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}

variable {I : Nat → Prop} {F N : Nat → Nat → Prop} {e : Nat → Nat}

def Booked (G : Game n) (f g : Nat → Nat) (r j : Nat) :=
  ∀i,i<j → G.red (f (r+i)) (g i) ∧ G.red (f (r+i+1)) (mate (g i))

def Offer (G : Game n) (U P : Nat → Prop) (g : Nat → Nat) (j a b v : Nat) :=
  U v ∧ ¬P v ∧ ¬Back g j v ∧ G.red a v ∧ G.red b (turn g j v)

theorem assignment (B : Units G U A g j) (H : PrefixPath G U g j f q (2*r+q) P)
    (miss : ∀i,i<k → Covered D (fun v => U v ∧ ¬G.red (f i) v))
    (stock : Picks m U) (space : k+2*r+j+2*D≤m+1)
    (hq : q≤r) (room : r+j<k) (bk : Booked G f g r j) :
    ∃e,Row (fun _ => True) (k-1-q) e ∧
      (∀i,i<k-1-q → Offer G U P g j (f (q+i)) (f (q+i+1)) (e i)) ∧
      ∀v,Used g j v → P v ∨ Used e (k-1-q) v := by
  let L := k-1-q
  let E := fun i => r≤q+i ∧ q+i<r+j ∧ ¬P (g (q+i-r))
  let a := fun i => g (q+i-r)
  let R := fun i v => Offer G U P g j (f (q+i)) (f (q+i+1)) v ∧ (E i → a i=v)
  have ok : ∀i,i<L → E i → R i (a i) := by
    rintro i _ ⟨le,lt,no⟩
    have li : q+i-r<j := by omega
    have h := bk _ li
    rw [show r+(q+i-r)=q+i by omega] at h
    have front : Used g j (a i) := ⟨_,li,rfl⟩
    refine ⟨⟨(B.size.mem _ li).1,no,B.not_both front,h.1,?_⟩,fun _ => rfl⟩
    rw [show turn g j (a i)=mate (a i) from if_pos (Or.inl front : Double g j (a i))];exact h.2
  have inj : ∀i l,i<L → l<L → E i → E l → a i=a l → i=l := by
    rintro i l _ _ ⟨b,h,_⟩ ⟨c,w,_⟩ e
    have := B.size.inj (q+i-r) (q+l-r) (by omega) (by omega) e
    omega
  have free : ∀i,i<L → ¬E i → Picks L (R i) := by
    intro i hi un
    have ban := (H.2.2.1.2.add B.backs.2).add
      ((miss (q+i) (by unfold L at hi;omega)).add ((miss (q+i+1) (by unfold L at hi;omega)).map (turn g j)))
    apply picks_mono (drop_set (p:=L) stock ban (by unfold L;omega)) (Nat.le_refl _)
    rintro v ⟨u,h⟩
    have nb : ¬Back g j v := fun t => h (.inl (.inr t))
    refine ⟨⟨u,fun t => h (.inl (.inl ⟨t,nb⟩)),nb,?_,?_⟩,fun e => False.elim (un e)⟩
    · exact Classical.byContradiction (fun g => h (.inr (.inl ⟨u,g⟩)))
    exact Classical.byContradiction (fun e => h (.inr (.inr ⟨_,⟨B.valid u,e⟩,twice _ _ _⟩)))
  obtain ⟨e,row,good⟩ := finish_gaps R E a ok inj free
  refine ⟨e,row,fun i hi => (good _ hi).1,?_⟩
  rintro v ⟨l,hl,rfl⟩
  by_cases used : P (g l)
  · exact .inl used
  have len : r+l-q<L := by unfold L;omega
  have eq : q+(r+l-q)-r=l := by omega
  have why : E (r+l-q) := ⟨by omega,by omega,by rwa [eq]⟩
  have same := (good _ len).2 why
  unfold a at same;rw [eq] at same
  exact .inr ⟨_,len,same.symm⟩

theorem front_unique (ha : ¬Back g j a) (hb : ¬Back g j b) (e : Atom g j a b) : a=b := by
  rcases e with eq|rfl
  · exact eq.symm
  by_cases d : Double g j a
  · have v := (show Used g j a ∨ Back g j a from d).resolve_right ha
    rw [show turn g j a=mate a from if_pos d] at hb
    exact False.elim (hb (by unfold Back;rw [mate_back];exact v))
  exact (show turn g j a=a from if_neg d).symm


theorem advance (bx : ∀u,X u → u<n) (sep : Sep X U) (rf : Row X k f) (hi : i+1<k)
    (H : PrefixPath G U g j f i b P) (sub : ∀v,Q v → U v)
    (dis : Sep P Q) (stable : Stable g j Q) (cost : Count 1 (Paid g j Q))
    (span : Span G Q (f i) (f (i+1))) :
    PrefixPath G U g j f (i+1) (b+1) (fun v => P v ∨ Q v) := by
  refine ⟨fun v h => h.elim (H.1 _) (sub _),stable_add H.2.1 stable,
    paid_add H.2.2.1 cost dis,?_⟩
  obtain ⟨_,_,p,l,r⟩ := span
  have away : Sep (fun v => Used f (i+1) v ∨ P v) Q := by
    rintro u (⟨a,h,rfl⟩|u) t
    · exact sep _ (rf.mem _ (by omega)) (sub _ t)
    exact dis _ u t
  have last : Sep (fun v => (Used f (i+1) v ∨ P v) ∨ Q v)
      (fun v => v=f (i+1)) := by
    rintro u h rfl
    rcases h with (⟨l,hl,e⟩|e)|e
    · have := rf.inj l _ (by omega) hi e;omega
    · exact sep _ (rf.mem _ hi) (H.1 _ e)
    exact sep _ (rf.mem _ hi) (sub _ e)
  have all := (H.2.2.2.link p away l).link (Trace.one (bx _ (rf.mem _ hi))) last (G.rsymm _ _ r)
  apply all.change
  intro v;constructor
  · rintro (((⟨j,h,e⟩|e)|e)|e)
    · exact .inl ⟨j,by omega,e⟩
    · exact .inr (.inl e)
    · exact .inr (.inr e)
    exact .inl ⟨i+1,by omega,e.symm⟩
  rintro (⟨j,h,e⟩|e|e)
  · by_cases eq : j=i+1
    · exact .inr (eq ▸ e.symm)
    exact .inl (.inl (.inl ⟨j,by omega,e⟩))
  · exact .inl (.inl (.inr e))
  exact .inl (.inr e)

theorem fill (B : Units G U A g j) (H : PrefixPath G U g j f q b P)
    (bx : ∀u,X u → u<n) (sep : Sep X U) (rf : Row X k f) (hq : q<k)
    (re : Row (fun _ => True) (k-1-q) e)
    (ok : ∀i,i<k-1-q → Offer G U P g j (f (q+i)) (f (q+i+1)) (e i))
    (li : i≤k-1-q) :
    PrefixPath G U g j f (q+i) (b+i) (fun u => P u ∨ Many (fun h => Atom g j (e h)) i u) := by
  induction i with
  | zero =>
    have eq : (fun u => P u ∨ Many (fun h => Atom g j (e h)) 0 u) = P := by
      funext v;apply propext
      exact ⟨by rintro (h|⟨l,h,_⟩);exact h;omega,Or.inl⟩
    rw [eq];exact H
  | succ i ih =>
    have a := ok i (by omega)
    have dis : Sep (fun u => P u ∨ Many (fun h => Atom g j (e h)) i u) (Atom g j (e i)) := by
      rintro u (h|⟨l,h,t⟩) s
      · exact away_atom H.2.1 a.2.1 _ h s
      have v := front_unique (ok l (by omega)).2.2.1 a.2.2.1 (atom_trans t (atom_symm s))
      have := re.inj l i (by omega) (by omega) v
      omega
    have result := advance bx sep rf (by omega) (ih (by omega)) (B.atom_inside a.1) dis
      (atom_stable _ _ _) (B.unit_cost _) ⟨_,_,B.walk a.1,a.2.2.2⟩
    rw [many_step]
    simpa only [or_assoc] using result

theorem folded_cycle (B : Units G U A g j) (ac : Count r A) (pos : 0<r)
    (en : Supply G U A f k (2*r+j))
    (bx : ∀u,X u → u<n) (sep : Sep X U) (rf : Row X k f)
    (miss : ∀i,i<k → Covered D (fun v => U v ∧ ¬G.red (f i) v))
    (stock : Picks m U) (space : k+2*r+j+2*D≤m+1)
    (room : r+j<k) (bk : Booked G f g r j)
    (last : Common G U (k+2*r+j) (f (k-1)) (f 0)) :
    Has n (2*k+(2*r+j)) G.red := by
  obtain ⟨q,P,hq,H⟩ := best_paths B ac pos en (by omega) bx sep rf
  obtain ⟨e,re,ok,done⟩ := assignment B H miss stock space hq room bk
  let T := fun u => P u ∨ Many (fun h => Atom g j (e h)) (k-1-q) u
  have K : PrefixPath G U g j f (k-1) (2*r+(k-1)) T := by
    have z := fill B H bx sep rf (by omega) re ok (Nat.le_refl _)
    rw [show q+(k-1-q)=k-1 by omega,show 2*r+q+(k-1-q)=2*r+(k-1) by omega] at z
    exact z
  have all : ∀v,Back g j v → T v := by
    intro v h
    have u : T (mate v) := by
      rcases done _ h with x|⟨i,hi,t⟩
      · exact .inl x
      exact .inr ⟨_,hi,.inl t.symm⟩
    have hv := K.2.1 _ u
    rw [show turn g j (mate v)=mate (mate v) from if_pos (Or.inl h : Double g j (mate v)),
        mate_back] at hv
    exact hv
  have raw := B.raw K.2.2.1 all
  have away : Sep (Used f k) T := by
    rintro v ⟨i,h,rfl⟩ t
    exact sep _ (rf.mem _ h) (K.1 _ t)
  have size := (Count.row f rf).sum raw away
  have path := K.2.2.2
  rw [show k-1+1=k by omega] at path
  obtain ⟨v,⟨hv,lv,rv⟩,free⟩ := has_extra last raw.2 (by omega)
  have endp : Sep (fun u => Used f k u ∨ T u) (fun u => u=v) := by
    rintro _ (⟨i,h,rfl⟩|t) eq
    · exact sep _ (rf.mem _ h) (eq.symm ▸ hv)
    exact free (eq ▸ t)
  have sol := (path.arc size.1 size.2).join
    (Arc.one (G:=G) (P:=fun u => u=v) (B.bd _ hv) rfl) endp lv
  rw [show 2*k+(2*r+j)=k+(2*r+(k-1)+j)+1 by omega]
  exact sol.close (by omega) (G.rsymm _ _ rv)

#print axioms Folds.folded_cycle
end WildCycles.Folds
