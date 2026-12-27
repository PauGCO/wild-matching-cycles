import Incoming
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace WildCycles.Degree
open Split Critical
variable {n m k i j x y z u v s t a b d r p q w L D h : Nat} {G : Game n}
variable {P Q X A V : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}

variable {c0 b0 l : Nat} {e : Nat → Nat}

def Trace (G : Game n) (P : Nat → Prop) (a b : Nat) :=
  ∃l, Arc G P l a b ∧ Covered l P

theorem Trace.one (ha : a<n) : Trace G (fun u => u=a) a a :=
  ⟨1,Arc.one ha rfl,one_cover _⟩

theorem Trace.link (f : Trace G P a x) (g : Trace G Q y b)
    (sep : Sep P Q) (edge : G.red x y) :
    Trace G (fun u => P u ∨ Q u) a b := by
  obtain ⟨_,l,r⟩ := f
  obtain ⟨_,s,t⟩ := g
  exact ⟨_,l.join s sep edge,r.add t⟩

theorem Trace.change (old : Trace G P a b) (same : ∀u,P u ↔ Q u) :
    Trace G Q a b := by
  rwa [show Q=P from funext (fun x => propext (same x).symm)]

theorem Trace.arc (T : Trace G P a b) (size : Picks l P) (bound : Covered l P) :
    Arc G P l a b := by
  obtain ⟨i,arc,cv⟩ := T
  have eq : i=l := by
    rcases Nat.lt_trichotomy i l with small|eq|large
    · obtain ⟨_,h,t⟩ := has_extra size cv small
      exact False.elim (t h)
    · exact eq
    obtain ⟨_,g,row,_⟩ := arc
    obtain ⟨_,h,t⟩ := has_extra (show Picks i P from ⟨g,row.mem,row.inj⟩) bound large
    exact False.elim (t h)
  exact eq ▸ arc

def SegmentSet (f e g : Nat → Nat) (p i a : Nat) :=
  Used f (i+1) a ∨ ∃j,j<p ∧ e j<i ∧ g j=a

theorem follow (S : Pack G A V D p f e g) (ba : ∀a,A a → a<n) (bv : ∀a,V a → a<n)
    (sep : Sep A V)
    (edge : ∀i,i+1<D → ¬Used e p i → G.red (f i) (f (i+1))) (hi : i<D) :
    Trace G (SegmentSet f e g p i) (f 0) (f i) := by
  induction i with
  | zero =>
    apply (Trace.one (G:=G) (ba _ (S.row.mem _ hi))).change
    intro w
    constructor
    · intro h;exact .inl ⟨0,by decide,h.symm⟩
    rintro (⟨j,hj,rfl⟩|⟨_,_,u,_⟩)
    · rw [show j=0 by omega]
    omega
  | succ i ih =>
    have prev := ih (by omega)
    have more := Trace.one (G:=G) (ba _ (S.row.mem _ hi))
    have off : Sep (SegmentSet f e g p i) (fun u => u=f (i+1)) := by
      rintro _ (⟨j,hj,rfl⟩|⟨j,hj,_,rfl⟩) eq
      · have := S.row.inj j (i+1) (by omega) hi eq;omega
      exact sep.ne (S.row.mem _ hi) (S.ways.mem _ hj) eq.symm
    by_cases h : Used e p i
    · obtain ⟨j,hj,t⟩ := h
      have gap := Trace.one (G:=G) (bv _ (S.ways.mem _ hj))
      have left : Sep (SegmentSet f e g p i) (fun u => u=g j) := by
        rintro _ (⟨b,hb,rfl⟩|⟨b,hb,l,rfl⟩) eq
        · exact sep.ne (S.row.mem b (by omega)) (S.ways.mem _ hj) eq
        rw [S.ways.inj _ _ hb hj eq] at l;omega
      have right : Sep (fun v => SegmentSet f e g p i v ∨ v=g j)
          (fun v => v=f (i+1)) := by
        rintro v (h|h) b
        · exact off v h b
        exact sep.ne (S.row.mem _ hi) (S.ways.mem _ hj) (b.symm.trans h)
      have edges := S.edge j hj
      rw [t] at edges
      apply ((prev.link gap left edges.1).link more right (G.rsymm _ _ edges.2)).change
      intro v
      constructor
      · rintro (((⟨b,hb,eq⟩|⟨b,hb,l,eq⟩)|eq)|eq)
        · exact .inl ⟨_,by omega,eq⟩
        · exact .inr ⟨_,hb,by omega,eq⟩
        · exact .inr ⟨_,hj,by omega,eq.symm⟩
        exact .inl ⟨i+1,by omega,eq.symm⟩
      rintro (⟨b,hb,eq⟩|⟨b,hb,l,eq⟩)
      · by_cases s : b=i+1
        · subst b;exact .inr eq.symm
        exact .inl (.inl (.inl ⟨_,by omega,eq⟩))
      by_cases same : e b=i
      · have := S.gaps.inj b j hb hj (same.trans t.symm)
        subst b;exact .inl (.inr eq.symm)
      exact .inl (.inl (.inr ⟨_,hb,by omega,eq⟩))
    apply (prev.link more off (edge i hi h)).change
    intro v
    constructor
    · rintro ((⟨b,hb,eq⟩|⟨b,hb,l,eq⟩)|eq)
      · exact .inl ⟨_,by omega,eq⟩
      · exact .inr ⟨_,hb,by omega,eq⟩
      exact .inl ⟨i+1,by omega,eq.symm⟩
    rintro (⟨b,hb,eq⟩|⟨b,hb,l,eq⟩)
    · by_cases s : b=i+1
      · subst b;exact .inr eq.symm
      exact .inl (.inl ⟨_,by omega,eq⟩)
    have ne : e b≠i := fun u => h ⟨_,hb,u⟩
    exact .inl (.inr ⟨_,hb,by omega,eq⟩)

theorem chain (S : Pack G A V D p f e g) (ba : ∀a,A a → a<n) (bv : ∀a,V a → a<n)
    (sep : Sep A V)
    (edge : ∀i,i+1<D → ¬Used e p i → G.red (f i) (f (i+1))) (pos : 0<D) :
    Arc G (fun v => A v ∨ Used g p v) (D+p) (f 0) (f (D-1)) := by
  have used : Trace G (fun v => Used f D v ∨ Used g p v) (f 0) (f (D-1)) := by
    apply (follow (i:=D-1) S ba bv sep edge (by omega)).change
    intro v;unfold SegmentSet
    rw [show D-1+1=D by omega]
    constructor
    · rintro (h|⟨j,hj,_,eq⟩)
      · exact .inl h
      exact .inr ⟨_,hj,eq⟩
    rintro (h|⟨j,hj,eq⟩)
    · exact .inl h
    have := S.gaps.mem _ hj
    exact .inr ⟨_,hj,by omega,eq⟩
  have apart : Sep (Used f D) (Used g p) := by
    rintro _ ⟨i,hi,rfl⟩ ⟨j,hj,eq⟩;exact sep.ne (S.row.mem _ hi) (S.ways.mem _ hj) eq.symm
  have pool := (used_cov f D).add (used_cov g p)
  have size := picks_join (W:=fun v => Used f D v ∨ Used g p v)
    ⟨f,fun _ h => ⟨_,h,rfl⟩,S.row.inj⟩ ⟨g,fun _ h => ⟨_,h,rfl⟩,S.ways.inj⟩
    apart (fun _ h => .inl h) (fun _ h => .inr h)
  obtain ⟨l,u,row,t⟩ := used.arc size pool
  exact ⟨l,u,row.mapPred (by rintro _ (⟨i,hi,rfl⟩|h);exact .inl (S.row.mem _ hi);exact .inr h),t⟩

#print axioms Degree.chain
end WildCycles.Degree
