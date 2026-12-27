import QuotaXVI
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace WildCycles.Finish
open Split
variable {n b c a j k i l u v x y z f g e r w B : Nat} {G : Game n}
  {p q s h t : List Nat} {P V J Y : Nat → Prop} {R : Adj}

def FreeR (G : Game n) (V : Nat → Prop) (t : List Nat) (x v : Nat) :=
   V v ∧ v∉t ∧ G.red x v
def Plain (V J : Nat → Prop) (t : List Nat) (v : Nat) := V v ∧ v∉t ∧ ¬J v
def DegreeV (G : Game n) (V : Nat → Prop) (x k : Nat) :=
   Picks k (fun v => V v ∧ G.red x v)

/-- V excludes any already booked exceptional assignments, and B is an
upper bound on the number of unpaired-to-anchor positions in V. -/
structure Stage (G : Game n) (P V J : Nat → Prop) (p t : List Nat)
    (B b a c : Nat) : Prop where
  crew : Crew G P V J (t++p) b a c
  simple : (t++p).Nodup
  positions : ∀u∈t,V u
  ordinary : ∀u∈p,P u
  size : b+t.length=p.length+a
  paid : a≤t.length
  slack : t.length≤B+a
  left : Covered (B+a-t.length) (Plain V J t)

def Attain (G : Game n) (P V J : Nat → Prop) (p : List Nat) (B i : Nat) :=
   ∃t b a c, t.length=i ∧ Stage G P V J p t B b a c

theorem Crew.bases (G : Game n) (V J : Nat → Prop) (ord : ∀u∈p,P u) :
    Crew G P V J p p.length 0 0 := by
  induction p with
  | nil => exact .nil
  | cons x l ih =>
    exact .push (Rod.base G V J (ord _ (by simp))) (ih (fun u h => ord _ (by simp [h])))

theorem beginStage (G : Game n) (nd : p.Nodup) (ord : ∀u∈p,P u)
    (cap : Covered B (fun v => V v ∧ ¬J v)) :
    Attain G P V J p B 0 := by
  exact ⟨[],p.length,0,0,rfl,Crew.bases G V J ord,nd,by simp,ord,rfl,Nat.zero_le _,
     Nat.zero_le _,restrict_cov cap (fun _ z => ⟨z.1,z.2.2⟩)⟩

theorem cutCover (cap : Covered k V) (xv : V x) (le : k≤l+1)
    (sub : ∀u,Y u → V u ∧ u≠x) : Covered l Y := by
  apply (pick_or_cover l _).resolve_left;intro h
  have one : Picks 1 (fun z => z=x) := ⟨fun _ => x,fun _ _ => rfl,by intro i j hi hj;omega⟩
  have all := picks_join (W:=V) one h (by rintro _ rfl y;exact (sub _ y).2 rfl)
    (by rintro _ rfl;exact xv) (fun u a => (sub u a).1)
  obtain ⟨_,u,f⟩ := has_extra all cap (by omega)
  exact f u

theorem Stage.alt (st : Stage G P V J p t B b a c) (h : Crew G P V J (t++p) b a i) :
    Stage G P V J p t B b a i := {st with crew:=h}

theorem Stage.augment (st : Stage G P V J p t B b a c) (sep : Sep P V)
    (vz : V z) (fresh : z∉t)
    (next : (J z ∧ ∃d,Crew G P V J (z::(t++p)) b (a+1) d) ∨
      (¬J z ∧ ∃d l,b=l+1 ∧ Crew G P V J (z::(t++p)) l a d)) :
    Attain G P V J p B (t.length+1) := by
  have nd : (z::(t++p)).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,st.simple⟩
    exact fun h => (List.mem_append.mp h).elim fresh (fun g => sep _ (st.ordinary _ g) vz)
  have vs : ∀v∈z::t,V v := by
    intro v h
    rcases List.mem_cons.mp h with rfl|e
    · exact vz
    exact st.positions _ e
  have sub : ∀u,Plain V J (z::t) u → Plain V J t u ∧ u≠z := by
    rintro u ⟨g,f,h⟩
    exact ⟨⟨g,fun a => f (by simp [a]),h⟩,fun e => f (by simp [e])⟩
  have len := st.size
  have pd := st.paid
  have lim := st.slack
  rcases next with ⟨_,d,h⟩|⟨neg,d,l,eq,h⟩
  · refine ⟨z::t,b,a+1,d,rfl,h,nd,vs,st.ordinary,by simp;omega,by simp;omega,by simp;omega,?_⟩
    rw [show B+(a+1)-(z::t).length=B+a-t.length by simp;omega]
    exact restrict_cov st.left (fun u e => (sub _ e).1)
  have good : Plain V J t z := ⟨vz,fresh,neg⟩
  have ge : 0<B+a-t.length := by
    obtain ⟨f,cov⟩ := st.left
    obtain ⟨i,hi,_⟩ := cov _ good
    omega
  exact ⟨z::t,l,a,d,rfl,h,nd,vs,st.ordinary,by simp;omega,by simp;omega,by simp;omega,
    cutCover st.left good (by simp;omega) sub⟩

theorem Stage.unmatched (st : Stage G P V J p t B b a c) (sep : Sep P V)
    (stop : ¬ Attain G P V J p B (t.length+1))
    (l : Lead G P V J (t++p) b a c x j) (hit : FreeR G V t x z) : Plain V J t z := by
  refine ⟨hit.1,hit.2.1,fun jz => stop (st.augment sep hit.1 hit.2.1 ?_)⟩
  exact .inl ⟨jz,l.install hit.1 jz hit.2.2⟩

theorem Stage.noJoin (st : Stage G P V J p t B b a c) (sep : Sep P V)
    (stop : ¬ Attain G P V J p B (t.length+1))
    (prop : ∀{x y z},x≠y → R x z → R y z → Plain V J t z) :
    Block G P V J R (t++p) b a := by
  intro x y z d l ne h e eq crew
  have vz := prop ne h e
  exact stop (st.augment sep vz.1 vz.2.1 (.inr ⟨vz.2.2,d,l,eq,crew⟩))


/-- Only use contacts which are not already attachable. -/
def OpenR (G : Game n) (V J : Nat → Prop) (t : List Nat) (x v : Nat) :=
   Plain V J t v ∧ G.red x v

theorem Stage.block (st : Stage G P V J p t B b a c) (sep : Sep P V)
    (stop : ¬ Attain G P V J p B (t.length+1)) :
    Block G P V J (OpenR G V J t) (t++p) b a :=
  fun ne h e eq crew => st.noJoin (R:=OpenR G V J t) sep stop (fun _ v _ => v.1) ne h e eq crew

theorem sharedOpen : Shared G P V (OpenR G V J t) :=
  fun _ _ _ a b => ⟨a.1.1,a.2,b.2⟩

theorem Stage.visible (st : Stage G P V J p t B b a c) (sep : Sep P V)
    (stop : ¬ Attain G P V J p B (t.length+1))
    (l : Lead G P V J (t++p) b a c x j) (many : Picks k (FreeR G V t x)) :
    Picks k (OpenR G V J t x) :=
  picks_mono many (Nat.le_refl _) (fun _ v => ⟨st.unmatched sep stop l v,v.2.2⟩)

theorem DegreeV.left (deg : DegreeV G V x w) (le : t.length+k≤w) :
    Picks k (FreeR G V t x) :=
  picks_mono (drop_set deg (coverList t) le) (Nat.le_refl _) (fun _ h => ⟨h.1.1,h.2,h.1.2⟩)

theorem DegreeV.extra (deg : DegreeV G V x w) (extra : Picks i (fun z => z∈t ∧ ¬G.red x z))
    (le : t.length+k≤w+i) : Picks k (FreeR G V t x) := by
  have all := picks_join (W:=fun z => (V z ∧ G.red x z) ∨ z∈t)
    deg extra (fun _ r e => e.2 r.2) (fun _ r => .inl r) (fun _ r => .inr r.1)
  apply picks_mono (drop_set all (coverList t) le) (Nat.le_refl _)
  intro z h
  have l := h.1.resolve_right h.2
  exact ⟨l.1,h.2,l.2⟩

#print axioms Finish.Stage.augment
#print axioms Finish.Stage.unmatched
#print axioms Finish.Stage.block
#print axioms Finish.DegreeV.extra
end WildCycles.Finish
