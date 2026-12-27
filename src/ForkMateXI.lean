import BalancedXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

def RedBlock (G : Game n) (P : Nat → Prop) (D : Nat) : Prop :=
  Picks D P ∧ (∀u,P u → u<n) ∧ (∀u v,P u → P v → u≠v → ¬G.blue u v)

theorem one_bridge (aP : RedBlock G P D) (aQ : RedBlock G Q D)
    (pq : Sep P Q) (size : n=4*D) (xx : x<n)
    (out : ¬(P x ∨ Q x)) (exclude : ¬(P (mate x) ∨ Q (mate x))) :
    ∃u v,P u ∧ Q v ∧ Wild u v := by
  apply Classical.byContradiction;intro no
  let T := fun u => P u ∨ Q u
  let Z := fun u => T (mate u)
  have pick : Picks (D+D) T := picks_join aP.1 aQ.1 pq (fun _ => Or.inl) (fun _ => Or.inr)
  have other : Picks (D+D) Z := by
    obtain ⟨f,h,r⟩ := pick
    refine ⟨fun i => mate (f i),?_,fun i j a b e => r _ _ a b (mate_inj e)⟩
    intro i hi;unfold Z;rw [mate_back];exact h _ hi
  have bd : ∀u,T u → u<n := fun _ q => q.elim (aP.2.1 _) (aQ.2.1 _)
  have mz : ∀u,Z u → u<n := by
    intro u t;have h := bd _ t;unfold mate at h;split at h <;> omega
  have sep : Sep T Z := by
    intro u h t
    have e := (G.pair (bd _ h) (bd _ t) (has_mate u)).2
    rcases h with p|q <;> rcases t with p'|q'
    · exact aP.2.2 _ _ p p' (has_mate u).2 e
    · exact no ⟨_,_,p,q',has_mate u⟩
    · exact no ⟨_,_,p',q,(has_mate u).symm⟩
    exact aQ.2.2 _ _ q q' (has_mate u).2 e
  have both := picks_join (W:=fun u => T u ∨ Z u) pick other sep (fun _ => Or.inl) (fun _ => Or.inr)
  have cov : Covered n (fun u => u<n) := ⟨id,fun i hi => ⟨i,hi,rfl⟩⟩
  rw [show D+D+(D+D)=n by omega] at both
  exact (all_if_full both (fun _ t => t.elim (bd _) (mz _)) cov xx).elim out exclude

theorem block_walk (cP : RedBlock G P D) (large : 2≤D)
    (ha : P a) (hb : P b) (ab : a≠b) : Arc G P D a b := by
  obtain ⟨f,r,sa,sb⟩ := ends_row cP.1 large ha hb ab
  have bd : ∀i,i<D → f i<n := fun i h => cP.2.1 _ (r.mem _ h)
  refine ⟨by omega,f,r,bd,sa,sb,?_⟩
  intro i hi
  have ne : f i≠f (i+1) := fun h => by have := r.inj i (i+1) (by omega) hi h;omega
  exact G.otherwise (bd _ (by omega)) (bd _ hi) ne
    (cP.2.2 _ _ (r.mem _ (by omega)) (r.mem _ hi) ne)

theorem three_blocks (cP : RedBlock G P D) (cQ : RedBlock G Q D) (cT : RedBlock G T D)
    (pq : Sep P Q) (qt : Sep Q T) (tp : Sep T P)
    (size : n=4*D) (large : 2≤D) (xx : x<n)
    (out : ∀u,u=x ∨ u=mate x → P u ∨ Q u ∨ T u → False) :
    Has n (3*D) G.red := by
  obtain ⟨a,b,ha,hb,ab⟩ := one_bridge cP cQ pq size xx
    (fun h => out _ (.inl rfl) (h.imp_right Or.inl)) (fun h => out _ (.inr rfl) (h.imp_right Or.inl))
  obtain ⟨d,e,hd,he,de⟩ := one_bridge cQ cT qt size xx
    (fun h => out _ (.inl rfl) (.inr h)) (fun h => out _ (.inr rfl) (.inr h))
  obtain ⟨v,w,hv,hw,vw⟩ := one_bridge cT cP tp size xx
    (fun h => out _ (.inl rfl) (h.elim (fun t => .inr (.inr t)) Or.inl))
    (fun h => out _ (.inr rfl) (h.elim (fun t => .inr (.inr t)) Or.inl))
  have wa : w≠a := by rintro rfl;exact qt.ne hb hv (mate_unique ab vw.symm)
  have bd : b≠d := by rintro rfl;exact tp.ne he ha (mate_unique de ab.symm)
  have ev : e≠v := by rintro rfl;exact pq.ne hw hd (mate_unique vw de.symm)
  have left := (block_walk cP large hw ha wa).join (block_walk cQ large hb hd bd) pq
    (G.pair (cP.2.1 _ ha) (cQ.2.1 _ hb) ab).1
  have path := left.join (block_walk cT large he hv ev)
    (by rintro _ (p|q) t;exact tp _ t p;exact qt _ q t) (G.pair (cQ.2.1 _ hd) (cT.2.1 _ he) de).1
  rw [show 3*D=D+D+D by omega]
  exact path.close (by omega) (G.pair (cT.2.1 _ hv) (cP.2.1 _ hw) vw).1

#print axioms Track.three_blocks
end WildCycles.Track
