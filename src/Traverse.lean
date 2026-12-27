import Order
/- A depth first search on individual vertices. A free partner of the current
tip gets priority. The stack and the popped vertices are indexed separately. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace WildCycles.Split.DFS
variable {n l r L h k d p u i j m s B z : Nat} {G : Game n} {a x f : Nat → Nat}

def Free (n l r : Nat) (a x : Nat → Nat) (u : Nat) :=
  u<n ∧ ¬Used x r u ∧ ¬Used a l u

def Block (G : Game n) (l B : Nat) (a : Nat → Nat) (y p : Nat) :=
  p≤l ∧ ∀i,i<l → (i<p ∨ p+B≤i) → G.red y (a i)

def Record (G : Game n) (l r B : Nat) (a x : Nat → Nat) :=
  ∀j,j<r → ∃p, Block G l B a (x j) p

def Seed (G : Game n) (m L : Nat) := ∃z,m≤z ∧ z≤L ∧ Has n z G.blue

structure State (G : Game n) (l r : Nat) (a x : Nat → Nat) : Prop where
  stack : Row (fun t => t<n) l a
  saved : Row (fun t => t<n) r x
  sep : Sep (Used a l) (Used x r)
  adj : ∀i,i+1<l → G.blue (a i) (a (i+1))
  dead : ∀u,Used x r u → ∀v,Free n l r a x v → G.red u v
  mirror : ∀v,Free n l r a x v →
    Free n l r a x (mate v) ∨ (0<l ∧ mate v=a (l-1))
  root : 0<l →
    (l=1 ∧ Free n l r a x (mate (a 0))) ∨ (2≤l ∧ mate (a 0)=a 1) ∨
    (Used x r (mate (a 0)) ∧ ∀i,0<i → i<l → G.red (mate (a 0)) (a i))

theorem used_snoc : Used (snocAt a l z) (l+1) u ↔ Used a l u ∨ z=u := by
  constructor
  · rintro ⟨i,hi,e⟩;unfold snocAt at e
    split at e
    · exact .inl ⟨_,by assumption,e⟩
    exact .inr e
  · rintro (⟨i,hi,e⟩|e)
    · exact ⟨i,by omega,by rw [snocAt,if_pos hi,e]⟩
    exact ⟨l,by omega,by rw [snocAt,if_neg (by omega),e]⟩

theorem snoc (row : Row (fun v => v<n) l a) (bd : z<n) (new : ¬Used a l z) :
    Row (fun v => v<n) (l+1) (snocAt a l z) := by
  constructor
  · intro i hi; unfold snocAt;split
    · exact row.mem _ (by assumption)
    exact bd
  intro i j hi hj eq
  unfold snocAt at eq;split at eq <;> split at eq
  · exact row.inj _ _ (by assumption) (by assumption) eq
  · exact False.elim (new ⟨_,by assumption,eq⟩)
  · exact False.elim (new ⟨_,by assumption,eq.symm⟩)
  omega

theorem empty (G : Game n) (even : n%2=0) :
    State G 0 0 (fun _ => 0) (fun _ => 0) := by
  have row : Row (fun v => v<n) 0 (fun _ => 0) :=
    ⟨by intro i hi;omega,by intro i j hi;omega⟩
  refine ⟨row,row,by rintro _ ⟨i,hi,_⟩;omega,by intro i hi;omega,
    by rintro _ ⟨i,hi,_⟩;omega,?_,by omega⟩
  rintro v ⟨h,_,_⟩
  exact .inl ⟨by unfold mate;split <;> omega,by rintro ⟨i,hi,_⟩;omega,by rintro ⟨i,hi,_⟩;omega⟩

def Priority (n l r : Nat) (a x : Nat → Nat) (u : Nat) :=
  0<l → Free n l r a x (mate (a (l-1))) → u=mate (a (l-1))

variable (S : State G l r a x)
include S

theorem push (hz : Free n l r a x z) (edge : 0<l → G.blue (a (l-1)) z)
    (pr : Priority n l r a x z) : State G (l+1) r (snocAt a l z) x := by
  let f := snocAt a l z
  have prev : ∀v,Free n (l+1) r f x v → Free n l r a x v ∧ z≠v := by
    rintro v ⟨b,t,miss⟩
    exact ⟨⟨b,t,fun h => miss (used_snoc.mpr (.inl h))⟩,fun e => miss (used_snoc.mpr (.inr e))⟩
  have top : f (l+1-1)=z := by simp [f,snocAt]
  refine ⟨snoc S.stack hz.1 hz.2.2,S.saved,?_,?_,?_,?_,?_⟩
  · intro u hu h
    rcases used_snoc.mp hu with old|eq
    · exact S.sep _ old h
    exact hz.2.1 (eq.symm ▸ h)
  · intro i hi;unfold snocAt;rw [if_pos (by omega : i<l)]
    split
    · exact S.adj _ (by assumption)
    rw [show i=l-1 by omega];exact edge (by omega)
  · exact fun u hu v hv => S.dead _ hu _ (prev _ hv).1
  · intro v hv
    obtain ⟨old,ne⟩ := prev _ hv
    rcases S.mirror _ old with h|⟨hl,eq⟩
    · by_cases e : z=mate v
      · exact .inr ⟨by omega,e.symm.trans top.symm⟩
      refine .inl ⟨h.1,h.2.1,fun t => ?_⟩
      exact (used_snoc.mp t).elim h.2.2 e
    · have e : mate (a (l-1))=v := by rw [←eq,mate_back]
      exact False.elim (ne ((pr hl (e.symm ▸ old)).trans e))
  intro _
  by_cases b : l=0
  · subst l
    have old := (S.mirror _ hz).resolve_right (by omega)
    rw [show snocAt a 0 z 0=z by rfl]
    refine .inl ⟨rfl,old.1,old.2.1,fun t => ?_⟩
    exact (used_snoc.mp t).elim old.2.2 (has_mate _).2
  rw [show snocAt a l z 0=a 0 by unfold snocAt;rw [if_pos (by omega)]]
  right
  rcases S.root (by omega) with ⟨one,fr⟩|⟨two,e⟩|⟨m,red⟩
  · subst l
    exact .inl ⟨by omega,(pr (by decide) fr).symm⟩
  · exact .inl ⟨by omega,by rw [snocAt,if_pos (by omega),e]⟩
  · right;refine ⟨m,?_⟩
    intro i hi h;unfold snocAt;split
    · exact red _ hi (by assumption)
    exact S.dead _ m _ hz

theorem push_record (old : Record G l r B a x) (hz : Free n l r a x z) :
    Record G (l+1) r B (snocAt a l z) x := by
  intro j hj
  obtain ⟨p,hp,w⟩ := old j hj
  refine ⟨p,by omega,?_⟩
  intro i hi h;unfold snocAt;split
  · exact w _ (by assumption) h
  exact S.dead _ ⟨j,hj,rfl⟩ _ hz

omit S in
theorem free_stock (sz : l+r+k≤n) : Picks k (Free n l r a x) := by
  have univ : Picks n (fun v => v<n) := ⟨id,fun _ h => h,fun _ _ _ _ e => e⟩
  apply picks_mono (drop_set (p:=k) univ ((used_cov a l).add (used_cov x r)) (by omega))
    (Nat.le_refl _)
  rintro v ⟨b,h⟩
  exact ⟨b,fun e => h (.inr e),fun e => h (.inl e)⟩

end WildCycles.Split.DFS
