import Turn
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace WildCycles.Split
variable {n j k a b i l x y v w M r : Nat} {G : Game n} {P Q X U : Nat → Prop} {f g : Nat → Nat}

def Avoid (G : Game n) (U : Nat → Prop) (x v : Nat) := U v ∧ ¬G.red x v
def Fresh (G : Game n) (U : Nat → Prop) (g : Nat → Nat) (j x v : Nat) :=
  U v ∧ G.red x v ∧ ¬ Used g j v

theorem fresh_supply (size : Picks M U) (cap : Covered r (Avoid G U x)) (le : r+j ≤ M)
    (g : Nat → Nat) : Picks (M-r-j) (Fresh G U g j x) := by
  apply picks_mono (drop_set (p:=M-r-j) size (cap.add (used_cov g j)) (by omega)) (Nat.le_refl _)
  rintro v ⟨hv,free⟩
  exact ⟨hv,Classical.byContradiction (fun h => free (.inl ⟨hv,h⟩)),fun h => free (.inr h)⟩

theorem overlap (size : Picks M U) (ax : Covered r (Avoid G U x)) (ay : Covered r (Avoid G U y))
    (big : 2*r+k ≤ M) : Common G U k x y := by
  apply picks_mono (drop_set (p:=k) size (ax.add ay) (by omega)) (Nat.le_refl _)
  rintro u ⟨hu,h⟩
  exact ⟨hu,Classical.byContradiction (fun e => h (.inl ⟨hu,e⟩)),
    Classical.byContradiction (fun e => h (.inr ⟨hu,e⟩))⟩

/-- If insertion fails, all fresh left neighbours at a contact miss a.
Distinct contacts have disjoint fresh left neighbourhoods. -/
theorem incompatible (rf : Row X (j+1) f) (rg : Row U j g) (edges : Links G j f g)
    (ha : X a) (free : ¬ Used f (j+1) a)
    (bad : ¬ AP G X U (j+1) (f 0) (f j))
    (hi : i<j) (ci : G.red a (g i)) (h : Fresh G U g j (f i) v) :
    ¬G.red a v ∧ ∀ l,l<j → G.red a (g l) → G.red (f l) v → i=l := by
  constructor
  · intro yes
    exact bad (insert_turn rf rg edges (Nat.le_refl _) hi ha free h.1 h.2.2 h.2.1 ci ci
      (by rw [if_pos rfl];exact yes))
  intro l hl cl red
  by_cases same : i=l
  · exact same
  by_cases lt : i<l
  · exact False.elim (bad (insert_turn rf rg edges (by omega) hl ha free h.1 h.2.2 h.2.1 ci cl
      (by rw [if_neg same];exact red)))
  · exact False.elim (bad (insert_turn rf rg edges (by omega) hi ha free h.1 h.2.2 red cl ci
      (by rw [if_neg (Ne.symm same)];exact h.2.1)))

theorem augment (rf : Row X (j+1) f) (rg : Row U j g) (edges : Links G j f g)
    (ha : X a) (free : ¬ Used f (j+1) a)
    (size : Picks M U) (cap : ∀u,X u → Covered r (Avoid G U u))
    (pair : 2*r+2 ≤ M) (hj : 0<j) (short : r+j+1 ≤ M) :
    AP G X U (j+1) (f 0) (f j) := by
  by_cases hit : ∃i,i<j ∧ G.red a (g i)
  case neg =>
    obtain ⟨w,hw,aw,bw⟩ := first_at (overlap size (cap _ ha) (cap _ (rf.mem 1 (by omega))) pair)
      (by omega)
    obtain ⟨v,⟨hv,av,bv⟩,vw⟩ := has_extra (overlap size (cap _ ha) (cap _ (rf.mem 0 (by omega))) pair)
      (one_cover w) (by decide)
    have unused : ∀z,G.red a z → ¬ Used g j z := by
      rintro _ e ⟨l,hl,rfl⟩;exact hit ⟨l,hl,e⟩
    exact insert_front rf rg edges hj ha free hv hw (unused v av) (unused w aw)
      vw bv (G.rsymm _ _ av) aw (G.rsymm _ _ bw)
  obtain ⟨i,hi,ci⟩ := hit
  apply Classical.byContradiction
  intro bad
  have supply : ∀l,l<j → Picks (M-r-j) (Fresh G U g j (f l)) :=
    fun l hl => fresh_supply size (cap _ (rf.mem l (by omega))) (by omega) g
  let slot := fun l v => Avoid G U a v ∧ G.red (f l) v ∧
    ((¬G.red a (g l) ∧ v=g l) ∨ (G.red a (g l) ∧ ¬Used g j v))
  have choices : ∀l,l<j → ∃v,slot l v := by
    intro l hl
    by_cases h : G.red a (g l)
    · obtain ⟨v,hv⟩ := first_at (supply _ hl) (by omega)
      have miss := (incompatible rf rg edges ha free bad hl h hv).1
      exact ⟨v,⟨hv.1,miss⟩,hv.2.1,.inr ⟨h,hv.2.2⟩⟩
    · exact ⟨g l,⟨rg.mem _ hl,h⟩,(edges _ hl).1,.inl ⟨h,rfl⟩⟩
  have unique : ∀l t v,l<j → t<j → slot l v → slot t v → l=t := by
    rintro l t v hl ht ⟨hv,r1,⟨_,e⟩|⟨p,h⟩⟩ ⟨_,r2,⟨_,d⟩|⟨q,g'⟩⟩
    · exact rg.inj _ _ hl ht (e.symm.trans d)
    · exact False.elim (g' ⟨l,hl,e.symm⟩)
    · exact False.elim (h ⟨t,ht,d.symm⟩)
    · exact (incompatible rf rg edges ha free bad hl p ⟨hv.1,r1,h⟩).2 t ht q r2
  let other := fun v => ∃l,l<j ∧ l≠i ∧ slot l v
  have count : Picks (j-1) other := by
    let h := fun l => if e : l<j then Classical.choose (choices l e) else 0
    have hs : ∀l,l<j → slot l (h l) := by
      intro l hl;unfold h;rw [dif_pos hl];exact Classical.choose_spec (choices l hl)
    let ix := fun l => if l<i then l else l+1
    have pos : ∀l,l<j-1 → ix l<j := by intro l hl;unfold ix;split <;> omega
    refine ⟨fun l => h (ix l),fun l hl => ⟨_,pos l hl,by unfold ix;split <;> omega,hs _ (pos l hl)⟩,?_⟩
    intro l t hl ht eq
    dsimp only at eq
    have e := unique _ _ _ (pos l hl) (pos t ht) (hs _ (pos l hl)) (eq.symm ▸ hs _ (pos t ht))
    unfold ix at e;split at e <;> split at e <;> omega
  have sep : Sep (Fresh G U g j (f i)) other := by
    rintro v h ⟨l,hl,ne,t⟩
    have hv : slot i v := ⟨⟨h.1,(incompatible rf rg edges ha free bad hi ci h).1⟩,
      h.2.1,.inr ⟨ci,h.2.2⟩⟩
    exact ne (unique _ _ _ hl hi t hv)
  have excess := picks_join (W:=Avoid G U a) (supply i hi) count sep
    (fun _ h => ⟨h.1,(incompatible rf rg edges ha free bad hi ci h).1⟩)
    (by rintro _ ⟨_,_,_,h⟩;exact h.1)
  obtain ⟨v,h,nh⟩ := has_extra excess (cap _ ha) (by omega)
  exact nh h

/-- Arbitrary distinct endpoints are allowed. There are k+1 bases. -/
theorem alternating_path (size : Picks M U) (cap : ∀u,X u → Covered r (Avoid G U u))
    (pair : 2*r+2 ≤ M) (long : r+k ≤ M) (stock : Picks (k+1) X)
    (hk : 1 ≤ k) (hx : X x) (hy : X y) (xy : x≠y) : AP G X U k x y := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : k=0
    · subst k
      obtain ⟨v,hv,xv,yv⟩ := first_at (overlap size (cap _ hx) (cap _ hy) pair) (by omega)
      refine ⟨fun t => if t=0 then x else y,fun _ => v,⟨?_,?_⟩,
        ⟨fun _ _ => hv,by intro i j hi hj _;omega⟩,rfl,rfl,?_⟩
      · intro t h;split <;> assumption
      · intro t u ht hu eq;split at eq <;> split at eq <;>
          first | omega | exact False.elim (xy eq) | exact False.elim (xy eq.symm)
      · intro i hi;rw [show i=0 by omega];exact ⟨xv,G.rsymm _ _ yv⟩
    obtain ⟨f,g,rf,rg,fx,fy,edges⟩ := ih (by omega)
      (picks_mono stock (by omega) (fun _ h => h)) (by omega)
    obtain ⟨a,ha,free⟩ := has_extra stock (used_cov f (k+1)) (by omega)
    rw [←fx,←fy]
    exact augment rf rg edges ha free size cap pair (by omega) (by omega)
end WildCycles.Split
