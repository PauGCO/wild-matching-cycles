import Tables
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace WildCycles.Split
variable {n l r L h k d p u i j m s B C : Nat} {G : Game n} {a x : Nat → Nat}

/-- A popped tip sees both vertices of all late stack pairs, or both
vertices of all sufficiently early stack pairs. It also sees every free pair. -/
def Bands (G : Game n) (l r B C : Nat) (a x : Nat → Nat) :=
  ∀ j,j<r → (∀i,i<l → C≤i → touches G (x j) (a i/2)) ∨
            (∀i,i<l → i<B → touches G (x j) (a i/2))

theorem bands_push (S : Search G l r a x) (old : Bands G l r B C a x)
    {z : Nat} (free : FreePair n l r a x (z/2)) :
    Bands G (l+1) r B C (snocAt a l z) x := by
  intro j hj
  have new : touches G (x j) (z/2) := by
    intro w hw
    apply S.dead j hj
    rwa [hw]
  rcases old j hj with low|high
  · left;intro i hi e
    unfold snocAt;split
    · exact low _ (by omega) e
    · exact new
  · right;intro i hi e
    unfold snocAt;split
    · exact high _ (by omega) e
    · exact new

def Seed (G : Game n) (m L : Nat) := ∃z,m≤z ∧ z≤2*L ∧ Has n z G.blue

theorem clear_front (H : Chain G (l+1) a) (short : l+1≤L) (no : ¬Seed G m L)
    (_len : 3≤m) (hi : i<l) (dist : 2*i+m≤2*l+1) :
    touches G (mate (a l)) (a i/2) := by
  intro z eq
  have old : ∃u, u≤2*i+1 ∧ flatPath a u=z := by
    by_cases h : z=a i
    · exact ⟨2*i,by omega,by rw [flat_even,h]⟩
    have e : z=mate (a i) := mate_unique ⟨eq.symm,Ne.symm h⟩ (has_mate _)
    exact ⟨2*i+1,by omega,by rw [flat_odd,e]⟩
  obtain ⟨u,hu,e⟩ := old
  rw [←e,←flat_odd]
  have bd := H.bound (i:=2*l+1) (by omega)
  apply G.otherwise bd (H.bound (by omega)) (fun g => by have := H.simple (by omega) (by omega) g;omega)
  intro blue
  exact no ⟨2*l+1+1-u,by omega,by omega,segment_cycle H (by omega) (by omega) (G.bsymm _ _ blue)⟩

theorem bands_pop (S : Search G (l+1) r a x) (old : Bands G (l+1) r B C a x)
    (short : l+1≤L) (no : ¬Seed G m L) (len : 3≤m) (width : 2*B+m ≤ 2*C+5) :
    Bands G l (r+1) B C a (snocAt x r (mate (a l))) := by
  intro j hj
  unfold snocAt
  by_cases prev : j<r
  · rw [if_pos prev]
    rcases old j prev with low|high
    · exact .inl (fun i hi => low i (by omega))
    · exact .inr (fun i hi => high i (by omega))
  rw [if_neg prev]
  by_cases low : l≤C
  · exact .inl (by intro i hi h;omega)
  exact .inr (fun i hi h => clear_front S.path short no len hi (by omega))

def Available (n r : Nat) (x : Nat → Nat) (y : Nat) :=
  y<n/2 ∧ ∀j,j<r → x j/2 ≠ y

theorem bands_red (S : Search G l k a x) (bands : Bands G l k B C a x)
    (hk : 2≤k) (hd : d≤k) (reserve : l+k+2 ≤ n/2) (left : C+2*k≤n/2)
    (right : l-B+2*k≤n/2) : Has n (2*k+d) G.red := by
  let X := Used x k
  let Y := Available n k x
  let P := FreePair n C k a x
  let Q := FreePair n (l-B) k (fun i => a (i+B)) x
  have stock : Picks k X := ⟨x,fun i hi => ⟨i,hi,rfl⟩,
    fun i j hi hj e => S.inj i j hi hj (by rw [e])⟩
  have bound : ∀u,X u → u<n := by
    rintro u ⟨i,hi,rfl⟩;have := S.saved i hi;omega
  have pairs : ∀y,Y y → y<n/2 ∧ ∀u,X u → u/2≠y := by
    intro y hy
    refine ⟨hy.1,?_⟩
    rintro _ ⟨i,hi,rfl⟩;exact hy.2 i hi
  have pl : ∀y,P y → Y y := fun _ h => ⟨h.1,h.2.2⟩
  have qh : ∀y,Q y → Y y := fun _ h => ⟨h.1,h.2.2⟩
  have free : Picks 2 (fun y => Y y ∧ ∀ u,X u → touches G u y) := by
    apply picks_mono (free_select a x (by decide : 1≤2) reserve) (Nat.le_refl _)
    intro y h
    refine ⟨⟨h.1,h.2.2⟩,?_⟩
    rintro _ ⟨i,hi,rfl⟩ z e
    apply S.dead i hi
    rwa [e]
  apply two_tables hk hd stock bound pairs (P:=P) (Q:=Q)
    (free_select a x (by omega) (by omega)) (free_select (fun i => a (i+B)) x (by omega) (by omega))
    pl qh _ free
  rintro _ ⟨j,hj,rfl⟩
  have find : ∀y, Y y → (∀i,i<l → a i/2=y → touches G (x j) y) → touches G (x j) y := by
    intro y h ok z e
    by_cases active : ∃i,i<l ∧ a i/2=y
    · obtain ⟨i,hi,hi'⟩ := active
      exact ok i hi hi' z e
    apply S.dead _ hj
    rw [e]
    exact ⟨h.1,fun i hi eq => active ⟨i,hi,eq⟩,h.2⟩
  rcases bands j hj with low|high
  · left;intro y h
    apply find y (pl _ h)
    intro i hi e
    have le : C≤i := Nat.le_of_not_gt (fun lt => h.2.1 _ lt e)
    rw [←e];exact low _ hi le
  · right;intro y h
    apply find y (qh _ h)
    intro i hi e
    have le : i<B := by
      apply Nat.lt_of_not_ge
      intro ge
      apply h.2.1 (i-B) (by omega)
      dsimp only
      rw [show i-B+B=i by omega];exact e
    rw [←e];exact high _ hi le

end WildCycles.Split
