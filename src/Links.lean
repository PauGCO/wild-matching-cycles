import Alternating
import Order
/- A partial path cover. The occupied gaps can be kept under segment reversal. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace WildCycles.Split
variable {n m k l i j p a b z w D h : Nat} {G : Game n} {P Q X U V : Nat → Prop}
    {f u v : Nat → Nat}

theorem distinct_supply (stock : Picks h P) (T : Nat → Nat → Prop)
    (room : ∀u,P u → Picks k (T u)) (dis : ∀u v,P u → P v → u≠v → Sep (T u) (T v))
    (inside : ∀u,P u → ∀v,T u v → Q v) :
    Picks (h*k) Q := by
  induction h generalizing P Q with
  | zero =>
    rw [Nat.zero_mul]
    exact ⟨id,by intro i hi;omega,by intro i j hi;omega⟩
  | succ h ih =>
    obtain ⟨x,hx⟩ := first_at stock (by omega)
    have rest := drop_set (p:=h) stock (one_cover x) (by omega)
    let W := fun v => Q v ∧ ¬T x v
    have r : Picks (h*k) W := by
      apply ih rest (fun u t => room u t.1) (fun u v t e => dis u v t.1 e.1)
      exact fun u t v e => ⟨inside _ t.1 _ e,dis u x t.1 hx t.2 v e⟩
    rw [Nat.succ_mul]
    exact picks_join r (room _ hx) (fun _ q => q.2) (fun _ q => q.1) (inside _ hx)

structure Pack (G : Game n) (P V : Nat → Prop) (p j : Nat) (f u v : Nat → Nat) : Prop where
  row : Row P p f
  gaps : Row (fun t => t+1<p) j u
  ways : Row V j v
  edge : ∀i,i<j → G.red (f (u i)) (v i) ∧ G.red (f (u i+1)) (v i)

def shiftGap (a b t : Nat) := if a<t ∧ t<b then a+b-t else t

theorem stretch_pack (S : Pack G P V p j f u v) (ab : a<b) (bp : b<p)
    (openA : ¬Used u j a) (openB : ¬Used u j b)
    (hz : V z) (free : ¬Used v j z) (az : G.red (f a) z) (bz : G.red (f b) z) :
    ∃f u v,Pack G P V p (j+1) f u v := by
  let F := reverseV f (a+1) (b+1)
  let U := fun i => shiftGap a b (u i)
  have old : ∀i,i<j → u i≠a ∧ u i≠b ∧ u i+1<p :=
    fun i hi => ⟨fun e => openA ⟨_,hi,e⟩,fun e => openB ⟨_,hi,e⟩,S.gaps.mem _ hi⟩
  have move : Row (fun t => t+1<p) j U := by
    constructor
    · intro i hi;have := old i hi
      unfold U shiftGap;split <;> omega
    intro i l hi hl e
    have one := old i hi;have two := old l hl
    apply S.gaps.inj _ _ hi hl
    unfold U shiftGap at e
    split at e <;> split at e <;> omega
  have avail : ¬Used U j a := by
    rintro ⟨i,hi,e⟩
    have := old i hi;unfold U shiftGap at e;split at e <;> omega
  refine ⟨F,insertV U j a,insertV v j z,S.row.reversal (by omega),
    move.insertV (by omega) (by omega) avail,S.ways.insertV (by omega) hz free,?_⟩
  intro i hi
  by_cases lt : i<j
  · rw [show insertV U j a i=U i by unfold insertV;rw [if_pos lt],
      show insertV v j z i=v i by unfold insertV;rw [if_pos lt]]
    have oldi := old _ lt
    have edges := S.edge i lt
    by_cases inner : a<u i ∧ u i<b
    · have h1 : F (U i)=f (u i+1) := by
        unfold F U shiftGap reverseV
        rw [if_pos inner,if_pos (by omega),show a+1+(b+1)-1-(a+b-u i)=u i+1 by omega]
      have h2 : F (U i+1)=f (u i) := by
        unfold F U shiftGap reverseV
        rw [if_pos inner,if_pos (by omega),show a+1+(b+1)-1-(a+b-u i+1)=u i by omega]
      rw [h1,h2];exact edges.symm
    have h1 : F (U i)=f (u i) := by
      unfold F U shiftGap reverseV
      rw [if_neg inner,if_neg (by omega)]
    have h2 : F (U i+1)=f (u i+1) := by
      unfold F U shiftGap reverseV
      rw [if_neg inner,if_neg (by omega)]
    rw [h1,h2];exact edges
  rw [show i=j by omega,show insertV U j a j=a by simp [insertV],
    show insertV v j z j=z by simp [insertV]]
  unfold F reverseV
  rw [if_neg (by omega : ¬(a+1≤a ∧ a<b+1)),if_pos (by omega),
    show a+1+(b+1)-1-(a+1)=b by omega]
  exact ⟨az,bz⟩

theorem pack_paths (stock : Picks p P) (pool : Picks m V)
    (miss : ∀x,P x → Covered D (fun t => V t ∧ ¬G.red x t))
    (room : j≤p) (supply : D+j+k≤m+1) (count : D<(p-j)*k) :
    ∃f u v, Pack G P V p j f u v := by
  induction j with
  | zero =>
    obtain ⟨f,h,inj⟩ := stock
    exact ⟨f,id,id,⟨h,inj⟩,⟨by intro i hi;omega,by intro i l hi;omega⟩,
      ⟨by intro i hi;omega,by intro i l hi;omega⟩,by intro i hi;omega⟩
  | succ j ih =>
    have prev := Nat.mul_le_mul_right k (by omega : p-(j+1)≤p-j)
    obtain ⟨f,u,v,S⟩ := ih (by omega) (by omega) (by omega)
    let E := fun i => i<p ∧ ¬Used u j i
    let T := fun i t => V t ∧ ¬Used v j t ∧ G.red (f i) t
    have indices : Picks p (fun i => i<p) := ⟨id,fun _ h => h,fun _ _ _ _ e => e⟩
    have free : Picks (p-j) E := drop_set indices (used_cov u j) (by omega)
    have many : ∀i,E i → Picks k (T i) := by
      intro i e
      apply picks_mono (drop_set (p:=k) pool ((miss _ (S.row.mem _ e.1)).add (used_cov v j))
        (by omega)) (Nat.le_refl _)
      rintro t ⟨h,g⟩
      exact ⟨h,fun b => g (.inr b),Classical.byContradiction (fun b => g (.inl ⟨h,b⟩))⟩
    apply Classical.byContradiction;intro no
    have dis : ∀a b,E a → E b → a≠b → Sep (T a) (T b) := by
      rintro a b ha hb ne z ⟨hz,fr,az⟩ ⟨_,_,bz⟩
      rcases Nat.lt_or_gt_of_ne ne with lt|lt
      · exact no (stretch_pack S lt hb.1 ha.2 hb.2 hz fr az bz)
      exact no (stretch_pack S lt ha.1 hb.2 ha.2 hz fr bz az)
    obtain ⟨a,ha⟩ := first_at free (by omega)
    have rest := drop_set (p:=p-(j+1)) free (one_cover a) (by omega)
    have large : Picks ((p-(j+1))*k) (fun t => V t ∧ ¬G.red (f a) t) := by
      apply distinct_supply rest T (fun i h => many _ h.1) (fun i l a b => dis i l a.1 b.1)
      exact fun i h t b => ⟨b.1,fun e => dis i a h.1 ha h.2 t b ⟨b.1,b.2.1,e⟩⟩
    obtain ⟨z,h,b⟩ := has_extra large (miss _ (S.row.mem _ ha.1)) count
    exact b h
end WildCycles.Split
