import EvenManyXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

/-- A set of fresh loose positions unavailable to ordinary offers. -/
def Blocked (G : Game n) (A P V F : Nat → Prop) (g : Nat → Nat) (L j a b r : Nat) :=
  ∃Y : Nat → Prop, Picks r Y ∧ (∀z,Y z → F z ∧ ¬Used g j z) ∧
  ∀f e, Frame G A P V F L j f e g → Ends f L a b →
    ∀i, Ready A f e L j i → Sep (Offer G V f g j i) Y

theorem quota_bound (C : Board G A P V F L p B h a b) (H : Frame G A P V F L j f e g)
    (ends : Ends f L a b) (ha : A a) (hb : A b) (bad : ¬Fit G A P V F L (j+1) a b)
    (un : Blocked G A P V F g L j a b r) (ht : h=j+v)
    (cost : Covered u (Cost A f e j)) (paid : Picks w (fun l => l<j ∧ F (g l)))
    (up : u<p) (add : N=0 ∨ (N=1 ∧ ∃i, Ready A f e L j i ∧ Picks (v+1) (Offer G V f g j i))) :
    (p-u)*v+N+r+w≤B := by
  obtain ⟨Y,ys,inside,apart⟩ := un
  let T := fun i => Ready A f e L j i ∧ Picks v (Offer G V f g j i)
  have ready : Picks (p-u) T := by
    have rr := offers_ready C H ends ha hb cost
    rwa [show h-j=v by omega] at rr
  have dis := disjoint_offers C H ends bad
  let R := fun z => (F z ∧ ¬Used g j z) ∧ ¬Y z
  have into : ∀i,Ready A f e L j i → ∀z,Offer G V f g j i z → R z :=
    fun i hi z t => ⟨⟨open_only C H ends bad hi t,t.2.2⟩,apart f e H ends i hi z t⟩
  have stock : Picks ((p-u)*v+N) R := by
    rcases add with rfl|⟨rfl,i,hi,many⟩
    · exact distinct_supply ready _ (fun _ z => z.2) (fun _ _ h t => dis _ _ h.1 t.1)
        (fun _ h => into _ h.1)
    have less := drop_set (p:=p-u-1) ready (one_cover i) (by omega)
    have lower : Picks ((p-u-1)*v) (fun z => R z ∧ ¬Offer G V f g j i z) :=
      distinct_supply less _ (fun _ z => z.1.2) (fun _ _ h t => dis _ _ h.1.1 t.1.1)
        (fun _ h z zz => ⟨into _ h.1.1 z zz,dis _ i h.1.1 hi h.2 z zz⟩)
    rw [show (p-u)*v+1=(p-u-1)*v+(v+1) by
      conv => lhs;rw [show p-u=p-u-1+1 by omega,Nat.add_mul,Nat.one_mul,Nat.add_assoc]]
    exact picks_join lower many (fun _ h => h.2) (fun _ t => t.1) (into i hi)
  have both : Picks ((p-u)*v+N+r) (fun z => F z ∧ ¬Used g j z) :=
    picks_join stock ys (fun _ t => t.2) (fun _ z => z.1) inside
  have old : Picks w (fun z => F z ∧ Used g j z) := by
    obtain ⟨l,mem,inj⟩ := paid
    exact ⟨fun i => g (l i),fun i hi => ⟨(mem _ hi).2,_,(mem i hi).1,rfl⟩,
      fun i z hi hz h => inj _ _ hi hz (H.S.ways.inj _ _ (mem _ hi).1 (mem _ hz).1 h)⟩
  exact count_le (picks_join both old (fun _ l r => l.2 r.2) (fun _ t => t.1) (fun _ t => t.1)) C.pool

theorem quota_limit (C : Board G A P V F L p B h a b) (H : Frame G A P V F L j f e g)
    (ends : Ends f L a b) (ha : A a) (hb : A b) (bad : ¬Fit G A P V F L (j+1) a b)
    (un : Blocked G A P V F g L j a b r) (ht : h=j+v)
    (pj : j<p) (vv : v=2 ∨ v=3) (le : B≤(p-j)*v+j+r)
    (hi : Ready A f e L j i) : ¬Picks (v+1) (Offer G V f g j i) := by
  intro act
  obtain ⟨u,lim,q⟩ := measure (restrict_cov (range j).2 (Q:=Cost A f e j) (fun _ t => t.1))
  let Y := fun l => l<j ∧ F (g l)
  obtain ⟨w,off,wc⟩ := measure (restrict_cov (range j).2 (Q:=Y) (fun _ t => t.1))
  have rest := (show Count (u+(j-u)) (fun i => i<j) from by
    rw [show u+(j-u)=j by omega];exact range _).split q (fun _ t => t.1)
  have cv : Covered (j-u+w) (Cost A (fun i => f (L-1-i)) (fun l => L-2-e l) j) := by
    apply restrict_cov (rest.2.add wc.2)
    rintro i ⟨hi,oo⟩
    have t : e i+1<L := H.S.gaps.mem _ hi
    dsimp only at oo
    rw [show L-1-(L-2-e i)=e i+1 by omega] at oo
    by_cases left : Cost A f e j i
    · exact .inr ⟨hi,(H.paid i hi).2.2.mpr ⟨left.2,oo⟩⟩
    exact .inl ⟨hi,left⟩
  have wu := count_le (picks_mono (Q:=Cost A f e j) wc.1 (Nat.le_refl _)
    (fun _ t => ⟨t.1,((H.paid _ t.1).2.2.mp t.2).1⟩)) q.2
  have c1 := quota_bound C H ends ha hb bad un ht q.2 wc.1 (by omega)
    (N:=1) (.inr ⟨rfl,i,hi,act⟩)
  have c2 := quota_bound C (rev H) (turn_ends ends) ha hb bad un ht cv wc.1 (by omega)
    (N:=0) (.inl rfl)
  rcases vv with rfl|rfl <;> omega
#print axioms Track.quota_limit
end WildCycles.Track
