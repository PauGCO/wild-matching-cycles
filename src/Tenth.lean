import OffBlocks
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace WildCycles.Degree
open Split Critical
variable {n m k i j x y z u v s t a b d r p q : Nat} {J : Game n} {P Q W : Nat → Prop} {f : Nat → Nat}

theorem off_cycle (U : Tour n m J.blue) (hx : U.Out x) (hy : U.Out (mate x))
    (all : ∀C : Tour n (m+1) J.blue, InTour C x)
    (wide : n=m+k+1) (hk : 2≤k) (hd : d≤k)
    (many : Picks a (Bad (J:=J) U x)) (few : Covered a (Bad (J:=J) U x))
    (lim : Covered b (Scar (J:=J) U x))
    (early : 2*a≤d) (later : 2*d+a+2*b≤m) (finish : k+d+b≤m)
    (access : 5*a+2*b≤(m+1)/2) :
    Has n (2*k+d) J.red := by
  have supply : Picks k (Base (J:=J) U x) :=
    drop_set (p:=k) (U.outsiders (k:=k+1) (by omega) (by omega)) (one_cover x) (by omega)
  obtain ⟨f,row,even⟩ := interleave supply (fun _ h => h.1) many few (by omega)
  let T := fun i v => InTour U v ∧ (i<d → InTour U (mate v)) ∧ J.red (f i) v ∧
    (d≤i → J.red v (f (step k i))) ∧ (i<d → J.red (mate v) (f (step k i)))
  have choose : ∀i,i<k → ∀g : Nat → Nat, ∃u,T i u ∧ ∀j,j<i → GapApart d i u j (g j) := by
    intro i hi g
    have l := row.mem i hi
    have r := row.mem _ (step_lt hi)
    have today := even i hi
    have tomorrow := even _ (step_lt hi)
    have cases : (Bad (J:=J) U x (f i) → i<2*a ∧ ¬Bad (J:=J) U x (f (step k i))) ∧
        (Bad (J:=J) U x (f (step k i)) → i<2*a) := by
      rw [today,tomorrow];unfold step;split <;> omega
    by_cases left : Bad (J:=J) U x (f i)
    · obtain ⟨le,miss⟩ := cases.1 left
      obtain ⟨u,h,v,away,free⟩ := fresh_pair (i:=i) U hx hy few lim (half_away U hx l all)
        (by omega) g
      have red := J.otherwise l.1.1 h.1.bd (l.1.ne h.1) (fun e => away ⟨h.1,e⟩)
      refine ⟨u,⟨h.1,fun _ => v.1,red,fun e => False.elim (by omega),
        fun _ => J.rsymm _ _ (red_clean U r miss v.1 v.2)⟩,?_⟩
      intro j hj;obtain ⟨m,n,q⟩ := free j hj
      exact ⟨m,fun _ => n,fun _ => q⟩
    by_cases right : Bad (J:=J) U x (f (step k i))
    · have le := cases.2 right
      obtain ⟨u,h,v,away,free⟩ := fresh_pair (i:=i) U hx hy few lim (half_away U hx r all)
        (by omega) g
      have red := J.otherwise r.1.1 h.1.bd (r.1.ne h.1) (fun e => away ⟨h.1,e⟩)
      refine ⟨mate u,⟨v.1,fun _ => by rw [mate_back];exact h.1,red_clean U l left v.1 v.2,fun e => False.elim (by omega),
        fun _ => by rw [mate_back];exact J.rsymm _ _ red⟩,?_⟩
      intro j hj;obtain ⟨m,n,q⟩ := free j hj
      exact ⟨q.symm,fun _ e => m (mate_inj e),fun _ => by rw [mate_back]; exact m.symm⟩
    by_cases dbl : i<d
    · have zero : Covered 0 (fun _ => False) := ⟨id,by intro _ h;contradiction⟩
      obtain ⟨u,h,v,_,free⟩ := fresh_pair (i:=i) U hx hy few lim zero (by omega) g
      refine ⟨u,⟨h.1,fun _ => v.1,red_clean U l left h.1 h.2,fun e => False.elim (by omega),
        fun _ => J.rsymm _ _ (red_clean U r right v.1 v.2)⟩,?_⟩
      intro j hj;obtain ⟨m,n,q⟩ := free j hj
      exact ⟨m,fun _ => n,fun _ => q⟩
    obtain ⟨u,h,free⟩ := fresh_single (i:=i) (d:=d) U lim (by omega) g
    exact ⟨u,⟨h.1,fun e => False.elim (dbl e),red_clean U l left h.1 h.2,
      fun _ => J.rsymm _ _ (red_clean U r right h.1 h.2),fun e => False.elim (dbl e)⟩,
      fun j hj => (free j hj).resolve_right dbl⟩
  obtain ⟨g,hg,gi⟩ := choose_mixed k d T choose
  refine mixed_blocks hd hk f g (fun i hi => (row.mem i hi).1.1) row.inj ?_ gi ?_
    (fun i hi => (hg i hi).2.2)
  · exact fun i hi => ⟨(hg i hi).1.bd,fun e => ((hg i hi).2.1 e).bd⟩
  exact fun i j hi hj => ⟨(row.mem i hi).1.ne (hg j hj).1,
    fun e => (row.mem i hi).1.ne ((hg j hj).2.1 e)⟩

theorem block_budget (hs : 14≤s) (hm : s≤m) (cost : 10*(a+b)≤s) :
    let k := thirds s
    let d := s-2*k
    2*a≤d ∧ d≤k ∧ 2*d+a+2*b≤m ∧ k+d+b≤m ∧ 5*a+2*b≤(m+1)/2 := by
  dsimp [thirds];omega

/-- The proposed one-tenth-plus-two estimate, from a shorter blue cycle.
This statement has no external computation or classical graph hypothesis. -/
theorem tenth (hs : 14≤s) (ht : s+2≤t) {G : Game (target s t)}
    (nr : ¬ Has (target s t) s G.red) (nb : ¬ Has (target s t) t G.blue)
    (U : Tour (target s t) (t-2) G.blue) (hx : U.Out x) (hy : U.Out (mate x)) :
    Picks (s/10+2) (Neighbours (target s t) G.red x) := by
  rcases pick_or_cover (s/10+1) (Neighbours (target s t) G.red x) with many|few
  · exact many
  have no : ¬ Has (target s t) (t-2+2) G.blue := by rwa [show t-2+2=t by omega]
  have low : Low (target s t) t G.red x := by
    obtain ⟨f,g⟩ := few
    refine ⟨hx.1,f,?_⟩;intro u p
    obtain ⟨j,hj,e⟩ := g _ p
    exact ⟨j,by omega,e⟩
  have all : ∀C : Tour (target s t) (t-2+1) G.blue, InTour C x := by
    rw [show t-2+1=t-1 by omega];exact compulsory low nb
  have wide : target s t=t-2+thirds s+1 := by unfold target;split <;> omega
  obtain ⟨a,b,sum,pl,sm,lim⟩ := charges U hx hy no few
  obtain ⟨early,hd,later,finish,access⟩ := block_budget (m:=t-2) (a:=a) (b:=b) hs (by omega) (by omega)
  have cyc := off_cycle U hx hy all wide (by unfold thirds;omega) hd pl sm lim early later finish access
  rw [show 2*thirds s+(s-2*thirds s)=s by unfold thirds;omega] at cyc
  exact False.elim (nr cyc)

theorem tenth_marked (hs : 14≤s) (ht : s+2≤t) {G : Game (target s t)}
    (bad : Obstruction s t G) (mark : Marked (target s t) t G x) :
    Picks (s/10+2) (Neighbours (target s t) G.red x) := by
  obtain ⟨U,p,q⟩ := mark.shorter
  exact tenth hs ht bad.nr bad.nb U p q

#check tenth
#print axioms Degree.off_cycle
#print axioms Degree.tenth
#print axioms Degree.tenth_marked
end WildCycles.Degree
