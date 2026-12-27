import High
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace WildCycles
namespace Split
variable {n m k l s b x y : Nat} {G : Game n} {P Q : Nat → Prop} {f g : Nat → Nat}

theorem even_ring (hk : 2 ≤ k) (p : Row P k f) (q : Row Q k g) (sep : Sep P Q)
    (bp : ∀u,P u → u<n) (bq : ∀u,Q u → u<n)
    (edges : ∀i,i<k → G.red (f i) (g i) ∧ G.red (g i) (f (step k i))) :
    Has n (2*k) G.red := by
  have v := mixed_blocks (d:=0) (G:=G) (by omega) hk f g
    (fun i hi => bp _ (p.mem i hi)) p.inj
    (fun i hi => ⟨bq _ (q.mem i hi),by intro;omega⟩)
    (fun i j hi hj ne => ⟨fun e => ne (q.inj i j hi hj e),by intro;omega,by intro;omega⟩)
    (fun i j hi hj => ⟨sep.ne (p.mem i hi) (q.mem j hj),by intro;omega⟩)
    (fun i hi => ⟨(edges i hi).1,fun _ => (edges i hi).2,by intro;omega⟩)
  exact v

theorem odd_ring (hk : 2 ≤ k) (p : Row P (k+1) f) (q : Row Q k g) (sep : Sep P Q)
    (bp : ∀u,P u → u<n) (bq : ∀u,Q u → u<n)
    (edges : ∀i,i<k → G.red (f i) (g i) ∧ G.red (g i) (f (i+1)))
    (close : G.red (f k) (f 0)) : Has n (2*k+1) G.red := by
  have v := weave f g (by omega) p q bp bq sep edges (by intro i hi h;omega)
  rw [show 2*k+1=k+1+k by omega]
  exact v.close (by omega) close

variable {a : Nat → Nat} -- path parameter

/-- A long chord closes a simple segment. Its endpoints need not be paired. -/
theorem segment_cycle (H : Chain G l a) {i j : Nat} (hi : i+2 ≤ j) (hj : j < 2*l)
    (edge : G.blue (flatPath a i) (flatPath a j)) : Has n (j+1-i) G.blue := by
  let f := fun b => flatPath a (i+b)
  refine ⟨⟨f,by omega,fun b hb => H.bound (by omega),?_,?_⟩⟩
  · intro b r hb hr eq
    have := H.simple (i:=i+b) (j:=i+r) (by omega) (by omega) eq
    omega
  · intro b hb
    unfold f step
    split
    · rw [← Nat.add_assoc]
      exact H.linkFlat (by omega)
    · rw [Nat.add_zero,show i+b = j by omega]
      exact G.bsymm _ _ edge

/-- In the absence of a blue chord spanning at least m vertices, all
sufficiently separated pairs of positions are joined in red. -/
def Far (G : Game n) (l m : Nat) (a : Nat → Nat) :=
  ∀ i j, i+m ≤ j+1 → j < 2*l → G.red (flatPath a i) (flatPath a j)

theorem even_far (H : Chain G l a) (hk : 2 ≤ k) (hm : k+1 ≤ m)
    (fit : m+k ≤ 2*l) (no : Far G l m a) : Has n (2*k) G.red := by
  let P := fun u => ∃i,i<k ∧ flatPath a i=u
  let Q := fun u => ∃i,i<k ∧ flatPath a (m+i)=u
  have F : Row P k (flatPath a) :=
    ⟨fun i hi => ⟨i,hi,rfl⟩,fun i j hi hj e => H.simple (by omega) (by omega) e⟩
  have T : Row Q k (fun i => flatPath a (m+i)) := by
    refine ⟨fun i hi => ⟨i,hi,rfl⟩,?_⟩
    intro i j hi hj e
    have := H.simple (i:=m+i) (j:=m+j) (by omega) (by omega) e;omega
  apply even_ring hk F T
  · rintro _ ⟨i,hi,rfl⟩ ⟨j,hj,e⟩
    have := H.simple (by omega) (by omega) e;omega
  · rintro _ ⟨i,hi,rfl⟩; exact H.bound (by omega)
  · rintro _ ⟨i,hi,rfl⟩; exact H.bound (by omega)
  · intro i hi
    exact ⟨no i (m+i) (by omega) (by omega),G.rsymm _ _
      (no (step k i) (m+i) (by unfold step;split <;> omega) (by omega))⟩

theorem odd_far (H : Chain G l a) (hk : 2 ≤ k) (hm : k+1 ≤ m)
    (fit : m+1+k ≤ 2*l) (no : Far G l m a) : Has n (2*k+1) G.red := by
  let P := fun u => ∃i,i<k+1 ∧ flatPath a i=u
  let Q := fun u => ∃i,i<k ∧ flatPath a (m+1+i)=u
  have F : Row P (k+1) (fun i => flatPath a (step (k+1) i)) := by
    refine ⟨fun i hi => ⟨_,step_lt hi,rfl⟩,?_⟩
    intro i j hi hj e
    exact step_inj hi hj (H.simple (i:=step (k+1) i) (j:=step (k+1) j)
      (by have := step_lt hi;omega) (by have := step_lt hj;omega) e)
  have T : Row Q k (fun i => flatPath a (m+1+i)) := by
    refine ⟨fun i hi => ⟨i,hi,rfl⟩,?_⟩
    intro i j hi hj e
    have := H.simple (i:=m+1+i) (j:=m+1+j) (by omega) (by omega) e;omega
  apply odd_ring hk F T
  · rintro _ ⟨i,hi,rfl⟩ ⟨j,hj,e⟩
    have := H.simple (by omega) (by omega) e;omega
  · rintro _ ⟨i,hi,rfl⟩; exact H.bound (by omega)
  · rintro _ ⟨i,hi,rfl⟩; exact H.bound (by omega)
  · intro i hi
    exact ⟨no _ _ (by unfold step;split <;> omega) (by omega),G.rsymm _ _
      (no (step (k+1) (i+1)) (m+1+i) (by unfold step;split <;> omega) (by omega))⟩
  · dsimp only
    rw [show step (k+1) k=0 from if_neg (by omega),show step (k+1) 0=1 from if_pos (by omega)]
    have e : Wild (flatPath a 0) (flatPath a 1) := by
      change Wild (flatPath a (2*0)) (flatPath a (2*0+1))
      rw [flat_even,flat_odd]
      exact has_mate _
    exact (G.pair (H.bound (by omega)) (H.bound (by omega)) e).1

end Split
open Split
variable {n m k s l : Nat} {G : Game n}

def halfCap (s : Nat) := (s+3)/2
def startLen (s : Nat) := s+5
def chainLen (s : Nat) := (3*s+13)/4

theorem zigzag_seed (hs : 7 ≤ s) (nr : ¬ Has n s G.red)
    (size : chainLen s+2*thirds s ≤ n/2+2) :
    ∃ m, startLen s ≤ m ∧ m ≤ 2*chainLen s ∧ Has n m G.blue := by
  have hk : 2 ≤ thirds s := by unfold thirds;omega
  have hd : s-2*thirds s ≤ thirds s := by unfold thirds;omega
  have nred : ¬ Has n (2*thirds s+(s-2*thirds s)) G.red := by
    rwa [show 2*thirds s+(s-2*thirds s)=s by unfold thirds;omega]
  obtain ⟨a,H⟩ := dfs_chain hk hd nred size
  have hm : s/2+1 ≤ startLen s := by unfold startLen;omega
  by_cases chord : ∃i j,i+startLen s ≤ j+1 ∧ j<2*chainLen s ∧
      G.blue (flatPath a i) (flatPath a j)
  · obtain ⟨i,j,h,e,edge⟩ := chord
    exact ⟨j+1-i,by omega,by omega,segment_cycle H (by omega) e edge⟩
  have far : Far G (chainLen s) (startLen s) a := by
    intro i j lo hj
    exact G.otherwise (H.bound (by omega)) (H.bound hj)
      (fun e => by have := H.simple (by omega) hj e;omega) (fun b => chord ⟨i,j,lo,hj,b⟩)
  apply False.elim
  apply nr
  by_cases par : s%2=0
  · have yes := even_far H (k:=s/2) (by omega) hm (by unfold chainLen startLen;omega) far
    rwa [show 2*(s/2)=s by omega] at yes
  · have yes := odd_far H (k:=s/2) (by omega) hm (by unfold chainLen startLen;omega) far
    rwa [show 2*(s/2)+1=s by omega] at yes
end WildCycles
