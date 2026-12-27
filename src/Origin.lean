import Windows
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace WildCycles.Split
variable {n l r L h k d p u i j m s B C : Nat} {G : Game n} {a x : Nat → Nat}

theorem window_red (S : Search G l k a x) (old : History G l k B a x)
    (hk : 2≤k) (hd : d≤k) (reserve : l+k+2 ≤ n/2) (space : B+2*k≤n/2) :
    Has n (2*k+d) G.red := by
  have lab : ∀u,∃p,Used x k u → Window G l B a u p := by
    intro u
    by_cases h : Used x k u
    · obtain ⟨j,hj,rfl⟩ := h
      obtain ⟨p,hp⟩ := old j hj
      exact ⟨p,fun _ => hp⟩
    exact ⟨0,fun e => False.elim (h e)⟩
  let key := fun u => Classical.choose (lab u)
  have stock : Picks k (Used x k) := ⟨x,fun i hi => ⟨i,hi,rfl⟩,
    fun i j hi hj e => S.inj i j hi hj (by rw [e])⟩
  obtain ⟨f,rf,mono⟩ := ordered_row key stock
  obtain ⟨y,ry,h⟩ := window_gaps S hk reserve space rf (fun i => key (f i))
    (fun i hi => Classical.choose_spec (lab (f i)) (rf.mem i hi)) mono
  refine block_cycle hd hk f y ?_ rf.inj ?_ ry.inj ?_ ?_
  · intro i hi
    obtain ⟨j,hj,e⟩ := rf.mem i hi
    have := S.saved j hj
    omega
  · intro i hi;have := (h i hi).1.1;omega
  · intro i j hi hj
    obtain ⟨a,ha,e⟩ := rf.mem i hi
    have := (h j hj).1.2 a ha
    omega
  · intro i hi
    obtain ⟨_,u,v⟩ := h i hi
    exact ⟨u _ (by omega),G.rsymm _ _ (v _ (by omega)),G.rsymm _ _ (v _ (by omega))⟩

theorem window_search (hk : 2≤k) (hd : d≤k) (nr : ¬ Has n (2*k+d) G.red)
    (len : 3≤m) (no : ¬Seed G m L) (reserve : L+k≤n/2) (space : B+2*k≤n/2)
    (width : m ≤ 2*B+3) : ∃ a, Chain G L a := by
  suffices go : ∀fuel l r a x, Search G l r a x → History G l r B a x →
      l≤L → r<k → L+2*k ≤ fuel+l+2*r → ∃ b, Chain G L b by
    refine go (L+2*k) 0 0 (fun _ => 0) (fun _ => 0) ?_ (by intro j hj;omega)
      (by omega) (by omega) (by omega)
    exact ⟨⟨by intro i hi; omega,by intro i j hi; omega,by intro i hi; omega⟩,
      by intro i hi; omega,by intro i j hi; omega,by intro i j hi; omega,by intro i hi; omega⟩
  intro fuel
  induction fuel with
  | zero => intro l r a x S history short few enough;omega
  | succ fuel ih =>
    intro l r a x S history short few enough
    by_cases hit : l=L
    · subst l;exact ⟨a,S.path⟩
    by_cases can : ∃z,FreePair n l r a x (z/2) ∧ (0<l → G.blue (mate (a (l-1))) z)
    · obtain ⟨z,f,e⟩ := can
      exact ih (l+1) r _ x (S.push f e) (window_push S history f) (by omega) few (by omega)
    cases l with
    | zero =>
      obtain ⟨y,hy,_⟩ := free_select (l:=0) (r:=r) (n:=n) a x (k:=1) (by omega) (by omega)
      have good := hy 0 (by omega)
      exact False.elim (can ⟨2*y 0,by rw [show 2*y 0/2 = y 0 by omega];exact good,by intro e;omega⟩)
    | succ l =>
      have stopped : ∀z,FreePair n (l+1) r a x (z/2) → ¬G.blue (mate (a l)) z := by
        intro z hz e
        exact can ⟨z,hz,fun _ => e⟩
      have next := S.pop stopped
      have record := window_pop S history short no len width
      by_cases last : k=r+1
      · subst k
        exact False.elim (nr (window_red next record hk hd (by omega) space))
      · exact ih l (r+1) _ _ next record (by omega) (by omega) (by omega)

end WildCycles.Split
namespace WildCycles
open Split
variable {n m k s l : Nat} {G : Game n}

theorem window_seed (hs : 7≤s) (nr : ¬ Has n s G.red)
    (length : chainLen s+thirds s ≤ n/2) (space : halfCap s+2*thirds s≤n/2) : Seed G (startLen s) (chainLen s) := by
  have hk : 2 ≤ thirds s := by unfold thirds;omega
  have hd : s-2*thirds s ≤ thirds s := by unfold thirds;omega
  have nred : ¬ Has n (2*thirds s+(s-2*thirds s)) G.red := by
    rwa [show 2*thirds s+(s-2*thirds s)=s by unfold thirds;omega]
  apply Classical.byContradiction
  intro no
  obtain ⟨a,H⟩ := window_search hk hd nred (by unfold startLen;omega) no
    length space (by unfold startLen halfCap;omega)
  have hm : s/2+1 ≤ startLen s := by unfold startLen;omega
  have far : Far G (chainLen s) (startLen s) a := by
    intro i j lo hj
    apply G.otherwise (H.bound (by omega)) (H.bound hj)
      (fun e => by have := H.simple (by omega) hj e;omega)
    intro blue
    exact no ⟨j+1-i,by omega,by omega,segment_cycle H (by omega) hj blue⟩
  apply nr
  by_cases par : s%2=0
  · have yes := even_far H (k:=s/2) (by omega) hm (by unfold chainLen startLen;omega) far
    rwa [show 2*(s/2)=s by omega] at yes
  · have yes := odd_far H (k:=s/2) (by omega) hm (by unfold chainLen startLen;omega) far
    rwa [show 2*(s/2)+1=s by omega] at yes
end WildCycles
