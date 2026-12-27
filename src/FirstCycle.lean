import Spine
import SingleGaps
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace WildCycles.Split.DFS
variable {n l r L h k d p u i j m s B z : Nat} {G : Game n} {a x f : Nat → Nat}

theorem generate (even : n%2=0) (hk : 2≤k)
    (forbid : Has n (2*k) G.red → Has n (2*k+1) G.red → False)
    (length : 3≤m) (size : m+k≤L) (no : ¬Seed G m L) (reserve : L+k+1≤n) :
    ∃a r x,State G L r a x := by
  let B := m-2
  suffices go : ∀fuel l r a x, State G l r a x → Record G l r B a x →
      l≤L → r<k → L+2*k ≤ fuel+l+2*r → ∃b r y,State G L r b y by
    exact go (L+2*k) 0 0 _ _ (empty G even) (by intro j hj;omega) (by omega) (by omega) (by omega)
  intro fuel
  induction fuel with
  | zero => intro l r a x S history short few enough;omega
  | succ fuel ih =>
    intro l r a x S history short few enough
    by_cases hit : l=L
    · subst l;exact ⟨_,_,_,S⟩
    by_cases can : ∃z,Free n l r a x z ∧ (0<l → G.blue (a (l-1)) z)
    · have choice : ∃z,Free n l r a x z ∧ (0<l → G.blue (a (l-1)) z) ∧ Priority n l r a x z := by
        by_cases avail : 0<l ∧ Free n l r a x (mate (a (l-1)))
        · exact ⟨_,avail.2,fun _ => (G.pair (S.stack.mem _ (by omega : l-1<l))
            avail.2.1 (has_mate _)).2,fun _ _ => rfl⟩
        obtain ⟨z,f,e⟩ := can
        exact ⟨z,f,e,fun h u => False.elim (avail ⟨h,u⟩)⟩
      obtain ⟨z,f,e,pr⟩ := choice
      exact ih (l+1) r _ x (push S f e pr) (push_record S history f) (by omega) few (by omega)
    cases l with
    | zero =>
      obtain ⟨y,hy⟩ := first_at (free_stock (a:=a) (x:=x) (l:=0) (r:=r) (k:=1) (n:=n)
        (by omega)) (by decide)
      exact False.elim (can ⟨_,hy,by omega⟩)
    | succ l =>
      have stopped : ∀z,Free n (l+1) r a x z → ¬G.blue (a l) z := by
        intro z hz e
        exact can ⟨z,hz,fun _ => e⟩
      have next := pop S stopped
      have record := pop_record S history no length short (by unfold B;omega)
      by_cases last : k=r+1
      · subst k
        obtain ⟨e,o⟩ := saved_cycle next record hk (by omega) (by unfold B;omega)
        exact False.elim (forbid e o)
      · exact ih l (r+1) _ _ next record (by omega) (by omega) (by omega)

theorem initial (hs : 9≤s) (sz : n=2*s+6) (nr : ¬Has n s G.red) :
    Seed G (s+5) (s+5+s/2+s%2) := by
  apply Classical.byContradiction;intro no
  have forbid : Has n (2*(s/2)) G.red → Has n (2*(s/2)+1) G.red → False := by
    intro e o
    by_cases b : s%2=0
    · exact nr (by rwa [show 2*(s/2)=s by omega] at e)
    exact nr (by rwa [show 2*(s/2)+1=s by omega] at o)
  obtain ⟨a,r,x,S⟩ := generate (by omega) (by omega) forbid (by omega) (by omega) no (by omega)
  obtain ⟨f,H,red,far⟩ := first_edge S no (by omega) (by omega)
  apply nr
  by_cases b : s%2=0
  · have e := reach_even H (k:=s/2) (by omega) (by omega) (by omega) far
    rwa [show 2*(s/2)=s by omega] at e
  have o := reach_odd H (k:=s/2) (by omega) (by omega) (by omega) far red
  rwa [show 2*(s/2)+1=s by omega] at o
end WildCycles.Split.DFS
