import PigeonTen
set_option autoImplicit false
set_option maxHeartbeats 4800000

namespace WildCycles.Ring.G10
open Split

/- The all-even fan. The hub is 10, and the two other outsiders are 11 and 12.
   Every ring vertex has a mate. Among outsiders only 11 needs one. -/
namespace Fan

abbrev O (a : Nat) := a < 10 ∧ a%2 = 1
abbrev E (a : Nat) := a < 10 ∧ a%2 = 0
abbrev Tail (a : Nat) := 11 ≤ a ∧ a ≤ 12

variable {P : Board} {a b e y : Nat}

-- Small, explicit cycles can be written in cyclic order, including their closing edge.
def edges (R : Adj) (k : Nat) (v : Nat → Nat) : List Nat → Prop
  | [] => True
  | i::is => R (v i) (v (step k i)) ∧ edges R k v is

theorem circle {k : Nat} {R : Adj} (l : List Nat)
    (len : l.length = k) (big : 3 ≤ k)
    (nd : l.Nodup) (bd : ∀ i ∈ l, i < 13)
    (walk : edges R k (fun i => l[i]?.getD 0) (List.range k)) : Has 13 k R := by
  let v := fun (i : Nat) => l[i]?.getD 0
  have get (i) (hi : i < l.length) : v i = l[i] := by simp [v,hi]
  refine ⟨⟨v,big,?_,?_,?_⟩⟩
  · intro i hi
    have h : i < l.length := by omega
    rw [get i h]
    exact bd _ (List.getElem_mem h)
  · intro i j hi hj eq
    have ti : i < l.length := by omega
    have tj : j < l.length := by omega
    rw [get i ti,get j tj] at eq
    have dist := List.pairwise_iff_getElem.mp nd
    rcases Nat.lt_trichotomy i j with h|h|h
    · exact False.elim (dist i j ti tj h eq)
    · exact h
    · exact False.elim (dist j i tj ti h eq.symm)
  · intro i hi
    have take (s : List Nat) (hs : edges R k v s) (hm : i ∈ s) : R (v i) (v (step k i)) := by
      induction s with
      | nil => simp at hm
      | cons j s ih =>
        rcases List.mem_cons.mp hm with rfl|mem
        · exact hs.1
        exact ih hs.2 mem
    exact take _ walk (List.mem_range.mpr hi)

structure Fan (P : Board) : Prop where
  ring : ∀ i, i<10 → P.b i (step 10 i)
  hub : ∀ i, E i → P.b i 10

-- Rotate the chosen odd vertex to position 1 and place the chosen outsider at 11.
private def rot (a y i : Nat) :=
  if i < 10 then (i + a - 1) % 10 else if i = 10 then 10 else if i = 11 then y else 23-y

private theorem perm (oa : O a) (ty : Tail y) :
    Row (fun i => i < 13) 13 (rot a y) := by
  constructor
  · intro i hi
    unfold rot
    split <;> first | omega | split <;> first | omega | split <;> omega
  · intro i j hi hj h
    unfold rot at h
    split at h <;> split at h <;> repeat' first | omega | split at h

-- A blue edge between two odd positions would make an eleven-cycle through the hub.
-- If an outsider sees an odd position, it cannot also see an even one.
private theorem around (H : Fan P) (oa : O a) (ty : Tail y) :
    (¬ P.b a 10) ∧ (∀ j, O j → a ≠ j → ¬ P.b a j) ∧
    (P.b a y → ∀ j, E j → ¬ P.b j y) := by
  let f := rot a y
  let B : Adj := fun i j => P.b (f i) (f j)
  have no : ¬ Has 13 11 B := fun h => P.nb (transfer (perm oa ty) h)
  have link (i) (hi : i<10) : B i (step 10 i) := by
    have r := H.ring (f i) (by unfold f rot; rw [if_pos hi]; omega)
    have h : step 10 (f i) = f (step 10 i) := by
      unfold f rot
      rw [if_pos hi,if_pos (step_lt hi)]
      unfold step
      split <;> split <;> omega
    rw [h] at r
    exact r
  have spoke (i) (hi : E i) : B i 10 := by
    apply H.hub
    unfold f rot
    rw [if_pos hi.1]
    constructor <;> omega
  have flip {i j} (h : B i j) : B j i := P.bs h
  have start : f 1 = a := by unfold f rot; simp; omega
  have pos (j) (hj : j < 10) : ∃ i, i < 10 ∧ i%2 = j%2 ∧ f i = j := by
    refine ⟨(j+11-a)%10,by omega,by omega,?_⟩
    unfold f rot
    rw [if_pos (by omega)]
    omega
  have e0 := link 0 (by decide)
  have e1 := link 1 (by decide)
  have e2 := link 2 (by decide)
  have e3 := link 3 (by decide)
  have e4 := link 4 (by decide)
  have e5 := link 5 (by decide)
  have e6 := link 6 (by decide)
  have e7 := link 7 (by decide)
  have e8 := link 8 (by decide)
  have e9 := link 9 (by decide)
  have s0 := spoke 0 (by decide)
  have s2 := spoke 2 (by decide)
  have s4 := spoke 4 (by decide)
  have s6 := spoke 6 (by decide)
  have s8 := spoke 8 (by decide)

  refine ⟨?_,?_,?_⟩
  · intro h
    have t : B 1 10 := by unfold B; rw [start]; exact h
    apply no
    apply circle [0,1,10,2,3,4,5,6,7,8,9] rfl (by decide) (by decide) (by decide)
    exact ⟨e0,t,flip s2,e2,e3,e4,e5,e6,e7,e8,e9,trivial⟩

  · intro j oj ne h
    obtain ⟨i,hi,par,eq⟩ := pos j oj.1
    have n : i ≠ 1 := fun e => ne (by rw [e,start] at eq; exact eq)
    have t : B 1 i := by unfold B; rw [start,eq]; exact h
    apply no
    rcases (by omega : i=3 ∨ i=5 ∨ i=7 ∨ i=9) with rfl|rfl|rfl|rfl
    · apply circle [0,1,3,2,10,4,5,6,7,8,9] rfl (by decide) (by decide) (by decide)
      exact ⟨e0,t,flip e2,s2,flip s4,e4,e5,e6,e7,e8,e9,trivial⟩
    · apply circle [0,1,5,4,3,2,10,6,7,8,9] rfl (by decide) (by decide) (by decide)
      exact ⟨e0,t,flip e4,flip e3,flip e2,s2,flip s6,e6,e7,e8,e9,trivial⟩
    · apply circle [0,1,7,6,5,4,3,2,10,8,9] rfl (by decide) (by decide) (by decide)
      exact ⟨e0,t,flip e6,flip e5,flip e4,flip e3,flip e2,s2,flip s8,e8,e9,trivial⟩
    · apply circle [0,1,9,8,7,6,5,4,3,2,10] rfl (by decide) (by decide) (by decide)
      exact ⟨e0,t,flip e8,flip e7,flip e6,flip e5,flip e4,flip e3,flip e2,s2,flip s0,trivial⟩

  · intro h j ej g
    obtain ⟨i,hi,par,eq⟩ := pos j ej.1
    have t : B 1 11 := by unfold B; rw [start]; exact h
    have u : B i 11 := by unfold B; rw [eq]; exact g
    apply no
    rcases (by omega : i=0 ∨ i=2 ∨ i=4 ∨ i=6 ∨ i=8) with rfl|rfl|rfl|rfl|rfl
    · apply circle [0,9,8,7,6,5,4,3,2,1,11] rfl (by decide) (by decide) (by decide)
      exact ⟨flip e9,flip e8,flip e7,flip e6,flip e5,flip e4,flip e3,flip e2,flip e1,t,flip u,trivial⟩
    · apply circle [0,1,11,2,3,4,5,6,7,8,9] rfl (by decide) (by decide) (by decide)
      exact ⟨e0,t,flip u,e2,e3,e4,e5,e6,e7,e8,e9,trivial⟩
    · apply circle [0,1,11,4,3,2,10,6,7,8,9] rfl (by decide) (by decide) (by decide)
      exact ⟨e0,t,flip u,flip e3,flip e2,s2,flip s6,e6,e7,e8,e9,trivial⟩
    · apply circle [0,1,11,6,5,4,3,2,10,8,9] rfl (by decide) (by decide) (by decide)
      exact ⟨e0,t,flip u,flip e5,flip e4,flip e3,flip e2,s2,flip s8,e8,e9,trivial⟩
    · apply circle [0,1,11,8,7,6,5,4,3,2,10] rfl (by decide) (by decide) (by decide)
      exact ⟨e0,t,flip u,flip e7,flip e6,flip e5,flip e4,flip e3,flip e2,s2,flip s0,trivial⟩

private theorem odds : Picks 5 O :=
  ⟨fun i => 2*i+1, fun _ _ => ⟨by dsimp; omega,by dsimp; omega⟩, by intro i j _ _ h; dsimp at h; omega⟩

private theorem evens : Covered 5 E :=
  ⟨fun i => 2*i,fun x _ => ⟨x/2, by omega, by dsimp; omega⟩⟩

-- Choose the remaining three odds freely after prescribing the two endpoints.
private theorem complete (a b : Nat) :
    ∃ c d f, O c ∧ O d ∧ O f ∧ c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c ∧
                                       f ≠ a ∧ f ≠ b ∧ f ≠ c ∧ f ≠ d := by
  have two := (one_cover a).add (one_cover b)
  obtain ⟨c,oc,nc⟩ := has_extra odds two (by decide)
  have three := two.add (one_cover c)
  obtain ⟨d,od,nd⟩ := has_extra odds three (by decide)
  obtain ⟨f,of',nf⟩ := has_extra odds (three.add (one_cover d)) (by decide)
  exact ⟨c,d,f,oc,od,of',by omega,by omega,by omega,by omega,by omega,
    by omega,by omega,by omega,by omega⟩

private theorem cl (H : Fan P) (oa : O a) (ob : O b) (ne : a ≠ b) : P.r a b :=
  (P.casesAt _ _ (by omega) (by omega) ne).resolve_right ((around H oa (y:=11) (by decide)).2.1 b ob ne)

private theorem redHub (H : Fan P) (oa : O a) : P.r a 10 :=
  (P.casesAt _ _ (by omega) (by omega) (by omega)).resolve_right
    (around H oa (y:=11) (by decide)).1

-- The five distinct mates of the odds avoid both the hub and the odd positions.
private theorem mates (H : Fan P) : Picks 5 (fun j => (E j ∨ Tail j) ∧ ∃ i, O i ∧ WM P i j) := by
  apply inject P 5 (by decide)
  intro i j hi w
  have oi : O (2*i+1) := ⟨by omega,by omega⟩
  refine ⟨?_,2*i+1,oi,w⟩
  obtain ⟨hj,ne,_,blue⟩ := w
  obtain ⟨ex,other,_⟩ := around H oi (y:=11) (by decide)
  by_cases ej : E j
  · exact .inl ej
  by_cases tj : Tail j
  · exact .inr tj
  rcases (by unfold E at ej; unfold Tail at tj; omega : j = 10 ∨ O j) with rfl|oj
  · exact False.elim (ex blue)
  exact False.elim (other _ oj ne blue)

-- Two of these mates are even. A red star from y to all evens would
-- connect their wild edges to a spanning path in the six-vertex red clique.
private theorem noOdd (H : Fan P) (ty : Tail y) (oa : O a) : ¬ P.b a y := by
  intro contact
  have avoid := (around H oa ty).2.2 contact
  have red (j) (ej : E j) : P.r j y :=
    (P.casesAt _ _ (by omega) (by omega) (by omega)).resolve_right (avoid j ej)
  have outside := (one_cover 11).add (one_cover 12)
  obtain ⟨k,⟨tk,i,oi,rk⟩,nk⟩ := has_extra (mates H) outside (by decide)
  obtain ⟨l,⟨tl,j,oj,rl⟩,nl⟩ := has_extra (mates H) (outside.add (one_cover k)) (by decide)
  have ek : E k := tk.resolve_right (by intro h; omega)
  have el : E l := tl.resolve_right (by intro h; omega)
  obtain ⟨_,ik,rik,bik⟩ := rk
  obtain ⟨_,jl,rjl,bjl⟩ := rl
  have ij : i ≠ j := by
    rintro rfl
    exact P.one i k l (by omega) (by omega) (by omega) ik jl (by omega) rik bik rjl bjl
  have kl : k ≠ l := fun h => nl (.inr h.symm)
  obtain ⟨c,d,f,oc,od,of',ca,cb,da,db,dc,fa,fb,fc,fd⟩ := complete i j
  apply P.nr
  apply circle (k:=9) [i,k,y,l,j,c,d,10,f] rfl (by decide)
  · simp [List.nodup_cons]
    repeat' first | apply And.intro | assumption | (apply Ne.symm; assumption) | omega (config := {splitDisjunctions := false})
  · simp <;> repeat' first | apply And.intro | omega (config := {splitDisjunctions := false})
  exact ⟨rik,red _ ek,P.rs (red _ el),P.rs rjl,cl H oj oc cb.symm,cl H oc od dc.symm,
    redHub H od,P.rs (redHub H of'),cl H of' oi fa,trivial⟩

-- Thus all five mates are in the five even positions, exhausting them.
private theorem hit (H : Fan P) (ee : E e) : ∃ i, O i ∧ WM P i e := by
  obtain ⟨j,⟨t,i,oi,w⟩,miss⟩ := has_extra (mates H) (evens.erase ee) (by decide)
  have ej : E j := t.resolve_right (fun ty => noOdd H ty oi w.2.2.2)
  have eq : j = e := Classical.byContradiction (fun h => miss ⟨ej,h⟩)
  subst j
  exact ⟨i,oi,w⟩

-- A second red edge at an even position, now to either tail vertex,
-- would close a nine-cycle through all five odds and all three outsiders.
private theorem blue (H : Fan P) (ee : E e) (ty : Tail y) : P.b e y := by
  refine (P.casesAt _ _ (by omega) (by omega) (by omega)).resolve_left ?_
  intro r
  let z := 23-y
  have tz : Tail z := by unfold z; constructor <;> omega
  have yz : y ≠ z := by unfold z; omega
  have red {i u} (oi : O i) (tu : Tail u) : P.r i u :=
    (P.casesAt _ _ (by omega) (by omega) (by omega)).resolve_right (noOdd H tu oi)
  obtain ⟨i,oi,_,_,ri,_⟩ := hit H ee
  obtain ⟨j,oj,ji⟩ := has_extra odds (one_cover i) (by decide)
  obtain ⟨c,d,f,oc,od,of',ca,cb,da,db,dc,fa,fb,fc,fd⟩ := complete i j
  apply P.nr
  apply circle (k:=9) [i,e,y,j,c,z,d,10,f] rfl (by decide)
  · simp [List.nodup_cons]
    repeat' first | apply And.intro | assumption | (apply Ne.symm; assumption) | omega (config := {splitDisjunctions := false})
  · simp <;> repeat' first | apply And.intro | omega (config := {splitDisjunctions := false})
  exact ⟨ri,r,P.rs (red oj ty),cl H oj oc cb.symm,red oc tz,P.rs (red od tz),
    redHub H od,P.rs (redHub H of'),cl H of' oi fa,trivial⟩

-- The mate of 11 cannot be odd or even, but either of its last two
-- possibilities extends the blue path 0,1,...,8 to an eleven-cycle.
theorem impossible (H : Fan P) : False := by
  obtain ⟨y,hy,ne,ry,by'⟩ := P.matched 11 (by decide)
  by_cases oy : O y
  · exact noOdd H (y:=11) (by decide) oy (P.bs by')
  by_cases ey : E y
  · obtain ⟨a,oa,_,ay,ra,ba⟩ := hit H ey
    exact P.one y 11 a hy (by decide) (by omega) ne.symm ay.symm (by omega)
      (P.rs ry) (P.bs by') (P.rs ra) (P.bs ba)
  have oy' : y=10 ∨ y=12 := by unfold O at oy; unfold E at ey; omega
  have endEdge : P.b 8 y := by
    rcases oy' with rfl|rfl
    · exact H.hub 8 (by decide)
    exact blue H (by decide) (by decide)
  apply P.nb
  apply circle (k:=11) [0,1,2,3,4,5,6,7,8,y,11] rfl (by decide)
  · rcases oy' with rfl|rfl <;> decide
  · rcases oy' with rfl|rfl <;> decide
  exact ⟨H.ring 0 (by decide),H.ring 1 (by decide),H.ring 2 (by decide),H.ring 3 (by decide),
    H.ring 4 (by decide),H.ring 5 (by decide),H.ring 6 (by decide),H.ring 7 (by decide),
    endEdge,P.bs by',P.bs (blue H (e:=0) (y:=11) (by decide) (by decide)),trivial⟩

end Fan
end WildCycles.Ring.G10
