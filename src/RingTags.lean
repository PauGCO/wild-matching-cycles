import Panel
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace WildCycles.Ring
def tagAt (n code v : Nat) := if v<n then Nat.mod (Nat.shiftRight code (Nat.mul 4 v)) 16 else 0
variable {E : Adj}

theorem fast9 {n : Nat} (code a0 a1 a2 a3 a4 a5 a6 a7 a8 : Nat)
    (h0 : tagAt n code a0=1) (h1 : tagAt n code a1=2) (h2 : tagAt n code a2=3) (h3 : tagAt n code a3=4) (h4 : tagAt n code a4=5) (h5 : tagAt n code a5=6) (h6 : tagAt n code a6=7) (h7 : tagAt n code a7=8) (h8 : tagAt n code a8=9)
    (e0 : E a0 a1) (e1 : E a1 a2) (e2 : E a2 a3) (e3 : E a3 a4) (e4 : E a4 a5) (e5 : E a5 a6) (e6 : E a6 a7) (e7 : E a7 a8) (e8 : E a8 a0) :
    Has n 9 E := by
  let f := fun i : Nat => if i=0 then a0 else if i=1 then a1 else if i=2 then a2 else if i=3 then a3 else if i=4 then a4 else if i=5 then a5 else if i=6 then a6 else if i=7 then a7 else a8
  have cases : ∀i,i<9 → i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 := by intro i hi;omega
  have lab : ∀i,i<9 → tagAt n code (f i)=i+1 := by
    intro i hi
    rcases cases _ hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
    · exact h8
  refine ⟨⟨f,by decide,?_,?_,?_⟩⟩
  · intro i hi
    have := lab _ hi
    unfold tagAt at this
    split at this <;> omega
  · intro i j hi hj e
    have t := lab i hi
    rw [e,lab _ hj] at t;omega
  · intro i hi
    rcases cases _ hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact e0
    · exact e1
    · exact e2
    · exact e3
    · exact e4
    · exact e5
    · exact e6
    · exact e7
    · exact e8

theorem fast11 {n : Nat} (code a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Nat)
    (h0 : tagAt n code a0=1) (h1 : tagAt n code a1=2) (h2 : tagAt n code a2=3) (h3 : tagAt n code a3=4) (h4 : tagAt n code a4=5) (h5 : tagAt n code a5=6) (h6 : tagAt n code a6=7) (h7 : tagAt n code a7=8) (h8 : tagAt n code a8=9) (h9 : tagAt n code a9=10) (h10 : tagAt n code a10=11)
    (e0 : E a0 a1) (e1 : E a1 a2) (e2 : E a2 a3) (e3 : E a3 a4) (e4 : E a4 a5) (e5 : E a5 a6) (e6 : E a6 a7) (e7 : E a7 a8) (e8 : E a8 a9) (e9 : E a9 a10) (e10 : E a10 a0) :
    Has n 11 E := by
  let f := fun i : Nat => if i=0 then a0 else if i=1 then a1 else if i=2 then a2 else if i=3 then a3 else if i=4 then a4 else if i=5 then a5 else if i=6 then a6 else if i=7 then a7 else if i=8 then a8 else if i=9 then a9 else a10
  have cases : ∀i,i<11 → i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 := by intro i hi;omega
  have lab : ∀i,i<11 → tagAt n code (f i)=i+1 := by
    intro i hi
    rcases cases _ hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
    · exact h8
    · exact h9
    · exact h10
  refine ⟨⟨f,by decide,?_,?_,?_⟩⟩
  · intro i hi
    have := lab _ hi
    unfold tagAt at this
    split at this <;> omega
  · intro i j hi hj e
    have t := lab i hi
    rw [e,lab _ hj] at t;omega
  · intro i hi
    rcases cases _ hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact e0
    · exact e1
    · exact e2
    · exact e3
    · exact e4
    · exact e5
    · exact e6
    · exact e7
    · exact e8
    · exact e9
    · exact e10

theorem fast12 {n : Nat} (code a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Nat)
    (h0 : tagAt n code a0=1) (h1 : tagAt n code a1=2) (h2 : tagAt n code a2=3) (h3 : tagAt n code a3=4) (h4 : tagAt n code a4=5) (h5 : tagAt n code a5=6) (h6 : tagAt n code a6=7) (h7 : tagAt n code a7=8) (h8 : tagAt n code a8=9) (h9 : tagAt n code a9=10) (h10 : tagAt n code a10=11) (h11 : tagAt n code a11=12)
    (e0 : E a0 a1) (e1 : E a1 a2) (e2 : E a2 a3) (e3 : E a3 a4) (e4 : E a4 a5) (e5 : E a5 a6) (e6 : E a6 a7) (e7 : E a7 a8) (e8 : E a8 a9) (e9 : E a9 a10) (e10 : E a10 a11) (e11 : E a11 a0) :
    Has n 12 E := by
  let f := fun i : Nat => if i=0 then a0 else if i=1 then a1 else if i=2 then a2 else if i=3 then a3 else if i=4 then a4 else if i=5 then a5 else if i=6 then a6 else if i=7 then a7 else if i=8 then a8 else if i=9 then a9 else if i=10 then a10 else a11
  have cases : ∀i,i<12 → i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 := by intro i hi;omega
  have lab : ∀i,i<12 → tagAt n code (f i)=i+1 := by
    intro i hi
    rcases cases _ hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
    · exact h8
    · exact h9
    · exact h10
    · exact h11
  refine ⟨⟨f,by decide,?_,?_,?_⟩⟩
  · intro i hi
    have := lab _ hi
    unfold tagAt at this
    split at this <;> omega
  · intro i j hi hj e
    have t := lab i hi
    rw [e,lab _ hj] at t;omega
  · intro i hi
    rcases cases _ hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact e0
    · exact e1
    · exact e2
    · exact e3
    · exact e4
    · exact e5
    · exact e6
    · exact e7
    · exact e8
    · exact e9
    · exact e10
    · exact e11
end WildCycles.Ring
