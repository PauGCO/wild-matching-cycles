import PanelXI
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace WildCycles.Table
variable {E : Adj}

theorem fast10 {n : Nat} (code a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Nat)
    (h0 : Ring.tagAt n code a0=1) (h1 : Ring.tagAt n code a1=2) (h2 : Ring.tagAt n code a2=3) (h3 : Ring.tagAt n code a3=4) (h4 : Ring.tagAt n code a4=5) (h5 : Ring.tagAt n code a5=6) (h6 : Ring.tagAt n code a6=7) (h7 : Ring.tagAt n code a7=8) (h8 : Ring.tagAt n code a8=9) (h9 : Ring.tagAt n code a9=10)
    (e0 : E a0 a1) (e1 : E a1 a2) (e2 : E a2 a3) (e3 : E a3 a4) (e4 : E a4 a5) (e5 : E a5 a6) (e6 : E a6 a7) (e7 : E a7 a8) (e8 : E a8 a9) (e9 : E a9 a0) :
    Has n 10 E := by
  let f := fun i : Nat => if i=0 then a0 else if i=1 then a1 else if i=2 then a2 else if i=3 then a3 else if i=4 then a4 else if i=5 then a5 else if i=6 then a6 else if i=7 then a7 else if i=8 then a8 else a9
  have cases : ∀i,i<10 → i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 := by intro i hi;omega
  have lab : ∀i,i<10 → Ring.tagAt n code (f i)=i+1 := by
    intro i hi
    rcases cases _ hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
  refine ⟨⟨f,by decide,?_,?_,?_⟩⟩
  · intro i hi
    have := lab _ hi
    unfold Ring.tagAt at this
    split at this <;> omega
  · intro i j hi hj e
    have t := lab i hi
    rw [e,lab _ hj] at t;omega
  · intro i hi
    rcases cases _ hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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

theorem forbid4 (P : Desk 13 9 10 3) (x i j k l : Nat)
    (lo : 9≤x) (hi : x<13) (il : i<j) (jl : j<k) (kl : k<l) (lt : l<9)
    (b0 : P.b x i) (b1 : P.b x j) (b2 : P.b x k) (b3 : P.b x l) : False := by
  have cap := P.cap x lo hi
  have := cap.exhaust3 (a:=i) (b:=j) (c:=k) (d:=l)
    ⟨by omega,b0⟩ ⟨by omega,b1⟩ ⟨by omega,b2⟩ (by omega) (by omega) (by omega) ⟨lt,b3⟩
  omega

end WildCycles.Table
