import TagsElevenXI
import Order
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace WildCycles.Table
variable {E : Adj}


theorem fast12 {n : Nat} (code a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Nat)
    (h0 : Ring.tagAt n code a0=1) (h1 : Ring.tagAt n code a1=2) (h2 : Ring.tagAt n code a2=3) (h3 : Ring.tagAt n code a3=4) (h4 : Ring.tagAt n code a4=5) (h5 : Ring.tagAt n code a5=6) (h6 : Ring.tagAt n code a6=7) (h7 : Ring.tagAt n code a7=8) (h8 : Ring.tagAt n code a8=9) (h9 : Ring.tagAt n code a9=10) (h10 : Ring.tagAt n code a10=11) (h11 : Ring.tagAt n code a11=12)
    (e0 : E a0 a1) (e1 : E a1 a2) (e2 : E a2 a3) (e3 : E a3 a4) (e4 : E a4 a5) (e5 : E a5 a6) (e6 : E a6 a7) (e7 : E a7 a8) (e8 : E a8 a9) (e9 : E a9 a10) (e10 : E a10 a11) (e11 : E a11 a0) :
    Has n 12 E := by
  let f := fun i : Nat => if i=0 then a0 else if i=1 then a1 else if i=2 then a2 else if i=3 then a3 else if i=4 then a4 else if i=5 then a5 else if i=6 then a6 else if i=7 then a7 else if i=8 then a8 else if i=9 then a9 else if i=10 then a10 else a11
  have cases : ∀i,i<12 → i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 := by intro i hi;omega
  have lab : ∀i,i<12 → Ring.tagAt n code (f i)=i+1 := by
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
    have := lab i hi
    unfold Ring.tagAt at this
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

theorem fast13 {n : Nat} (code a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Nat)
    (h0 : Ring.tagAt n code a0=1) (h1 : Ring.tagAt n code a1=2) (h2 : Ring.tagAt n code a2=3) (h3 : Ring.tagAt n code a3=4) (h4 : Ring.tagAt n code a4=5) (h5 : Ring.tagAt n code a5=6) (h6 : Ring.tagAt n code a6=7) (h7 : Ring.tagAt n code a7=8) (h8 : Ring.tagAt n code a8=9) (h9 : Ring.tagAt n code a9=10) (h10 : Ring.tagAt n code a10=11) (h11 : Ring.tagAt n code a11=12) (h12 : Ring.tagAt n code a12=13)
    (e0 : E a0 a1) (e1 : E a1 a2) (e2 : E a2 a3) (e3 : E a3 a4) (e4 : E a4 a5) (e5 : E a5 a6) (e6 : E a6 a7) (e7 : E a7 a8) (e8 : E a8 a9) (e9 : E a9 a10) (e10 : E a10 a11) (e11 : E a11 a12) (e12 : E a12 a0) :
    Has n 13 E := by
  let f := fun i : Nat => if i=0 then a0 else if i=1 then a1 else if i=2 then a2 else if i=3 then a3 else if i=4 then a4 else if i=5 then a5 else if i=6 then a6 else if i=7 then a7 else if i=8 then a8 else if i=9 then a9 else if i=10 then a10 else if i=11 then a11 else a12
  have cases : ∀i,i<13 → i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 := by intro i hi;omega
  have lab : ∀i,i<13 → Ring.tagAt n code (f i)=i+1 := by
    intro i hi
    rcases cases _ hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
    · exact h12
  refine ⟨⟨f,by decide,?_,?_,?_⟩⟩
  · intro i hi
    have := lab i hi
    unfold Ring.tagAt at this
    split at this <;> omega
  · intro i j hi hj e
    have t := lab i hi
    rw [e,lab _ hj] at t;omega
  · intro i hi
    rcases cases _ hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
    · exact e12

theorem fast14 {n : Nat} (code a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : Nat)
    (h0 : Ring.tagAt n code a0=1) (h1 : Ring.tagAt n code a1=2) (h2 : Ring.tagAt n code a2=3) (h3 : Ring.tagAt n code a3=4) (h4 : Ring.tagAt n code a4=5) (h5 : Ring.tagAt n code a5=6) (h6 : Ring.tagAt n code a6=7) (h7 : Ring.tagAt n code a7=8) (h8 : Ring.tagAt n code a8=9) (h9 : Ring.tagAt n code a9=10) (h10 : Ring.tagAt n code a10=11) (h11 : Ring.tagAt n code a11=12) (h12 : Ring.tagAt n code a12=13) (h13 : Ring.tagAt n code a13=14)
    (e0 : E a0 a1) (e1 : E a1 a2) (e2 : E a2 a3) (e3 : E a3 a4) (e4 : E a4 a5) (e5 : E a5 a6) (e6 : E a6 a7) (e7 : E a7 a8) (e8 : E a8 a9) (e9 : E a9 a10) (e10 : E a10 a11) (e11 : E a11 a12) (e12 : E a12 a13) (e13 : E a13 a0) :
    Has n 14 E := by
  let f := fun i : Nat => if i=0 then a0 else if i=1 then a1 else if i=2 then a2 else if i=3 then a3 else if i=4 then a4 else if i=5 then a5 else if i=6 then a6 else if i=7 then a7 else if i=8 then a8 else if i=9 then a9 else if i=10 then a10 else if i=11 then a11 else if i=12 then a12 else a13
  have cases : ∀i,i<14 → i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 := by intro i hi;omega
  have lab : ∀i,i<14 → Ring.tagAt n code (f i)=i+1 := by
    intro i hi
    rcases cases _ hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
    · exact h12
    · exact h13
  refine ⟨⟨f,by decide,?_,?_,?_⟩⟩
  · intro i hi
    have := lab i hi
    unfold Ring.tagAt at this
    split at this <;> omega
  · intro i j hi hj e
    have t := lab i hi
    rw [e,lab _ hj] at t;omega
  · intro i hi
    rcases cases _ hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
    · exact e12
    · exact e13

theorem forbid6 {n m s : Nat} (P : Desk n m s 5) (x a0 a1 a2 a3 a4 a5 : Nat)
    (lo : m≤x) (hi : x<n) (l0 : a0<a1) (l1 : a1<a2) (l2 : a2<a3) (l3 : a3<a4) (l4 : a4<a5) (lt : a5<m)
    (b0 : P.b x a0) (b1 : P.b x a1) (b2 : P.b x a2) (b3 : P.b x a3) (b4 : P.b x a4) (b5 : P.b x a5) : False := by
  have c0 := P.cap x lo hi
  have c1 := c0.erase (x:=a0) ⟨by omega,b0⟩
  have c2 := c1.erase (x:=a1) ⟨⟨by omega,b1⟩,by omega⟩
  have c3 := c2.erase (x:=a2) ⟨⟨⟨by omega,b2⟩,by omega⟩,by omega⟩
  have c4 := c3.erase (x:=a3) ⟨⟨⟨⟨by omega,b3⟩,by omega⟩,by omega⟩,by omega⟩
  have c5 := c4.erase (x:=a4) ⟨⟨⟨⟨⟨by omega,b4⟩,by omega⟩,by omega⟩,by omega⟩,by omega⟩
  obtain ⟨f,h⟩ := c5
  obtain ⟨j,hj,_⟩ := h a5 ⟨⟨⟨⟨⟨⟨by omega,b5⟩,by omega⟩,by omega⟩,by omega⟩,by omega⟩,by omega⟩
  omega

def Quint12 (i j k l : Nat) : Prop :=
  ∀P : Desk 16 12 12 5, (∀a,a<12 → P.b a (step 12 a)) →
    P.b 12 0 → P.b 12 i → P.b 12 j → P.b 12 k → P.b 12 l → False

end WildCycles.Table
