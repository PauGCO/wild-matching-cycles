import TenProofAll
import Rotation
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace WildCycles.Table
open Split Ring
variable {m n i x y z u v k a b d : Nat} {G : Game n}

theorem shift_cap {D : Nat} (c : Tour n m G.blue) (hi : i<m)
    (top : ∀u,c.Out u → Covered D (Mask G c u)) :
    ∀u,(c.shift hi).Out u → Covered D (Mask G (c.shift hi) u) := by
  intro u hu
  let inv := fun j => if i≤j then j-i else m+j-i
  have hold : c.Out u := by
    refine ⟨hu.1,?_⟩
    intro j hj e
    have rev : rotateAt m i (inv j)=j := by unfold inv rotateAt;split <;> split <;> omega
    apply hu.2 (inv j) (by unfold inv;split <;> omega)
    change u=c.v (rotateAt m i (inv j))
    rwa [rev]
  apply restrict_cov ((top _ hold).map inv)
  intro j hj
  have := hj.1
  exact ⟨rotateAt m i j,⟨rot_lt hi hj.1,hj.2⟩,by unfold inv rotateAt;split <;> split <;> omega⟩

theorem cases9 (nm : Normal 9 u v) : Triple9 u v := by
  unfold Normal at nm
  have cases : u=2 ∧ v=4 ∨ u=2 ∧ v=5 ∨ u=2 ∧ v=6 ∨ u=3 ∧ v=6 := by omega
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Ten.contacts24
  · exact Ten.contacts25
  · exact Ten.contacts26
  exact Ten.contacts36

theorem start9 (mm : m=9) (c : Tour n m G.blue) (top : ∀u,c.Out u → Covered 3 (Mask G c u)) (H : PairedRing (G:=G) c)
    (sz : n=m+4) (hx : c.Out x) (nr : ¬Has n 10 G.red) (nb : ¬Has n (m+1) G.blue)
    (nm : Normal m u v) (hi : i<m)
    (e : G.blue x (c.v i)) (e' : G.blue x (c.v (rotateAt m i u)))
    (e'' : G.blue x (c.v (rotateAt m i v))) : False := by
  have check := cases9 (u:=u) (v:=v) (by rwa [←mm])
  unfold Normal at nm
  let C := c.shift hi
  have HH : PairedRing (G:=G) C := fun j hj => H _ (rot_lt hi hj)
  have out : C.Out x := ⟨hx.1,fun j hj => hx.2 _ (rot_lt hi hj)⟩
  have root : G.blue x (C.v 0) := by
    change G.blue x (c.v (rotateAt m i 0))
    rwa [show rotateAt m i 0=i by simp [rotateAt,hi]]

  subst m;subst n
  obtain ⟨P,h,f⟩ := assign C HH out nr nb (by decide) (shift_cap c hi top)
  exact check P h (f _ (by decide) root) (f _ (by omega) e') (f _ (by omega) e'')

theorem sorted9 (mm : m=9) (c : Tour n m G.blue) (top : ∀u,c.Out u → Covered 3 (Mask G c u)) (H : PairedRing (G:=G) c)
    (sz : n=m+4) (hx : c.Out x) (nr : ¬Has n 10 G.red) (nb : ¬Has n (m+1) G.blue)
    (ea : Mask G c x a) (eb : Mask G c x b) (ed : Mask G c x d)
    (ab : a<b) (bd : b<d) : False := by
  have stop : Stuck G c := fun ⟨r,_⟩ => nb ⟨r⟩
  have da := ed.1
  have xy : a+2≤b := by
    by_cases h : a+1=b
    · exfalso;exact no_next c stop hx ea (by rw [show step m a=b by unfold step;split <;> omega];exact eb.2)
    omega
  have yz : b+2≤d := by
    by_cases h : b+1=d
    · exfalso;exact no_next c stop hx eb (by rw [show step m b=d by unfold step;split <;> omega];exact ed.2)
    omega
  have za : d+2≤m+a := by
    by_cases h : d+1=m ∧ a=0
    · exfalso;exact no_next c stop hx ed (by rw [show step m d=a by unfold step;split <;> omega];exact ea.2)
    omega
  rcases gaps xy yz da za with n1|n2|n3
  · apply start9 mm c top H sz hx nr nb n1 ea.1 ea.2
    · rw [show rotateAt m a (b-a)=b by unfold rotateAt;split <;> omega];exact eb.2
    rw [show rotateAt m a (d-a)=d by unfold rotateAt;split <;> omega];exact ed.2
  · apply start9 mm c top H sz hx nr nb n2 eb.1 eb.2
    · rw [show rotateAt m b (d-b)=d by unfold rotateAt;split <;> omega];exact ed.2
    rw [show rotateAt m b (m-b+a)=a by unfold rotateAt;split <;> omega];exact ea.2
  apply start9 mm c top H sz hx nr nb n3 ed.1 ed.2
  · rw [show rotateAt m d (m-d+a)=a by unfold rotateAt;split <;> omega];exact ea.2
  rw [show rotateAt m d (m-d+b)=b by unfold rotateAt;split <;> omega];exact eb.2

theorem three9 (mm : m=9) (c : Tour n m G.blue) (top : ∀u,c.Out u → Covered 3 (Mask G c u)) (H : PairedRing (G:=G) c)
    (sz : n=m+4) (hx : c.Out x) (nr : ¬Has n 10 G.red) (nb : ¬Has n (m+1) G.blue)
    (p : Picks 3 (Mask G c x)) : False := by
  obtain ⟨f,h,inj⟩ := p
  have l := h 0 (by decide)
  have q := h 1 (by decide)
  have r := h 2 (by decide)
  have a : f 0≠f 1 := fun e => (by decide : 0≠1) (inj _ _ (by decide) (by decide) e)
  have b : f 0≠f 2 := fun e => (by decide : 0≠2) (inj _ _ (by decide) (by decide) e)
  have d : f 1≠f 2 := fun e => (by decide : 1≠2) (inj _ _ (by decide) (by decide) e)
  by_cases ab : f 0 < f 1
  · by_cases bc : f 1 < f 2
    · exact sorted9 mm c top H sz hx nr nb l q r ab bc
    by_cases ac : f 0 < f 2
    · exact sorted9 mm c top H sz hx nr nb l r q ac (by omega)
    exact sorted9 mm c top H sz hx nr nb r l q (by omega) ab
  by_cases ac : f 0 < f 2
  · exact sorted9 mm c top H sz hx nr nb q l r (by omega) ac
  by_cases bc : f 1 < f 2
  · exact sorted9 mm c top H sz hx nr nb q r l bc (by omega)
  exact sorted9 mm c top H sz hx nr nb r q l (by omega) (by omega)

theorem ten_test : RingTest 10 10 3 := by
  intro G c H no ⟨x,hx,p⟩ top
  apply Classical.byContradiction;intro nr
  exact three9 (by decide) c top H (by decide) hx nr no p

#check ten_test
#print axioms Table.ten_test
end WildCycles.Table
