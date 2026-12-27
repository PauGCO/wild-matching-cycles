import Panel
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace WildCycles.Ring
open Split
variable {m n i x y z u v k a b d : Nat} {G : Game n}

def Normal (m u v : Nat) := 2≤u ∧ 2*u≤v ∧ u+v≤m ∧ (u+v=m → v=2*u)

def Checked (m : Nat) := ∀u v, Normal m u v → Triple m u v

theorem gaps (xy : a+2≤b) (yz : b+2≤d) (top : d<m) (za : d+2≤m+a) :
    Normal m (b-a) (d-a) ∨ Normal m (d-b) (m-b+a) ∨ Normal m (m-d+a) (m-d+b) := by
  unfold Normal
  omega

theorem rotate (tests : Checked m) (c : Tour n m G.blue) (H : PairedRing (G:=G) c)
    (sz : n=m+3) (hx : c.Out x) (nr : ¬Has n 9 G.red) (nb : ¬Has n (m+1) G.blue)
    (nm : Normal m u v) (hi : i<m)
    (e : G.blue x (c.v i)) (e' : G.blue x (c.v (rotateAt m i u)))
    (e'' : G.blue x (c.v (rotateAt m i v))) : False := by
  have check := tests u v nm
  unfold Normal at nm
  let C := c.shift hi
  have HH : PairedRing (G:=G) C := fun j hj => H _ (rot_lt hi hj)
  have out : C.Out x := ⟨hx.1,fun j hj => hx.2 _ (rot_lt hi hj)⟩
  have root : G.blue x (C.v 0) := by
    change G.blue x (c.v (rotateAt m i 0))
    rwa [show rotateAt m i 0=i by simp [rotateAt,hi]]
  obtain ⟨y,hy,yx⟩ := has_extra (C.outsiders (k:=3) (by omega) (by omega)) (one_cover x) (by decide)
  obtain ⟨z,hz,other⟩ := has_extra (C.outsiders (k:=3) (by omega) (by omega))
    ((one_cover x).add (one_cover y)) (by decide)
  have zx : z≠x := fun eq => other (.inl eq)
  have zy : z≠y := fun eq => other (.inr eq)
  by_cases ym : mate y<n
  · exact transport C HH sz out hy hz (Ne.symm yx) zx.symm zy.symm ym nr nb check
      (by omega) (by omega) root e' e''
  have zm : mate z<n := by
    have := hy.1
    have := hz.1
    unfold mate at *
    split at ym <;> split <;> omega
  exact transport C HH sz out hz hy zx.symm (Ne.symm yx) zy zm nr nb check
    (by omega) (by omega) root e' e''

theorem sorted (tests : Checked m) (c : Tour n m G.blue) (H : PairedRing (G:=G) c)
    (sz : n=m+3) (hx : c.Out x) (nr : ¬Has n 9 G.red) (nb : ¬Has n (m+1) G.blue)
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
  · apply rotate tests c H sz hx nr nb n1 ea.1 ea.2
    · rw [show rotateAt m a (b-a)=b by unfold rotateAt;split <;> omega];exact eb.2
    rw [show rotateAt m a (d-a)=d by unfold rotateAt;split <;> omega];exact ed.2
  · apply rotate tests c H sz hx nr nb n2 eb.1 eb.2
    · rw [show rotateAt m b (d-b)=d by unfold rotateAt;split <;> omega];exact ed.2
    rw [show rotateAt m b (m-b+a)=a by unfold rotateAt;split <;> omega];exact ea.2
  apply rotate tests c H sz hx nr nb n3 ed.1 ed.2
  · rw [show rotateAt m d (m-d+a)=a by unfold rotateAt;split <;> omega];exact ea.2
  rw [show rotateAt m d (m-d+b)=b by unfold rotateAt;split <;> omega];exact eb.2

theorem three (tests : Checked m) (c : Tour n m G.blue) (H : PairedRing (G:=G) c)
    (sz : n=m+3) (hx : c.Out x) (nr : ¬Has n 9 G.red) (nb : ¬Has n (m+1) G.blue)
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
    · exact sorted tests c H sz hx nr nb l q r ab bc
    by_cases ac : f 0 < f 2
    · exact sorted tests c H sz hx nr nb l r q ac (by omega)
    exact sorted tests c H sz hx nr nb r l q (by omega) ab
  by_cases ac : f 0 < f 2
  · exact sorted tests c H sz hx nr nb q l r (by omega) ac
  by_cases bc : f 1 < f 2
  · exact sorted tests c H sz hx nr nb q r l bc (by omega)
  exact sorted tests c H sz hx nr nb r q l (by omega) (by omega)
end WildCycles.Ring
