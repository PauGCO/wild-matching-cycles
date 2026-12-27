import OpenJoinXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem fit_change (fit : Fit G A P V F L j a b) (sub : ∀u,V u → U u) :
    Fit G A P U F L j a b := by
  obtain ⟨f,e,g,H,en⟩ := fit
  exact ⟨f,e,g,⟨⟨H.S.row,H.S.gaps,H.S.ways.mapPred sub,H.S.edge⟩,H.bare,H.paid⟩,en⟩

theorem terminal_fit {E : Nat}
    (C : Board G A P V F L p B (w-(i-1+(l-1))) a b)
    (base : Fit G A P V F L 0 a b) (ha : A a) (hb : A b)
    (lo : 1≤q) (scale : w=p+q+1) (bound : B≤w+q+1+E) (tiny : E≤1)
    (ii : i=1 ∨ i=2) (ll : l=1 ∨ l=2)
    (all : j+(i-1+(l-1))=p)
    (xred : Picks (w+E-(i-1+(l-1))) (fun v => V v ∧ G.red x v))
    (yred : Picks (w+E-(i-1+(l-1))) (fun v => V v ∧ G.red y v)) :
    Fit G A P V F L j a b ∨
      (i=1 ∧ 1≤j ∧ Opened G A P V F L (j-1) b x) ∨
      (l=1 ∧ 1≤j ∧ Opened G A P V F L (j-1) a y) := by
  by_cases zero : j=0
  · subst j;exact .inl base
  by_cases good : Fit G A P V F L j a b
  · exact .inl good
  right;apply Classical.byContradiction;intro no
  have work : Fit G A P V F L (j-1) a b := by
    refine grow C ha hb base ?_
    intro z hz
    have mul := Nat.mul_le_mul_right (w-(i-1+(l-1))-z) (show 2≤p-z by omega)
    by_cases small : p-z=2
    · omega
    have big := Nat.mul_le_mul_right (w-(i-1+(l-1))-z) (show 3≤p-z by omega)
    omega
  obtain ⟨f,e,g,H,en⟩ := work
  have normal : ∃f e, Frame G A P V F L (j-1) f e g ∧ f 0=a ∧ f (L-1)=b := by
    rcases en with t|t
    · exact ⟨_,_,H,t⟩
    exact ⟨_,_,rev H,by simpa only [Nat.sub_zero] using t.2,by simpa only [Nat.sub_self] using t.1⟩
  obtain ⟨r,s,W,ra,rb⟩ := normal
  let t := if i=1 then q+2+E else 0
  let z := if l=1 then q+2+E else 0
  have ticket := terminal_jam (x:=x) (y:=y) (t:=t) (s:=z) C W ra rb ha hb
    (by rwa [show j-1+1=j by omega])
    (by
      by_cases direct : i=1
      · right;refine ⟨?_,fun h => no (.inl ⟨direct,by omega,h⟩)⟩
        rwa [show t+(j-1)=w+E-(i-1+(l-1)) by unfold t;rw [if_pos direct];omega]
      left;exact if_neg direct)
    (by
      by_cases direct : l=1
      · right;refine ⟨?_,fun h => no (.inr ⟨direct,by omega,h⟩)⟩
        rwa [show z+(j-1)=w+E-(i-1+(l-1)) by unfold z;rw [if_pos direct];omega]
      left;exact if_neg direct) (by omega) (by omega)
  rw [show w-(i-1+(l-1))-(j-1)=q+2 by omega] at ticket
  unfold t z at ticket
  rcases ii with rfl|rfl <;> rcases ll with rfl|rfl <;>
    simp only [↓reduceIte,Nat.reduceEqDiff] at ticket <;>
    first
    | rw [show p-(j-1)=1 by omega] at ticket;omega
    | rw [show p-(j-1)=2 by omega] at ticket;omega
    | rw [show p-(j-1)=3 by omega] at ticket;omega

#print axioms Track.terminal_fit
end WildCycles.Track
