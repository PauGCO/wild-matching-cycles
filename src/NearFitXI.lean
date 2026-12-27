import StripXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}


theorem rectangle (h : a≤x) (k : b≤y) : a*y+(x-a)*b ≤ x*y := by
  have est := Nat.mul_le_mul_left (x-a) k
  have eq := Nat.add_mul a (x-a) y
  rw [Nat.add_sub_of_le h] at eq
  omega

theorem before_last {H : Nat}
    (scale : p+q+H=w+2*r) (low : 1≤r) (low' : r=1 → 1≤H)
    (margin : r+2≤q+H) (pool : B≤w+q)
    (eq : j+a+r=p+1) (inc : i<j-1) :
    i≤p ∧ i+2≤w-a ∧ B<(p-i)*(w-a-i)+i := by
  have est := rectangle (by omega : 2≤p-i) (by omega : 3≤w-a-i)
  omega

theorem final_room {H : Nat}
    (scale : p+q+H=w+2*r) (low : 1≤r) (low' : r=1 → 1≤H)
    (margin : r+2≤q+H) (plus : r+2=q+H → 3≤r+H) (pool : B≤w+q)
    (eq : j+a+r=p+1) (pos : 1≤j) (small : a≤2)
    (count : t+s=(2-a)*(w-a-(j-1)+1))
    (bad : 2*((p-(j-1))*(w-a-(j-1))+(j-1))+t+s≤2*B) : False := by
  by_cases two : r+2=q+H
  · have := rectangle (by omega : 1≤p-(j-1)) (by omega : 2≤w-a-(j-1))
    have Z := plus two
    rcases (by omega : a=0 ∨ a=1 ∨ a=2) with rfl|rfl|rfl <;> omega
  by_cases one : r=1
  · have := rectangle (by omega : 1+a≤p-(j-1)) (by omega : 3≤w-a-(j-1))
    rcases (by omega : a=0 ∨ a=1 ∨ a=2) with rfl|rfl|rfl <;> omega
  have := rectangle (by omega : 2+a≤p-(j-1)) (by omega : 3≤w-a-(j-1))
  rcases (by omega : a=0 ∨ a=1 ∨ a=2) with rfl|rfl|rfl <;> omega

theorem near_fit {H : Nat}
    (C : Board G A P V F L p B (w-(i-1+(l-1))) a b)
    (base : Fit G A P V F L 0 a b) (ha : A a) (hb : A b)
    (scale : p+q+H=w+2*r) (low : 1≤r) (low' : r=1 → 1≤H)
    (margin : r+2≤q+H) (plus : r+2=q+H → 3≤r+H) (bound : B≤w+q)
    (ii : i=1 ∨ i=2) (ll : l=1 ∨ l=2)
    (all : j+(i-1+(l-1))+r=p+1)
    (xred : Picks (w+1-(i-1+(l-1))) (fun v => V v ∧ G.red x v))
    (yred : Picks (w+1-(i-1+(l-1))) (fun v => V v ∧ G.red y v)) :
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
    exact fun z hz => before_last scale low low' margin bound all hz
  obtain ⟨f,e,g,H,en⟩ := work
  have normal : ∃f e, Frame G A P V F L (j-1) f e g ∧ f 0=a ∧ f (L-1)=b := by
    rcases en with t|t
    · exact ⟨_,_,H,t⟩
    exact ⟨_,_,rev H,by simpa only [Nat.sub_zero] using t.2,by simpa only [Nat.sub_self] using t.1⟩
  obtain ⟨r,s,W,ra,rb⟩ := normal
  let t := if i=1 then w-(i-1+(l-1))-(j-1)+1 else 0
  let z := if l=1 then w-(i-1+(l-1))-(j-1)+1 else 0
  have ticket := terminal_jam (x:=x) (y:=y) (t:=t) (s:=z) C W ra rb ha hb
    (by rwa [show j-1+1=j by omega])
    (by
      by_cases direct : i=1
      · right;refine ⟨?_,fun h => no (.inl ⟨direct,by omega,h⟩)⟩
        rwa [show t+(j-1)=w+1-(i-1+(l-1)) by unfold t;rw [if_pos direct];omega]
      left;exact if_neg direct)
    (by
      by_cases direct : l=1
      · right;refine ⟨?_,fun h => no (.inr ⟨direct,by omega,h⟩)⟩
        rwa [show z+(j-1)=w+1-(i-1+(l-1)) by unfold z;rw [if_pos direct];omega]
      left;exact if_neg direct) (by omega) (by omega)
  refine final_room scale low low' margin plus bound all (by omega) (by omega) ?_ ticket
  unfold t z
  rcases ii with rfl|rfl <;> rcases ll with rfl|rfl <;> simp <;> omega

#print axioms Track.near_fit
end WildCycles.Track
