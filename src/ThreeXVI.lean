import AnchorXVI
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace WildCycles.Finish
open Split
variable {n b c a j k i l u v x y z f g e r w B m D : Nat} {G : Game n}
  {p q s h t : List Nat} {P V J Y A : Nat → Prop} {R : Adj}
variable {M α L v₀ H₀ N : Nat} {H Q X : Nat → Prop} {l₁ l₂ t₁ t₂ : List Nat} {d₀ : Int}
variable {C : Tour n m G.blue} {I : Nat → Prop} {d : Nat}
open Degree

/-- Assignments can be made from a specified sublist of the anchors when
the other anchors have all their mates outside the ordinary construction. -/
theorem Crew.partition (f : Crew G P V J p b a c) (ma : MatchTo G J A)
    (nd : p.Nodup) (sep : Sep P V) (incl : ∀z,J z → V z)
    (lab : ∀z∈s,A z) (guard : ∀z,A z → mate z∈p → z∈s) :
    Lay G A P (s++p) ((s.length:Int)-b) := by
  obtain ⟨t,h,g⟩ := f.place ma nd sep incl
  obtain ⟨l,pe⟩ := removeSub h.simple (s:=s)
    (fun _ z => guard _ (h.labels _ z).1 (h.labels _ z).2)
  have := pe.length_eq
  rw [List.length_append,h.length] at this
  have mem : ∀u∈l,A u := fun _ e => lab _ (pe.mem_iff.mpr (List.mem_append.mpr (.inr e)))
  rw [show (↑s.length:Int)-b=(↑a-↑b)+l.length by omega]
  exact (g.both (anchors G P mem)).move (finishPerm pe p)

end WildCycles.Finish
