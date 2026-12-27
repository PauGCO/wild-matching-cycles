import Displace
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace WildCycles.Degree
open Split Critical
variable {n m k i j x y z u v s t a b d r p q : Nat} {J : Game n} {P Q W : Nat → Prop} {f : Nat → Nat}

variable {c : Tour n m J.blue} {T : Nat → Prop}

def Cap (J : Game n) (m r : Nat) : Prop :=
  ∀ C : Tour n m J.blue, ∀z, C.Out z → Covered r (Mask J C z)

def Hpos (c : Tour n m J.blue) (i : Nat) := c.v (step m (step m i))

def Linkable (J : Game n) (c : Tour n m J.blue) (T : Nat → Prop) (i : Nat) :=
  ∃v,T v ∧ J.red (c.v (step m i)) v

theorem displaced_bound (hx : c.Out x) (stop : Stuck J c) (cap : Cap J m r)
    (hi : Mask J c x i) (hj : Mask J c x j) (ne : i≠j)
    (bridge : J.blue (Hpos (J:=J) c i) (c.v (step m j))) :
    Covered r (fun v => Rest c (After J c x) v ∧ J.blue (c.v (step m i)) v) := by
  obtain ⟨U,out,_,retain,_⟩ := displace c hx stop hi hj ne bridge
  apply restrict_cov (spokes_cov U (cap U _ out))
  rintro v ⟨⟨hv,off⟩,blue⟩
  exact ⟨retain v hv (fun e => off ⟨i,hi,e.symm⟩),blue⟩

theorem off_blue (hi : Mask J c x i) {v : Nat} (hv : Rest c (After J c x) v)
    (no : ¬J.red (c.v (step m i)) v) : J.blue (c.v (step m i)) v :=
  (J.cover _ _ (c.bound _ (step_lt hi.1)) hv.1.bd (fun e => hv.2 ⟨i,hi,e⟩)).resolve_left no

/-- At most one anchor can fail for a set containing H and exceeding
the global displacement cap. Also applies to one selected H position. -/
theorem anchor_pair (hx : c.Out x) (stop : Stuck J c) (cap : Cap J m r)
    (hi : Mask J c x i) (hj : Mask J c x j) (ne : i≠j)
    (inside : ∀v,T v → Rest c (After J c x) v) (large : Picks (r+1) T)
    (special : T (Hpos (J:=J) c i)) :
    Linkable J c T i ∨ Linkable J c T j := by
  apply Classical.byContradiction;intro no
  have bridge := J.bsymm _ _ (off_blue hj (inside _ special) (fun h => no (.inr ⟨_,special,h⟩)))
  have count := displaced_bound hx stop cap hi hj ne bridge
  obtain ⟨v,hv,miss⟩ := has_extra large count (by omega)
  exact miss ⟨inside _ hv,off_blue hi (inside _ hv) (fun h => no (.inl ⟨v,hv,h⟩))⟩

theorem full_after_erase (hx : c.Out x) (stop : Stuck J c) (cap : Cap J m r)
    (hi : Mask J c x i) (hj : Mask J c x j) (ne : i≠j)
    (inside : ∀v,T v → Rest c (After J c x) v) (large : Picks (r+1) T)
    (special : T (Hpos (J:=J) c i)) (off : Hpos (J:=J) c i≠z)
    (unique : ∀v,T v → ∀b,Mask J c x b → J.red (c.v (step m b)) v → v=z)
    (hv : Rest c (After J c x) v) (fresh : ¬T v) :
    J.red (c.v (step m i)) v := by
  have bridge := J.bsymm _ _ (off_blue hj (inside _ special)
    (fun h => off (unique _ special j hj h)))
  have count := displaced_bound hx stop cap hi hj ne bridge
  by_cases red : J.red (c.v (step m i)) v
  · exact red
  have reduced := count.erase (x:=v) ⟨hv,off_blue hi hv red⟩
  have pos : 0<r := by
    obtain ⟨_,cov⟩ := count
    obtain ⟨_,lt,_⟩ := cov v ⟨hv,off_blue hi hv red⟩
    omega
  obtain ⟨a,ha,miss⟩ := has_extra large (reduced.add (one_cover z)) (by omega)
  have missz : a≠z := fun e => miss (.inr e)
  exact False.elim (miss (.inl ⟨⟨inside _ ha,off_blue hi (inside _ ha)
    (fun h => missz (unique _ ha i hi h))⟩,fun e => fresh (e ▸ ha)⟩))

#print axioms Degree.displaced_bound
#print axioms Degree.anchor_pair
#print axioms Degree.full_after_erase
end WildCycles.Degree
