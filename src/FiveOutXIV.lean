import OutletXIV
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem five_outlet (hs : 15≤s) (ht : s≤t) (f : Five s t)
    (J : Game (target s t)) (nr : ¬ Has (target s t) s J.red)
    (nb : ¬ Has (target s t) t J.blue) (C : Tour (target s t) (t-1) J.blue)
    (H : PairedRing (G:=J) C) (hx : C.Out x) (p : Picks D (Mask J C x))
    (top : Covered D (Mask J C x)) (lo : s-2*thirds s<D) : Outlet J C x := by
  let k := thirds s
  let d := s-2*k
  let U := t-1-(k+2*d)
  have size : target s t=t-1+k := by
    unfold Five Tie at f;unfold k target;split <;> omega
  have num : s=2*k+d ∧ k+2*d+U=t-1 ∧ U≤1 ∧ 5≤k ∧ d≤k ∧ k≤d+U+1 ∧ k≤d+2 := by
    unfold Five Tie at f;unfold U d k thirds;omega
  have no : ¬ Has (target s t) (t-1+1) J.blue := by rw [show t-1+1=t by omega];exact nb
  have half := half_ring C hx (fun ⟨v,_⟩ => no ⟨v⟩) p
  let r := D-d-U
  let w := t-1-2*D
  change d<D at lo
  apply outlet_lemma (r:=r) (w:=w) (u:=U) hx no p top H size
    (by unfold w;omega) (by unfold r w;omega) (by omega) (by omega)
    (by unfold r;omega) (by unfold r;omega) (by unfold r;omega) (by unfold r;omega)
  rw [show D+k+w+r=s by unfold r w;omega]
  exact nr

def UnionMask (J : Game n) (C : Tour n m J.blue) (i : Nat) :=
  ∃u,C.Out u ∧ Mask J C u i

theorem union_extra {J : Game n} {C : Tour n m J.blue} (hx : C.Out x)
    (p : Picks D (Mask J C x)) (extra : Outlet J C x) :
    Picks (D+1) (UnionMask J C) := by
  obtain ⟨y,i,hy,hi,off,_⟩ := extra
  refine picks_join p (Count.single i).1 ?_ (fun _ z => ⟨x,hx,z⟩) ?_
  · rintro _ h rfl;exact off h.2
  rintro _ rfl;exact ⟨_,hy,hi⟩

theorem fifteen_out (J : Game 20) (nr : ¬Has 20 15 J.red) (nb : ¬Has 20 16 J.blue)
    (C : Tour 20 15 J.blue) (hx : C.Out x) (h : Picks 6 (Mask J C x)) :
    Outlet J C x ∧ Picks 7 (UnionMask J C) := by
  have H : PairedRing (G:=J) C := by
    intro i hi;have sz := C.bound _ hi
    unfold mate;split <;> omega
  have f : Five 15 16 := by unfold Five Tie;omega
  have bd : Covered 6 (Mask J C x) := by
    apply (pick_or_cover 6 _).resolve_left;intro m
    have top := upper_five (by decide : 15≤15) (by decide : 15≤16) f J nr nb C H
    exact nr (large_fifteen J C H nb ⟨_,hx,m⟩ top)
  have z := five_outlet (by decide : 15≤15) (by decide : 15≤16) f J nr nb C H hx h bd (by decide)
  exact ⟨z,union_extra hx h z⟩

#check five_outlet
#check fifteen_out
#print axioms Track.five_outlet
#print axioms Track.fifteen_out
end WildCycles.Track
