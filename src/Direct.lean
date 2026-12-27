import CornerRingXI
import EarlyExtensionXVII
import EvenHighXI
import FirstThreeXI
import FirstTwoXI
import FourLowXI
import FourStepXI
import GrowthXI
import LongPeakXI
import PenultimateXI
import PerfectPeakXI
import Range
import RowNine
import ShortPeakXI
import Shorter
import ThirdXI
import TrimPeakXI
import TrioRingXI
import TwoXI
set_option autoImplicit false
set_option maxHeartbeats 9600000

namespace WildCycles.Direct
open Split Critical Degree Folds Track Finish
variable {n m k d D u x : Nat} {G : Game n} {c : Tour n m G.blue}

/-- All eligible blue rings are considered at once. In particular the
    degree bound still holds after a switch to a different paired ring. -/
def Bound (G : Game n) (m D : Nat) : Prop :=
  ∀ C : Tour n m G.blue, PairedRing (G:=G) C →
    ∀ y, C.Out y → Covered D (Mask G C y)

theorem maximum (init : ∃ C : Tour n m G.blue, PairedRing (G:=G) C)
    (room : m < n) :
    ∃ D, Bound G m D ∧ ∃ C : Tour n m G.blue, PairedRing (G:=G) C ∧
      ∃ y, C.Out y ∧ Picks D (Mask G C y) := by
  suffices ∀ L, Bound G m L →
      ∃ D, Bound G m D ∧ ∃ C : Tour n m G.blue, PairedRing (G:=G) C ∧
        ∃ y, C.Out y ∧ Picks D (Mask G C y) by
    exact this m (fun _ _ _ _ => ⟨id,fun i h => ⟨i,h.1,rfl⟩⟩)
  intro L
  induction L with
  | zero =>
    intro top
    obtain ⟨C,H⟩ := init
    obtain ⟨f,h,_⟩ := C.outsiders (k:=1) (by decide) (by omega)
    exact ⟨0,top,C,H,_,h 0 (by decide),id,by intros;omega,by intros;omega⟩
  | succ L ih =>
    intro top
    by_cases att : ∃ C : Tour n m G.blue, PairedRing (G:=G) C ∧
        ∃ y, C.Out y ∧ Picks (L+1) (Mask G C y)
    · exact ⟨_,top,att⟩
    exact ih fun C H y hy => (pick_or_cover L _).resolve_left (fun p => att ⟨C,H,y,hy,p⟩)

/-- The target uses all k outsiders, with d extra ring positions. The
    slack u separates the long rings from the boundary lengths. -/
structure Shape (n m k d u : Nat) : Prop where
  size : n=m+k
  length : m=k+2*d+u
  big : 4≤k
  extra : 2≤d
  order : d≤k
  near : k≤d+3
  room : 2*k+d≤m+1
  corner : k=d+3 → u=2

theorem low (L : Shape n m k d u)
    (H : PairedRing (G:=G) c) (hx : c.Out x) (no : ¬ Has n (m+1) G.blue)
    (p : Picks D (Mask G c x)) (cap : Bound G m D) (lo : D≤d) :
    Has n (2*k+d) G.red := by
  have top := cap c H
  obtain ⟨size,len,hk,hd,le,near,room,_⟩ := L
  by_cases tiny : D≤1
  · exact sparse_subset (q:=k) c H size (by omega) (by omega) le top (by omega) (by omega)
  by_cases few : 2*D≤d+1
  · exact low_four H hx no p top size hk few (by omega) le (by omega) room
  have all : m=3*d → Cap G m D := by
    intro eq C
    apply cap C
    intro i hi
    have := C.bound i hi
    unfold mate;split <;> omega
  by_cases wide : 2*D+d+2≤m
  · by_cases eq : m=3*d
    · exact tight_capped hx no p top (all eq) (by omega) (by omega) (by omega)
        lo (by omega) wide (by omega) (by omega)
    exact tight_free hx no p top (by omega) (by omega) wide (by omega) hd lo (by omega) (by omega)
  have eq : d=D := by omega
  subst d
  by_cases short : m=3*D
  · rw [show 2*k+D=3*D by omega]
    exact perfect_peak hx no (by omega) short p (all short) (by omega)
  exact walk_peak H hx no (by omega) p cap (by omega) size (by omega) (by omega)

/-- For slack at least three, the only relevant information about the
    lengths is the excess degree, the spare positions and their balance. -/
theorem longRing (L : Shape n m k d u)
    (H : PairedRing (G:=G) c) (hx : c.Out x) (no : ¬ Has n (m+1) G.blue)
    (p : Picks D (Mask G c x)) (top : ∀y,c.Out y → Covered D (Mask G c y))
    (hi : d<D) (half : 2*D≤m) (lim : D<k+d)
    (short : m<2*D+d+2 ∨ m<D+k+d) (late : 3≤u) :
    Has n (D+(2*k-(D-d))) G.red := by
  obtain ⟨size,len,hk,hd,le,near,room,corner⟩ := L
  have slope : k≤d+2 := by omega
  have tall : k≤D := by omega
  by_cases three : u=3
  · by_cases one : D=d+1
    · rw [show D-d=1 by omega]
      exact first_three H hx no p top tall (by omega) (by omega) hk size half
    by_cases two : D=d+2
    · rw [show D-d=2 by omega]
      exact second_three H hx no p top tall (by omega) (by omega) hk size half
    exact third_ring H hx no p top tall (by omega) (by omega) size half
      (by omega) (by omega) (by omega)
  by_cases edge : u=4 ∨ (u=5 ∧ 5≤D-d)
  · exact plus_four (U:=u) H hx no p top tall hk (by omega) (by omega) (by omega)
      (by omega) size half (by omega) (by omega) (by omega) (by intro a;omega)
  apply broad H hx no p top (by omega) tall (by omega) (by omega) (by omega) _ half
  intro h
  by_cases small : u≤D-d
  · exact .inr ⟨u,by omega⟩
  exact .inl (by omega)

/-- For slack at most two, trim the maximum whenever the ring still has
    space. A failed trim gives the local theorem, the two-slack construction
    or one of the boundary geometries. -/
theorem shortRing (L : Shape n m k d u)
    (H : PairedRing (G:=G) c) (hx : c.Out x) (no : ¬ Has n (m+1) G.blue)
    (p : Picks D (Mask G c x)) (cap : Bound G m D)
    (hi : d<D) (half : 2*D≤m) (lim : D<k+d)
    (short : m<2*D+d+2 ∨ m<D+k+d) (early : u≤2) :
    Has n (2*k+d) G.red := by
  obtain ⟨size,len,hk,hd,le,near,room,corner⟩ := L
  have top := cap c H
  by_cases trim : 2*D+d+1≤m ∧ m≤3*D ∧ k≤D+1
  · exact trim_peak H hx no size p cap hd hi trim.1 (by omega) trim.2.2 trim.2.1
  have adjust : D+(2*k-(D-d))=2*k+d := by omega
  by_cases two : u=2
  · by_cases one : D=d+1
    · have h := first_two H hx no p top (by omega) (by omega) (by omega) hk size half
      rwa [show D+(2*k-1)=2*k+d by omega] at h
    by_cases tall : m+3≤3*D
    · rw [←adjust]
      exact even_high H hx no p top (by omega) (by omega) (by omega) size half
        (by omega) (by omega) (by omega) hk tall
    rw [show 2*k+d=3*D-2 by omega]
    by_cases large : 5≤D
    · exact corner_ring H hx no p top large (by omega) (by omega)
    rw [show 3*D-2=D+(2*4-2) by omega]
    exact trio_ring H hx no p top (by omega) (by omega) (by omega)
  by_cases narrow : m+2>3*D
  · rw [show 2*k+d=3*D-1 by omega]
    exact smaller_peak H hx no (by omega) (by omega) (by omega) p cap
  by_cases small : d=2
  · rw [←adjust]
    exact penultimate_ring H hx no p top (by omega) size half hk (by omega) (by omega) (by omega)
  have w : Finish.Window n m k d D (D-d) (m-2*D) u := by constructor <;> omega
  exact extension _ _ _ _ _ _ _ _ w G c H top ⟨_,hx,p⟩ no

/-- A single extension theorem for every red target of length at least ten. -/
theorem extend (L : Shape n m k d u)
    (init : ∃ C : Tour n m G.blue, PairedRing (G:=G) C)
    (no : ¬Has n (m+1) G.blue) : Has n (2*k+d) G.red := by
  have size := L.size
  have big := L.big
  have hd := L.extra
  obtain ⟨D,cap,C,H,x,hx,p⟩ := maximum init (by omega)
  by_cases lo : D≤d
  · exact low L H hx no p cap lo
  have top := cap C H
  have stop : Stuck G C := fun ⟨z,_⟩ => no ⟨z⟩
  by_cases wide : 2*D+d+2≤m ∧ D+k+d≤m
  · exact tight_middle C H stop hx (by omega) (by omega) (by omega) (by omega)
      p top wide.1 wide.2
  apply Classical.byContradiction
  intro nr
  have upper := count_le p (half_bound (q:=k) (by omega : 10≤2*k+d) H (by omega) no nr _ hx)
  have half := half_ring C hx stop p
  have lim : D<k+d := by omega
  by_cases late : 3≤u
  · have ans := longRing L H hx no p top (by omega) half lim (by omega) late
    rw [show D+(2*k-(D-d))=2*k+d by omega] at ans
    exact nr ans
  exact nr (shortRing L H hx no p cap (by omega) half lim (by omega) (by omega))

theorem step {s t : Nat} (hs : 10≤s) (ht : s≤t) (known : Earlier (s+t)) :
    Forces (target s t) s t := by
  intro J
  apply Classical.byContradiction
  intro bad
  have nr : ¬Has (target s t) s J.red := fun r => bad (.inl r)
  have no : ¬Has (target s t) (t-1+1) J.blue := by
    rw [show t-1+1=t by omega]
    exact fun b => bad (.inr b)
  have blue := inherited (G:=J.swap) (s:=t) (t:=s) (by rwa [Nat.add_comm]) (by omega) nr
  obtain ⟨U⟩ := prefix_cycle blue (by omega) (by omega) (blue_near hs ht) (Nat.sub_le _ _)
  let V : Tour (target s t) (t-1) J.blue :=
    ⟨U.v,U.long,fun j hj => Nat.lt_of_lt_of_le (U.bound j hj) (Nat.sub_le _ _),U.simple,U.link⟩
  have paired : PairedRing (G:=J) V := by
    intro i hi
    change mate (U.v i)<target s t
    have lt := U.bound i hi
    unfold evenPart at lt
    unfold mate;split <;> omega
  have dims : Shape (target s t) (t-1) (bases s t) (doubles s t)
      (t-1-(bases s t+2*doubles s t)) := by
    unfold doubles bases target thirds
    split <;> constructor <;> omega
  have red := extend dims ⟨V,paired⟩ no
  rw [(standard_sizes (by omega : 7≤s) ht).2.2.2.1] at red
  exact nr red

/-- Induct on the sum. Every large pair needs only the previous blue length,
    with the colours exchanged when this changes the order of the lengths. -/
theorem formula : FullFormula := by
  suffices all : ∀ l, Earlier l by
    exact fun s t hs ht => all (s+t+1) s t hs ht (by omega)
  intro l
  induction l with
  | zero => intro a b _ _ h;omega
  | succ l ih =>
    intro s t hs ht h
    by_cases prior : s+t<l
    · exact ih s t hs ht prior
    by_cases small : s≤9
    · by_cases eight : s≤8
      · exact rows8 hs ht eight
      have : s=9 := by omega
      subst s
      exact nine_row ht
    rw [show answer s t=target s t by unfold answer;split <;> omega]
    exact exact_of_upper hs ht (step (by omega) ht (by rwa [show s+t=l by omega]))

end WildCycles.Direct
