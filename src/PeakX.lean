import Anchors
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace WildCycles.Degree
open Split Critical
variable {n m k i j x y z u v s t a b d r p q : Nat} {J : Game n} {P Q W : Nat → Prop} {f : Nat → Nat}

variable {D : Nat} {G : Game (target s t)}

def Attains (G : Game (target s t)) (D : Nat) : Prop :=
  ∃c : Tour (target s t) (t-1) G.blue, PairedRing (G:=G) c ∧
    ∃x,c.Out x ∧ Picks D (Mask G c x)

def Ceiling (G : Game (target s t)) (D : Nat) : Prop :=
  ∀ c : Tour (target s t) (t-1) G.blue, PairedRing (G:=G) c →
    ∀ x,c.Out x → Covered D (Mask G c x)

structure Peak (G : Game (target s t)) (D : Nat) : Prop where
  att : Attains (s:=s) (t:=t) G D
  top : Ceiling (s:=s) (t:=t) G D
  range : allowance s t < D ∧ D ≤ highCap s ∧ 2*D≤t-1 ∧ Difficult s t D

theorem reach (bad : Obstruction s t G) {l : Nat} (top : Ceiling (s:=s) (t:=t) G l) :
    ∃D,Peak (s:=s) (t:=t) G D := by
  induction l with
  | zero =>
    obtain ⟨U,paired⟩ := paired_start bad
    obtain ⟨_,D,le,_,_,_,⟨x,hx,p⟩,_⟩ := bad.every U paired
    obtain ⟨_,yes,no⟩ := has_extra p (top U paired x hx) (by omega)
    exact False.elim (no yes)
  | succ l ih =>
    by_cases att : Attains (s:=s) (t:=t) G (l+1)
    · obtain ⟨U,paired,x,hx,p⟩ := att
      obtain ⟨_,D,le,cap,half,hard,⟨y,hy,r⟩,max⟩ := bad.every U paired
      have eq : D=l+1 := by
        by_cases small : D<l+1
        · obtain ⟨_,yes,no⟩ := has_extra p (max x hx) small
          exact False.elim (no yes)
        by_cases big : l+1<D
        · obtain ⟨_,yes,no⟩ := has_extra r (top U paired y hy) big
          exact False.elim (no yes)
        omega
      subst D
      exact ⟨_,⟨⟨U,paired,x,hx,p⟩,top,le,cap,half,hard⟩⟩
    exact ih (fun U paired x hx =>
      (pick_or_cover l _).resolve_left (fun p => att ⟨U,paired,x,hx,p⟩))

theorem get_peak (bad : Obstruction s t G) :
    ∃D,Peak (s:=s) (t:=t) G D := by
  apply reach (l:=t-1) bad
  intro c _ x _
  exact ⟨id,fun i hi => ⟨i,hi.1,rfl⟩⟩

def slack (s t : Nat) := t-1-(bases s t+2*doubles s t)
def tau (s t : Nat) := bases s t-doubles s t
def Small (s t D : Nat) : Prop := D≤bases s t-2+(t-s)/2

def Last (s t D : Nat) : Prop :=
  (tau s t=0 ∧ slack s t=0 ∧ D+1=doubles s t) ∨
    (D=doubles s t ∧ ((tau s t=0 ∧ slack s t≤2) ∨ (tau s t=1 ∧ slack s t≤1)))

def Border (s t D : Nat) : Prop :=
  D=doubles s t+1 ∧ tau s t≤2 ∧ ¬Small s t D

theorem partition (hs : 13≤s) (ht : s≤t) (peak : Peak (s:=s) (t:=t) G D) :
    (Small s t D ∧ D≤doubles s t) ∨ doubles s t+2≤D ∨ Border s t D ∨ Last s t D := by
  have force := peak.range.2.2.2.2.1
  unfold Small Border Last
  unfold Small tau slack
  unfold doubles bases target thirds at force ⊢
  split <;> (try split at force) <;> omega

theorem last_only (hs : 13≤s) (ht : s≤t) (last : Last s t D) :
    (s%3=0 ∧ s+1≤t ∧ t≤s+3) ∨ (s%3=2 ∧ t≤s+1) := by
  unfold Last tau slack doubles bases target thirds at last
  split at last <;> omega

theorem odd_only (hs : 14≤s) (ht : s+2≤t) (odd : target s t%2=1)
    (drop : cost (t-2) s+2≤target s t) : 3≤slack s t ∧ ¬Last s t D := by
  have notfive : ¬Five s t := (price_two hs (by omega) (.inl odd)).mp drop
  unfold Five Tie at notfive
  unfold Last slack tau doubles bases
  unfold target thirds at odd ⊢
  split at odd <;> (try split) <;> omega

theorem five_only (hs : 14≤s) (ht : s≤t) (five : Five s t) :
    slack s t≤1 ∧ tau s t≤2 ∧
    (s%3=1 → ¬Last s t D) := by
  unfold Five Tie at five
  unfold Last slack tau doubles bases target thirds
  split <;> omega

#print axioms Degree.get_peak
#print axioms Degree.partition
#print axioms Degree.odd_only
#print axioms Degree.five_only
end WildCycles.Degree
