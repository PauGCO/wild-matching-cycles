import FlanksXI
set_option autoImplicit false
set_option maxHeartbeats 6200000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}

variable {F : Nat → Prop} {e : Nat → Nat}

def Numeric (m k d D : Nat) :=
   (2≤D ∧ 2*D≤d) ∨
   (2≤d ∧ D≤d ∧ d+2≤2*D ∧ 2*D+d+3≤m ∧ D+k+d≤m ∧ 3*d+1≤m) ∨
   (5≤D ∧ k≤D ∧ 2*D≤m ∧ D≤k+d ∧
     (d+3≤D ∨ (d+2=D ∧ 2*D+k+3≤m+(D-d))) ∧ (D=k+d ∨ 2*D+k+1≤m+(D-d)))

theorem numeric_ok (hs : 10≤s) (ht : s≤t)
    (test : Numeric (t-1) (bases s t) (doubles s t) D) : RingTest s t D := by
  intro J c H no att top
  obtain ⟨x,hx,p⟩ := att
  obtain ⟨size,hk,le,order,width⟩ := standard_sizes (by omega : 7≤s) ht
  have nb : ¬ Has (target s t) (t-1+1) J.blue := by rwa [show t-1+1=t by omega]
  apply Eq.mp (congrArg (fun z => Has (target s t) z J.red) order)
  rcases test with low|mid|high
  · have ac : Count (t-1) (InTour c) :=
      ⟨⟨c.v,fun i hi => ⟨i,hi,rfl⟩,c.simple⟩,c.v,fun _ h => h⟩
    let k := bases s t
    let d := doubles s t
    let r := D-1
    let j := d-2*r
    have pos : 0<r := by unfold r;omega
    have eq : d=2*r+j := by unfold j d r;omega
    have room : r+j<k := by unfold j d r k;omega
    have num : k+2*D+2*(r+j)≤t-1+3 := by unfold k j d r;omega
    have stock := c.outsiders (k:=bases s t) (by omega) (Nat.le_of_eq size.symm)
    have miss := fun u (h : c.Out u) => missed h (top _ h)
    obtain ⟨f,rf,last,save⟩ := last_gap (L:=k+d) ac stock hk (by omega) miss
      (by unfold k d;omega) (by unfold k d;intro z;omega) (save_if_internal H top)
    obtain ⟨A,aa,inside,high⟩ := high_set hx nb p low.1
    obtain ⟨g,B,bk⟩ := reserve H size top rf aa inside hk room num
    have cap := fun i (h : i<k) => miss _ (rf.mem _ h)
    have en := power (d:=d) high inside cap save (by omega) (by unfold d;omega)
    change Has _ (2*k+d) _
    rw [eq] at en last ⊢
    rw [←Nat.add_assoc] at last
    exact folded_cycle B aa pos en (fun _ h => h.1) (fun _ h t => h.ne t rfl)
      rf cap ac.1 (by unfold k d at *;omega) room bk last
  · exact middle_cycle_free hx nb p top (by omega) hk (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  have sol := longer (k:=bases s t) (r:=D-doubles s t) H hx nb p top
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rwa [show D+(2*bases s t-(D-doubles s t))=2*bases s t+doubles s t by omega] at sol

def FiniteLeft : Prop :=
  ∀s t D,10≤s → listed s t D →
    ¬(s≤t ∧ Numeric (t-1) (bases s t) (doubles s t) D) → RingTest s t D

theorem finite_equiv : Tests10to12 ↔ FiniteLeft := by
  refine ⟨fun tests s t D hs l _ => tests s t D hs l,?_⟩
  intro rest s t D hs l
  by_cases h : s≤t ∧ Numeric (t-1) (bases s t) (doubles s t) D
  · exact numeric_ok hs h.1 h.2
  exact rest s t D hs l h

#print axioms Track.numeric_ok
#print axioms Track.finite_equiv
end WildCycles.Track
