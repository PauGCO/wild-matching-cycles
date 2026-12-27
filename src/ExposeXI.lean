import ReassignXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem turn_ends (ends : Ends f L a b) : Ends (fun i => f (L-1-i)) L a b := by
  unfold Ends;dsimp only;rw [Nat.sub_zero,Nat.sub_self]
  exact ends.symm.imp And.symm And.symm

def CanUse (G : Game n) (A P V F : Nat → Prop) (g : Nat → Nat) (L j a b y : Nat) :=
  ∃f e i, Frame G A P V F L j f e g ∧ Ends f L a b ∧ Ready A f e L j i ∧ f i=y

theorem flip_ready (H : Frame G A P V F L j f e g) (ends : Ends f L a b)
    (hi : i+1<L) (op : ¬Used e j i) (eq : f (i+1)=y) (ny : ¬A y) :
    CanUse G A P V F g L j a b y := by
  have t : f (L-1-(L-2-i))=y := by rwa [show L-1-(L-2-i)=i+1 by omega]
  refine ⟨_,_,L-2-i,rev H,turn_ends ends,⟨by omega,?_,by dsimp only;rwa [t]⟩,t⟩
  rintro ⟨l,hl,eql⟩;dsimp only at eql
  have := H.S.gaps.mem _ hl
  exact op ⟨_,hl,by omega⟩

theorem expose (H : Frame G A P V F L j f e g) (ends : Ends f L a b)
    (flex : Flexible G A f e g L j)
    (size : Count L (fun v => A v ∨ P v)) (ap : Sep A P) (ha : A a) (hb : A b) (hy : P y) :
    CanUse G A P V F g L j a b y := by
  have all := (Count.row f H.S.row).closed size (by rintro _ ⟨l,h,rfl⟩;exact H.S.row.mem _ h)
  obtain ⟨v,hv,eq⟩ := all _ (.inr hy)
  have ny := fun h => ap _ h hy
  have pos : 0<v := by
    by_cases zero : v=0
    · subst v;rcases ends with t|t
      · exact False.elim (ny ((eq.symm.trans t.1).symm ▸ ha))
      exact False.elim (ny ((eq.symm.trans t.1).symm ▸ hb))
    omega
  by_cases used : Used e j (v-1)
  · obtain ⟨l,hl,slot⟩ := used
    have target : f (e l+1)=y := by rwa [show e l+1=v by omega]
    obtain ⟨i,hi,access⟩ := flex
    have link := access l hl
    have step := H.S.edge l hl
    have adm := H.paid l hl
    have na : ¬A (f (e l+1)) := by rwa [target]
    have heads := (H.bare _ hi.1 hi.2.1).resolve_left hi.2.2
    have ok : Allowed A F (f (e l)) (g l) (f i) :=
      ⟨adm.1,fun t => False.elim (hi.2.2 t),fun h => ⟨(adm.2.2.mp h).1,hi.2.2⟩,
       fun h => adm.2.2.mpr ⟨h.1,na⟩⟩
    rcases Nat.lt_trichotomy (e l) i with lt|same|lt
    · obtain ⟨r,s,h,x,z,op,u,_⟩ := reassign H lt hi.1 hl (.inl ⟨rfl,hi.2.1⟩)
          (.inr heads) ⟨step.1,link⟩ ok
      exact ⟨_,_,i,h,by unfold Ends;rw [x,z];exact ends,
        ⟨hi.1,op,by rwa [u]⟩,u.trans target⟩
    · exact False.elim (hi.2.1 ⟨l,hl,same⟩)
    have room := H.S.gaps.mem _ hl
    obtain ⟨r,s,h,x,z,op,_,u⟩ := reassign H lt room hl (.inr ⟨rfl,hi.2.1⟩)
        (.inl heads) ⟨link,step.1⟩ ok.flip
    exact flip_ready h (by unfold Ends;rw [x,z];exact ends) room op (u.trans target) ny
  exact flip_ready H ends (by omega : v-1+1<L) used (by rwa [show v-1+1=v by omega]) ny

#print axioms Track.expose
end WildCycles.Track
