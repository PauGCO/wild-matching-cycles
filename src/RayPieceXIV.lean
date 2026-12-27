import RayTailXIV
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

def Piece (A V X : Nat → Prop) (a b v x y i : Nat) :=
  ((i=a ∨ i=b) ∧ A i) ∨ (i=v ∧ V i) ∨ ((i=x ∨ i=y) ∧ X i)

theorem ray_piece (R : Regions G A V X D) (rich : ∀u,X u → ∀b,A b → G.red u b)
    (ha : A a) (hb : A b) (ab : a≠b) (hx : X x) (hy : X y) (xy : x≠y)
    (hv : V v) (rx : G.red x v) (tr : G.red y v ∨ G.red a v) :
    Arc G (Piece A V X a b v x y) 5 b x := by
  let L := fun i => i=a ∨ i=y
  obtain ⟨i,j,mid,bl,jr⟩ : ∃i j,Arc G L 2 i j ∧ G.red b i ∧ G.red j v := by
    rcases tr with h|h
    · exact ⟨a,y,Arc.two (R.ba _ ha) (R.bx _ hy) (R.ax.ne ha hy) (.inl rfl) (.inr rfl)
        (G.rsymm _ _ (rich _ hy _ ha)),R.red _ _ hb ha (Ne.symm ab),h⟩
    exact ⟨y,a,Arc.two (R.bx _ hy) (R.ba _ ha) (R.ax.ne ha hy).symm (.inr rfl) (.inl rfl)
        (rich _ hy _ ha),G.rsymm _ _ (rich _ hy _ hb),h⟩
  have one := Arc.one (G:=G) (P:=fun u => u=b) (R.ba _ hb) rfl
  have left := one.join mid (by
    rintro u rfl (h|h)
    · exact ab h.symm
    exact R.ax.ne hb hy h) bl
  have right : Arc G (fun u => u=v ∨ u=x) 2 v x :=
    Arc.two (R.bv _ hv) (R.bx _ hx) (R.vx.ne hv hx) (.inl rfl) (.inr rfl) (G.rsymm _ _ rx)
  apply widen_arc (left.join right (by
    rintro u (rfl|rfl|rfl) (h|h)
    · exact R.av.ne hb hv h
    · exact R.ax.ne hb hx h
    · exact R.av.ne ha hv h
    · exact R.ax.ne ha hx h
    · exact R.vx.ne hv hy h.symm
    exact xy h.symm) jr)
  rintro u ((rfl|rfl|rfl)|rfl|rfl)
  · exact .inl ⟨.inr rfl,hb⟩
  · exact .inl ⟨.inl rfl,ha⟩
  · exact .inr (.inr ⟨.inr rfl,hy⟩)
  · exact .inr (.inl ⟨rfl,hv⟩)
  exact .inr (.inr ⟨.inl rfl,hx⟩)

theorem pads {p v q : Nat → Nat} (R : Regions G A V X D)
    (xc : Picks k X) (len : 2*(r+1)≤k) (room : 2*(r+1)≤D)
    (Z : Rays G A V X (r+1) p v q) :
    ∃a b y,A a ∧ A b ∧ a≠b ∧ X y ∧ p r≠y ∧ (q r=y ∨ q r=a) ∧
      (∀i,i<r → q i≠a ∧ q i≠b ∧ p i≠y ∧ q i≠y) := by
  have er := Z.ends r (by omega)
  have old : ∀i,i<r → p i≠q r ∧ q i≠q r := by
    intro i hi
    constructor
    · intro e;have := Z.sep i r (q r) (by omega) (by omega) (.inl e.symm) (.inr rfl);omega
    intro e;have := Z.sep i r (q r) (by omega) (by omega) (.inr e.symm) (.inr rfl);omega
  obtain ⟨a,ha,oa,h⟩ : ∃a,A a ∧ ¬Used q r a ∧ (q r=a ∨ X (q r)) := by
    rcases er.2.1 with h|h
    · exact ⟨_,h,by rintro ⟨i,hi,e⟩;exact (old _ hi).2 e,.inl rfl⟩
    obtain ⟨a,ha,off⟩ := has_extra R.size (used_cov q r) (by omega)
    exact ⟨a,ha,off,.inr h⟩
  obtain ⟨b,hb,ob⟩ := has_extra R.size ((used_cov q r).add (one_cover a)) (by omega)
  obtain ⟨y,hy,ne,t,f⟩ : ∃y,X y ∧ p r≠y ∧ (q r=y ∨ q r=a) ∧
      ∀i,i<r → p i≠y ∧ q i≠y := by
    rcases h with h|h
    · obtain ⟨y,hy,off⟩ := has_extra xc ((used_cov p (r+1)).add (used_cov q r)) (by omega)
      exact ⟨y,hy,fun e => off (.inl ⟨r,by omega,e⟩),.inr h,fun i hi =>
        ⟨fun e => off (.inl ⟨i,by omega,e⟩), fun e => off (.inr ⟨i,hi,e⟩)⟩⟩
    exact ⟨_,h,er.2.2.1,.inl rfl,old⟩
  exact ⟨a,b,y,ha,hb,fun e => ob (.inr e.symm),hy,ne,t,fun i hi =>
    ⟨fun e => oa ⟨i,hi,e⟩,fun e => ob (.inl ⟨i,hi,e⟩),f _ hi⟩⟩

#print axioms Track.pads
end WildCycles.Track
