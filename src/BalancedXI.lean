import LastSlotXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem balance_path (xs : Covered D X) (size : Picks (2*D) U)
    (cap : ∀u,X u → Covered D (Avoid G U u)) (large : 4≤D)
    (off : ¬ X a) (ca : Covered D (Avoid G U a))
    (ok : P x) (near : ∀u,X u → ∃v,U v ∧ G.red x v ∧ G.red u v)
    (start : ∃v,U v ∧ G.red a v ∧ G.red x v)
    (bound : ∀u,X u → ¬P u → Covered (D-2) (Avoid G U u))
    (more : FreshPair G X U D) (sub : ∀u,Y u → X u) (hx : Y x)
    (count : Picks k Y) (upper : Covered k Y) (pos : 0<k) :
    ∃b,P b ∧ AP G (fun u => Y u ∨ u=a) U k a b := by
  induction k generalizing Y with
  | zero => omega
  | succ k ih =>
    let T := fun u => Y u ∨ u=a
    have capT : ∀u,T u → Covered D (Avoid G U u) := by
      rintro u (h|rfl)
      · exact cap _ (sub _ h)
      exact ca
    have out : x≠a := fun e => off (e ▸ sub _ hx)
    by_cases small : k=0
    · subst k
      obtain ⟨v,hv,av,xv⟩ := start
      refine ⟨x,ok,fun t => if t=0 then a else x,fun _ => v,⟨?_,?_⟩,
        ⟨fun _ _ => hv,by intro i j hi hj _;omega⟩,rfl,rfl,?_⟩
      · intro t h;split
        · exact .inr rfl
        exact .inl hx
      · intro t u ht hu eq;split at eq <;> split at eq <;>
          first | omega | exact False.elim (out eq) | exact False.elim (out eq.symm)
      · intro i hi;rw [show i=0 by omega];exact ⟨av,G.rsymm _ _ xv⟩
    have short : k<D := by
      have := count_le count (restrict_cov xs sub)
      omega
    have choose : ∃y,Y y ∧ y≠x ∧ (P y → ∀u,Y u → P u) := by
      by_cases good : ∀u,Y u → P u
      · obtain ⟨y,hy,ne⟩ := has_extra count (one_cover x) (by omega)
        exact ⟨y,hy,ne,fun _ => good⟩
      have some : ∃u,Y u ∧ ¬P u := by
        apply Classical.byContradiction;intro no
        exact good (fun u h => Classical.byContradiction (fun q => no ⟨u,h,q⟩))
      obtain ⟨y,hy,no⟩ := some
      exact ⟨y,hy,fun e => no (e.symm ▸ ok),fun q => False.elim (no q)⟩
    obtain ⟨y,hy,yx,good⟩ := choose
    let W := fun u => Y u ∧ u≠y
    have smaller : Picks k W := drop_set count (one_cover y) (by omega)
    have less : Covered k W := upper.erase hy
    obtain ⟨b,pb,f,g,rf,rg,st,last,edges⟩ :=
      ih (fun _ h => sub _ h.1) ⟨hx,yx.symm⟩ smaller less (by omega)
    have tr : Row T (k+1) f := rf.mapPred (by rintro _ (h|e);exact .inl h.1;exact .inr e)
    have ny : y≠a := fun e => off (e ▸ sub _ hy)
    have free : ¬Used f (k+1) y := by
      rintro ⟨i,hi,e⟩
      rcases rf.mem i hi with h|q
      · exact h.2 e
      exact ny (e.symm.trans q)
    have yy : T y := .inl hy
    by_cases hit : P y
    · have old : Used f (k+1) x :=
        all_if_full (used_picks rf) (by rintro _ ⟨i,hi,rfl⟩;exact rf.mem _ hi)
          (less.add (one_cover a)) (.inl ⟨hx,yx.symm⟩)
      have inn : ∀u,T u → u≠f 0 → Y u := by
        rw [st];intro u hu ne;exact hu.resolve_right ne
      obtain ⟨v,hv,xv,yv⟩ := near _ (sub _ hy)
      obtain ⟨u,hu,ne,path⟩ := balance_finish tr rg edges yy free size capT short large
        (by omega) (fun u h q => sub _ (inn _ h q)) xs
          ⟨x,v,old,by rwa [st],hv,xv,yv⟩ more
      rw [st] at path
      exact ⟨u,good hit u (inn u hu ne),path⟩
    have path := strict_augment tr rg edges yy free size capT (bound _ (sub _ hy) hit)
      (by omega) (by omega) (by omega)
    rw [st,last] at path
    exact ⟨b,pb,path⟩

#print axioms Track.balance_path
end WildCycles.Track
