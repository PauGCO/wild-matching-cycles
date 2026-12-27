import LockXI
set_option autoImplicit false
set_option maxHeartbeats 6200000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}

variable {F : Nat → Prop} {e : Nat → Nat}

def Later (P : Nat → Prop) (v : Nat) := P v ∧ P (mate v) ∧ mate v<v

theorem boxes (h : Picks (k+1) P) (bd : ∀u,P u → u<2*k) :
    ∃v,Later P v := by
  obtain ⟨f,mem,inj⟩ := h
  have cv : Covered k (fun i => i<k) := (range _).2
  apply Classical.byContradiction;intro no
  have diff : ∀i l,i<k+1 → l<k+1 → f i/2=f l/2 → i=l := by
    intro i l hi hl eq
    by_cases same : f i=f l
    · exact inj _ _ hi hl same
    have e : mate (f i)=f l := mate_unique (has_mate _) ⟨eq,same⟩
    rcases Nat.lt_or_gt_of_ne same with sm|gt
    · exact False.elim (no ⟨f l,mem _ hl,by rw [←e,mate_back];exact mem _ hi,
        by rw [←e,mate_back,e];exact sm⟩)
    exact False.elim (no ⟨f i,mem _ hi,by rw [e];exact mem _ hl,by rwa [e]⟩)
  obtain ⟨i,hi,t⟩ := cv.escape (p:=k+1) (by omega) (fun i => f i/2) diff
  have := bd _ (mem _ hi)
  exact t (by omega)

theorem pair_stock (ac : Picks D A) (pc : Picks p P) (apart : Sep A P)
    (bd : ∀u,A u ∨ P u → u<2*k)
    (isolated : ∀a,A a → ¬(A (mate a) ∨ P (mate a)))
    (space : k+j≤D+p) : Picks j (Later P) := by
  by_cases zero : j=0
  · exact ⟨id,by intro i hi;omega,by intro i hi;omega⟩
  have all := picks_join (W:=fun u => A u ∨ P u) ac pc apart
    (fun _ z => .inl z) (fun _ z => .inr z)
  have pick := pick_or_cover (j-1) (Later P)
  rw [show j-1+1=j by omega] at pick
  apply pick.resolve_right;intro few
  obtain ⟨v,h,m,lt⟩ := boxes (k:=k) (drop_set all few (by omega)) (fun _ t => bd _ t.1)
  have u := h.1.resolve_left (fun f => isolated _ f m.1)
  have z := m.1.resolve_left (fun f => isolated _ f (by rw [mate_back];exact .inr u))
  exact h.2 ⟨u,z,lt⟩

theorem start_pair (u : A a) (ha : Picks D A) (hp : Picks (D+j) P) (sep : Sep A P)
    (ba : ∀v,A v → v<n) (bp : ∀v,P v → v<n)
    (rich : ∀v,P v → ∀a,A a → G.red v a)
    (more : Picks j (Later P)) (le : j≤D) (pos : 0<D) :
    ∃v,P v ∧ Arc G (fun u => A u ∨ P u) (2*D+j) a v := by
  induction D generalizing A P j a with
  | zero => omega
  | succ D ih =>
    have first := Arc.one (G:=G) (P:=fun t => t=a) (ba _ u) rfl
    obtain ⟨r,z,Q,i,zp,ends,body,sub,stock,left,room⟩ :
        ∃r z Q i,P z ∧ P r ∧ Arc G Q i r z ∧ (∀w,Q w → P w) ∧
        Picks (D+(j+1-i)) (fun w => P w ∧ ¬Q w) ∧
        Picks (j+1-i) (Later (fun w => P w ∧ ¬Q w)) ∧
        i≤j+1 ∧ j+1-i≤D := by
      by_cases zero : j=0
      · subst j
        obtain ⟨v,hv⟩ := first_at hp (by omega)
        refine ⟨v,v,fun w => w=v,1,hv,hv,Arc.one (bp _ hv) rfl,by rintro _ rfl;exact hv,
          drop_set hp (one_cover v) (by omega),⟨id,by intro l h;omega,by intro l h;omega⟩,by omega⟩
      obtain ⟨v,hv⟩ := first_at more (by omega)
      let Q := fun w => w=v ∨ w=mate v
      have sub : ∀w,Q w → P w := by rintro _ (rfl|rfl);exact hv.1;exact hv.2.1
      refine ⟨v,mate v,Q,2,hv.2.1,hv.1,
        Arc.two (bp _ hv.1) (bp _ hv.2.1) (has_mate _).2 (.inl rfl) (.inr rfl)
          (G.pair (bp _ hv.1) (bp _ hv.2.1) (has_mate _)).1,sub,
        drop_set hp ((one_cover v).add (one_cover (mate v))) (by omega),?_,by omega⟩
      apply picks_mono (drop_set (p:=j+1-2) more (one_cover v) (by omega)) (Nat.le_refl _)
      rintro w ⟨⟨p,q,m⟩,ne⟩
      have t := hv.2.2
      have diff : w≠mate v := by intro e;rw [e,mate_back] at m;omega
      refine ⟨⟨p,fun b => b.elim ne diff⟩,⟨q,?_⟩,m⟩
      rintro (eq|eq)
      · exact diff (by rw [←eq,mate_back])
      exact ne (mate_inj eq)
    have ax : Sep (fun t => t=a) Q := by rintro _ rfl h;exact sep _ u (sub _ h)
    have prefixPath := first.join body ax (G.rsymm _ _ (rich _ ends _ u))
    have endsize := room.1
    rw [show 2*(D+1)+j=1+i+(2*D+(j+1-i)) by omega]
    by_cases zero : D=0
    · rw [show 1+i+(2*D+(j+1-i))=1+i by omega]
      obtain ⟨len,f,rf,w⟩ := prefixPath
      exact ⟨_,zp,len,f,rf.mapPred (by rintro _ (rfl|h);exact .inl u;exact .inr (sub _ h)),w⟩
    have tail := drop_set (p:=D) ha (one_cover a) (by omega)
    obtain ⟨b,hb⟩ := first_at tail (by omega)
    obtain ⟨w,hw,rest⟩ := ih hb tail stock (fun _ x y => sep _ x.1 y.1)
      (fun _ h => ba _ h.1) (fun _ h => bp _ h.1) (fun _ p _ y => rich _ p.1 _ y.1)
      left room.2 (by omega)
    have away : Sep (fun w => w=a ∨ Q w) (fun w => (A w ∧ ¬w=a) ∨ (P w ∧ ¬Q w)) := by
      rintro v (e|e) (h|h)
      · exact h.2 e
      · exact sep _ (e.symm ▸ u) h.1
      · exact sep _ h.1 (sub _ e)
      exact h.2 e
    obtain ⟨len,f,rf,fin⟩ := prefixPath.join rest away (rich _ zp _ hb.1)
    refine ⟨w,hw.1,len,f,rf.mapPred ?_,fin⟩
    rintro _ ((rfl|h)|h|h)
    · exact .inl u
    · exact .inr (sub _ h)
    · exact .inl h.1
    exact .inr h.1

theorem pair_path (ha : Picks D A) (hp : Picks (D+j) P) (sep : Sep A P)
    (ba : ∀v,A v → v<n) (bp : ∀v,P v → v<n)
    (rich : ∀v,P v → ∀a,A a → G.red v a)
    (more : Picks j (Later P)) (le : j≤D) (pos : 0<D) :
    ∃a v,A a ∧ P v ∧ Arc G (fun u => A u ∨ P u) (2*D+j) a v := by
  obtain ⟨a,ae⟩ := first_at ha pos
  obtain ⟨v,hv,r⟩ := start_pair ae ha hp sep ba bp rich more le pos
  exact ⟨a,v,ae,hv,r⟩

#print axioms Track.pair_stock
#print axioms Track.pair_path

theorem span_pairs (ha : Picks D A) (hp : Picks (D-1+j) P) (sep : Sep A P)
    (ba : ∀v,A v → v<n) (bp : ∀v,P v → v<n)
    (rich : ∀v,P v → ∀a,A a → G.red v a)
    (more : Picks j (Later P)) (le : j<D) (pos : 2≤D)
    (aa : A a) (ab : A b) (ne : a≠b) :
    Arc G (fun u => A u ∨ P u) (2*D-1+j) b a := by
  let W := fun x => A x ∧ ¬x=a
  have wh : Picks (D-1) W := drop_set ha (one_cover a) (by omega)
  obtain ⟨v,pv,body⟩ := start_pair (G:=G) (a:=b) ⟨ab,ne.symm⟩ wh hp
    (fun _ x => sep _ x.1) (fun _ t => ba _ t.1) bp (fun _ x _ y => rich _ x _ y.1) more (by omega) (by omega)
  have cut : Sep (fun x => W x ∨ P x) (fun x => x=a) := by
    rintro u (e|e) rfl
    · exact e.2 rfl
    exact sep _ aa e
  have sol := body.join (Arc.one (G:=G) (P:=fun t => t=a) (ba _ aa) rfl)
    cut (rich _ pv _ aa)
  rw [show 2*(D-1)+j+1=2*D-1+j by omega] at sol
  obtain ⟨l,f,row,z⟩ := sol
  refine ⟨l,f,row.mapPred ?_,z⟩
  rintro _ ((e|e)|rfl)
  · exact .inl e.1
  · exact .inr e
  exact .inl aa

#print axioms Track.span_pairs
end WildCycles.Track
