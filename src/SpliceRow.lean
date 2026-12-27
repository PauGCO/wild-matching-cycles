import SpliceLong
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace WildCycles.Split.Bridge
variable {n m k l i j p q a b c z w D h r x y u v : Nat} {G : Game n}
    {P Q X U V A B W Y : Nat → Prop} {f : Nat → Nat}

def Segment (G : Game n) (U A : Nat → Prop) (f : Nat → Nat) (a z c b i : Nat) :=
  ∃W r, (∀t,W t → U t) ∧ ¬W a ∧ ¬W z ∧ ¬W c ∧ Covered (2*i) (Ban A W) ∧ Covered (i+min i b) (Outer A W) ∧
    Picks r (Paid A W) ∧ Covered r (Paid A W) ∧
    Arc G (fun t => Used f (i+1) t ∨ W t) (2*i+1+min i b+r) (f 0) (f i)

theorem segments (bx : ∀t,X t → t<n) (sep : Sep X U) (rf : Row X k f) (hi : i<k)
    (make : ∀j,j+1<k → ∀W,Covered (2*j) (Ban A W) → Covered (j+min j b) (Outer A W) →
      Piece G U A (fun t => W t ∨ t=c) (f j) (f (j+1)) a z (if j<b then 2 else 1)) :
    Segment G U A f a z c b i := by
  induction i with
  | zero =>
    let W := fun _ : Nat => False
    have ban : Covered 0 (Ban A W) := ⟨id,by rintro _ ⟨_,e|e⟩ <;> contradiction⟩
    have outer : Covered (0+min 0 b) (Outer A W) := ⟨id,by rintro _ ⟨_,e⟩;contradiction⟩
    have cov : Covered 0 (Paid A W) := ⟨id,by rintro _ ⟨_,e⟩;contradiction⟩
    refine ⟨W,0,fun _ e => False.elim e,id,id,id,ban,outer,⟨id,by intro i hi;omega,by intro i j hi;omega⟩,cov,?_⟩
    rw [show 2*0+1+min 0 b+0=1 by omega]
    exact Arc.one (bx _ (rf.mem _ hi)) (.inl ⟨0,by decide,rfl⟩)
  | succ i ih =>
    obtain ⟨W,r,mem,na,nz,nc,ban,outer,stock,cov,path⟩ := ih (by omega)
    obtain ⟨Y,h,u,v,iny,avoid,ya,yz,extra,extra2,more,few,gap,left,right⟩ := make i hi W ban outer
    have away : Sep Y W := fun t h g => avoid t h (.inl g)
    let V := fun t => W t ∨ Y t
    have good : ∀t,V t → U t := fun t e => e.elim (mem _) (iny _)
    have plus : Covered (2*(i+1)) (Ban A V) := by
      rw [show 2*(i+1)=2*i+2 by omega]
      apply restrict_cov (ban.add extra)
      rintro t ⟨no,(e|e)|(e|e)⟩
      · exact .inl ⟨no,.inl e⟩
      · exact .inr ⟨no,.inl e⟩
      · exact .inl ⟨no,.inr e⟩
      exact .inr ⟨no,.inr e⟩
    have plus2 : Covered (i+1+min (i+1) b) (Outer A V) := by
      rw [show i+1+min (i+1) b=i+min i b+(if i<b then 2 else 1) by split <;> omega]
      apply restrict_cov (outer.add extra2)
      rintro t ⟨no,e|e⟩
      · exact .inl ⟨no,e⟩
      exact .inr ⟨no,e⟩
    have many : Picks (r+h) (Paid A V) :=
      picks_join stock more (fun _ t s => away _ s.2 t.2)
        (fun _ t => ⟨t.1,.inl t.2⟩) (fun _ t => ⟨t.1,.inr t.2⟩)
    have few' : Covered (r+h) (Paid A V) := by
      apply restrict_cov (cov.add few)
      rintro _ ⟨t,e|e⟩
      · exact .inl ⟨t,e⟩
      exact .inr ⟨t,e⟩
    refine ⟨V,r+h,good,fun t => t.elim na ya,fun t => t.elim nz yz,
      fun t => t.elim nc (fun e => avoid _ e (.inr rfl)),plus,plus2,many,few',?_⟩
    have all : ∀t,Used f (i+1) t → X t := by rintro _ ⟨j,hj,rfl⟩;exact rf.mem _ (by omega)
    have first : Sep (fun t => Used f (i+1) t ∨ W t) Y := by
      rintro t (e|e) q
      · exact sep _ (all _ e) (iny _ q)
      exact away _ q e
    have last : Sep (fun t => (Used f (i+1) t ∨ W t) ∨ Y t) (fun t => t=f (i+1)) := by
      rintro t e q;subst t
      rcases e with (⟨j,hj,e⟩|t)|t
      · have := rf.inj j (i+1) (by omega) hi e;omega
      · exact sep _ (rf.mem _ hi) (mem _ t)
      exact sep _ (rf.mem _ hi) (iny _ t)
    have tip := Arc.one (G:=G) (P:=fun t => t=f (i+1)) (bx _ (rf.mem _ hi)) rfl
    have extended := ((path.join gap first left).join tip last right)
    rw [show 2*(i+1)+1+min (i+1) b+(r+h) =
      2*i+1+min i b+r+((if i<b then 2 else 1)+h)+1 by split <;> omega]
    apply mono extended
    rintro t (((⟨j,hj,e⟩|e)|e)|e)
    · exact .inl ⟨j,by omega,e⟩
    · exact .inr (.inl e)
    · exact .inr (.inr e)
    exact .inl ⟨i+1,by omega,e.symm⟩

theorem ordering (stock : Picks k X) (hk : 2≤k) (hx : X x) (hy : X y) (xy : x≠y) :
    ∃f,Row X k f ∧ f 0=x ∧ f (k-1)=y := by
  obtain ⟨g,mg,inj⟩ := drop_set (p:=k-2) stock ((one_cover x).add (one_cover y)) (by omega)
  have old : Row X (k-2) g := ⟨fun i hi => (mg _ hi).1,inj⟩
  have more := old.insertV (i:=0) (by omega) hx (by
    rintro ⟨j,hj,e⟩;exact (mg _ hj).2 (.inl e))
  have ineq : ¬Used (insertV g 0 x) (k-2+1) y := by
    rintro ⟨i,hi,e⟩
    unfold insertV at e;split at e
    · omega
    split at e
    · exact xy e
    exact (mg (i-1) (by omega)).2 (.inr e)
  have all := more.insertV (i:=k-1) (by omega) hy ineq
  rw [show k-2+1+1=k by omega] at all
  exact ⟨_,all,by unfold insertV;rw [if_pos (by omega)];simp,by simp [insertV]⟩

end WildCycles.Split.Bridge
