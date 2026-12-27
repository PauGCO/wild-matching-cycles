import IntakeXVII
set_option autoImplicit false
set_option maxHeartbeats 6500000
namespace WildCycles.Finish
open Split Critical Degree Folds Track
variable {n b c a j k i l u v x y z f g e r w B m D d δ ρ σ T F M α L N : Nat} {G : Game n}
  {p q s h t o l₁ l₂ t₁ t₂ : List Nat} {P V J Y A H Q X U I Z : Nat → Prop} {R : Adj}
  {C : Tour n m G.blue} {d₀ d₁ : Int}

theorem Ledger.missing (f0 : Ledger G P V J X t p b a)
    (cov : Covered (b+1) (fun z => Plain V J t z ∨ X z)) :
    Covered 1 (fun z => V z ∧ z∉t ∧ ¬J z ∧ ¬∃x j,Lead G P V J p b a 0 x j ∧ G.red x z) := by
  apply restrict_cov (atMost f0.total cov (fun _ z => billIn z) (u:=1) (by omega))
  rintro z ⟨vz,off,no,bad⟩
  refine ⟨.inl ⟨vz,off,no⟩,fun e => ?_⟩
  obtain ⟨x,j,l,hz⟩ := billOut f0.apart e vz
  exact bad ⟨_,_,l,hz.2⟩

theorem Ledger.pluck (f0 : Ledger G P V J X t p b a)
    (sep : Sep P V) (incl : ∀z,J z → V z)
    (ma : MatchTo G J A) (al : FullList A s D)
    (clean : ∀z,V z → z∈p → z∈t)
    (cov : Covered (b+1) (fun z => Plain V J t z ∨ X z))
    (pool : Picks 2 (fun z => V z ∧ z∉t ∧ H z)) :
    ∃z, V z ∧ z∉t ∧ H z ∧ Plucked G A P V t (s++p) z ((D:Int)-b) := by
  obtain ⟨z,⟨vz,off,hz⟩,ok⟩ := has_extra pool (f0.missing cov) (by omega)
  refine ⟨z,vz,off,hz,?_⟩
  by_cases jz : J z
  · obtain ⟨aa,red⟩ := ma.hit _ jz
    have mem := (al.exacts _).mpr aa
    have pe := List.perm_cons_erase mem
    have len := pe.length_eq
    rw [al.length,List.length_cons] at len
    refine ⟨[mate z],s.erase (mate z)++p,1,_,pe.symm.append_right p,
      ⟨_,_,red,.inl ⟨aa,rfl⟩,.one _⟩,f0.crew.intake ma f0.simple sep incl
      (fun _ t0 => (al.exacts _).mp (List.mem_of_mem_erase t0)) ?_ ?_ ?_ ?_,by omega⟩
    · intro u h hu
      have ne : u≠mate z := fun eq => off (clean _ vz (by simpa only [eq,mate_back] using hu))
      exact (List.mem_erase_of_ne ne).mpr ((al.exacts _).mpr h)
    · intro v h hv
      have ne : mate v≠mate z := fun eq => hv (List.mem_cons.mpr (.inl (mate_inj eq)))
      exact (List.mem_erase_of_ne ne).mpr ((al.exacts _).mpr (ma.hit _ h).1)
    · exact fun _ h e => .tail _ (clean _ h e)
    exact restrict_cov (f0.missing cov) (fun _ e => ⟨e.1,fun v => e.2.1 (.tail _ v),e.2.2⟩)
  have ex : ∃x j,Lead G P V J p b a 0 x j ∧ G.red x z :=
    Classical.byContradiction (fun h => ok ⟨vz,off,jz,h⟩)
  obtain ⟨x,j,⟨q0,p0,y,b0,a0,pe,rod,rem,rfl,rfl⟩,red⟩ := ex
  have rest := f0.rest pe rod rem
  have nd := pe.nodup f0.simple
  have bill : Bill G V J X t x z := .inl ⟨⟨vz,off,jz⟩,red⟩
  have mc : Covered 1 (fun v => V v ∧ v∉z::t ∧ ¬J v ∧
        ¬∃u i,Lead G P V J p0 b0 a0 0 u i ∧ G.red u v) := by
    have joined := picks_join (W:=fun v => v=z ∨ Seen G P V J (Bill G V J X t) p0 b0 a0 0 v)
      (unitPick (P:=fun v => v=z) rfl) rest.total (by
        rintro _ rfl ⟨u,i,l,h⟩
        have ne := (List.nodup_append.mp nd).2.2 _ rod.walk.memL _ l.info.2.2.1
        obtain ⟨_,_,r0⟩ := billShared f0.apart rod.left.base l.info.2.1 ne bill h
        obtain ⟨_,made⟩ := l.splice rod vz r0 red
        exact Block.swap (@f0.block) pe ne bill h rfl made)
      (fun _ e => .inl e) (fun _ e => .inr e)
    apply restrict_cov (atMost joined cov (by intro v h;rcases h with rfl|e;exact .inl ⟨vz,off,jz⟩;exact billIn e) (u:=1) (by omega))
    rintro v ⟨hv,vo,nj,bad⟩
    refine ⟨.inl ⟨hv,fun e => vo (.tail _ e),nj⟩,?_⟩
    rintro (eq|e)
    · exact vo (List.mem_cons.mpr (.inl eq))
    obtain ⟨u,i,l,h⟩ := billOut f0.apart e hv
    exact bad ⟨u,i,l,h.2⟩
  obtain ⟨l,y0,used,_,tip,run⟩ := rod.rightEnd ma
  obtain ⟨s0,eq,len,mem⟩ := used.split al
  refine ⟨q0++l,s0++p0,_,_,?_,⟨_,_,red,tip,run⟩,
    rem.intake ma rest.simple sep incl mem ?_ ?_ ?_ mc,?_⟩
  · apply List.perm_iff_count.mpr
    intro v
    have := List.perm_iff_count.mp pe v
    have := List.perm_iff_count.mp eq v
    simp only [List.count_append] at *
    omega
  · intro v av e
    exact (List.mem_append.mp (eq.mem_iff.mp ((al.exacts _).mpr av))).resolve_left
      (fun g0 => (List.nodup_append.mp nd).2.2 _ (used.labels _ g0).2 _ e rfl)
  · intro v hv no
    apply (List.mem_append.mp (eq.mem_iff.mp ((al.exacts _).mpr (ma.hit _ hv).1))).resolve_left
    intro e
    have h := (used.labels _ e).2
    rw [mate_back] at h
    exact no (.tail _ (clean _ (incl _ hv) (pe.mem_iff.mpr (List.mem_append.mpr (.inl h)))))
  · exact fun _ h e => .tail _ (clean _ h (pe.mem_iff.mpr (List.mem_append.mpr (.inr e))))
  have := rod.right.lim
  omega

#print axioms Finish.Ledger.pluck
end WildCycles.Finish
