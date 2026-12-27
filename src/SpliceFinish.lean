import SpliceRow
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace WildCycles.Split.Bridge
variable {n m k l i j p q a b c z w D d h r x y u v : Nat} {G : Game n}
    {P Q X U V A B W Y : Nat → Prop} {f : Nat → Nat}

theorem close (R : Regions G A V X D) (sub : ∀u,A u → U u)
    (sep : Sep X U) (cv : Covered D A) (ha : A a) (hc : A c) (ac : a≠c)
    (vz : U z) (bd : z<n) (za : z≠a) (xa : ∀u,A u → G.red u x) (yz : G.red y z)
    (ea : G.red z a) (rf : Row X k f) (fx : f 0=x) (fy : f (k-1)=y)
    (hk : 2≤k) (hb : b<k) (seg : Segment G U A f a z c b (k-1)) :
    Has n (2*k+b+D-1) G.red := by
  obtain ⟨W,r,_,na,nz,nc,_,_,many,few,path⟩ := seg
  have two : Picks 2 (fun u => u=a ∨ u=c) := by
    refine ⟨fun i => if i=0 then a else c,?_,?_⟩
    · intro i _;dsimp only;split
      · exact .inl rfl
      exact .inr rfl
    intro i j hi hj e;dsimp only at e;split at e <;> split at e <;>
      first | omega | exact False.elim (ac e) | exact False.elim (ac e.symm)
  have room : r+2≤D := by
    have both : Picks (r+2) A := by
      apply picks_join many two
      · rintro t q (e|e)
        · exact na (e ▸ q.2)
        exact nc (e ▸ q.2)
      · exact fun _ t => t.1
      rintro u (e|e)
      · exact e.symm ▸ ha
      exact e.symm ▸ hc
    apply Nat.le_of_not_gt;intro no
    obtain ⟨_,g,h⟩ := has_extra both cv no
    exact h g
  let P := fun u => A u ∧ u≠z ∧ ¬W u
  obtain ⟨t,mt,inj⟩ := drop_set (p:=D-r-2) R.size
    (((one_cover a).add (one_cover z)).add few) (by omega)
  have row : Row P (D-r-2) t := by
    refine ⟨?_,inj⟩
    intro i hi
    have h := mt _ hi
    exact ⟨h.1,fun e => h.2 (.inl (.inr e)),fun e => h.2 (.inr ⟨h.1,e⟩)⟩
  let g := insertV t 0 a
  have rg : Row P (D-r-1) g := by
    have add := row.insertV (i:=0) (by omega) (a:=a) ⟨ha,za.symm,na⟩
      (by rintro ⟨i,hi,e⟩;exact (mt _ hi).2 (.inl (.inl e)))
    rwa [show D-r-2+1=D-r-1 by omega] at add
  have body : Arc G P (D-r-1) a (g (D-r-1-1)) := by
    refine ⟨by omega,g,rg,fun i hi => R.ba _ (rg.mem _ hi).1,by simp [g,insertV],rfl,?_⟩
    intro i hi
    exact R.red _ _ (rg.mem _ (by omega)).1 (rg.mem _ hi).1 (fun e => by
      have := rg.inj i (i+1) (by omega) hi e;omega)
  have beginPath := Arc.one (G:=G) (P:=fun u => u=z) bd rfl
  have arc := beginPath.join body (by rintro _ rfl h;exact h.2.1 rfl) ea
  have apart : Sep (fun t => Used f (k-1+1) t ∨ W t) (fun u => u=z ∨ P u) := by
    rintro u (⟨j,hj,e⟩|h) (eq|t)
    · exact sep.ne (rf.mem _ (by omega : j<k)) vz (e.trans eq)
    · exact sep _ (e ▸ rf.mem j (by omega)) (sub _ t.1)
    · exact nz (eq ▸ h)
    exact t.2.2 h
  rw [fx,fy] at path
  have final := (path.join arc apart yz).close (by omega) (xa _ (rg.mem _ (by omega)).1)
  rwa [show 2*(k-1)+1+min (k-1) b+r+(1+(D-r-1))=2*k+b+D-1 by omega] at final

theorem splice_cycle (ring : Tour n m G.blue) (H : PairedRing (G:=G) ring)
    (stop : Stuck G ring) (hx : ring.Out x) (eq : n=m+k)
    (hk : 2≤k) (hd : d≤k) (big : 2≤D) (sm : D≤d)
    (many : Picks D (Mask G ring x)) (bound : ∀u,ring.Out u → Covered D (Mask G ring u))
    (wide : k+2*d+D+6≤m) (longer : k+d+2*D+1≤m) : Has n (2*k+d) G.red := by
  let A := After G ring x
  let U := InTour ring
  let b := d+1-D
  obtain ⟨y,z,a,hy,xy,hz,ha,za,yz,ea⟩ := enter_gap ring H stop hx (by omega) big many bound
  obtain ⟨R,_⟩ := regions_of ring stop hx many
  obtain ⟨c,hc,ca⟩ := has_extra R.size (one_cover a) (by omega)
  have cv : Covered D A := (bound _ hx).map (fun i => ring.v (step m i))
  have sub : ∀u,A u → U u := fun _ h => in_after h
  have sep : Sep ring.Out U := fun _ h t => h.ne t rfl
  have bd : ∀t,U t → t<n := fun _ h => h.bd
  have xa : ∀u,A u → G.red u x := by
    rintro _ ⟨i,h,rfl⟩
    exact G.rsymm _ _ (G.otherwise hx.1 (ring.bound _ (step_lt h.1)) (hx.2 _ (step_lt h.1))
      (no_next ring stop hx h))
  have stock : Picks m U := ⟨ring.v,fun i hi => ⟨i,hi,rfl⟩,ring.simple⟩
  have mates : Covered k (fun t => U t ∧ ¬U (mate t)) := by
    apply restrict_cov ((ring.outside_cover (k:=k) (by omega)).map mate)
    rintro t ⟨⟨i,hi,rfl⟩,e⟩
    exact ⟨_,⟨H i hi,fun j hj ht => e ⟨j,hj,ht.symm⟩⟩,mate_back _⟩
  have miss : ∀u,ring.Out u → Covered D (fun t => U t ∧ ¬G.red u t) := by
    intro u hu
    apply restrict_cov ((bound _ hu).map ring.v)
    rintro _ ⟨⟨i,hi,rfl⟩,no⟩
    exact ⟨_,⟨hi,(G.cover _ _ hu.1 (ring.bound _ hi) (hu.2 _ hi)).resolve_left no⟩,rfl⟩
  obtain ⟨f,rf,fx,fy⟩ := ordering (ring.outsiders (k:=k) (by omega) (by omega)) hk hx hy xy
  have path : Segment G U A f a z c b (k-1) := by
    apply segments R.bx sep rf (by omega)
    intro j hj W ban outer
    have cap : Covered (2*j+1) (Ban A (fun t => W t ∨ t=c)) := by
      apply restrict_cov (ban.add (one_cover (mate c)))
      rintro t ⟨nt,(e|e)|(e|e)⟩
      · exact .inl ⟨nt,.inl e⟩
      · exact False.elim (nt (e.symm ▸ hc))
      · exact .inl ⟨nt,.inr e⟩
      right;rw [←e,mate_back]
    split
    · exact long bd stock cv cap miss mates R.red (rf.mem _ (by omega)) (rf.mem _ hj)
        (by unfold b at *;omega) a z ha
    have direct : Covered (j+min j b) (Outer A (fun t => W t ∨ t=c)) := by
      apply restrict_cov outer
      rintro t ⟨nt,e|e⟩
      · exact ⟨nt,e⟩
      exact False.elim (nt (e.symm ▸ hc))
    exact short bd stock cv direct miss (rf.mem _ (by omega)) (rf.mem _ hj)
      (by unfold b at *;omega) a z ha
  have done := close R sub sep cv ha hc (Ne.symm ca) hz hz.bd za xa yz ea rf fx fy hk
    (by unfold b;omega) path
  rwa [show 2*k+b+D-1=2*k+d by unfold b;omega] at done

end WildCycles.Split.Bridge
