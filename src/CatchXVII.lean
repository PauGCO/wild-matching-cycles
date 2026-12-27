import AtWidthXVII
set_option autoImplicit false
set_option maxHeartbeats 6500000
namespace WildCycles.Finish
open Split Critical Degree Folds Track
variable {n b c a j k i l u v x y z f g e r w B m D d δ ρ σ T F M α L N : Nat} {G : Game n}
  {p q s h t o l₁ l₂ t₁ t₂ : List Nat} {P V J Y A H Q X U I Z : Nat → Prop} {R : Adj}
  {C : Tour n m G.blue} {d₀ d₁ : Int}
variable {a₁ a₂ x₁ x₂ : Nat} {s₁ s₂ : List Nat}

theorem Crew.narrow (cr : Crew G P V J p b a c)
    (sub : ∀z∈p,V z → U z) (inc : ∀z∈p,J z → Y z) : Crew G P U Y p b a c := by
  induction cr with
  | nil => exact .nil
  | @push f0 g0 x y i j B D K rod _ ih =>
    have tail := ih (fun _ e => sub _ (List.mem_append.mpr (.inr e)))
      (fun _ e => inc _ (List.mem_append.mpr (.inr e)))
    have run : ∀{u v l},Run (Alt G P V) u l v → (∀z∈l,V z → U z) → Run (Alt G P U) u l v := by
      intro u v l rn
      induction rn with
      | one => exact fun _ => .one _
      | @push a0 b0 c0 l e t0 h0 =>
        intro h
        have left := h _ (List.mem_cons.mpr (.inl rfl))
        have right := h _ (.tail _ t0.memL)
        exact .push ⟨e.1,e.2.imp (fun g1 => ⟨g1.1,right g1.2⟩) (fun g1 => ⟨left g1.1,g1.2⟩)⟩
          (h0 (fun _ h1 => h _ (.tail _ h1)))
    exact Crew.push (x:=x) (y:=y) (i:=i) (j:=j) (p:=f0)
      ⟨rod.left.imp_right (fun h => ⟨inc _ (List.mem_append.mpr (.inl rod.walk.memL)) h.1,h.2⟩),
       rod.right.imp_right (fun h => ⟨inc _ (List.mem_append.mpr (.inl rod.walk.memR)) h.1,h.2⟩),
       run rod.walk (fun _ e => sub _ (List.mem_append.mpr (.inl e))),rod.real⟩ tail
  | perm _ pe ih =>
    exact .perm (ih (fun _ e => sub _ (pe.mem_iff.mp e)) (fun _ e => inc _ (pe.mem_iff.mp e))) pe

theorem Half.catchPort (bk : Half G A V Q N D a b x y z s)
    (f0 : Reserve G C A P V Q H p q l₁ l₂ k D N w M u d g r)
    (st : Stage G P (LeftV V [z]) (Ports (LeftV V [z]) (b::s)) l₂ t (w+M) B i c)
    (len : t.length+2=w) (hv : H v) (off : v∉t)
    (port : Ports (LeftV V [z]) (b::s) v) : Has n (2*k+d) G.red := by
  let U := LeftV V [z]
  let W := LeftV V [z,v]
  have f1 := f0.src.data
  have := f0.count
  obtain ⟨_,sub,_⟩ := bk.info f0.src (by omega)
  have av := sub _ port.2
  have pe := List.perm_cons_erase port.2
  let s0 := (b::s).erase (mate v)
  have arm : Tie G V y (mate v) [v] := by
    simpa only [mate_back] using Tie.via (x:=y) (a:=mate v) (V:=V) (G:=G)
      (by rw [mate_back];exact port.1.1) (by rw [mate_back];exact f1.red _ bk.last _ hv)
      (by rw [mate_back];exact (G.pair (f1.regions.bv _ port.1.1) (f1.regions.ba _ av)
        (has_mate v)).1)
  have new0 : Booking G A V Q N D a (mate v) x y z [v] s0 :=
    ⟨bk.full.change (.cons _ pe),bk.first,bk.last,bk.diff,bk.left,arm,by simp [mate_back]⟩
  have sep : Sep P U := fun _ h e => f1.regions.vx _ e.1 (.inr h)
  have cut : ∀u∈t++l₂,U u → W u := by
    intro u h e
    have ne : u≠v := fun eq => off (eq ▸ st.spent sep h e)
    exact ⟨e.1,by simpa [ne] using e.2⟩
  have cr : Crew G P W (Ports W s0) (t++l₂) B i c := by
    apply st.crew.narrow cut
    intro j h e
    have ne : mate j≠mate v := fun eq => off ((mate_inj eq) ▸ st.spent sep h e.1)
    exact ⟨cut _ h e.1,(List.mem_erase_of_ne ne).mpr e.2⟩
  refine new0.atWidth f0 (t:=t) (B:=B) (i:=i) (c:=c)
    ⟨cr,st.simple,fun _ e => cut _ (List.mem_append.mpr (.inl e)) (st.positions _ e),
      st.ordinary,st.size,st.paid,st.slack,restrict_cov st.left ?_⟩ (by simpa using len)
  rintro j ⟨hj,away,nj⟩
  have ne : j≠v := fun e => hj.2 (by simp [e])
  exact ⟨⟨hj.1,fun e => hj.2 (by simp at e;simp [e])⟩,away,fun h => nj
    ⟨hj,(List.mem_erase_of_ne (fun eq => ne (mate_inj eq))).mpr h.2⟩⟩

theorem Half.catchAll (bk : Half G A V Q N D a b x y z s)
    (f0 : Reserve G C A P V Q H p q l₁ l₂ k D N w M u d g r)
    (st : Stage G P (LeftV V [z]) (Ports (LeftV V [z]) (b::s)) l₂ t (w+M) B i c)
    (len : t.length+2=w) (hv : H v) (vv : LeftV V [z] v) (off : v∉t)
    (hit : Hit G P (LeftV V [z]) (Ports (LeftV V [z]) (b::s)) l₂ t B i v) :
    Has n (2*k+d) G.red := by
  let U := LeftV V [z]
  let J := Ports U (b::s)
  by_cases jv : J v
  · exact bk.catchPort f0 st len hv off jv
  obtain ⟨u0,j,c0,l,hz⟩ := hit.resolve_left (fun h => jv h.1)
  have sep : Sep P U := fun _ h e => f0.src.data.regions.vx _ e.1 (.inr h)
  have lf : Lead G P U (Plus J v) (t++l₂) B i c0 u0 j :=
    l.lift (fun _ e => e) (fun _ e => .inl e)
  obtain ⟨c1,cr⟩ := lf.install vv (.inr rfl) hz
  have nd : ((v::t)++l₂).Nodup := List.nodup_cons.mpr ⟨fun e => off (st.spent sep e vv),st.simple⟩
  have old := st.size
  have := st.paid
  have := st.slack
  have := f0.count
  have pos : 1≤w+M+i-t.length := by omega
  refine bk.finish f0 (B:=B) (i:=i+1) (c:=c1) (t:=v::t)
    ⟨cr,nd,?_,st.ordinary,by simp;omega,by simp;omega,by simp;omega,?_⟩
      (by simp) hv (by simp;omega)
  · intro j h;rcases List.mem_cons.mp h with rfl|e;exact vv;exact st.positions _ e
  apply cutCover st.left (show Plain U J t v from ⟨vv,off,jv⟩) (by simp;omega)
  rintro j ⟨e,k0,t0⟩
  exact ⟨⟨e,fun h => k0 (.tail _ h),fun h => t0 (.inl h)⟩,fun eq => t0 (.inr eq)⟩

#print axioms Finish.Half.catchAll
end WildCycles.Finish
