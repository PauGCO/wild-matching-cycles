import CatchXVII
set_option autoImplicit false
set_option maxHeartbeats 6500000
namespace WildCycles.Finish
open Split Critical Degree Folds Track
variable {n b c a j k i l u v x y z f g e r w B m D d δ ρ σ T F M α L N : Nat} {G : Game n}
  {p q s h t o l₁ l₂ t₁ t₂ : List Nat} {P V J Y A H Q X U I Z : Nat → Prop} {R : Adj}
  {C : Tour n m G.blue} {d₀ d₁ : Int}
variable {a₁ a₂ x₁ x₂ : Nat} {s₁ s₂ : List Nat}

/-- Three fresh common neighbours and at most two missing ones. -/
theorem hookThree (cr : Crew G P V J p b a 0) (nd : p.Nodup)
    (bl : Block G P V J (OpenR G V J t) p b a)
    (each : ∀{x j},Lead G P V J p b a 0 x j → Picks 1 (OpenR G V J t x))
    (pool : Picks 3 (fun z => V z ∧ z∉t ∧ H z))
    (cov : Covered B (Plain V J t)) (le : B≤b+2) :
    ∃v,V v ∧ v∉t ∧ H v ∧ (J v ∨ ∃x j,Lead G P V J p b a 0 x j ∧ G.red x v) := by
  apply Classical.byContradiction;intro neg
  have work := quota (v:=1) (t:=0) cr nd sharedOpen bl
    (by intro x j l0;simpa using each l0)
  have both := picks_join (W:=Plain V J t) work pool (by
    rintro z ⟨x,j,l,hz⟩ ⟨vz,off,hh⟩
    exact neg ⟨_,vz,off,hh,.inr ⟨x,j,l,hz.2⟩⟩)
    (by rintro _ ⟨_,_,_,hz⟩;exact hz.1) (fun _ z0 => ⟨z0.1,z0.2.1,fun j0 =>
      neg ⟨_,z0.1,z0.2.1,z0.2.2,.inl j0⟩⟩)
  have := numBound both cov (fun _ h => h)
  omega

/-- Release a booked position into the ordinary paths. The endpoint
receiving it and the endpoint connecting through v lie on separate paths. -/
theorem Booking.release {w0 : Nat} (bk : Booking G A V Q N D a b x y z [w0] s)
    (f0 : Reserve G C A P V Q H p q l₁ l₂ k D N w M u d g r)
    (st : Stage G P (LeftV V [z,w0]) (Ports (LeftV V [z,w0]) s) l₂ t (w+M) B i 0)
    (len : t.length+3=w)
    (pay : ∃u j,Lead G P (LeftV V [z,w0]) (Ports (LeftV V [z,w0]) s) (t++l₂) B i 0 u j ∧
       G.red u w0 ∧ ∃v,LeftV V [z,w0] v ∧ v∉t ∧ H v ∧
         (Ports (LeftV V [z,w0]) s v ∨
           ∃u1 j1 c1,Lead G P (LeftV V [z]) (Ports (LeftV V [z]) (b::s))
             ((w0::t)++l₂) B (i+1) c1 u1 j1 ∧ G.red u1 v)) :
    Has n (2*k+d) G.red := by
  let U := LeftV V [z,w0]
  let W := LeftV V [z]
  let J := Ports U s
  let K := Ports W (b::s)
  obtain ⟨u0,j,l,red,v,hv,off,hh,hit⟩ := pay
  have sub : ∀v,U v → W v := fun _ h => ⟨h.1,fun e => h.2 (by simp at e;simp [e])⟩
  have grow : ∀v,J v → K v := fun _ h => ⟨sub _ h.1,.tail _ h.2⟩
  obtain ⟨vw,eq⟩ := bk.right.list.2 w0 (by simp)
  have ne : w0≠z := by have := bk.details.2.2.1;simpa [ne_comm] using this
  have ww : W w0 := ⟨vw,by simp [ne]⟩
  have jw : K w0 := ⟨ww,by rw [eq,mate_back];simp⟩
  obtain ⟨c0,cr⟩ := (l.lift sub grow).install ww jw red
  have nd : ((w0::t)++l₂).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,st.simple⟩
    intro e
    rcases List.mem_append.mp e with h|h
    · exact (st.positions _ h).2 (by simp)
    exact f0.src.data.regions.vx _ vw (.inr (st.ordinary _ h))
  have sz := st.size
  have pd := st.paid
  have sl := st.slack
  have move : Stage G P W K l₂ (w0::t) (w+M) B (i+1) c0 := by
    refine ⟨cr,nd,?_,st.ordinary,by simp;omega,by simp;omega,by simp;omega,?_⟩
    · intro u e;rcases List.mem_cons.mp e with rfl|e;exact ww;exact sub _ (st.positions _ e)
    rw [show w+M+(i+1)-(w0::t).length=w+M+i-t.length by simp;omega]
    apply restrict_cov st.left
    rintro u ⟨h,away,nj⟩
    have ne0 : u≠w0 := fun e => away (by simp [e])
    exact ⟨⟨h.1,by simpa [ne0] using h.2⟩,fun e => away (.tail _ e),fun e => nj (grow _ e)⟩
  have fresh : v∉w0::t := fun h =>
    (List.mem_cons.mp h).elim (fun e => hv.2 (by simp [e])) off
  have sep : Sep P W := fun _ h e => f0.src.data.regions.vx _ e.1 (.inr h)
  refine bk.half.catchAll f0 move (by simp;omega) hh (sub _ hv) fresh ?_
  exact hit.imp_left (fun jv => ⟨grow _ jv,fun e => fresh (move.spent sep e (sub _ hv))⟩)

theorem Booking.pay {w0 u0 : Nat} (bk : Booking G A V Q N D a b x y z [w0] s)
    (f0 : Reserve G C A P V Q H p q l₁ l₂ k D N w M u d g r)
    (st : Stage G P (LeftV V [z,w0]) (Ports (LeftV V [z,w0]) s) l₂ t (w+M) B i 0)
    (len : t.length+3=w) (cap : w+M+i-t.length≤B+1)
    (pool : Picks 3 (fun v => LeftV V [z,w0] v ∧ v∉t ∧ H v))
    (bl : Block G P (LeftV V [z,w0]) (Ports (LeftV V [z,w0]) s)
        (OpenR G (LeftV V [z,w0]) (Ports (LeftV V [z,w0]) s) t) (t++l₂) B i)
    (each : ∀{u j},Lead G P (LeftV V [z,w0]) (Ports (LeftV V [z,w0]) s) (t++l₂) B i 0 u j →
        Picks 1 (OpenR G (LeftV V [z,w0]) (Ports (LeftV V [z,w0]) s) t u))
    (lead : Lead G P (LeftV V [z,w0]) (Ports (LeftV V [z,w0]) s) (t++l₂) B i 0 u0 j)
    (hit : G.red u0 w0) : Has n (2*k+d) G.red := by
  let U := LeftV V [z,w0]
  let W := LeftV V [z]
  let J := Ports U s
  let K := Ports W (b::s)
  have sub : ∀v,U v → W v := fun _ h => ⟨h.1,fun e => h.2 (by simp at e;simp [e])⟩
  have grow : ∀v,J v → K v := fun _ h => ⟨sub _ h.1,.tail _ h.2⟩
  refine bk.release f0 st len ⟨u0,j,lead,hit,?_⟩
  obtain ⟨l,r0,y0,B0,i0,mv,rod,rem,rfl,rfl⟩ := lead
  obtain ⟨v,hv,off,hh,good⟩ := hookThree rem (List.nodup_append.mp (mv.nodup st.simple)).2.1
    (Block.rest (Block.swap (@bl) mv) rod)
    (fun {_ _} f1 => each ((f1.more rod).move mv.symm)) pool st.left (by omega)
  refine ⟨v,hv,off,hh,?_⟩
  rcases good with h|⟨u1,j1,l0,h⟩
  · exact .inl h
  obtain ⟨vw,eq⟩ := bk.right.list.2 w0 (by simp)
  have ne : w0≠z := by have := bk.details.2.2.1;simpa [ne_comm] using this
  have ww : W w0 := ⟨vw,by simp [ne]⟩
  have jw : K w0 := ⟨ww,by rw [eq,mate_back];simp⟩
  have next := (l0.lift sub grow).more ((rod.lift sub grow).pin ww jw hit)
  rw [show i0+1+j=i0+j+1 by omega] at next
  exact .inr ⟨u1,j1,_,next.move (.cons _ mv.symm),h⟩

#print axioms Finish.Booking.pay
end WildCycles.Finish
