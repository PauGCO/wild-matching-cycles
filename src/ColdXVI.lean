import AnchorXVI
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace WildCycles.Finish
open Split
variable {n b c a j k i l u v x y z f g e r w B m D : Nat} {G : Game n}
  {p q s h t : List Nat} {P V J Y A : Nat → Prop} {R : Adj}
variable {C : Tour n m G.blue} {I : Nat → Prop} {d : Nat}

/-- In Case I an ordinary vertex of minimum red degree has its partner in
the active list, unless it is the unmatched game vertex. -/
def Partner (G : Game n) (V : Nat → Prop) (p : List Nat) (w : Nat) :=
   ∀x∈p,¬DegreeV G V x (w+1) → mate x<n → mate x∈p ∧ DegreeV G V (mate x) (w+1)

theorem Partner.some (bp : ∀x∈p,x<n) (pa : Partner G V p w)
    (even : n%2=0) (pos : 0<p.length) : ∃y∈p,DegreeV G V y (w+1) := by
  obtain ⟨x,hx⟩ : ∃x,x∈p := by
    cases p with
    | nil => simp at pos
    | cons h t => exact ⟨h,by simp⟩
  by_cases good : DegreeV G V x (w+1)
  · exact ⟨_,hx,good⟩
  have := bp x hx
  exact ⟨_,pa _ hx good (by unfold mate;split <;> omega)⟩

theorem Stage.offers (st : Stage G P V J p t w b a c) (sep : Sep P V)
    (incl : ∀z,J z → V z) (mn : Least G P V J (t++p) b a c)
    (stop : ¬ Attain G P V J p w (t.length+1))
    (low : ∀x∈p,DegreeV G V x w) (le : t.length=w)
    (pa : Partner G V p w) (out : ∀x∈p,C.Out x) (par : n%2=u) (size : p.length=w+u)
    (al : FullList A s D) (ma : MatchTo G J A) (space : b+r+1≤D)
    (fresh : ∀i,I i → V (C.v i) ∧ C.v i∉t) :
    Adequate G C I (fun i => Receives G A P (s++(t++p)) r (C.v i)) := by
  by_cases blind : ∃x j, Cold G V p t x ∧ Lead G P V J (t++p) b a c x j ∧ mate x<n
  · obtain ⟨x,j,⟨hx,neg⟩,l,bd⟩ := blind
    have weak : ¬DegreeV G V x (w+1) := fun h => neg (h.left (by omega))
    have hm := (pa _ hx weak bd).1
    have sees := allSpent (v:=0) (low _ hx) (by omega) neg
    obtain ⟨d,k,o,_⟩ := l.expose st.simple sep incl (fun _ z h => sees _ (st.spent sep z h))
      (List.mem_append.mpr (.inr hm)) (st.ordinary _ hm)
    refine .inr ⟨_,_,out _ hx,out _ hm,has_mate _,?_⟩
    intro i _ h
    rcases h with hit|hit
    · exact ((l.realize ma st.simple sep incl al).receives hit).lower (by omega)
    exact ((o.realize ma st.simple sep incl al).receives hit).lower (by omega)
  have cap : Covered u (fun z => Cold G V p t z ∧ ∃j,Lead G P V J (t++p) b a c z j) := by
    refine ⟨fun _ => n-1,?_⟩
    rintro x ⟨h,j,l⟩
    have bd := (out _ h.1).1
    have bad : ¬mate x<n := fun h0 => blind ⟨x,j,h,l,h0⟩
    unfold mate at bad
    exact ⟨0,by split at bad <;> omega,by change n-1=x;split at bad <;> omega⟩
  refine .inl ⟨id,?_⟩
  rintro i ⟨hi,fail⟩
  apply False.elim
  apply fail
  obtain ⟨vi,off⟩ := fresh _ hi
  by_cases good : J (C.v i)
  · exact (st.crew.accept ma st.simple sep incl al
      (fun e => off (st.spent sep e vi)) good).lower (by omega)
  have := st.size
  obtain ⟨x,j,l,h⟩ := st.saturated sep incl mn stop low (by omega) cap
    (by omega) (by omega) ⟨vi,off,good⟩
  exact ((l.realize ma st.simple sep incl al).receives h.2).lower (by omega)

theorem Stock.plain (gate : Gate G A P) (res : Stock G C P (r+1) q)
    (no : ¬Has n (m+1) G.blue) (pool : Pool (G:=G) C I (q++p) r)
    (room : Room G A P p (r+2)) (nd : (q++p).Nodup)
    (bd : ∀u∈q++p,u<n) (big : 3≤p.length+2+3*r) :
    Has n (p.length+2+3*r) G.red := by
  cases res with
  | @next x y r q hx hy pair px py rest =>
    obtain ⟨s,h,lay⟩ := room
    have ready := (Ready.fresh G C A hx hy pair px py).keep lay
    have pe : ((x::y::q)++p).Perm (q++([x,y]++p)) := List.perm_append_comm_assoc [x,y] q p
    have ans := ready.finish gate no rest (pool.move pe) (by omega) (pe.nodup nd)
      (fun _ e => bd _ (pe.mem_iff.mpr e)) (by simp;omega)
    simpa [Nat.add_comm 2] using ans

theorem Stock.last (gate : Gate G A P) (res : Stock G C P (r+1) q)
    (no : ¬Has n (m+1) G.blue) (pool : Pool (G:=G) C I (q++p) (r+1))
    (room : Room G A P p (r+1))
    (offer : Adequate G C I (fun i => Receives G A P p (r+1) (C.v i)))
    (nd : (q++p).Nodup) (bd : ∀u∈q++p,u<n) :
    Has n (p.length+3*(r+1)) G.red := by
  have pq : Pool (G:=G) C I q (r+1) :=
    ⟨pool.supply,pool.bound,fun i h a => pool.away _ h (List.mem_append.mpr (.inl a))⟩
  obtain ⟨t,len,simp0,src,finish⟩ := res.plan no pq offer A
  have built := finish _ room (fun _ _ h _ => h)
  have size : (t++(q++p)).length=p.length+3*(r+1) := by
    simp only [List.length_append,res.len,len];omega
  rw [←size]
  apply built.close gate (by omega) _ _ (by omega)
  · refine List.nodup_append.mpr ⟨simp0,nd,?_⟩
    rintro u hu v hv rfl
    obtain ⟨i,h,rfl⟩ := src _ hu
    exact pool.away _ h hv
  intro u hu
  rcases List.mem_append.mp hu with e|e
  · obtain ⟨i,h,rfl⟩ := src _ e
    exact C.bound _ (pool.bound _ h)
  exact bd _ e

#print axioms Finish.Partner.some
#print axioms Finish.Stage.offers
#print axioms Finish.Stock.plain
#print axioms Finish.Stock.last
end WildCycles.Finish
