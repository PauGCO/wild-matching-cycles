import PortXVI
set_option autoImplicit false
set_option maxHeartbeats 6200000
namespace WildCycles.Finish
open Split Critical Degree
variable {n m k i j x y a b r v z : Nat} {G : Game n} {C : Tour n m G.blue}
  {p q t w l : List Nat} {A P I : Nat → Prop} {d s u : Int}

/-- An ordered inventory. Its disjointness is enforced by the global list
of vertices, so it can also be used for locally checking the operations. -/
inductive Stock (G : Game n) (C : Tour n m G.blue) (P : Nat → Prop) :
    Nat → List Nat → Prop where
  | none : Stock G C P 0 []
  | next {x y k q} : C.Out x → C.Out y → Wild x y → P x → P y →
      Stock G C P k q → Stock G C P (k+1) (x::y::q)

theorem Stock.len (h : Stock G C P r q) : q.length=2*r := by
  induction h with
  | none => rfl
  | next _ _ _ _ _ _ ih => simp only [List.length_cons];omega

/-- All fresh positions are outside the vertex inventory. -/
structure Pool (C : Tour n m G.blue) (I : Nat → Prop) (p : List Nat) (r : Nat) : Prop where
  supply : Picks (m/3+r) I
  bound : ∀u,I u → u<m
  away : ∀u,I u → C.v u ∉ p

theorem Pool.take (pool : Pool (G:=G) C I p (r+1)) (hi : I i) :
    Pool (G:=G) C (fun j => I j ∧ j≠i) (C.v i::p) r := by
  refine ⟨drop_set pool.supply (one_cover i) (by omega),fun _ h => pool.bound _ h.1,?_⟩
  intro j hj
  rw [List.mem_cons]
  exact fun e => e.elim (fun h => hj.2 (C.simple _ _ (pool.bound _ hj.1) (pool.bound _ hi) h))
    (pool.away j hj.1)

theorem Pool.move (pool : Pool (G:=G) C I p r) (pe : p.Perm q) :
    Pool (G:=G) C I q r :=
  ⟨pool.supply,pool.bound,fun j h t => pool.away j h (pe.mem_iff.mpr t)⟩

/-- The extra list gives precisely the r vertices spent as connectors. -/
theorem Ready.grow (f : Ready G C A P p s) (no : ¬ Has n (m+1) G.blue)
    (res : Stock G C P r q) (pool : Pool (G:=G) C I (q++p) (r+k)) :
    ∃ t, t.length=r ∧ t.Nodup ∧ (∀v∈t, ∃i,I i ∧ C.v i=v) ∧
      (∀v∈t,v∉q++p) ∧ Ready G C A P (t++(q++p)) (s-r) ∧
      ∃ I', (∀i,I' i → I i) ∧ Pool (G:=G) C I' (t++(q++p)) k := by
  induction res generalizing I p s with
  | none => exact ⟨[],rfl,by simp,by simp,by simp,by simpa using f,
      I,fun _ e => e,by simpa using pool⟩
  | @next a b r q oa ob pair pa pb rest ih =>
    rw [show r+1+k=(r+k)+1 by omega] at pool
    obtain ⟨j,hj,h⟩ := f.step no oa ob pair pa pb pool.supply pool.bound (by omega)
    have rem := pool.take hj
    have pe : (C.v j::((a::b::q)++p)).Perm (q++(C.v j::a::b::p)) := by
      apply List.perm_iff_count.mpr;intro z
      simp only [List.count_cons,List.count_append];omega
    obtain ⟨t,len,nd,src,dis,g,J,sub,more⟩ := ih h (rem.move pe)
    have pe' : (t++(q++(C.v j::a::b::p))).Perm ((C.v j::t)++((a::b::q)++p)) := by
      apply List.perm_iff_count.mpr;intro z
      simp only [List.count_cons,List.count_append];omega
    refine ⟨C.v j::t,by simp [len],List.nodup_cons.mpr ⟨?_,nd⟩,?_,?_,?_,
       J,fun i h => (sub i h).1,more.move pe'⟩
    · exact fun hz => dis _ hz (pe.mem_iff.mp (by simp))
    · intro v hv
      rcases List.mem_cons.mp hv with rfl|e
      · exact ⟨_,hj,rfl⟩
      obtain ⟨i,u,eq⟩ := src _ e
      exact ⟨i,u.1,eq⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl|e
      · exact pool.away _ hj
      exact fun he => dis _ e (pe.mem_iff.mp (List.mem_cons_of_mem _ he))
    rw [show s-↑(r+1 : Nat)=s-1-↑r by omega]
    exact g.move pe'

/-- The path construction and the final tour are linked in this theorem.
No assumption about the choices made by the reserve routine remains. -/
theorem Ready.finish (H : Gate G A P) (f : Ready G C A P p s)
    (no : ¬ Has n (m+1) G.blue) (res : Stock G C P r q)
    (pool : Pool (G:=G) C I (q++p) r) (room : (r:Int)≤s)
    (nd : (q++p).Nodup) (bd : ∀u∈q++p,u<n) (big : 3≤p.length+3*r) :
    Has n (p.length+3*r) G.red := by
  obtain ⟨t,len,simple,src,dis,g,_⟩ := f.grow (k:=0) no res pool
  obtain ⟨_,deck⟩ := g.seal
  have eq : (t++(q++p)).length=p.length+3*r := by
    simp only [List.length_append,res.len,len];omega
  rw [←eq]
  apply deck.close H (by omega) _ _ (by omega)
  · exact List.nodup_append.mpr ⟨simple,nd,fun a x b y e => dis _ x (e.symm ▸ y)⟩
  intro v hv
  rcases List.mem_append.mp hv with ht|hp
  · obtain ⟨i,hi,rfl⟩ := src _ ht
    exact C.bound _ (pool.bound _ hi)
  exact bd _ hp

#print axioms Finish.Pool.take
#print axioms Finish.Ready.grow
#print axioms Finish.Ready.finish
end WildCycles.Finish
