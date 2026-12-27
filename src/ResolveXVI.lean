import ReceiveXVI
import CountingXV
set_option autoImplicit false
set_option maxHeartbeats 5600000
namespace WildCycles.Finish
open Split Critical Degree
variable {n m k i j x y a b r v z : Nat} {G : Game n} {C : Tour n m G.blue}
  {p q t w l : List Nat} {A P I F H : Nat → Prop} {d s u : Int}

/-- Choose distinct postponed vertices from a supply which may overlap a
previously chosen list of connectors. -/
theorem pickList (many : Picks k H) :
    ∃t : List Nat,t.length=k ∧ t.Nodup ∧ ∀v∈t,H v := by
  induction k generalizing H with
  | zero => exact ⟨[],rfl,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨x,hx⟩ := first_at many (by omega)
    obtain ⟨t,l,s,w⟩ := ih (drop_set many (one_cover x) (by omega))
    refine ⟨x::t,by simp [l],List.nodup_cons.mpr ⟨fun h => (w _ h).2 rfl,s⟩,?_⟩
    intro v h
    rcases List.mem_cons.mp h with rfl|e
    · exact hx
    exact (w _ e).1

theorem coverList (t : List Nat) : Covered t.length (fun x => x∈t) := by
  induction t with
  | nil => exact ⟨id,by simp⟩
  | cons a t ih =>
    obtain ⟨f,h⟩ := ih
    refine ⟨fun j => if j=t.length then a else f j,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|e
    · exact ⟨t.length,by simp,by simp⟩
    obtain ⟨i,p,r⟩ := h _ e
    exact ⟨i,by simp;omega,by simp [show i≠t.length by omega,r]⟩

/-- All indices in F offer a contact. The chosen vertex list for the rest
of the construction may be fixed after the reserved pairs have been joined. -/
theorem Stock.plan (res : Stock G C P (r+1) q) (no : ¬ Has n (m+1) G.blue)
    (pool : Pool (G:=G) C I q (r+1)) (usable : Adequate G C I F) (A : Nat → Prop) :
    ∃ t, t.length=r+1 ∧ t.Nodup ∧ (∀v∈t, ∃i,I i ∧ C.v i=v) ∧
       ∀ p : List Nat, Room G A P p (r+1) →
        (∀i,I i → F i → C.v i ∈ t → Receives G A P p (r+1) (C.v i)) →
        Room G A P (t++(q++p)) 0 := by
  cases res with
  | @next x y r q hx hy pair px py rest =>
    have first := Ready.fresh G C A hx hy pair px py
    have pe : (x::y::q).Perm (q++[x,y]) := List.perm_append_comm (l₁:=[x,y])
    obtain ⟨t,len,nd,src,_,g,J,sub,sup⟩ := first.grow (k:=1) no rest (pool.move pe)
    obtain ⟨i,hi,go⟩ := g.pay no usable sub sup.supply sup.bound
    refine ⟨C.v i::t,by simp [len],List.nodup_cons.mpr ⟨?_,nd⟩,?_,?_⟩
    · exact fun h => sup.away i hi (List.mem_append.mpr (.inl h))
    · intro v h
      rcases List.mem_cons.mp h with rfl|e
      · exact ⟨_,sub _ hi,rfl⟩
      exact src _ e
    intro p ok good
    have ans := go.realize ok (fun h => good i (sub _ hi) h (by simp))
    rw [show (-2:Int)-r+(↑r+1)+1=0 by omega] at ans
    apply ans.move
    simp only [List.append_assoc,List.cons_append]
    apply List.perm_iff_count.mpr;intro z;simp only [List.count_cons,List.count_append,List.count_nil];omega

/-- The hypotheses on delayed connectors are uniform in their order.
This permits placement of the exceptional path after every reserve decision. -/
def Delayed (G : Game n) (C : Tour n m G.blue) (A P I F H : Nat → Prop)
    (p : List Nat) (k r : Nat) :=
  ∀d : List Nat, d.length=k → d.Nodup → (∀v∈d,H v) →
    Room G A P (d++p) r ∧
      ∀i,I i → F i → C.v i ∉ d → Receives G A P (d++p) r (C.v i)

/-- The one-contact branch in Cases I, III and IV with r+1 reserved pairs.
The conclusion includes the postponed connectors and is a simple game tour. -/
theorem terminal (gate : Gate G A P) (res : Stock G C P (r+1) q)
    (no : ¬ Has n (m+1) G.blue) (pool : Pool (G:=G) C I (q++p) (r+1))
    (usable : Adequate G C I F) (sup : Picks (k+(r+1)) H)
    (hs : ∀u,H u → u<n ∧ u∉q++p) (pre : Delayed G C A P I F H p k (r+1))
    (nd : (q++p).Nodup) (bd : ∀u∈q++p,u<n) :
    Has n (p.length+k+3*(r+1)) G.red := by
  have pq : Pool (G:=G) C I q (r+1) :=
    ⟨pool.supply,pool.bound,fun i h a => pool.away _ h (List.mem_append.mpr (.inl a))⟩
  obtain ⟨t,len,simp0,src,finish⟩ := res.plan no pq usable A
  obtain ⟨o,olen,os,om⟩ := pickList (drop_set (p:=k) sup (coverList t) (by omega))
  obtain ⟨room,applyHere⟩ := pre o olen os (fun _ z => (om _ z).1)
  have built := finish _ room (fun i a b w => applyHere i a b (fun e => (om _ e).2 w))
  have complete : Room G A P (t++(o++(q++p))) 0 :=
    built.move ((List.perm_append_comm_assoc q o p).append_left _)
  have size : (t++(o++(q++p))).length=p.length+k+3*(r+1) := by
    simp only [List.length_append,res.len,olen,len];omega
  rw [←size]
  apply complete.close gate (by omega) _ _ (by omega)
  · refine List.nodup_append.mpr ⟨simp0, List.nodup_append.mpr
      ⟨os,nd,fun x a y b e => (hs _ (om _ a).1).2 (e.symm ▸ b)⟩,?_⟩
    rintro u hu v hv rfl
    rcases List.mem_append.mp hv with e|e
    · exact (om _ e).2 hu
    obtain ⟨i,h,rfl⟩ := src _ hu
    exact pool.away _ h e
  intro u hu
  rcases List.mem_append.mp hu with e|e
  · obtain ⟨i,h,rfl⟩ := src _ e
    exact C.bound _ (pool.bound _ h)
  rcases List.mem_append.mp e with b|b
  · exact (hs _ (om _ b).1).1
  exact bd _ b

#print axioms Finish.pickList
#print axioms Finish.Stock.plan
#print axioms Finish.terminal
end WildCycles.Finish
