import HarvestXVI
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace WildCycles.Finish
open Split
variable {n b c a j k i l u v x y z f g e r w B m D : Nat} {G : Game n}
  {p q s h t : List Nat} {P V J Y A : Nat → Prop} {R : Adj}
variable {C : Tour n m G.blue} {I : Nat → Prop} {d : Nat}

open Critical Degree Folds Track

structure Inventory (G : Game n) (C : Tour n m G.blue) (A V : Nat → Prop)
    (s q p : List Nat) (k D w : Nat) : Prop where
  regions : Regions G A V C.Out D
  anchors : FullList A s D
  outside : FullList C.Out (q++p) k
  ring : ∀u,V u → InTour C u
  many : Picks (D+w) V

def FreshIndex (C : Tour n m R) (V : Nat → Prop) (t : List Nat) (i : Nat) :=
   i<m ∧ V (C.v i) ∧ C.v i∉t

theorem Inventory.data (inv : Inventory G C A V s q p k D w)
    (st : Stage G C.Out V J p t B b a c) :
    (q++(s++(t++p))).Nodup ∧ (∀u∈q++(s++(t++p)),u<n) := by
  let L := s++t
  have lab : ∀x∈L,A x ∨ V x := fun x h =>
    (List.mem_append.mp h).imp (inv.anchors.exacts x).mp (st.positions x)
  have simple : L.Nodup := List.nodup_append.mpr ⟨inv.anchors.simple,
    (List.nodup_append.mp st.simple).1,by
     rintro x hx y hy rfl
     exact inv.regions.av _ ((inv.anchors.exacts _).mp hx) (st.positions _ hy)⟩
  have pe : (L++(q++p)).Perm (q++(s++(t++p))) := by
    apply List.perm_iff_count.mpr;intro z;unfold L;simp only [List.count_append];omega
  constructor
  · apply pe.nodup
    refine List.nodup_append.mpr ⟨simple,inv.outside.simple,?_⟩
    rintro x hx y hy rfl
    have out := (inv.outside.exacts _).mp hy
    exact (lab _ hx).elim (fun h => inv.regions.ax _ h out) (fun h => inv.regions.vx _ h out)
  intro x hx
  rcases List.mem_append.mp (pe.mem_iff.mpr hx) with e|e
  · exact (lab _ e).elim (inv.regions.ba _) (inv.regions.bv _)
  exact ((inv.outside.exacts _).mp e).1

theorem Inventory.pool (inv : Inventory G C A V s q p k D w) (cap : t.length+(m/3+r)≤D+w) :
    Pool (G:=G) C (FreshIndex C V t) (q++(s++(t++p))) r := by
  have left := drop_set inv.many (coverList t) cap
  refine ⟨on_positions (c:=C) (fun _ z => inv.ring _ z.1) left,fun _ e => e.1,?_⟩
  rintro i ⟨hi,v,abs⟩ h
  have notOut : C.v i∉q++p := fun h => inv.regions.vx _ v ((inv.outside.exacts _).mp h)
  rcases List.mem_append.mp h with e|e
  · exact notOut (List.mem_append.mpr (.inl e))
  rcases List.mem_append.mp e with f|f
  · exact inv.regions.av _ ((inv.anchors.exacts _).mp f) v
  exact notOut (List.mem_append.mpr (.inr ((List.mem_append.mp f).resolve_left abs)))

theorem Inventory.red (inv : Inventory G C A V s q p k D w) (gate : Gate G A C.Out)
    (ma : MatchTo G J A) (incl : ∀z,J z → V z)
    (no : ¬ Has n (m+1) G.blue) (res : Stock G C C.Out r q)
    (cap : Covered w (fun z => V z ∧ ¬J z)) (low : ∀x∈p,DegreeV G V x w)
    (pa : Partner G V p w) (par : n%2=u) (size : p.length=w+u)
    (lim : m/3+r≤D) (space : p.length+2*r≤D) (big : 3≤D) :
    Has n (D+w+p.length+3*r) G.red := by
  have out : ∀x∈p,C.Out x := fun _ h => (inv.outside.exacts _).mp (List.mem_append.mpr (.inr h))
  have sep : Sep C.Out V := fun x y z => inv.regions.vx x z y
  have start := reachFirst (G:=G) (List.nodup_append.mp inv.outside.simple).2.1 out
    cap sep incl size low (fun hu pos =>
      pa.some (fun _ e => (out _ e).1) (by omega) (by omega)) (Nat.le_refl w)
  have len := inv.anchors.length
  obtain ⟨t,b,a,c,sz,st⟩ := start
  obtain ⟨nd,bd⟩ := inv.data st
  have base := st.crew.realize ma st.simple sep incl inv.anchors
  have cost := st.paid
  have eq := st.size
  cases r with
  | zero =>
    cases res with
    | none =>
      have room : Room G A C.Out (s++(t++p)) 0 := ⟨_,by omega,base⟩
      rw [show D+w+p.length+3*0=(s++(t++p)).length by simp;omega]
      exact room.close gate (by omega) nd bd (by simp;omega)
  | succ r =>
    by_cases next : Attain G C.Out V J p w (w+1)
    · obtain ⟨l,B,f,g,lz,h⟩ := next
      obtain ⟨s0,t0⟩ := inv.data h
      have := h.size
      have := h.paid
      have lay := h.crew.realize ma h.simple sep incl inv.anchors
      have ans := res.plain gate no (inv.pool (t:=l) (by omega)) ⟨_,by omega,lay⟩
        s0 t0 (by simp;omega)
      rw [show D+w+p.length+3*(r+1)=(s++(l++p)).length+2+3*r by simp;omega]
      exact ans
    · obtain ⟨d,h,minimal⟩ := st.crew.minimum
      have stop : ¬Attain G C.Out V J p w (t.length+1) := by rwa [sz]
      have offers := (st.alt h).offers (r:=r+1) (I:=FreshIndex C V t) sep incl
        minimal stop low sz pa out par size inv.anchors ma (by omega) (fun _ v => v.2)
      have ans := res.last gate no (inv.pool (t:=t) (by omega))
        ⟨_,by omega,base⟩ (by simpa using offers) nd bd
      rw [show D+w+p.length+3*(r+1)=(s++(t++p)).length+3*(r+1) by simp;omega]
      exact ans

#print axioms Finish.Inventory.pool
#print axioms Finish.Inventory.red
end WildCycles.Finish
