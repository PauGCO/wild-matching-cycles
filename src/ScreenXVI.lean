import BookXVI
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace WildCycles.Finish
open Split
variable {n b c a j k i l u v x y z f g e r w B m D : Nat} {G : Game n}
  {p q s h t : List Nat} {P V J Y A : Nat → Prop} {R : Adj}
variable {M α L v₀ H₀ N : Nat} {H Q X : Nat → Prop} {l₁ l₂ t₁ t₂ : List Nat} {d₀ : Int}

open Folds Track

structure Scene (G : Game n) (A P V Q H : Nat → Prop)
    (p q : List Nat) (k D N w M : Nat) : Prop where
  regions : Regions G A V (fun u => Q u ∨ P u) D
  gate : Gate G A P
  ordinary : FullList P p (k-N)
  others : FullList Q q N
  sep : Sep Q P
  small : N<k
  num : 0<N
  anchors : Count D A
  common : Picks D H
  sub : ∀z,H z → V z
  red : ∀x,Q x → ∀v,H v → G.red x v
  loose : Covered (w+M) (fun z => V z ∧ ¬A (mate z))

def LeftV (V : Nat → Prop) (s : List Nat) (z : Nat) := V z ∧ z∉s

theorem Scene.close (o : Scene G A P V Q H p q k D N w M)
    (ab : A a) (bb : A b) (an : ([a,b]++s).Nodup) (am : ∀z∈s,A z)
    (tn : t.Nodup) (tv : ∀z∈t,V z) (room : t.length+(N-1)≤D)
    (make : ∀h : List Nat,h.length+1=q.length → (∀z∈h,H z) →
      Room G A P ([a,b]++t++q++h++s++p) 0)
    (num : L=k+2+s.length+t.length+(N-1)) (big : 3≤k) :
    Has n L G.red := by
  obtain ⟨h,len,nd,src⟩ := pickList (drop_set (p:=N-1) o.common (coverList t) room)
  have f := o.ordinary
  have g := o.others
  have qsz := g.length
  have psz := f.length
  have gt := o.small
  have pos := o.num
  have job := make h (by omega) (fun _ z => (src _ z).1)
  have size : ([a,b]++t++q++h++s++p).length=L := by
    simp only [List.length_append,List.length_cons,List.length_nil];omega
  rw [←size]
  apply job.close o.gate (by omega) _ _ (by omega)
  all_goals
    have pe : (([a,b]++s)++(t++h)++(q++p)).Perm ([a,b]++t++q++h++s++p) := by
      apply List.perm_iff_count.mpr;intro z;simp only [List.count_append];omega
    have av : ∀x∈[a,b]++s,A x := by
      intro x hx
      rcases List.mem_append.mp hx with e|e
      · simp at e;rcases e with rfl|rfl;exact ab;exact bb
      exact am _ e
    have vv : ∀x∈t++h,V x := fun _ e =>
      (List.mem_append.mp e).elim (tv _) (fun z => o.sub _ (src _ z).1)
    have xv : ∀x∈q++p,Q x ∨ P x := fun _ e =>
      (List.mem_append.mp e).imp (g.exacts _).mp (f.exacts _).mp
  · apply pe.nodup
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr
      ⟨an,List.nodup_append.mpr ⟨tn,nd,?_⟩,?_⟩,
      List.nodup_append.mpr ⟨g.simple,f.simple,?_⟩,?_⟩
    · rintro x a y b rfl;exact (src _ b).2 a
    · rintro x a y b rfl;exact o.regions.av _ (av _ a) (vv _ b)
    · rintro x a y b rfl;exact o.sep _ ((g.exacts _).mp a) ((f.exacts _).mp b)
    rintro x a y b rfl
    rcases List.mem_append.mp a with l|l
    · exact o.regions.ax _ (av _ l) (xv _ b)
    exact o.regions.vx _ (vv _ l) (xv _ b)
  intro x hx
  rcases List.mem_append.mp (pe.mem_iff.mpr hx) with l|l
  · exact (List.mem_append.mp l).elim (fun h => o.regions.ba _ (av _ h))
      (fun h => o.regions.bv _ (vv _ h))
  exact o.regions.bx _ (xv _ l)

theorem Scene.rail (o : Scene G A P V Q H p q k D N w M)
    (ch : ChoiceQ G A V Q N M a b x y l₁ l₂) : Rail G H q x y :=
  railQ o.red o.others ch.first ch.last ch.diff

theorem Scene.fixed (o : Scene G A P V Q H p q k D N w M)
    (ch : ChoiceQ G A V Q N M a b x y l₁ l₂)
    (an : ([a,b]++s).Nodup) (am : ∀z∈s,A z) (nt : t.Nodup)
    (tv : ∀z∈t,LeftV V (l₁++l₂) z)
    (room : (l₁++l₂).length+t.length+(N-1)≤D)
    (lay : Lay G A P (s++(t++p)) d₀) (le : -1≤d₀)
    (num : L=k+2+s.length+((l₁++l₂).length+t.length)+(N-1)) (big : 3≤k) :
    Has n L G.red := by
  obtain ⟨nd,sub⟩ := ch.list
  refine o.close (t:=(l₁++l₂)++t) ch.left ch.right an am
    (List.nodup_append.mpr ⟨nd,nt,?_⟩) (fun _ e => (List.mem_append.mp e).elim
      (sub _) (fun z => (tv _ z).1)) (by rw [List.length_append];exact room)
      ?_ (by rw [List.length_append];exact num) big
  · rintro x a y b rfl;exact (tv _ b).2 a
  intro h len ok
  have piece := (o.rail ch).stay ch.left ch.right P ch.start ch.ender len ok
  refine ⟨1+d₀,by omega,(lay.add piece).move ?_⟩
  apply List.perm_iff_count.mpr;intro z;simp only [List.count_append];omega

theorem Scene.change (o : Scene G A P V Q H p q k D N w M)
    (ch : ChoiceQ G A V Q N M a b x y l₁ l₂)
    (an : ([a,b]++s).Nodup) (am : ∀z∈s,A z) (nt : t.Nodup)
    (tv : ∀z∈t,LeftV V (l₁++l₂) z)
    (room : (l₁++l₂).length+t.length+1+(N-1)≤D)
    (short : (l₁++l₂).length<2) (hz : H z) (vz : LeftV V (l₁++l₂) z) (off : z∉t)
    (take : Receives G A P (s++(t++p)) d₀ z) (le : -2≤d₀)
    (num : L=k+2+s.length+((l₁++l₂).length+t.length+1)+(N-1)) (big : 3≤k) :
    Has n L G.red := by
  obtain ⟨nd,sub⟩ := ch.list
  have eq := ch.firstDirect short
  subst l₁
  refine o.close (t:=z::(([]++l₂)++t)) ch.left ch.right an am
    (List.nodup_cons.mpr ⟨fun h => (List.mem_append.mp h).elim vz.2 off,
       List.nodup_append.mpr ⟨nd,nt,?_⟩⟩) ?_
    (by rw [List.length_cons,List.length_append];exact room)
      ?_ (by rw [List.length_cons,List.length_append];exact num) big
  · rintro x a y b rfl;exact (tv _ b).2 a
  · intro v e
    rcases List.mem_cons.mp e with rfl|r
    · exact vz.1
    exact (List.mem_append.mp r).elim (sub _) (fun z => (tv _ z).1)
  intro h len ok
  obtain ⟨d,lo,g⟩ := (o.rail ch).replace ch.left ch.right ch.ender len ok take (o.red _ ch.first _ hz)
  refine ⟨d,by omega,g.move ?_⟩
  apply List.perm_iff_count.mpr;intro v;simp only [List.count_append,List.count_cons,List.count_nil];omega

#print axioms Finish.Scene.close
#print axioms Finish.Scene.fixed
#print axioms Finish.Scene.change
end WildCycles.Finish
