import OutsideXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem rescue {E : Nat}
    (no : ¬ Has n (m+1) G.blue) (ring : ∀v,V v → InTour c v)
    (R : Regions G A V c.Out D) (ac : Count D A) (vc : Count (D+w) V)
    (pc : Count p P) (px : ∀u,P u → c.Out u)
    (ha : A a) (hb : A b) (ne : a≠b) (sz : Count (2*B) W) (mw : Mates W) (wp : ∀v,W v → P v)
    (rich : ∀x,P x → ∀v,A v → G.red x v)
    (iso : ∀a,A a → ¬(A (mate a) ∨ P (mate a)))
    (order : D+p=(n+1)/2+B) (few : ¬Picks (B+1) (Later P))
    (ec : Covered E (Unclaimed A V)) (low : w≤E)
    (stock : Picks E (fun x => P x ∧ ¬W x ∧ Picks (w+1) (fun v => V v ∧ G.red x v)))
    (ww : 2≤w) (pos : 1≤B) (lim : p<D) (large : 2≤D)
    (len : j=w-2+B) (dense : m<3*(D+w-1-j)) :
    ∃g,Row (fun v => V v ∧ ¬(v=mate a ∨ v=mate b)) j g ∧
      Arc G (fun v => (A v ∨ P v) ∨ Used g j v) (D+p+j) b a := by
  let T := fun v => V v ∧ ¬(v=mate a ∨ v=mate b)
  let N := w-2
  have ap : Sep A P := fun _ h t => R.ax _ h (px _ t)
  have vw : Sep T W := fun _ h t => R.vx _ h.1 (px _ (wp _ t))
  have aw : Sep A W := fun _ h t => ap _ h (wp _ t)
  have wt : ∀v,W v → c.Out v := fun _ z => px _ (wp _ z)
  have pts : Picks (D+w-2) T :=
    drop_set vc.1 ((one_cover (mate a)).add (one_cover (mate b))) (by omega)
  have C := start_board R ac pc px ec a b wp stock
  have pre : Fit (Paint G W) A P T (Unclaimed A V) (D+p) N a b := by
    refine grow C ha hb (base_fit ac.1 pc.1 ap ha hb ne large lim) ?_
    intro i hi
    have le : 2≤w+1-2-i := by unfold N at hi;omega
    have big := Nat.mul_le_mul_left (E-i) le
    omega
  have gained : Supported G A P T W (D+p) (N+1) (N+1) a b := by
    by_cases ok : Fit (Paint G W) A P T (Unclaimed A V) (D+p) (N+1) a b
    · obtain ⟨f,e,g,F,H,ends,save⟩ := unpaint ok mw vw
      exact ⟨f,e,g,F,H,ends,fun i h => ⟨.inl (save _ h).1,fun _ => save _ h⟩⟩
    obtain ⟨f,e,g,H,ends⟩ := pre
    obtain ⟨r,s,old,fin,flex⟩ := can_turn C H ends ha hb ok (by unfold N;omega) rfl (by unfold N;omega)
    have fresh := drop_set (p:=D) pts (used_cov g N) (by unfold N;omega)
    obtain ⟨x,z,wx,hz,xz⟩ := touch no mw wt (first_at sz.1 (by omega))
      (fun _ z => ring _ z.1.1) fresh (by omega)
    have bd : ∀u,A u ∨ P u → u<2*((n+1)/2) := by
      intro v h
      have : v<n := h.elim (R.ba _) (fun t => (px _ t).1)
      omega
    have place : A (mate z) ∨ P (mate z) := by
      by_cases good : A (mate z)
      · exact .inl good
      have bound := R.bv _ hz.1.1
      exact .inr (occupied ac.1 pc.1 ap bd iso order few
        (by omega : z<2*((n+1)/2)) (fun h => R.av _ h hz.1.1)
        (fun h => R.vx _ hz.1.1 (px _ h)) good)
    have hit := G.rsymm _ _ (G.pair (R.bv _ hz.1.1)
      (place.elim (R.ba _) (fun t => (px _ t).1)) (has_mate _)).1
    exact outside_touch C old fin flex mw wp vw ha hb wx hz.1 hz.2 xz place
      (fun h => hz.1.2 (.inr (by rw [←h,mate_back])))
      (fun h => hz.1.2 (.inl (by rw [←h,mate_back]))) hit ⟨And.right,fun t => ⟨hz.1.1,t⟩⟩
  obtain ⟨F,fit⟩ := guarded_extra (j:=j) no sz mw wt (ac.sum pc ap) aw wp ha hb
    (fun _ h => ring _ h.1) pts (by omega) (by omega) (by unfold N;omega) (by unfold N;omega) gained
  exact frame_arc fit (by omega) R.ba (fun _ t => R.bv _ t.1)
    (fun _ h => R.bx _ (px _ h)) (fun _ h t => R.av _ h t.1)
    (fun _ h t => R.vx _ t.1 (px _ h)) R.red rich

#print axioms Track.rescue
end WildCycles.Track
