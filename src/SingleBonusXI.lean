import ExtraSpokeXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}


theorem single_bonus {E t : Nat}
    (no : ¬ Has n (m+1) G.blue) (ring : ∀v,V v → InTour c v)
    (R : Regions G A V c.Out D) (ac : Count D A) (vc : Count (D+w) V)
    (pc : Count p P) (px : ∀u,P u → c.Out u)
    (ha : A a) (hb : A b) (ne : a≠b) (sz : Count (2*B) W) (mw : Mates W) (wp : ∀v,W v → P v)
    (rich : ∀x,P x → ∀v,A v → G.red x v)
    (ec : Covered E (Unclaimed A V)) (hi : E≤w+1)
    (stock : Picks t (fun x => P x ∧ ¬W x ∧ Picks w (fun v => V v ∧ G.red x v)))
    (ww : 4≤w) (pos : 2≤B) (lim : p<D) (large : 2≤D)
    (order : t+4=w+1) (more : w<E → ∃y,P y ∧ ¬W y ∧ Picks (w+1) (fun z => V z ∧ G.red y z)) (len : j=w-4+B) (close : m<3*D) (dense : m<3*(D+w-1-j)) :
    ∃g,Row (fun v => V v ∧ ¬(v=mate a ∨ v=mate b)) j g ∧
      Arc G (fun v => (A v ∨ P v) ∨ Used g j v) (D+p+j) b a := by
  let T := fun v => V v ∧ ¬(v=mate a ∨ v=mate b)
  let N := w-4
  have ap : Sep A P := fun _ h t => R.ax _ h (px _ t)
  have vw : Sep T W := fun _ h t => R.vx _ h.1 (px _ (wp _ t))
  have aw : Sep A W := fun _ h t => ap _ h (wp _ t)
  have wt : ∀v,W v → c.Out v := fun _ z => px _ (wp _ z)
  have pts : Picks (D+w-2) T :=
    drop_set vc.1 ((one_cover (mate a)).add (one_cover (mate b))) (by omega)
  have C := start_board R ac pc px ec a b wp stock
  have extra : w<E → ∃y,P y ∧ Picks (w-2+1) (fun z => T z ∧ (Paint G W).red y z) := by
    intro low
    obtain ⟨y,hy,hyw,hyv⟩ := more low
    refine ⟨y,hy,?_⟩
    apply picks_mono (drop_set (p:=w-2+1) hyv ((one_cover (mate a)).add (one_cover (mate b)))
      (by omega)) (Nat.le_refl _)
    rintro z ⟨⟨hz,hit⟩,free⟩
    exact ⟨⟨hz,free⟩,hit,.inl ⟨hyw,vw z ⟨hz,free⟩⟩⟩
  have pre : Fit (Paint G W) A P T (Unclaimed A V) (D+p) N a b := by
    have old := grow (j:=N-1) C ha hb (base_fit ac.1 pc.1 ap ha hb ne large lim) (by
      intro i h
      have le : 3≤w-2-i := by unfold N at h;omega
      have big := Nat.mul_le_mul_left (t-i) le
      unfold N at h;omega)
    by_cases zero : N=0
    · simpa only [zero,Nat.zero_sub] using old
    obtain ⟨f,e,g,H,ends⟩ := old
    rw [show N=N-1+1 by omega]
    exact plain_quota C H ends ha hb (by unfold N;omega) (by unfold N;omega) (by unfold N;omega)
      (by intro h;apply extra;unfold N at h;omega)
  have gained : Supported G A P T W (D+p) (N+1) (N+1) a b := by
    obtain ⟨f,e,g,H,ends⟩ := pre
    have fresh := drop_set (p:=D+2) pts (used_cov g N) (by unfold N;omega)
    have triple : Picks 3 (Active G T W g N) := by
      apply (pick_or_cover 2 _).resolve_right
      intro two
      have more := drop_set (p:=D) fresh two (by omega)
      obtain ⟨o,h,wo,target,red⟩ := touch no mw wt (first_at sz.1 (by omega))
        (fun _ z => ring _ z.1.1.1) more close
      exact target.2 ⟨target.1.1,target.1.2,o,wo,red⟩
    exact reserve_quota C H ends mw wp vw ha hb triple (by unfold N;omega) (by unfold N;omega)
      (by unfold N;omega) (by intro h;apply extra;unfold N at h;omega)
  obtain ⟨F,fit⟩ := guarded_extra (j:=j) no sz mw wt (ac.sum pc ap) aw wp ha hb
    (fun _ h => ring _ h.1) pts (by omega) (by omega) (by unfold N;omega) (by unfold N;omega) gained
  exact frame_arc fit (by omega) R.ba (fun _ t => R.bv _ t.1)
    (fun _ h => R.bx _ (px _ h)) (fun _ h t => R.av _ h t.1)
    (fun _ h t => R.vx _ t.1 (px _ h)) R.red rich

#print axioms Track.single_bonus
end WildCycles.Track
