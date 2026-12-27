import VacantXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem start_board {E t : Nat}
    (R : Regions G A V c.Out D) (ac : Count D A) (pc : Count p P) (px : ∀u,P u → c.Out u)
    (ec : Covered E (Unclaimed A V)) (a b : Nat)
    (wp : ∀v,W v → P v)
    (stock : Picks t (fun x => P x ∧ ¬W x ∧ Picks h (fun v => V v ∧ G.red x v))) :
    Board (Paint G W) A P (fun v => V v ∧ ¬(v=mate a ∨ v=mate b)) (Unclaimed A V) (D+p) t E (h-2) a b := by
  let T := fun v => V v ∧ ¬(v=mate a ∨ v=mate b)
  have ap : Sep A P := fun _ h t => R.ax _ h (px _ t)
  have vw : Sep V W := fun _ h t => R.vx _ h (px _ (wp _ t))
  have C : Board (Paint G W) A P T (Unclaimed A V) (D+p) t E (h-2) a b := by
    refine ⟨ac.sum pc ap,?_,ap,ec,?_⟩
    · apply picks_mono stock (Nat.le_refl _)
      rintro x ⟨hx,hw,rich⟩
      refine ⟨hx,?_⟩
      by_cases small : h<2
      · exact ⟨id,by intro i hi;omega,by intro i l hi hl;omega⟩
      apply picks_mono (drop_set (p:=h-2) rich ((one_cover (mate a)).add
        (one_cover (mate b))) (by omega)) (Nat.le_refl _)
      exact fun _ t => ⟨⟨t.1.1,t.2⟩,t.1.2,.inl ⟨hw,vw _ t.1.1⟩⟩
    intro v h no
    have mv : A (mate v) := Classical.byContradiction (fun e => no ⟨h.1,e⟩)
    exact ⟨mv,fun e => h.2 (.inl (by rw [←e,mate_back])),fun e => h.2 (.inr (by rw [←e,mate_back])),
      (Paint G W).rsymm _ _ ((Paint G W).pair (R.bv _ h.1) (R.ba _ mv) (has_mate _)).1⟩
  exact C

theorem mixed_start {E t : Nat}
    (R : Regions G A V c.Out D) (ac : Count D A) (pc : Count p P) (px : ∀u,P u → c.Out u)
    (ec : Covered E (Unclaimed A V)) (ha : A a) (hb : A b) (ne : a≠b)
    (lim : p<D) (large : 2≤D)
    (mw : Mates W) (wp : ∀v,W v → P v)
    (stock : Picks t (fun x => P x ∧ ¬W x ∧ Picks w (fun v => V v ∧ G.red x v)))
    (more : Picks (E-2) (fun x => P x ∧ ¬W x ∧ Picks (w+1) (fun v => V v ∧ G.red x v)))
    (scale : t+1=w+q) (hi : E≤w+q) (lo : 1≤q) (need : N≤w-2) :
    Guard G A P (fun v => V v ∧ ¬(v=mate a ∨ v=mate b)) W (D+p) N N a b := by
  let T := fun v => V v ∧ ¬(v=mate a ∨ v=mate b)
  have ap : Sep A P := fun _ h t => R.ax _ h (px _ t)
  have C := start_board R ac pc px ec a b wp stock
  have fit : Fit (Paint G W) A P T (Unclaimed A V) (D+p) N a b := by
    have begin0 : Fit (Paint G W) A P T (Unclaimed A V) (D+p) 0 a b :=
      base_fit ac.1 pc.1 ap ha hb ne large lim
    have first : ∀i,i+2≤w-2 → i≤t ∧ i+2≤w-2 ∧ E<(t-i)*(w-2-i)+i := by
      intro i h
      have m := Nat.mul_le_mul_left (t-i) (show 2≤w-2-i by omega)
      omega
    by_cases sm : N≤w-3
    · exact grow C ha hb begin0 (fun i h => first i (by omega))
    have upper := start_board R ac pc px ec a b wp more
    rw [show w+1-2=w-2+1 by omega] at upper
    have prev := grow (j:=N-1) C ha hb begin0 (fun i h => first i (by omega))
    obtain ⟨f,e,g,H,ends⟩ := prev
    rw [show N=N-1+1 by omega]
    apply Classical.byContradiction;intro bad
    have := mixed_jam C H ends ha hb bad upper (by omega)
    omega
  exact unpaint fit mw (fun _ h t => R.vx _ h.1 (px _ (wp _ t)))

#print axioms Track.mixed_start
end WildCycles.Track
