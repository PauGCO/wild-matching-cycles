import EqualityCountXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem quota_turn (C : Board G A P V F L p B h a b) (H : Frame G A P V F L j f e g)
    (ends : Ends f L a b) (ha : A a) (hb : A b) (bad : ¬Fit G A P V F L (j+1) a b)
    (un : Blocked G A P V F g L j a b r) (ht : h=j+v)
    (pj : j<p) (vv : v=2 ∨ v=3) (le : B≤(p-j)*v+j+r)
    (hy : P y) (extra : Picks (h+1) (fun z => V z ∧ G.red y z)) : False := by
  have sources := preimage H.S.row C.size C.stock (fun _ t => Or.inr t.1)
  obtain ⟨i,⟨hi,pi,stock⟩,off⟩ := has_extra sources (used_cov e j) pj
  have ni := fun z => C.apart _ z pi
  have rd : Ready A f e L j i := by
    refine ⟨?_,off,ni⟩
    have ne : i≠L-1 := by
      intro eq;apply ni;rw [eq];rcases ends with t|t
      · rwa [t.2]
      rwa [t.2]
    omega
  have flex : Flexible G A f e g L j := by
    refine ⟨i,rd,?_⟩
    intro l hl
    apply Classical.byContradiction;intro miss
    have cv := (used_cov g j).erase (x:=g l) ⟨_,hl,rfl⟩
    apply quota_limit C H ends ha hb bad un ht pj vv le rd
    apply picks_mono (drop_set (p:=v+1) stock cv (by omega)) (Nat.le_refl _)
    rintro z ⟨⟨hz,red⟩,free⟩
    exact ⟨hz,red,fun use => free ⟨use,by rintro rfl;exact miss red⟩⟩
  obtain ⟨f',e',i',H',ends',rd',eq⟩ := expose H ends flex C.size C.apart ha hb hy
  apply quota_limit C H' ends' ha hb bad un ht pj vv le rd'
  apply picks_mono (drop_set (p:=v+1) extra (used_cov g j) (by omega)) (Nat.le_refl _)
  exact fun _ t => ⟨t.1.1,by rw [eq];exact t.1.2,t.2⟩

theorem plain_quota (C : Board G A P V F L p B h a b) (H : Frame G A P V F L j f e g)
    (ends : Ends f L a b) (ha : A a) (hb : A b) (ht : h=j+3)
    (pj : j<p) (le : B≤(p-j)*3+j)
    (more : B=(p-j)*3+j → ∃y,P y ∧ Picks (h+1) (fun z => V z ∧ G.red y z)) :
    Fit G A P V F L (j+1) a b := by
  apply Classical.byContradiction;intro bad
  have ub := jam C H ends ha hb bad (by omega) (by omega)
  rw [show h-j=3 by omega] at ub
  obtain ⟨y,hy,extra⟩ := more (by omega)
  have un : Blocked G A P V F g L j a b 0 :=
    ⟨fun _ => False,⟨id,by intro i hi;omega,by intro i hi;omega⟩,fun _ e => e.elim,
      fun _ _ _ _ _ _ _ _ e => e.elim⟩
  exact quota_turn C H ends ha hb bad un ht pj (.inr rfl) (by omega) hy extra

theorem reserve_quota (C : Board (Paint G W) A P V F L p B h a b)
    (H : Frame (Paint G W) A P V F L j f e g) (ends : Ends f L a b)
    (mw : Mates W) (wp : ∀u,W u → P u) (vw : Sep V W) (ha : A a) (hb : A b)
    (act : Picks 3 (Active G V W g j)) (ht : h=j+2)
    (pj : j<p) (le : B≤(p-j)*2+j+3)
    (more : B=(p-j)*2+j+3 → ∃y,P y ∧ Picks (h+1) (fun z => V z ∧ (Paint G W).red y z)) :
    Supported G A P V W L (j+1) (j+1) a b := by
  by_cases ok : Fit (Paint G W) A P V F L (j+1) a b
  · obtain ⟨f,e,g,F,H,ends,save⟩ := unpaint ok mw vw
    exact ⟨f,e,g,F,H,ends,fun i h => ⟨.inl (save _ h).1,fun _ => save _ h⟩⟩
  by_cases loose : B<(p-j)*2+j+3
  · exact counted_three_both C H ends mw wp vw ha hb act (by omega) (by omega)
  apply Classical.byContradiction;intro bad
  obtain ⟨y,hy,extra⟩ := more (by omega)
  have un : Blocked (Paint G W) A P V F g L j a b 3 :=
    ⟨_,act,fun _ t => ⟨protected_hit C H ends mw wp vw ha hb bad t,t.2.1⟩,
      fun _ _ H' ends' _ hi _ t => distinct_hit C H' ends' mw wp vw ha hb bad hi t⟩
  exact quota_turn C H ends ha hb ok un ht pj (.inl rfl) le hy extra

#print axioms Track.quota_turn
#print axioms Track.plain_quota
#print axioms Track.reserve_quota
end WildCycles.Track
