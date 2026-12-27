import Access
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace WildCycles.Split.Seven
variable {n k D m a b c d u v w x y z : Nat} {G : Game n} {P Q X A V : Nat → Prop}
def Can (G : Game n) (A V : Nat → Prop) (y a : Nat) :=
  A a ∧ (G.red y a ∨ (V (mate a) ∧ G.red y (mate a)))

variable (R : Regions G A V X D)
include R

/-- All eligible anchors except b have mates in V or at y. -/
theorem avoid (big : 3≤D) (hy : X y) (miss : Covered D (Missing G A V y))
    (pool : ∀a,A a → a≠b → V (mate a) ∨ mate a=y) : ∃a,Can G A V y a ∧ a≠b := by
  by_cases direct : ∃a,A a ∧ a≠b ∧ G.red y a
  · obtain ⟨a,ha,ne,h⟩ := direct;exact ⟨a,⟨ha,.inl h⟩,ne⟩
  have loss : Picks (D-1) (fun a => A a ∧ Missing G A V y a) := by
    apply picks_mono (drop_set (p:=D-1) R.size (one_cover b) (by omega)) (Nat.le_refl _)
    rintro a ⟨h,l⟩
    exact ⟨h,.inl h,fun e => direct ⟨a,h,l,e⟩⟩
  have cost := budget miss loss R.av
  obtain ⟨a,h,free⟩ := has_extra R.size ((one_cover b).add (cost.map mate)) (by omega)
  have ne : a≠b := fun e => free (.inl e)
  refine ⟨a,⟨h,?_⟩,ne⟩
  rcases pool _ h ne with v|v
  · refine .inr ⟨v,Classical.byContradiction ?_⟩
    intro no
    exact free (.inr ⟨mate a,⟨v,.inr v,no⟩,mate_back a⟩)
  · have e := has_mate a
    rw [v] at e
    exact .inl (G.rsymm _ _ (G.pair (R.ba _ h) (R.bx _ hy) e).1)

theorem to_arm (h : Can G A V y a) :
    ∃v i,Arm G A V y a v i ∧ (v=a ∨ v=mate a) := by
  obtain ⟨ha,e|⟨u,v⟩⟩ := h
  · exact ⟨a,1,⟨ha,e,.inl ⟨rfl,rfl⟩⟩,.inl rfl⟩
  · exact ⟨mate a,2,⟨ha,v,.inr ⟨rfl,u,(G.pair (R.ba _ ha) (R.bv _ u) (has_mate _)).1⟩⟩,.inr rfl⟩

theorem anchors_of (p : Can G A V y a) (q : Can G A V z b) (ab : a≠b) :
    Anchors G A V y z := by
  obtain ⟨u,i,t,e⟩ := to_arm R p
  obtain ⟨w,j,l,h⟩ := to_arm R q
  refine ⟨a,b,u,w,i,j,ab,?_,t,l⟩
  intro eq;subst w
  rcases t.2.2 with ⟨_,ea⟩|⟨_,v,_⟩ <;> rcases l.2.2 with ⟨_,eb⟩|⟨_,vv,_⟩
  · exact ab (ea.symm.trans eb)
  · exact R.av _ (ea.symm ▸ p.1) vv
  · exact R.av _ (eb.symm ▸ q.1) v
  · have s := e.resolve_left (fun f => R.av _ (f.symm ▸ p.1) v)
    have r := h.resolve_left (fun f => R.av _ (f.symm ▸ q.1) vv)
    exact ab (mate_inj (s.symm.trans r))

/-- The two requested endpoints may coincide. Give priority to a direct
wild edge whenever a mate lies outside the ring. -/
theorem three_access (big : 3≤D) (hy : X y) (hz : X z)
    (miss : ∀v,X v → Covered D (Missing G A V v))
    (pool : ∀a,A a → V (mate a) ∨ mate a=y ∨ mate a=z) : Anchors G A V y z := by
  have direct : ∀v a,X v → A a → mate a=v → Can G A V v a := by
    rintro v a h l rfl
    exact ⟨l,.inl (G.rsymm _ _ (G.pair (R.ba _ l) (R.bx _ h) (has_mate _)).1)⟩
  by_cases dy : ∃a,A a ∧ mate a=y
  · obtain ⟨a,h,e⟩ := dy
    obtain ⟨b,hb,ba⟩ := avoid R big hz (miss _ hz) (b:=a) (by
      intro b hb ne
      rcases pool _ hb with v|p|q
      · exact .inl v
      · exact False.elim (ne (mate_inj (p.trans e.symm)))
      · exact .inr q)
    exact anchors_of R (direct _ _ hy h e) hb ba.symm
  have pz : ∀a,A a → V (mate a) ∨ mate a=z := by
    intro a h;exact (pool a h).imp_right (fun g => g.resolve_left (fun e => dy ⟨a,h,e⟩))
  by_cases dz : ∃a,A a ∧ mate a=z
  · obtain ⟨a,h,e⟩ := dz
    obtain ⟨b,hb,ba⟩ := avoid R big hy (miss _ hy) (b:=a) (by
      intro b hb ne
      exact .inl ((pz _ hb).resolve_right (fun q => ne (mate_inj (q.trans e.symm)))))
    exact anchors_of R hb (direct _ _ hz h e) ba
  obtain ⟨a,h,_⟩ := avoid R big hy (miss _ hy) (b:=n) (fun a h _ =>
    .inl ((pz a h).resolve_right (fun e => dz ⟨a,h,e⟩)))
  obtain ⟨b,g,ne⟩ := avoid R big hz (miss _ hz) (b:=a) (fun a h _ => pz a h)
  exact anchors_of R h g ne.symm

end WildCycles.Split.Seven
