import Assembly
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace WildCycles.Split
variable {n m k p q x y a b r D : Nat} {G : Game n} {P Q W A V X : Nat → Prop}

theorem first_at (h : Picks k P) (hk : k > 0) : ∃ x, P x := by
  obtain ⟨f,h,_⟩ := h
  exact ⟨f 0,h 0 hk⟩

theorem upto (P : Nat → Prop) (b : Nat) :
    ∃ q, q ≤ b ∧ Picks q P ∧ (q=b ∨ Covered q P) := by
  induction b with
  | zero => exact ⟨0,by omega,⟨id,by intro j hj;omega,by intro i j hi;omega⟩,.inl rfl⟩
  | succ b ih =>
    rcases pick_or_cover b P with all|few
    · exact ⟨b+1,by omega,all,.inl rfl⟩
    obtain ⟨q,hq,p,eq|c⟩ := ih
    · subst q;exact ⟨b,by omega,p,.inr few⟩
    · exact ⟨q,by omega,p,.inr c⟩

theorem two_points (h : Picks k P) (hk : 2 ≤ k) :
    ∃ x y, P x ∧ P y ∧ x ≠ y := by
  obtain ⟨f,hf,inj⟩ := h
  exact ⟨f 0,f 1,hf 0 (by omega),hf 1 (by omega),fun e => by
    have := inj 0 1 (by omega) (by omega) e
    omega⟩

/-- Select the smaller of the available second class and the cap. A set of
eligible outsiders larger by one lets us require different endpoints. -/
theorem select (R : Regions G A V X D) (hr : 2 ≤ r) (large : 6 ≤ D)
    (big : r+2 ≤ D) (elig : ∀ u, W u → X u)
    (stock : Picks (r+k) W) (rich : ∀ x y, X x → X y → P x → P y → Common G A (r+2) x y)
    (poor : ∀ x y, X x → X y → ¬P x → ¬P y → x ≠ y → Common G V (r/2+2) x y)
    (access : ∀ x y, W x → W y → (k=0 ∨ x≠y) → Anchors G A V x y) :
    Has n (D+r) G.red := by
  let Good := fun x => W x ∧ P x
  let Bad := fun x => W x ∧ ¬ P x
  by_cases many : Picks r Good
  · obtain ⟨v,hv⟩ := first_at many (by omega)
    have cv := rich v v (elig _ hv.1) (elig _ hv.1) hv.2 hv.2
    obtain ⟨a,b,ha,hb,ab⟩ := two_points cv (by omega)
    have sides : Anchors G A V v v :=
      ⟨a,b,a,b,1,1,ab,ab,⟨ha.1,ha.2.1,.inl ⟨rfl,rfl⟩⟩,⟨hb.1,hb.2.1,.inl ⟨rfl,rfl⟩⟩⟩
    refine assemble (P:=fun u => Good u ∧ u≠v) (Q:=fun u => u=v)
      (q:=1) R hr large big (by decide) (by omega)
      (fun _ h => elig _ h.1.1) (by rintro _ rfl;exact elig _ hv.1)
      (fun _ h e => h.2 e) (drop_set many (one_cover v) (by omega))
      (fun _ => v) ⟨fun _ _ => rfl,by intro i j hi hj _;omega⟩ ?_ ?_ sides
    · intro a b ha hb
      exact rich a b (elig a ha.1.1) (elig b hb.1.1) ha.1.2 hb.1.2
    · intro a b ha hb ne
      exact False.elim (ne (ha.trans hb.symm))
  obtain ⟨q,lim,cnt,top⟩ := upto Bad (r/2+1)
  have size : 1 ≤ q ∧ (k=0 ∨ 2 ≤ q) ∧ Picks (r+1-2*q) Good := by
    rcases top with eq|low
    · refine ⟨by omega,.inr (by omega),?_⟩
      rw [show r+1-2*q=0 by omega]
      exact ⟨id,by intro i hi;omega,by intro i j hi;omega⟩
    · have good : Picks (r+k-q) Good := by
        apply picks_mono (drop_set (p:=r+k-q) stock low (by omega)) (Nat.le_refl _)
        rintro z ⟨u,h⟩
        exact ⟨u,Classical.byContradiction (fun e => h ⟨u,e⟩)⟩
      have small : r+k-q < r := by
        apply Nat.lt_of_not_ge
        intro ge
        exact many (picks_mono good ge (fun _ h => h))
      exact ⟨by omega,by omega,picks_mono good (by omega) (fun _ h => h)⟩
  obtain ⟨g,hg,inj⟩ := cnt
  have ends := access _ _ (hg 0 (by omega)).1 (hg (q-1) (by omega)).1 (by
    rcases size.2.1 with h|h
    · exact .inl h
    · exact .inr (fun e => by have := inj 0 (q-1) (by omega) (by omega) e;omega))
  exact assemble (P:=Good) (Q:=Bad) R hr large big size.1 lim
    (fun _ h => elig _ h.1) (fun _ h => elig _ h.1) (fun _ h b => b.2 h.2)
    size.2.2 g ⟨hg,inj⟩
    (fun a b ha hb => rich a b (elig _ ha.1) (elig _ hb.1) ha.2 hb.2)
    (fun a b ha hb ne => picks_mono (poor a b (elig _ ha.1) (elig _ hb.1) ha.2 hb.2 ne) (by omega) (fun _ h => h)) ends

end WildCycles.Split
