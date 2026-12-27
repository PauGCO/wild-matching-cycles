import RescueXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem support_at (C : Board (Paint G W) A P V F L p B h a b)
    (H : Frame (Paint G W) A P V F L j f e g) (ends : Ends f L a b)
    (mw : Mates W) (wp : ∀u,W u → P u) (vw : Sep V W) (ha : A a) (hb : A b)
    (wx : W x) (hz : V z) (free : ¬Used g j z) (hit : G.red x z)
    (space : l+1<L) (op : ¬Used e j l) (clear : ¬W (f l))
    (red : G.red (f l) z) (ok : Allowed A F x z (f l)) :
    Supported G A P V W L (j+1) (j+1) a b := by
  let r := f
  let s := e
  have T := H
  have fin : Ends r L a b := ends
  have old : Frame G A P V F L j r s g :=
    ⟨⟨T.S.row,T.S.gaps,T.S.ways,fun i hi => ⟨(T.S.edge i hi).1.1,(T.S.edge i hi).2.1⟩⟩,T.bare,T.paid⟩
  have save : ∀i,i<j → ¬W (r (s i)) ∧ ¬W (r (s i+1)) := by
    intro i hi
    have good : ∀u,(Paint G W).red u (g i) → ¬W u := by
      rintro u ⟨_,t|t⟩ w
      · exact t.1 w
      have eq := mate_unique (has_mate u) t
      exact vw _ (T.S.ways.mem i hi) (eq ▸ mw _ w)
    exact ⟨good _ (T.S.edge i hi).1,good _ (T.S.edge i hi).2⟩
  have all := (Count.row r T.S.row).closed C.size (by rintro _ ⟨o,h,rfl⟩;exact T.S.row.mem _ h)
  obtain ⟨i,hi,eq⟩ := all x (.inr (wp _ wx))
  have nx : ¬A (r i) := by rw [eq];exact fun h => C.apart _ h (wp _ wx)
  have yes : Ready A r s L j i := by
    refine ⟨?_,?_,nx⟩
    · by_cases w : i=L-1
      · rw [w] at nx;rcases fin with t|t
        · exact False.elim (nx (t.2.symm ▸ hb))
        exact False.elim (nx (t.2.symm ▸ ha))
      omega
    rintro ⟨o,ho,rfl⟩
    exact (save _ ho).1 (by rwa [eq])
  have ne : i≠l := by rintro rfl;exact clear (by change W (r i);rwa [eq])
  exact assist old fin save yes space op ne ⟨hz,by rwa [eq],free⟩ (by change Allowed A F (r i) z (r l);rw [eq];exact ok) red clear

def Active (G : Game n) (V W : Nat → Prop) (g : Nat → Nat) (j v : Nat) :=
  V v ∧ ¬Used g j v ∧ ∃x,W x ∧ G.red x v

theorem protected_hit (C : Board (Paint G W) A P V F L p B h a b)
    (H : Frame (Paint G W) A P V F L j f e g) (ends : Ends f L a b)
    (mw : Mates W) (wp : ∀u,W u → P u) (vw : Sep V W) (ha : A a) (hb : A b)
    (bad : ¬Supported G A P V W L (j+1) (j+1) a b)
    (act : Active G V W g j z) : F z := by
  obtain ⟨hz,free,x,wx,hit⟩ := act
  apply Classical.byContradiction;intro no
  obtain ⟨u,va,vb,red⟩ := C.locked _ hz no
  have all := (Count.row f H.S.row).closed C.size (by rintro _ ⟨l,h,rfl⟩;exact H.S.row.mem _ h)
  obtain ⟨l,hl,eql⟩ := all (mate z) (.inl u)
  have last : l+1<L := by
    by_cases w : l=L-1
    · rw [w] at eql;rcases ends with w|w
      · exact False.elim (vb (eql.symm.trans w.2))
      exact False.elim (va (eql.symm.trans w.2))
    omega
  have al : A (f l) := eql.symm ▸ u
  have op : ¬Used e j l := by
    rintro ⟨i,hi,rfl⟩
    exact free ⟨_,hi,mate_inj (((H.paid i hi).1 al).trans eql)⟩
  apply bad;apply support_at C H ends mw wp vw ha hb wx hz free hit last op
  · exact fun t => C.apart _ al (wp _ t)
  · rw [eql];exact red.1
  exact ⟨fun h => False.elim (C.apart _ h (wp _ wx)),fun _ => eql.symm,
      ⟨fun t => False.elim (no t),fun t => False.elim (t.2 al)⟩⟩

theorem distinct_hit (C : Board (Paint G W) A P V F L p B h a b)
    (H : Frame (Paint G W) A P V F L j f e g) (ends : Ends f L a b)
    (mw : Mates W) (wp : ∀u,W u → P u) (vw : Sep V W) (ha : A a) (hb : A b)
    (bad : ¬Supported G A P V W L (j+1) (j+1) a b)
    (hl : Ready A f e L j l)
    (offer : Offer (Paint G W) V f g j l z) :
    ¬Active G V W g j z := by
  intro act
  have loose := protected_hit C H ends mw wp vw ha hb bad act
  obtain ⟨hz,free,x,wx,hit⟩ := act
  have clear : ¬W (f l) := by
    intro w
    rcases offer.2.1.2 with t|t
    · exact t.1 w
    have eq := mate_unique (has_mate (f l)) t
    exact vw _ hz (eq ▸ mw _ w)
  have nx := fun h => C.apart _ h (wp _ wx)
  apply bad;apply support_at C H ends mw wp vw ha hb wx hz free hit hl.1 hl.2.1 clear offer.2.1.1
  exact ⟨fun h => False.elim (nx h),fun h => False.elim (hl.2.2 h),
    fun _ => ⟨nx,hl.2.2⟩,fun _ => loose⟩

#print axioms Track.distinct_hit
end WildCycles.Track
