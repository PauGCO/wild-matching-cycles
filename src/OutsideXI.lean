import AssistXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem open_mate (H : Frame (Paint G W) A P V F L j f e g) (ends : Ends f L a b)
    (flex : Flexible (Paint G W) A f e g L j)
    (size : Count L (fun v => A v ∨ P v)) (ap : Sep A P) (ha : A a) (hb : A b)
    (avail : ¬Used g j z) (place : A (mate z) ∨ P (mate z)) (last : mate z≠b) (first : mate z≠a) :
    ∃r s l,Frame (Paint G W) A P V F L j r s g ∧ Ends r L a b ∧
        l+1<L ∧ ¬Used s j l ∧ r l=mate z := by
  rcases place with t|t
  · have all := (Count.row f H.S.row).closed size (by rintro _ ⟨l,h,rfl⟩;exact H.S.row.mem _ h)
    obtain ⟨l,hl,eql⟩ := all (mate z) (.inl t)
    have room : l+1<L := by
      by_cases w : l=L-1
      · rw [w] at eql;rcases ends with w|w
        · exact False.elim (last (eql.symm.trans w.2))
        exact False.elim (first (eql.symm.trans w.2))
      omega
    refine ⟨_,_,_,H,ends,room,?_,eql⟩
    rintro ⟨i,hi,rfl⟩
    have al : A (f (e i)) := eql.symm ▸ t
    exact avail ⟨_,hi,mate_inj (((H.paid i hi).1 al).trans eql)⟩
  obtain ⟨r,s,l,T,u,h,v⟩ := expose H ends flex size ap ha hb t
  exact ⟨r,s,l,T,u,h.1,h.2.1,v⟩

theorem outside_touch (C : Board (Paint G W) A P V F L p B h a b)
    (H : Frame (Paint G W) A P V F L j f e g) (ends : Ends f L a b)
    (flex : Flexible (Paint G W) A f e g L j)
    (mw : Mates W) (wp : ∀u,W u → P u) (vw : Sep V W) (ha : A a) (hb : A b)
    (wx : W x) (hz : V z) (free : ¬Used g j z) (hit : G.red x z)
    (place : A (mate z) ∨ P (mate z)) (last : mate z≠b) (first : mate z≠a)
    (red : G.red (mate z) z) (loose : F z ↔ ¬A (mate z)) :
    Supported G A P V W L (j+1) (j+1) a b := by
  obtain ⟨r,s,l,T,fin,space,op,slot⟩ := open_mate H ends flex C.size C.apart ha hb free place last first
  have clear : ¬W (r l) := by
    rw [slot];intro h
    exact vw _ hz (by have := mw _ h;rwa [mate_back] at this)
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
  have ne : i≠l := by rintro rfl;exact clear (by rwa [eq])
  apply assist old fin save yes space op ne ⟨hz,by rwa [eq],free⟩ _ (by rwa [slot]) clear
  exact ⟨fun h => False.elim (nx h),fun _ => slot.symm,
     fun h => ⟨nx,by rw [slot];exact loose.mp h⟩,fun h => loose.mpr (by rw [←slot];exact h.2)⟩

#print axioms Track.outside_touch
end WildCycles.Track
