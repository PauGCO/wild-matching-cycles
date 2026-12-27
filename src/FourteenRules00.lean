import TagsTwelveXI
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Table.Fourteen
variable (P : Desk 18 13 14 5)
theorem deg13_0_1_2_4_6_10 (eban : P.b 0 13) (ebbn : P.b 1 13) (ebcn : P.b 2 13) (eben : P.b 4 13) (ebgn : P.b 6 13) (ebkn : P.b 10 13) : False :=
  forbid6 P 13 0 1 2 4 6 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs eban) (P.bs ebbn) (P.bs ebcn) (P.bs eben) (P.bs ebgn) (P.bs ebkn)
theorem deg13_0_2_3_4_6_10 (eban : P.b 0 13) (ebcn : P.b 2 13) (ebdn : P.b 3 13) (eben : P.b 4 13) (ebgn : P.b 6 13) (ebkn : P.b 10 13) : False :=
  forbid6 P 13 0 2 3 4 6 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs eban) (P.bs ebcn) (P.bs ebdn) (P.bs eben) (P.bs ebgn) (P.bs ebkn)
theorem deg13_0_2_4_5_6_10 (eban : P.b 0 13) (ebcn : P.b 2 13) (eben : P.b 4 13) (ebfn : P.b 5 13) (ebgn : P.b 6 13) (ebkn : P.b 10 13) : False :=
  forbid6 P 13 0 2 4 5 6 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs eban) (P.bs ebcn) (P.bs eben) (P.bs ebfn) (P.bs ebgn) (P.bs ebkn)
theorem deg13_0_2_4_6_7_10 (eban : P.b 0 13) (ebcn : P.b 2 13) (eben : P.b 4 13) (ebgn : P.b 6 13) (ebhn : P.b 7 13) (ebkn : P.b 10 13) : False :=
  forbid6 P 13 0 2 4 6 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs eban) (P.bs ebcn) (P.bs eben) (P.bs ebgn) (P.bs ebhn) (P.bs ebkn)
theorem deg13_0_2_4_6_8_10 (eban : P.b 0 13) (ebcn : P.b 2 13) (eben : P.b 4 13) (ebgn : P.b 6 13) (ebin : P.b 8 13) (ebkn : P.b 10 13) : False :=
  forbid6 P 13 0 2 4 6 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs eban) (P.bs ebcn) (P.bs eben) (P.bs ebgn) (P.bs ebin) (P.bs ebkn)
theorem deg13_0_2_4_6_9_10 (eban : P.b 0 13) (ebcn : P.b 2 13) (eben : P.b 4 13) (ebgn : P.b 6 13) (ebjn : P.b 9 13) (ebkn : P.b 10 13) : False :=
  forbid6 P 13 0 2 4 6 9 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs eban) (P.bs ebcn) (P.bs eben) (P.bs ebgn) (P.bs ebjn) (P.bs ebkn)
theorem deg13_0_2_4_6_10_11 (eban : P.b 0 13) (ebcn : P.b 2 13) (eben : P.b 4 13) (ebgn : P.b 6 13) (ebkn : P.b 10 13) (ebln : P.b 11 13) : False :=
  forbid6 P 13 0 2 4 6 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs eban) (P.bs ebcn) (P.bs eben) (P.bs ebgn) (P.bs ebkn) (P.bs ebln)
theorem deg13_0_2_4_6_10_12 (eban : P.b 0 13) (ebcn : P.b 2 13) (eben : P.b 4 13) (ebgn : P.b 6 13) (ebkn : P.b 10 13) (ebmn : P.b 12 13) : False :=
  forbid6 P 13 0 2 4 6 10 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs eban) (P.bs ebcn) (P.bs eben) (P.bs ebgn) (P.bs ebkn) (P.bs ebmn)
theorem bad13_0_14 (eban : P.b 0 13) (ebao : P.b 0 14) (eran : P.r 0 13) (erao : P.r 0 14) : False :=
  P.one 0 13 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) eran eban erao ebao
theorem bad13_0_15 (eban : P.b 0 13) (ebap : P.b 0 15) (eran : P.r 0 13) (erap : P.r 0 15) : False :=
  P.one 0 13 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) eran eban erap ebap
theorem bad14_1_15 (ebbo : P.b 1 14) (ebbp : P.b 1 15) (erbo : P.r 1 14) (erbp : P.r 1 15) : False :=
  P.one 1 14 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erbo ebbo erbp ebbp
theorem bad13_0_16 (eban : P.b 0 13) (ebaq : P.b 0 16) (eran : P.r 0 13) (eraq : P.r 0 16) : False :=
  P.one 0 13 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) eran eban eraq ebaq
theorem bad14_1_16 (ebbo : P.b 1 14) (ebbq : P.b 1 16) (erbo : P.r 1 14) (erbq : P.r 1 16) : False :=
  P.one 1 14 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erbo ebbo erbq ebbq
theorem bad15_2_16 (ebcp : P.b 2 15) (ebcq : P.b 2 16) (ercp : P.r 2 15) (ercq : P.r 2 16) : False :=
  P.one 2 15 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ercp ebcp ercq ebcq
theorem fork0_16 (l : P.r 0 16 → False) (r : P.b 0 16 → False) : False :=
  (P.casesAt 0 16 (by decide) (by decide) (by decide)).elim l r
theorem bad13_0_17 (eban : P.b 0 13) (ebar : P.b 0 17) (eran : P.r 0 13) (erar : P.r 0 17) : False :=
  P.one 0 13 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) eran eban erar ebar
theorem bad14_1_17 (ebbo : P.b 1 14) (ebbr : P.b 1 17) (erbo : P.r 1 14) (erbr : P.r 1 17) : False :=
  P.one 1 14 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erbo ebbo erbr ebbr
theorem bad15_2_17 (ebcp : P.b 2 15) (ebcr : P.b 2 17) (ercp : P.r 2 15) (ercr : P.r 2 17) : False :=
  P.one 2 15 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ercp ebcp ercr ebcr
theorem fork0_17 (l : P.r 0 17 → False) (r : P.b 0 17 → False) : False :=
  (P.casesAt 0 17 (by decide) (by decide) (by decide)).elim l r
theorem bad16_4_17 (ebeq : P.b 4 16) (eber : P.b 4 17) (ereq : P.r 4 16) (erer : P.r 4 17) : False :=
  P.one 4 16 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ereq ebeq erer eber
theorem fork1_17 (l : P.r 1 17 → False) (r : P.b 1 17 → False) : False :=
  (P.casesAt 1 17 (by decide) (by decide) (by decide)).elim l r
theorem bad0_13_17 (eban : P.b 0 13) (ebnr : P.b 13 17) (eran : P.r 0 13) (ernr : P.r 13 17) : False :=
  P.one 13 0 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs eran) (P.bs eban) ernr ebnr
theorem bad1_14_17 (ebbo : P.b 1 14) (ebor : P.b 14 17) (erbo : P.r 1 14) (eror : P.r 14 17) : False :=
  P.one 14 1 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbo) (P.bs ebbo) eror ebor
theorem bad2_15_17 (ebcp : P.b 2 15) (ebpr : P.b 15 17) (ercp : P.r 2 15) (erpr : P.r 15 17) : False :=
  P.one 15 2 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ercp) (P.bs ebcp) erpr ebpr
theorem bad4_16_17 (ebeq : P.b 4 16) (ebqr : P.b 16 17) (ereq : P.r 4 16) (erqr : P.r 16 17) : False :=
  P.one 16 4 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ereq) (P.bs ebeq) erqr ebqr
theorem star17
    (h0 : P.r 0 17 → P.b 0 17 → False)
    (h1 : P.r 1 17 → P.b 1 17 → False)
    (h2 : P.r 2 17 → P.b 2 17 → False)
    (h3 : P.r 3 17 → P.b 3 17 → False)
    (h4 : P.r 4 17 → P.b 4 17 → False)
    (h5 : P.r 5 17 → P.b 5 17 → False)
    (h6 : P.r 6 17 → P.b 6 17 → False)
    (h7 : P.r 7 17 → P.b 7 17 → False)
    (h8 : P.r 8 17 → P.b 8 17 → False)
    (h9 : P.r 9 17 → P.b 9 17 → False)
    (h10 : P.r 10 17 → P.b 10 17 → False)
    (h11 : P.r 11 17 → P.b 11 17 → False)
    (h12 : P.r 12 17 → P.b 12 17 → False)
    (h13 : P.r 13 17 → P.b 13 17 → False)
    (h14 : P.r 14 17 → P.b 14 17 → False)
    (h15 : P.r 15 17 → P.b 15 17 → False)
    (h16 : P.r 16 17 → P.b 16 17 → False) : False := by
  obtain ⟨j,hi,ne,r,b⟩ := P.matched 17 (by decide)
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h0 (P.rs r) (P.bs b)
  · exact h1 (P.rs r) (P.bs b)
  · exact h2 (P.rs r) (P.bs b)
  · exact h3 (P.rs r) (P.bs b)
  · exact h4 (P.rs r) (P.bs b)
  · exact h5 (P.rs r) (P.bs b)
  · exact h6 (P.rs r) (P.bs b)
  · exact h7 (P.rs r) (P.bs b)
  · exact h8 (P.rs r) (P.bs b)
  · exact h9 (P.rs r) (P.bs b)
  · exact h10 (P.rs r) (P.bs b)
  · exact h11 (P.rs r) (P.bs b)
  · exact h12 (P.rs r) (P.bs b)
  · exact h13 (P.rs r) (P.bs b)
  · exact h14 (P.rs r) (P.bs b)
  · exact h15 (P.rs r) (P.bs b)
  · exact h16 (P.rs r) (P.bs b)
theorem fork1_8 (l : P.r 1 8 → False) (r : P.b 1 8 → False) : False :=
  (P.casesAt 1 8 (by decide) (by decide) (by decide)).elim l r
theorem fork7_9 (l : P.r 7 9 → False) (r : P.b 7 9 → False) : False :=
  (P.casesAt 7 9 (by decide) (by decide) (by decide)).elim l r
theorem fork0_9 (l : P.r 0 9 → False) (r : P.b 0 9 → False) : False :=
  (P.casesAt 0 9 (by decide) (by decide) (by decide)).elim l r
theorem fork9_11 (l : P.r 9 11 → False) (r : P.b 9 11 → False) : False :=
  (P.casesAt 9 11 (by decide) (by decide) (by decide)).elim l r
theorem fork8_11 (l : P.r 8 11 → False) (r : P.b 8 11 → False) : False :=
  (P.casesAt 8 11 (by decide) (by decide) (by decide)).elim l r
theorem fork8_12 (l : P.r 8 12 → False) (r : P.b 8 12 → False) : False :=
  (P.casesAt 8 12 (by decide) (by decide) (by decide)).elim l r
theorem fork7_12 (l : P.r 7 12 → False) (r : P.b 7 12 → False) : False :=
  (P.casesAt 7 12 (by decide) (by decide) (by decide)).elim l r
theorem fork10_14 (l : P.r 10 14 → False) (r : P.b 10 14 → False) : False :=
  (P.casesAt 10 14 (by decide) (by decide) (by decide)).elim l r
theorem fork8_15 (l : P.r 8 15 → False) (r : P.b 8 15 → False) : False :=
  (P.casesAt 8 15 (by decide) (by decide) (by decide)).elim l r
theorem fork0_15 (l : P.r 0 15 → False) (r : P.b 0 15 → False) : False :=
  (P.casesAt 0 15 (by decide) (by decide) (by decide)).elim l r
theorem fork15_16 (l : P.r 15 16 → False) (r : P.b 15 16 → False) : False :=
  (P.casesAt 15 16 (by decide) (by decide) (by decide)).elim l r
theorem fork14_16 (l : P.r 14 16 → False) (r : P.b 14 16 → False) : False :=
  (P.casesAt 14 16 (by decide) (by decide) (by decide)).elim l r
theorem fork2_16 (l : P.r 2 16 → False) (r : P.b 2 16 → False) : False :=
  (P.casesAt 2 16 (by decide) (by decide) (by decide)).elim l r
theorem fork13_16 (l : P.r 13 16 → False) (r : P.b 13 16 → False) : False :=
  (P.casesAt 13 16 (by decide) (by decide) (by decide)).elim l r
theorem fork12_16 (l : P.r 12 16 → False) (r : P.b 12 16 → False) : False :=
  (P.casesAt 12 16 (by decide) (by decide) (by decide)).elim l r
theorem fork9_16 (l : P.r 9 16 → False) (r : P.b 9 16 → False) : False :=
  (P.casesAt 9 16 (by decide) (by decide) (by decide)).elim l r
theorem fork1_16 (l : P.r 1 16 → False) (r : P.b 1 16 → False) : False :=
  (P.casesAt 1 16 (by decide) (by decide) (by decide)).elim l r
theorem bad16_6_17 (ebgq : P.b 6 16) (ebgr : P.b 6 17) (ergq : P.r 6 16) (ergr : P.r 6 17) : False :=
  P.one 6 16 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ergq ebgq ergr ebgr
theorem bad6_16_17 (ebgq : P.b 6 16) (ebqr : P.b 16 17) (ergq : P.r 6 16) (erqr : P.r 16 17) : False :=
  P.one 16 6 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ergq) (P.bs ebgq) erqr ebqr
theorem fork8_16 (l : P.r 8 16 → False) (r : P.b 8 16 → False) : False :=
  (P.casesAt 8 16 (by decide) (by decide) (by decide)).elim l r
theorem fork4_16 (l : P.r 4 16 → False) (r : P.b 4 16 → False) : False :=
  (P.casesAt 4 16 (by decide) (by decide) (by decide)).elim l r
theorem bad16_10_17 (ebkq : P.b 10 16) (ebkr : P.b 10 17) (erkq : P.r 10 16) (erkr : P.r 10 17) : False :=
  P.one 10 16 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erkq ebkq erkr ebkr
theorem bad10_16_17 (ebkq : P.b 10 16) (ebqr : P.b 16 17) (erkq : P.r 10 16) (erqr : P.r 16 17) : False :=
  P.one 16 10 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erkq) (P.bs ebkq) erqr ebqr
theorem fork10_15 (l : P.r 10 15 → False) (r : P.b 10 15 → False) : False :=
  (P.casesAt 10 15 (by decide) (by decide) (by decide)).elim l r
theorem bad0_13_16 (eban : P.b 0 13) (ebnq : P.b 13 16) (eran : P.r 0 13) (ernq : P.r 13 16) : False :=
  P.one 13 0 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs eran) (P.bs eban) ernq ebnq
theorem bad1_14_16 (ebbo : P.b 1 14) (eboq : P.b 14 16) (erbo : P.r 1 14) (eroq : P.r 14 16) : False :=
  P.one 14 1 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbo) (P.bs ebbo) eroq eboq
theorem bad2_15_16 (ebcp : P.b 2 15) (ebpq : P.b 15 16) (ercp : P.r 2 15) (erpq : P.r 15 16) : False :=
  P.one 15 2 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ercp) (P.bs ebcp) erpq ebpq
theorem fork2_17 (l : P.r 2 17 → False) (r : P.b 2 17 → False) : False :=
  (P.casesAt 2 17 (by decide) (by decide) (by decide)).elim l r
theorem fork8_17 (l : P.r 8 17 → False) (r : P.b 8 17 → False) : False :=
  (P.casesAt 8 17 (by decide) (by decide) (by decide)).elim l r
theorem star16
    (h0 : P.r 0 16 → P.b 0 16 → False)
    (h1 : P.r 1 16 → P.b 1 16 → False)
    (h2 : P.r 2 16 → P.b 2 16 → False)
    (h3 : P.r 3 16 → P.b 3 16 → False)
    (h4 : P.r 4 16 → P.b 4 16 → False)
    (h5 : P.r 5 16 → P.b 5 16 → False)
    (h6 : P.r 6 16 → P.b 6 16 → False)
    (h7 : P.r 7 16 → P.b 7 16 → False)
    (h8 : P.r 8 16 → P.b 8 16 → False)
    (h9 : P.r 9 16 → P.b 9 16 → False)
    (h10 : P.r 10 16 → P.b 10 16 → False)
    (h11 : P.r 11 16 → P.b 11 16 → False)
    (h12 : P.r 12 16 → P.b 12 16 → False)
    (h13 : P.r 13 16 → P.b 13 16 → False)
    (h14 : P.r 14 16 → P.b 14 16 → False)
    (h15 : P.r 15 16 → P.b 15 16 → False)
    (h17 : P.r 16 17 → P.b 16 17 → False) : False := by
  obtain ⟨j,hi,ne,r,b⟩ := P.matched 16 (by decide)
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=17 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h0 (P.rs r) (P.bs b)
  · exact h1 (P.rs r) (P.bs b)
  · exact h2 (P.rs r) (P.bs b)
  · exact h3 (P.rs r) (P.bs b)
  · exact h4 (P.rs r) (P.bs b)
  · exact h5 (P.rs r) (P.bs b)
  · exact h6 (P.rs r) (P.bs b)
  · exact h7 (P.rs r) (P.bs b)
  · exact h8 (P.rs r) (P.bs b)
  · exact h9 (P.rs r) (P.bs b)
  · exact h10 (P.rs r) (P.bs b)
  · exact h11 (P.rs r) (P.bs b)
  · exact h12 (P.rs r) (P.bs b)
  · exact h13 (P.rs r) (P.bs b)
  · exact h14 (P.rs r) (P.bs b)
  · exact h15 (P.rs r) (P.bs b)
  · exact h17 r b
theorem fork13_15 (l : P.r 13 15 → False) (r : P.b 13 15 → False) : False :=
  (P.casesAt 13 15 (by decide) (by decide) (by decide)).elim l r
theorem fork12_15 (l : P.r 12 15 → False) (r : P.b 12 15 → False) : False :=
  (P.casesAt 12 15 (by decide) (by decide) (by decide)).elim l r
theorem fork11_15 (l : P.r 11 15 → False) (r : P.b 11 15 → False) : False :=
  (P.casesAt 11 15 (by decide) (by decide) (by decide)).elim l r
theorem fork9_15 (l : P.r 9 15 → False) (r : P.b 9 15 → False) : False :=
  (P.casesAt 9 15 (by decide) (by decide) (by decide)).elim l r
theorem fork7_15 (l : P.r 7 15 → False) (r : P.b 7 15 → False) : False :=
  (P.casesAt 7 15 (by decide) (by decide) (by decide)).elim l r
theorem fork3_15 (l : P.r 3 15 → False) (r : P.b 3 15 → False) : False :=
  (P.casesAt 3 15 (by decide) (by decide) (by decide)).elim l r
theorem fork1_15 (l : P.r 1 15 → False) (r : P.b 1 15 → False) : False :=
  (P.casesAt 1 15 (by decide) (by decide) (by decide)).elim l r
theorem bad15_3_16 (ebdp : P.b 3 15) (ebdq : P.b 3 16) (erdp : P.r 3 15) (erdq : P.r 3 16) : False :=
  P.one 3 15 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erdp ebdp erdq ebdq
theorem deg16_0_2_4_6_7_10 (ebaq : P.b 0 16) (ebcq : P.b 2 16) (ebeq : P.b 4 16) (ebgq : P.b 6 16) (ebhq : P.b 7 16) (ebkq : P.b 10 16) : False :=
  forbid6 P 16 0 2 4 6 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebcq) (P.bs ebeq) (P.bs ebgq) (P.bs ebhq) (P.bs ebkq)
theorem deg16_0_2_4_6_8_10 (ebaq : P.b 0 16) (ebcq : P.b 2 16) (ebeq : P.b 4 16) (ebgq : P.b 6 16) (ebiq : P.b 8 16) (ebkq : P.b 10 16) : False :=
  forbid6 P 16 0 2 4 6 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebcq) (P.bs ebeq) (P.bs ebgq) (P.bs ebiq) (P.bs ebkq)
theorem fork6_16 (l : P.r 6 16 → False) (r : P.b 6 16 → False) : False :=
  (P.casesAt 6 16 (by decide) (by decide) (by decide)).elim l r
theorem bad3_15_16 (ebdp : P.b 3 15) (ebpq : P.b 15 16) (erdp : P.r 3 15) (erpq : P.r 15 16) : False :=
  P.one 15 3 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdp) (P.bs ebdp) erpq ebpq
theorem fork4_15 (l : P.r 4 15 → False) (r : P.b 4 15 → False) : False :=
  (P.casesAt 4 15 (by decide) (by decide) (by decide)).elim l r
theorem fork2_15 (l : P.r 2 15 → False) (r : P.b 2 15 → False) : False :=
  (P.casesAt 2 15 (by decide) (by decide) (by decide)).elim l r
theorem bad16_2_17 (ebcq : P.b 2 16) (ebcr : P.b 2 17) (ercq : P.r 2 16) (ercr : P.r 2 17) : False :=
  P.one 2 16 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ercq ebcq ercr ebcr
theorem bad15_4_17 (ebep : P.b 4 15) (eber : P.b 4 17) (erep : P.r 4 15) (erer : P.r 4 17) : False :=
  P.one 4 15 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erep ebep erer eber
theorem bad4_15_17 (ebep : P.b 4 15) (ebpr : P.b 15 17) (erep : P.r 4 15) (erpr : P.r 15 17) : False :=
  P.one 15 4 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erep) (P.bs ebep) erpr ebpr
theorem bad2_16_17 (ebcq : P.b 2 16) (ebqr : P.b 16 17) (ercq : P.r 2 16) (erqr : P.r 16 17) : False :=
  P.one 16 2 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ercq) (P.bs ebcq) erqr ebqr
theorem bad15_4_16 (ebep : P.b 4 15) (ebeq : P.b 4 16) (erep : P.r 4 15) (ereq : P.r 4 16) : False :=
  P.one 4 15 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erep ebep ereq ebeq
theorem fork5_8 (l : P.r 5 8 → False) (r : P.b 5 8 → False) : False :=
  (P.casesAt 5 8 (by decide) (by decide) (by decide)).elim l r
theorem fork6_15 (l : P.r 6 15 → False) (r : P.b 6 15 → False) : False :=
  (P.casesAt 6 15 (by decide) (by decide) (by decide)).elim l r
theorem bad4_15_16 (ebep : P.b 4 15) (ebpq : P.b 15 16) (erep : P.r 4 15) (erpq : P.r 15 16) : False :=
  P.one 15 4 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erep) (P.bs ebep) erpq ebpq
theorem bad15_5_16 (ebfp : P.b 5 15) (ebfq : P.b 5 16) (erfp : P.r 5 15) (erfq : P.r 5 16) : False :=
  P.one 5 15 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erfp ebfp erfq ebfq
theorem bad5_15_16 (ebfp : P.b 5 15) (ebpq : P.b 15 16) (erfp : P.r 5 15) (erpq : P.r 15 16) : False :=
  P.one 15 5 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erfp) (P.bs ebfp) erpq ebpq
theorem bad15_6_17 (ebgp : P.b 6 15) (ebgr : P.b 6 17) (ergp : P.r 6 15) (ergr : P.r 6 17) : False :=
  P.one 6 15 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ergp ebgp ergr ebgr
theorem bad6_15_17 (ebgp : P.b 6 15) (ebpr : P.b 15 17) (ergp : P.r 6 15) (erpr : P.r 15 17) : False :=
  P.one 15 6 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ergp) (P.bs ebgp) erpr ebpr
theorem fork3_16 (l : P.r 3 16 → False) (r : P.b 3 16 → False) : False :=
  (P.casesAt 3 16 (by decide) (by decide) (by decide)).elim l r
theorem bad15_6_16 (ebgp : P.b 6 15) (ebgq : P.b 6 16) (ergp : P.r 6 15) (ergq : P.r 6 16) : False :=
  P.one 6 15 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ergp ebgp ergq ebgq
theorem bad6_15_16 (ebgp : P.b 6 15) (ebpq : P.b 15 16) (ergp : P.r 6 15) (erpq : P.r 15 16) : False :=
  P.one 15 6 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ergp) (P.bs ebgp) erpq ebpq
theorem bad15_7_16 (ebhp : P.b 7 15) (ebhq : P.b 7 16) (erhp : P.r 7 15) (erhq : P.r 7 16) : False :=
  P.one 7 15 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erhp ebhp erhq ebhq
theorem bad7_15_16 (ebhp : P.b 7 15) (ebpq : P.b 15 16) (erhp : P.r 7 15) (erpq : P.r 15 16) : False :=
  P.one 15 7 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erhp) (P.bs ebhp) erpq ebpq
theorem bad15_8_16 (ebip : P.b 8 15) (ebiq : P.b 8 16) (erip : P.r 8 15) (eriq : P.r 8 16) : False :=
  P.one 8 15 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erip ebip eriq ebiq
theorem bad8_15_16 (ebip : P.b 8 15) (ebpq : P.b 15 16) (erip : P.r 8 15) (erpq : P.r 15 16) : False :=
  P.one 15 8 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erip) (P.bs ebip) erpq ebpq
theorem bad15_9_16 (ebjp : P.b 9 15) (ebjq : P.b 9 16) (erjp : P.r 9 15) (erjq : P.r 9 16) : False :=
  P.one 9 15 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erjp ebjp erjq ebjq
theorem bad9_15_16 (ebjp : P.b 9 15) (ebpq : P.b 15 16) (erjp : P.r 9 15) (erpq : P.r 15 16) : False :=
  P.one 15 9 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erjp) (P.bs ebjp) erpq ebpq
theorem bad15_10_17 (ebkp : P.b 10 15) (ebkr : P.b 10 17) (erkp : P.r 10 15) (erkr : P.r 10 17) : False :=
  P.one 10 15 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erkp ebkp erkr ebkr
theorem bad10_15_17 (ebkp : P.b 10 15) (ebpr : P.b 15 17) (erkp : P.r 10 15) (erpr : P.r 15 17) : False :=
  P.one 15 10 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erkp) (P.bs ebkp) erpr ebpr
theorem deg15_0_2_4_6_7_10 (ebap : P.b 0 15) (ebcp : P.b 2 15) (ebep : P.b 4 15) (ebgp : P.b 6 15) (ebhp : P.b 7 15) (ebkp : P.b 10 15) : False :=
  forbid6 P 15 0 2 4 6 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebap) (P.bs ebcp) (P.bs ebep) (P.bs ebgp) (P.bs ebhp) (P.bs ebkp)
theorem deg15_0_2_4_6_8_10 (ebap : P.b 0 15) (ebcp : P.b 2 15) (ebep : P.b 4 15) (ebgp : P.b 6 15) (ebip : P.b 8 15) (ebkp : P.b 10 15) : False :=
  forbid6 P 15 0 2 4 6 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebap) (P.bs ebcp) (P.bs ebep) (P.bs ebgp) (P.bs ebip) (P.bs ebkp)
theorem fork10_16 (l : P.r 10 16 → False) (r : P.b 10 16 → False) : False :=
  (P.casesAt 10 16 (by decide) (by decide) (by decide)).elim l r
theorem bad15_10_16 (ebkp : P.b 10 15) (ebkq : P.b 10 16) (erkp : P.r 10 15) (erkq : P.r 10 16) : False :=
  P.one 10 15 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erkp ebkp erkq ebkq
theorem bad10_15_16 (ebkp : P.b 10 15) (ebpq : P.b 15 16) (erkp : P.r 10 15) (erpq : P.r 15 16) : False :=
  P.one 15 10 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erkp) (P.bs ebkp) erpq ebpq
theorem fork10_17 (l : P.r 10 17 → False) (r : P.b 10 17 → False) : False :=
  (P.casesAt 10 17 (by decide) (by decide) (by decide)).elim l r
theorem fork14_15 (l : P.r 14 15 → False) (r : P.b 14 15 → False) : False :=
  (P.casesAt 14 15 (by decide) (by decide) (by decide)).elim l r
theorem bad15_11_16 (eblp : P.b 11 15) (eblq : P.b 11 16) (erlp : P.r 11 15) (erlq : P.r 11 16) : False :=
  P.one 11 15 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erlp eblp erlq eblq
theorem bad11_15_16 (eblp : P.b 11 15) (ebpq : P.b 15 16) (erlp : P.r 11 15) (erpq : P.r 15 16) : False :=
  P.one 15 11 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erlp) (P.bs eblp) erpq ebpq
theorem bad15_12_16 (ebmp : P.b 12 15) (ebmq : P.b 12 16) (ermp : P.r 12 15) (ermq : P.r 12 16) : False :=
  P.one 12 15 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ermp ebmp ermq ebmq
theorem bad12_15_16 (ebmp : P.b 12 15) (ebpq : P.b 15 16) (ermp : P.r 12 15) (erpq : P.r 15 16) : False :=
  P.one 15 12 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ermp) (P.bs ebmp) erpq ebpq
theorem bad0_13_15 (eban : P.b 0 13) (ebnp : P.b 13 15) (eran : P.r 0 13) (ernp : P.r 13 15) : False :=
  P.one 13 0 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs eran) (P.bs eban) ernp ebnp
theorem bad1_14_15 (ebbo : P.b 1 14) (ebop : P.b 14 15) (erbo : P.r 1 14) (erop : P.r 14 15) : False :=
  P.one 14 1 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbo) (P.bs ebbo) erop ebop
theorem fork15_17 (l : P.r 15 17 → False) (r : P.b 15 17 → False) : False :=
  (P.casesAt 15 17 (by decide) (by decide) (by decide)).elim l r
theorem fork16_17 (l : P.r 16 17 → False) (r : P.b 16 17 → False) : False :=
  (P.casesAt 16 17 (by decide) (by decide) (by decide)).elim l r
theorem fork12_17 (l : P.r 12 17 → False) (r : P.b 12 17 → False) : False :=
  (P.casesAt 12 17 (by decide) (by decide) (by decide)).elim l r
theorem fork11_17 (l : P.r 11 17 → False) (r : P.b 11 17 → False) : False :=
  (P.casesAt 11 17 (by decide) (by decide) (by decide)).elim l r
theorem fork9_17 (l : P.r 9 17 → False) (r : P.b 9 17 → False) : False :=
  (P.casesAt 9 17 (by decide) (by decide) (by decide)).elim l r
theorem deg17_0_2_4_6_8_10 (ebar : P.b 0 17) (ebcr : P.b 2 17) (eber : P.b 4 17) (ebgr : P.b 6 17) (ebir : P.b 8 17) (ebkr : P.b 10 17) : False :=
  forbid6 P 17 0 2 4 6 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebcr) (P.bs eber) (P.bs ebgr) (P.bs ebir) (P.bs ebkr)
theorem fork6_17 (l : P.r 6 17 → False) (r : P.b 6 17 → False) : False :=
  (P.casesAt 6 17 (by decide) (by decide) (by decide)).elim l r
theorem fork4_17 (l : P.r 4 17 → False) (r : P.b 4 17 → False) : False :=
  (P.casesAt 4 17 (by decide) (by decide) (by decide)).elim l r
theorem fork3_17 (l : P.r 3 17 → False) (r : P.b 3 17 → False) : False :=
  (P.casesAt 3 17 (by decide) (by decide) (by decide)).elim l r
theorem bad16_15_17 (ebpq : P.b 15 16) (ebpr : P.b 15 17) (erpq : P.r 15 16) (erpr : P.r 15 17) : False :=
  P.one 15 16 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erpq ebpq erpr ebpr
theorem bad15_16_17 (ebpq : P.b 15 16) (ebqr : P.b 16 17) (erpq : P.r 15 16) (erqr : P.r 16 17) : False :=
  P.one 16 15 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erpq) (P.bs ebpq) erqr ebqr
theorem fork11_16 (l : P.r 11 16 → False) (r : P.b 11 16 → False) : False :=
  (P.casesAt 11 16 (by decide) (by decide) (by decide)).elim l r
theorem bad15_17_16 (ebpr : P.b 15 17) (ebqr : P.b 16 17) (erpr : P.r 15 17) (erqr : P.r 16 17) : False :=
  P.one 17 15 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erpr) (P.bs ebpr) (P.rs erqr) (P.bs ebqr)
theorem star15
    (h0 : P.r 0 15 → P.b 0 15 → False)
    (h1 : P.r 1 15 → P.b 1 15 → False)
    (h2 : P.r 2 15 → P.b 2 15 → False)
    (h3 : P.r 3 15 → P.b 3 15 → False)
    (h4 : P.r 4 15 → P.b 4 15 → False)
    (h5 : P.r 5 15 → P.b 5 15 → False)
    (h6 : P.r 6 15 → P.b 6 15 → False)
    (h7 : P.r 7 15 → P.b 7 15 → False)
    (h8 : P.r 8 15 → P.b 8 15 → False)
    (h9 : P.r 9 15 → P.b 9 15 → False)
    (h10 : P.r 10 15 → P.b 10 15 → False)
    (h11 : P.r 11 15 → P.b 11 15 → False)
    (h12 : P.r 12 15 → P.b 12 15 → False)
    (h13 : P.r 13 15 → P.b 13 15 → False)
    (h14 : P.r 14 15 → P.b 14 15 → False)
    (h16 : P.r 15 16 → P.b 15 16 → False)
    (h17 : P.r 15 17 → P.b 15 17 → False) : False := by
  obtain ⟨j,hi,ne,r,b⟩ := P.matched 15 (by decide)
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=16 ∨ j=17 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h0 (P.rs r) (P.bs b)
  · exact h1 (P.rs r) (P.bs b)
  · exact h2 (P.rs r) (P.bs b)
  · exact h3 (P.rs r) (P.bs b)
  · exact h4 (P.rs r) (P.bs b)
  · exact h5 (P.rs r) (P.bs b)
  · exact h6 (P.rs r) (P.bs b)
  · exact h7 (P.rs r) (P.bs b)
  · exact h8 (P.rs r) (P.bs b)
  · exact h9 (P.rs r) (P.bs b)
  · exact h10 (P.rs r) (P.bs b)
  · exact h11 (P.rs r) (P.bs b)
  · exact h12 (P.rs r) (P.bs b)
  · exact h13 (P.rs r) (P.bs b)
  · exact h14 (P.rs r) (P.bs b)
  · exact h16 r b
  · exact h17 r b
theorem fork12_14 (l : P.r 12 14 → False) (r : P.b 12 14 → False) : False :=
  (P.casesAt 12 14 (by decide) (by decide) (by decide)).elim l r
theorem fork11_14 (l : P.r 11 14 → False) (r : P.b 11 14 → False) : False :=
  (P.casesAt 11 14 (by decide) (by decide) (by decide)).elim l r
theorem fork8_14 (l : P.r 8 14 → False) (r : P.b 8 14 → False) : False :=
  (P.casesAt 8 14 (by decide) (by decide) (by decide)).elim l r
theorem fork6_14 (l : P.r 6 14 → False) (r : P.b 6 14 → False) : False :=
  (P.casesAt 6 14 (by decide) (by decide) (by decide)).elim l r
theorem fork4_14 (l : P.r 4 14 → False) (r : P.b 4 14 → False) : False :=
  (P.casesAt 4 14 (by decide) (by decide) (by decide)).elim l r
theorem fork2_14 (l : P.r 2 14 → False) (r : P.b 2 14 → False) : False :=
  (P.casesAt 2 14 (by decide) (by decide) (by decide)).elim l r
theorem fork0_14 (l : P.r 0 14 → False) (r : P.b 0 14 → False) : False :=
  (P.casesAt 0 14 (by decide) (by decide) (by decide)).elim l r
theorem bad15_1_16 (ebbp : P.b 1 15) (ebbq : P.b 1 16) (erbp : P.r 1 15) (erbq : P.r 1 16) : False :=
  P.one 1 15 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erbp ebbp erbq ebbq
theorem bad14_2_16 (ebco : P.b 2 14) (ebcq : P.b 2 16) (erco : P.r 2 14) (ercq : P.r 2 16) : False :=
  P.one 2 14 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erco ebco ercq ebcq
theorem bad15_1_17 (ebbp : P.b 1 15) (ebbr : P.b 1 17) (erbp : P.r 1 15) (erbr : P.r 1 17) : False :=
  P.one 1 15 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erbp ebbp erbr ebbr
theorem bad14_2_17 (ebco : P.b 2 14) (ebcr : P.b 2 17) (erco : P.r 2 14) (ercr : P.r 2 17) : False :=
  P.one 2 14 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erco ebco ercr ebcr
theorem bad2_14_17 (ebco : P.b 2 14) (ebor : P.b 14 17) (erco : P.r 2 14) (eror : P.r 14 17) : False :=
  P.one 14 2 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erco) (P.bs ebco) eror ebor
theorem bad1_15_17 (ebbp : P.b 1 15) (ebpr : P.b 15 17) (erbp : P.r 1 15) (erpr : P.r 15 17) : False :=
  P.one 15 1 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbp) (P.bs ebbp) erpr ebpr
theorem fork0_3 (l : P.r 0 3 → False) (r : P.b 0 3 → False) : False :=
  (P.casesAt 0 3 (by decide) (by decide) (by decide)).elim l r
theorem fork2_5 (l : P.r 2 5 → False) (r : P.b 2 5 → False) : False :=
  (P.casesAt 2 5 (by decide) (by decide) (by decide)).elim l r
theorem fork2_7 (l : P.r 2 7 → False) (r : P.b 2 7 → False) : False :=
  (P.casesAt 2 7 (by decide) (by decide) (by decide)).elim l r
theorem fork3_8 (l : P.r 3 8 → False) (r : P.b 3 8 → False) : False :=
  (P.casesAt 3 8 (by decide) (by decide) (by decide)).elim l r
theorem fork2_9 (l : P.r 2 9 → False) (r : P.b 2 9 → False) : False :=
  (P.casesAt 2 9 (by decide) (by decide) (by decide)).elim l r
theorem fork2_12 (l : P.r 2 12 → False) (r : P.b 2 12 → False) : False :=
  (P.casesAt 2 12 (by decide) (by decide) (by decide)).elim l r
theorem fork2_11 (l : P.r 2 11 → False) (r : P.b 2 11 → False) : False :=
  (P.casesAt 2 11 (by decide) (by decide) (by decide)).elim l r
theorem bad2_14_16 (ebco : P.b 2 14) (eboq : P.b 14 16) (erco : P.r 2 14) (eroq : P.r 14 16) : False :=
  P.one 14 2 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erco) (P.bs ebco) eroq eboq
theorem bad1_15_16 (ebbp : P.b 1 15) (ebpq : P.b 15 16) (erbp : P.r 1 15) (erpq : P.r 15 16) : False :=
  P.one 15 1 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbp) (P.bs ebbp) erpq ebpq
theorem bad14_2_15 (ebco : P.b 2 14) (ebcp : P.b 2 15) (erco : P.r 2 14) (ercp : P.r 2 15) : False :=
  P.one 2 14 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erco ebco ercp ebcp
theorem bad15_3_17 (ebdp : P.b 3 15) (ebdr : P.b 3 17) (erdp : P.r 3 15) (erdr : P.r 3 17) : False :=
  P.one 3 15 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erdp ebdp erdr ebdr
theorem bad3_15_17 (ebdp : P.b 3 15) (ebpr : P.b 15 17) (erdp : P.r 3 15) (erpr : P.r 15 17) : False :=
  P.one 15 3 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdp) (P.bs ebdp) erpr ebpr
theorem bad16_1_17 (ebbq : P.b 1 16) (ebbr : P.b 1 17) (erbq : P.r 1 16) (erbr : P.r 1 17) : False :=
  P.one 1 16 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erbq ebbq erbr ebbr
theorem bad1_16_17 (ebbq : P.b 1 16) (ebqr : P.b 16 17) (erbq : P.r 1 16) (erqr : P.r 16 17) : False :=
  P.one 16 1 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbq) (P.bs ebbq) erqr ebqr
theorem fork1_4 (l : P.r 1 4 → False) (r : P.b 1 4 → False) : False :=
  (P.casesAt 1 4 (by decide) (by decide) (by decide)).elim l r
theorem fork4_12 (l : P.r 4 12 → False) (r : P.b 4 12 → False) : False :=
  (P.casesAt 4 12 (by decide) (by decide) (by decide)).elim l r
theorem bad16_3_17 (ebdq : P.b 3 16) (ebdr : P.b 3 17) (erdq : P.r 3 16) (erdr : P.r 3 17) : False :=
  P.one 3 16 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erdq ebdq erdr ebdr
theorem bad3_16_17 (ebdq : P.b 3 16) (ebqr : P.b 16 17) (erdq : P.r 3 16) (erqr : P.r 16 17) : False :=
  P.one 16 3 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdq) (P.bs ebdq) erqr ebqr
theorem bad16_5_17 (ebfq : P.b 5 16) (ebfr : P.b 5 17) (erfq : P.r 5 16) (erfr : P.r 5 17) : False :=
  P.one 5 16 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erfq ebfq erfr ebfr
theorem bad5_16_17 (ebfq : P.b 5 16) (ebqr : P.b 16 17) (erfq : P.r 5 16) (erqr : P.r 16 17) : False :=
  P.one 16 5 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erfq) (P.bs ebfq) erqr ebqr
theorem deg14_0_2_4_6_8_10 (ebao : P.b 0 14) (ebco : P.b 2 14) (ebeo : P.b 4 14) (ebgo : P.b 6 14) (ebio : P.b 8 14) (ebko : P.b 10 14) : False :=
  forbid6 P 14 0 2 4 6 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebao) (P.bs ebco) (P.bs ebeo) (P.bs ebgo) (P.bs ebio) (P.bs ebko)
theorem star10
    (h0 : P.r 0 10 → P.b 0 10 → False)
    (h1 : P.r 1 10 → P.b 1 10 → False)
    (h2 : P.r 2 10 → P.b 2 10 → False)
    (h3 : P.r 3 10 → P.b 3 10 → False)
    (h4 : P.r 4 10 → P.b 4 10 → False)
    (h5 : P.r 5 10 → P.b 5 10 → False)
    (h6 : P.r 6 10 → P.b 6 10 → False)
    (h7 : P.r 7 10 → P.b 7 10 → False)
    (h8 : P.r 8 10 → P.b 8 10 → False)
    (h9 : P.r 9 10 → P.b 9 10 → False)
    (h11 : P.r 10 11 → P.b 10 11 → False)
    (h12 : P.r 10 12 → P.b 10 12 → False)
    (h13 : P.r 10 13 → P.b 10 13 → False)
    (h14 : P.r 10 14 → P.b 10 14 → False)
    (h15 : P.r 10 15 → P.b 10 15 → False)
    (h16 : P.r 10 16 → P.b 10 16 → False)
    (h17 : P.r 10 17 → P.b 10 17 → False) : False := by
  obtain ⟨j,hi,ne,r,b⟩ := P.matched 10 (by decide)
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h0 (P.rs r) (P.bs b)
  · exact h1 (P.rs r) (P.bs b)
  · exact h2 (P.rs r) (P.bs b)
  · exact h3 (P.rs r) (P.bs b)
  · exact h4 (P.rs r) (P.bs b)
  · exact h5 (P.rs r) (P.bs b)
  · exact h6 (P.rs r) (P.bs b)
  · exact h7 (P.rs r) (P.bs b)
  · exact h8 (P.rs r) (P.bs b)
  · exact h9 (P.rs r) (P.bs b)
  · exact h11 r b
  · exact h12 r b
  · exact h13 r b
  · exact h14 r b
  · exact h15 r b
  · exact h16 r b
  · exact h17 r b
theorem fork14_17 (l : P.r 14 17 → False) (r : P.b 14 17 → False) : False :=
  (P.casesAt 14 17 (by decide) (by decide) (by decide)).elim l r
theorem deg17_2_4_6_8_10_12 (ebcr : P.b 2 17) (eber : P.b 4 17) (ebgr : P.b 6 17) (ebir : P.b 8 17) (ebkr : P.b 10 17) (ebmr : P.b 12 17) : False :=
  forbid6 P 17 2 4 6 8 10 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebcr) (P.bs eber) (P.bs ebgr) (P.bs ebir) (P.bs ebkr) (P.bs ebmr)
theorem deg16_2_4_6_8_10_12 (ebcq : P.b 2 16) (ebeq : P.b 4 16) (ebgq : P.b 6 16) (ebiq : P.b 8 16) (ebkq : P.b 10 16) (ebmq : P.b 12 16) : False :=
  forbid6 P 16 2 4 6 8 10 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebcq) (P.bs ebeq) (P.bs ebgq) (P.bs ebiq) (P.bs ebkq) (P.bs ebmq)
theorem star8
    (h0 : P.r 0 8 → P.b 0 8 → False)
    (h1 : P.r 1 8 → P.b 1 8 → False)
    (h2 : P.r 2 8 → P.b 2 8 → False)
    (h3 : P.r 3 8 → P.b 3 8 → False)
    (h4 : P.r 4 8 → P.b 4 8 → False)
    (h5 : P.r 5 8 → P.b 5 8 → False)
    (h6 : P.r 6 8 → P.b 6 8 → False)
    (h7 : P.r 7 8 → P.b 7 8 → False)
    (h9 : P.r 8 9 → P.b 8 9 → False)
    (h10 : P.r 8 10 → P.b 8 10 → False)
    (h11 : P.r 8 11 → P.b 8 11 → False)
    (h12 : P.r 8 12 → P.b 8 12 → False)
    (h13 : P.r 8 13 → P.b 8 13 → False)
    (h14 : P.r 8 14 → P.b 8 14 → False)
    (h15 : P.r 8 15 → P.b 8 15 → False)
    (h16 : P.r 8 16 → P.b 8 16 → False)
    (h17 : P.r 8 17 → P.b 8 17 → False) : False := by
  obtain ⟨j,hi,ne,r,b⟩ := P.matched 8 (by decide)
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h0 (P.rs r) (P.bs b)
  · exact h1 (P.rs r) (P.bs b)
  · exact h2 (P.rs r) (P.bs b)
  · exact h3 (P.rs r) (P.bs b)
  · exact h4 (P.rs r) (P.bs b)
  · exact h5 (P.rs r) (P.bs b)
  · exact h6 (P.rs r) (P.bs b)
  · exact h7 (P.rs r) (P.bs b)
  · exact h9 r b
  · exact h10 r b
  · exact h11 r b
  · exact h12 r b
  · exact h13 r b
  · exact h14 r b
  · exact h15 r b
  · exact h16 r b
  · exact h17 r b
theorem fork13_17 (l : P.r 13 17 → False) (r : P.b 13 17 → False) : False :=
  (P.casesAt 13 17 (by decide) (by decide) (by decide)).elim l r
theorem deg17_0_2_6_8_10_12 (ebar : P.b 0 17) (ebcr : P.b 2 17) (ebgr : P.b 6 17) (ebir : P.b 8 17) (ebkr : P.b 10 17) (ebmr : P.b 12 17) : False :=
  forbid6 P 17 0 2 6 8 10 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebcr) (P.bs ebgr) (P.bs ebir) (P.bs ebkr) (P.bs ebmr)
theorem deg16_0_2_6_8_10_12 (ebaq : P.b 0 16) (ebcq : P.b 2 16) (ebgq : P.b 6 16) (ebiq : P.b 8 16) (ebkq : P.b 10 16) (ebmq : P.b 12 16) : False :=
  forbid6 P 16 0 2 6 8 10 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebcq) (P.bs ebgq) (P.bs ebiq) (P.bs ebkq) (P.bs ebmq)
theorem deg17_0_4_6_8_10_12 (ebar : P.b 0 17) (eber : P.b 4 17) (ebgr : P.b 6 17) (ebir : P.b 8 17) (ebkr : P.b 10 17) (ebmr : P.b 12 17) : False :=
  forbid6 P 17 0 4 6 8 10 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs eber) (P.bs ebgr) (P.bs ebir) (P.bs ebkr) (P.bs ebmr)
theorem deg16_0_4_6_8_10_12 (ebaq : P.b 0 16) (ebeq : P.b 4 16) (ebgq : P.b 6 16) (ebiq : P.b 8 16) (ebkq : P.b 10 16) (ebmq : P.b 12 16) : False :=
  forbid6 P 16 0 4 6 8 10 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebeq) (P.bs ebgq) (P.bs ebiq) (P.bs ebkq) (P.bs ebmq)
theorem deg17_0_2_4_8_10_12 (ebar : P.b 0 17) (ebcr : P.b 2 17) (eber : P.b 4 17) (ebir : P.b 8 17) (ebkr : P.b 10 17) (ebmr : P.b 12 17) : False :=
  forbid6 P 17 0 2 4 8 10 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebcr) (P.bs eber) (P.bs ebir) (P.bs ebkr) (P.bs ebmr)
theorem deg17_0_2_4_6_7_10 (ebar : P.b 0 17) (ebcr : P.b 2 17) (eber : P.b 4 17) (ebgr : P.b 6 17) (ebhr : P.b 7 17) (ebkr : P.b 10 17) : False :=
  forbid6 P 17 0 2 4 6 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebcr) (P.bs eber) (P.bs ebgr) (P.bs ebhr) (P.bs ebkr)
theorem bad1_7_5 (ebbh : P.b 1 7) (ebfh : P.b 5 7) (erbh : P.r 1 7) (erfh : P.r 5 7) : False :=
  P.one 7 1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbh) (P.bs ebbh) (P.rs erfh) (P.bs ebfh)
theorem bad3_7_5 (ebdh : P.b 3 7) (ebfh : P.b 5 7) (erdh : P.r 3 7) (erfh : P.r 5 7) : False :=
  P.one 7 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdh) (P.bs ebdh) (P.rs erfh) (P.bs ebfh)
theorem bad1_8_3 (ebbi : P.b 1 8) (ebdi : P.b 3 8) (erbi : P.r 1 8) (erdi : P.r 3 8) : False :=
  P.one 8 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbi) (P.bs ebbi) (P.rs erdi) (P.bs ebdi)
theorem deg14_0_2_3_4_6_10 (ebao : P.b 0 14) (ebco : P.b 2 14) (ebdo : P.b 3 14) (ebeo : P.b 4 14) (ebgo : P.b 6 14) (ebko : P.b 10 14) : False :=
  forbid6 P 14 0 2 3 4 6 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebao) (P.bs ebco) (P.bs ebdo) (P.bs ebeo) (P.bs ebgo) (P.bs ebko)
theorem deg15_0_2_3_4_6_10 (ebap : P.b 0 15) (ebcp : P.b 2 15) (ebdp : P.b 3 15) (ebep : P.b 4 15) (ebgp : P.b 6 15) (ebkp : P.b 10 15) : False :=
  forbid6 P 15 0 2 3 4 6 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebap) (P.bs ebcp) (P.bs ebdp) (P.bs ebep) (P.bs ebgp) (P.bs ebkp)
theorem deg16_0_2_3_4_6_10 (ebaq : P.b 0 16) (ebcq : P.b 2 16) (ebdq : P.b 3 16) (ebeq : P.b 4 16) (ebgq : P.b 6 16) (ebkq : P.b 10 16) : False :=
  forbid6 P 16 0 2 3 4 6 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebcq) (P.bs ebdq) (P.bs ebeq) (P.bs ebgq) (P.bs ebkq)
theorem deg17_0_2_3_4_6_10 (ebar : P.b 0 17) (ebcr : P.b 2 17) (ebdr : P.b 3 17) (eber : P.b 4 17) (ebgr : P.b 6 17) (ebkr : P.b 10 17) : False :=
  forbid6 P 17 0 2 3 4 6 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebcr) (P.bs ebdr) (P.bs eber) (P.bs ebgr) (P.bs ebkr)
theorem star3
    (h0 : P.r 0 3 → P.b 0 3 → False)
    (h1 : P.r 1 3 → P.b 1 3 → False)
    (h2 : P.r 2 3 → P.b 2 3 → False)
    (h4 : P.r 3 4 → P.b 3 4 → False)
    (h5 : P.r 3 5 → P.b 3 5 → False)
    (h6 : P.r 3 6 → P.b 3 6 → False)
    (h7 : P.r 3 7 → P.b 3 7 → False)
    (h8 : P.r 3 8 → P.b 3 8 → False)
    (h9 : P.r 3 9 → P.b 3 9 → False)
    (h10 : P.r 3 10 → P.b 3 10 → False)
    (h11 : P.r 3 11 → P.b 3 11 → False)
    (h12 : P.r 3 12 → P.b 3 12 → False)
    (h13 : P.r 3 13 → P.b 3 13 → False)
    (h14 : P.r 3 14 → P.b 3 14 → False)
    (h15 : P.r 3 15 → P.b 3 15 → False)
    (h16 : P.r 3 16 → P.b 3 16 → False)
    (h17 : P.r 3 17 → P.b 3 17 → False) : False := by
  obtain ⟨j,hi,ne,r,b⟩ := P.matched 3 (by decide)
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h0 (P.rs r) (P.bs b)
  · exact h1 (P.rs r) (P.bs b)
  · exact h2 (P.rs r) (P.bs b)
  · exact h4 r b
  · exact h5 r b
  · exact h6 r b
  · exact h7 r b
  · exact h8 r b
  · exact h9 r b
  · exact h10 r b
  · exact h11 r b
  · exact h12 r b
  · exact h13 r b
  · exact h14 r b
  · exact h15 r b
  · exact h16 r b
  · exact h17 r b
theorem deg14_0_1_2_4_6_10 (ebao : P.b 0 14) (ebbo : P.b 1 14) (ebco : P.b 2 14) (ebeo : P.b 4 14) (ebgo : P.b 6 14) (ebko : P.b 10 14) : False :=
  forbid6 P 14 0 1 2 4 6 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebao) (P.bs ebbo) (P.bs ebco) (P.bs ebeo) (P.bs ebgo) (P.bs ebko)
theorem deg15_0_1_2_4_6_10 (ebap : P.b 0 15) (ebbp : P.b 1 15) (ebcp : P.b 2 15) (ebep : P.b 4 15) (ebgp : P.b 6 15) (ebkp : P.b 10 15) : False :=
  forbid6 P 15 0 1 2 4 6 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebap) (P.bs ebbp) (P.bs ebcp) (P.bs ebep) (P.bs ebgp) (P.bs ebkp)
theorem deg16_0_1_2_4_6_10 (ebaq : P.b 0 16) (ebbq : P.b 1 16) (ebcq : P.b 2 16) (ebeq : P.b 4 16) (ebgq : P.b 6 16) (ebkq : P.b 10 16) : False :=
  forbid6 P 16 0 1 2 4 6 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebbq) (P.bs ebcq) (P.bs ebeq) (P.bs ebgq) (P.bs ebkq)
theorem deg17_0_1_2_4_6_10 (ebar : P.b 0 17) (ebbr : P.b 1 17) (ebcr : P.b 2 17) (eber : P.b 4 17) (ebgr : P.b 6 17) (ebkr : P.b 10 17) : False :=
  forbid6 P 17 0 1 2 4 6 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebbr) (P.bs ebcr) (P.bs eber) (P.bs ebgr) (P.bs ebkr)
theorem star1
    (h0 : P.r 0 1 → P.b 0 1 → False)
    (h2 : P.r 1 2 → P.b 1 2 → False)
    (h3 : P.r 1 3 → P.b 1 3 → False)
    (h4 : P.r 1 4 → P.b 1 4 → False)
    (h5 : P.r 1 5 → P.b 1 5 → False)
    (h6 : P.r 1 6 → P.b 1 6 → False)
    (h7 : P.r 1 7 → P.b 1 7 → False)
    (h8 : P.r 1 8 → P.b 1 8 → False)
    (h9 : P.r 1 9 → P.b 1 9 → False)
    (h10 : P.r 1 10 → P.b 1 10 → False)
    (h11 : P.r 1 11 → P.b 1 11 → False)
    (h12 : P.r 1 12 → P.b 1 12 → False)
    (h13 : P.r 1 13 → P.b 1 13 → False)
    (h14 : P.r 1 14 → P.b 1 14 → False)
    (h15 : P.r 1 15 → P.b 1 15 → False)
    (h16 : P.r 1 16 → P.b 1 16 → False)
    (h17 : P.r 1 17 → P.b 1 17 → False) : False := by
  obtain ⟨j,hi,ne,r,b⟩ := P.matched 1 (by decide)
  have cases : j=0 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h0 (P.rs r) (P.bs b)
  · exact h2 r b
  · exact h3 r b
  · exact h4 r b
  · exact h5 r b
  · exact h6 r b
  · exact h7 r b
  · exact h8 r b
  · exact h9 r b
  · exact h10 r b
  · exact h11 r b
  · exact h12 r b
  · exact h13 r b
  · exact h14 r b
  · exact h15 r b
  · exact h16 r b
  · exact h17 r b
theorem bad5_8_7 (ebfi : P.b 5 8) (ebhi : P.b 7 8) (erfi : P.r 5 8) (erhi : P.r 7 8) : False :=
  P.one 8 5 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erfi) (P.bs ebfi) (P.rs erhi) (P.bs ebhi)
theorem deg14_0_2_4_6_7_10 (ebao : P.b 0 14) (ebco : P.b 2 14) (ebeo : P.b 4 14) (ebgo : P.b 6 14) (ebho : P.b 7 14) (ebko : P.b 10 14) : False :=
  forbid6 P 14 0 2 4 6 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebao) (P.bs ebco) (P.bs ebeo) (P.bs ebgo) (P.bs ebho) (P.bs ebko)
theorem star7
    (h0 : P.r 0 7 → P.b 0 7 → False)
    (h1 : P.r 1 7 → P.b 1 7 → False)
    (h2 : P.r 2 7 → P.b 2 7 → False)
    (h3 : P.r 3 7 → P.b 3 7 → False)
    (h4 : P.r 4 7 → P.b 4 7 → False)
    (h5 : P.r 5 7 → P.b 5 7 → False)
    (h6 : P.r 6 7 → P.b 6 7 → False)
    (h8 : P.r 7 8 → P.b 7 8 → False)
    (h9 : P.r 7 9 → P.b 7 9 → False)
    (h10 : P.r 7 10 → P.b 7 10 → False)
    (h11 : P.r 7 11 → P.b 7 11 → False)
    (h12 : P.r 7 12 → P.b 7 12 → False)
    (h13 : P.r 7 13 → P.b 7 13 → False)
    (h14 : P.r 7 14 → P.b 7 14 → False)
    (h15 : P.r 7 15 → P.b 7 15 → False)
    (h16 : P.r 7 16 → P.b 7 16 → False)
    (h17 : P.r 7 17 → P.b 7 17 → False) : False := by
  obtain ⟨j,hi,ne,r,b⟩ := P.matched 7 (by decide)
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h0 (P.rs r) (P.bs b)
  · exact h1 (P.rs r) (P.bs b)
  · exact h2 (P.rs r) (P.bs b)
  · exact h3 (P.rs r) (P.bs b)
  · exact h4 (P.rs r) (P.bs b)
  · exact h5 (P.rs r) (P.bs b)
  · exact h6 (P.rs r) (P.bs b)
  · exact h8 r b
  · exact h9 r b
  · exact h10 r b
  · exact h11 r b
  · exact h12 r b
  · exact h13 r b
  · exact h14 r b
  · exact h15 r b
  · exact h16 r b
  · exact h17 r b
theorem bad1_8_5 (ebbi : P.b 1 8) (ebfi : P.b 5 8) (erbi : P.r 1 8) (erfi : P.r 5 8) : False :=
  P.one 8 1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbi) (P.bs ebbi) (P.rs erfi) (P.bs ebfi)
theorem bad3_1_11 (ebbd : P.b 1 3) (ebbl : P.b 1 11) (erbd : P.r 1 3) (erbl : P.r 1 11) : False :=
  P.one 1 3 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erbd ebbd erbl ebbl
theorem bad3_8_5 (ebdi : P.b 3 8) (ebfi : P.b 5 8) (erdi : P.r 3 8) (erfi : P.r 5 8) : False :=
  P.one 8 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdi) (P.bs ebdi) (P.rs erfi) (P.bs ebfi)
theorem bad1_11_3 (ebbl : P.b 1 11) (ebdl : P.b 3 11) (erbl : P.r 1 11) (erdl : P.r 3 11) : False :=
  P.one 11 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbl) (P.bs ebbl) (P.rs erdl) (P.bs ebdl)
theorem bad3_12_7 (ebdm : P.b 3 12) (ebhm : P.b 7 12) (erdm : P.r 3 12) (erhm : P.r 7 12) : False :=
  P.one 12 3 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdm) (P.bs ebdm) (P.rs erhm) (P.bs ebhm)
theorem bad3_1_12 (ebbd : P.b 1 3) (ebbm : P.b 1 12) (erbd : P.r 1 3) (erbm : P.r 1 12) : False :=
  P.one 1 3 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erbd ebbd erbm ebbm
theorem bad3_11_7 (ebdl : P.b 3 11) (ebhl : P.b 7 11) (erdl : P.r 3 11) (erhl : P.r 7 11) : False :=
  P.one 11 3 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdl) (P.bs ebdl) (P.rs erhl) (P.bs ebhl)
theorem bad1_12_3 (ebbm : P.b 1 12) (ebdm : P.b 3 12) (erbm : P.r 1 12) (erdm : P.r 3 12) : False :=
  P.one 12 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbm) (P.bs ebbm) (P.rs erdm) (P.bs ebdm)
theorem bad3_9_5 (ebdj : P.b 3 9) (ebfj : P.b 5 9) (erdj : P.r 3 9) (erfj : P.r 5 9) : False :=
  P.one 9 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdj) (P.bs ebdj) (P.rs erfj) (P.bs ebfj)
theorem bad1_9_5 (ebbj : P.b 1 9) (ebfj : P.b 5 9) (erbj : P.r 1 9) (erfj : P.r 5 9) : False :=
  P.one 9 1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbj) (P.bs ebbj) (P.rs erfj) (P.bs ebfj)
theorem bad3_11_5 (ebdl : P.b 3 11) (ebfl : P.b 5 11) (erdl : P.r 3 11) (erfl : P.r 5 11) : False :=
  P.one 11 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdl) (P.bs ebdl) (P.rs erfl) (P.bs ebfl)
theorem bad1_11_5 (ebbl : P.b 1 11) (ebfl : P.b 5 11) (erbl : P.r 1 11) (erfl : P.r 5 11) : False :=
  P.one 11 1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbl) (P.bs ebbl) (P.rs erfl) (P.bs ebfl)
theorem bad3_12_5 (ebdm : P.b 3 12) (ebfm : P.b 5 12) (erdm : P.r 3 12) (erfm : P.r 5 12) : False :=
  P.one 12 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdm) (P.bs ebdm) (P.rs erfm) (P.bs ebfm)
theorem bad1_12_5 (ebbm : P.b 1 12) (ebfm : P.b 5 12) (erbm : P.r 1 12) (erfm : P.r 5 12) : False :=
  P.one 12 1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbm) (P.bs ebbm) (P.rs erfm) (P.bs ebfm)
theorem deg14_0_2_4_5_6_10 (ebao : P.b 0 14) (ebco : P.b 2 14) (ebeo : P.b 4 14) (ebfo : P.b 5 14) (ebgo : P.b 6 14) (ebko : P.b 10 14) : False :=
  forbid6 P 14 0 2 4 5 6 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebao) (P.bs ebco) (P.bs ebeo) (P.bs ebfo) (P.bs ebgo) (P.bs ebko)
theorem deg15_0_2_4_5_6_10 (ebap : P.b 0 15) (ebcp : P.b 2 15) (ebep : P.b 4 15) (ebfp : P.b 5 15) (ebgp : P.b 6 15) (ebkp : P.b 10 15) : False :=
  forbid6 P 15 0 2 4 5 6 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebap) (P.bs ebcp) (P.bs ebep) (P.bs ebfp) (P.bs ebgp) (P.bs ebkp)
theorem deg16_0_2_4_5_6_10 (ebaq : P.b 0 16) (ebcq : P.b 2 16) (ebeq : P.b 4 16) (ebfq : P.b 5 16) (ebgq : P.b 6 16) (ebkq : P.b 10 16) : False :=
  forbid6 P 16 0 2 4 5 6 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebcq) (P.bs ebeq) (P.bs ebfq) (P.bs ebgq) (P.bs ebkq)
theorem deg17_0_2_4_5_6_10 (ebar : P.b 0 17) (ebcr : P.b 2 17) (eber : P.b 4 17) (ebfr : P.b 5 17) (ebgr : P.b 6 17) (ebkr : P.b 10 17) : False :=
  forbid6 P 17 0 2 4 5 6 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebcr) (P.bs eber) (P.bs ebfr) (P.bs ebgr) (P.bs ebkr)
theorem star5
    (h0 : P.r 0 5 → P.b 0 5 → False)
    (h1 : P.r 1 5 → P.b 1 5 → False)
    (h2 : P.r 2 5 → P.b 2 5 → False)
    (h3 : P.r 3 5 → P.b 3 5 → False)
    (h4 : P.r 4 5 → P.b 4 5 → False)
    (h6 : P.r 5 6 → P.b 5 6 → False)
    (h7 : P.r 5 7 → P.b 5 7 → False)
    (h8 : P.r 5 8 → P.b 5 8 → False)
    (h9 : P.r 5 9 → P.b 5 9 → False)
    (h10 : P.r 5 10 → P.b 5 10 → False)
    (h11 : P.r 5 11 → P.b 5 11 → False)
    (h12 : P.r 5 12 → P.b 5 12 → False)
    (h13 : P.r 5 13 → P.b 5 13 → False)
    (h14 : P.r 5 14 → P.b 5 14 → False)
    (h15 : P.r 5 15 → P.b 5 15 → False)
    (h16 : P.r 5 16 → P.b 5 16 → False)
    (h17 : P.r 5 17 → P.b 5 17 → False) : False := by
  obtain ⟨j,hi,ne,r,b⟩ := P.matched 5 (by decide)
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h0 (P.rs r) (P.bs b)
  · exact h1 (P.rs r) (P.bs b)
  · exact h2 (P.rs r) (P.bs b)
  · exact h3 (P.rs r) (P.bs b)
  · exact h4 (P.rs r) (P.bs b)
  · exact h6 r b
  · exact h7 r b
  · exact h8 r b
  · exact h9 r b
  · exact h10 r b
  · exact h11 r b
  · exact h12 r b
  · exact h13 r b
  · exact h14 r b
  · exact h15 r b
  · exact h16 r b
  · exact h17 r b
theorem bad1_11_7 (ebbl : P.b 1 11) (ebhl : P.b 7 11) (erbl : P.r 1 11) (erhl : P.r 7 11) : False :=
  P.one 11 1 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbl) (P.bs ebbl) (P.rs erhl) (P.bs ebhl)
theorem bad1_12_7 (ebbm : P.b 1 12) (ebhm : P.b 7 12) (erbm : P.r 1 12) (erhm : P.r 7 12) : False :=
  P.one 12 1 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbm) (P.bs ebbm) (P.rs erhm) (P.bs ebhm)
theorem fork0_5 (l : P.r 0 5 → False) (r : P.b 0 5 → False) : False :=
  (P.casesAt 0 5 (by decide) (by decide) (by decide)).elim l r
theorem fork3_6 (l : P.r 3 6 → False) (r : P.b 3 6 → False) : False :=
  (P.casesAt 3 6 (by decide) (by decide) (by decide)).elim l r
end WildCycles.Table.Fourteen
