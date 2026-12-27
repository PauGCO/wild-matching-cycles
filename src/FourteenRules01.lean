import TagsTwelveXI
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Table.Fourteen
variable (P : Desk 18 13 14 5)
theorem fork4_7 (l : P.r 4 7 → False) (r : P.b 4 7 → False) : False :=
  (P.casesAt 4 7 (by decide) (by decide) (by decide)).elim l r
theorem fork0_7 (l : P.r 0 7 → False) (r : P.b 0 7 → False) : False :=
  (P.casesAt 0 7 (by decide) (by decide) (by decide)).elim l r
theorem fork6_9 (l : P.r 6 9 → False) (r : P.b 6 9 → False) : False :=
  (P.casesAt 6 9 (by decide) (by decide) (by decide)).elim l r
theorem fork6_11 (l : P.r 6 11 → False) (r : P.b 6 11 → False) : False :=
  (P.casesAt 6 11 (by decide) (by decide) (by decide)).elim l r
theorem fork10_12 (l : P.r 10 12 → False) (r : P.b 10 12 → False) : False :=
  (P.casesAt 10 12 (by decide) (by decide) (by decide)).elim l r
theorem fork6_12 (l : P.r 6 12 → False) (r : P.b 6 12 → False) : False :=
  (P.casesAt 6 12 (by decide) (by decide) (by decide)).elim l r
theorem fork2_4 (l : P.r 2 4 → False) (r : P.b 2 4 → False) : False :=
  (P.casesAt 2 4 (by decide) (by decide) (by decide)).elim l r
theorem fork0_4 (l : P.r 0 4 → False) (r : P.b 0 4 → False) : False :=
  (P.casesAt 0 4 (by decide) (by decide) (by decide)).elim l r
theorem fork4_6 (l : P.r 4 6 → False) (r : P.b 4 6 → False) : False :=
  (P.casesAt 4 6 (by decide) (by decide) (by decide)).elim l r
theorem fork6_8 (l : P.r 6 8 → False) (r : P.b 6 8 → False) : False :=
  (P.casesAt 6 8 (by decide) (by decide) (by decide)).elim l r
theorem fork4_8 (l : P.r 4 8 → False) (r : P.b 4 8 → False) : False :=
  (P.casesAt 4 8 (by decide) (by decide) (by decide)).elim l r
theorem fork2_8 (l : P.r 2 8 → False) (r : P.b 2 8 → False) : False :=
  (P.casesAt 2 8 (by decide) (by decide) (by decide)).elim l r
theorem fork8_10 (l : P.r 8 10 → False) (r : P.b 8 10 → False) : False :=
  (P.casesAt 8 10 (by decide) (by decide) (by decide)).elim l r
theorem bad16_7_17 (ebhq : P.b 7 16) (ebhr : P.b 7 17) (erhq : P.r 7 16) (erhr : P.r 7 17) : False :=
  P.one 7 16 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erhq ebhq erhr ebhr
theorem bad7_16_17 (ebhq : P.b 7 16) (ebqr : P.b 16 17) (erhq : P.r 7 16) (erqr : P.r 16 17) : False :=
  P.one 16 7 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erhq) (P.bs ebhq) erqr ebqr
theorem bad16_8_17 (ebiq : P.b 8 16) (ebir : P.b 8 17) (eriq : P.r 8 16) (erir : P.r 8 17) : False :=
  P.one 8 16 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) eriq ebiq erir ebir
theorem star6
    (h0 : P.r 0 6 → P.b 0 6 → False)
    (h1 : P.r 1 6 → P.b 1 6 → False)
    (h2 : P.r 2 6 → P.b 2 6 → False)
    (h3 : P.r 3 6 → P.b 3 6 → False)
    (h4 : P.r 4 6 → P.b 4 6 → False)
    (h5 : P.r 5 6 → P.b 5 6 → False)
    (h7 : P.r 6 7 → P.b 6 7 → False)
    (h8 : P.r 6 8 → P.b 6 8 → False)
    (h9 : P.r 6 9 → P.b 6 9 → False)
    (h10 : P.r 6 10 → P.b 6 10 → False)
    (h11 : P.r 6 11 → P.b 6 11 → False)
    (h12 : P.r 6 12 → P.b 6 12 → False)
    (h13 : P.r 6 13 → P.b 6 13 → False)
    (h14 : P.r 6 14 → P.b 6 14 → False)
    (h15 : P.r 6 15 → P.b 6 15 → False)
    (h16 : P.r 6 16 → P.b 6 16 → False)
    (h17 : P.r 6 17 → P.b 6 17 → False) : False := by
  obtain ⟨j,hi,ne,r,b⟩ := P.matched 6 (by decide)
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h0 (P.rs r) (P.bs b)
  · exact h1 (P.rs r) (P.bs b)
  · exact h2 (P.rs r) (P.bs b)
  · exact h3 (P.rs r) (P.bs b)
  · exact h4 (P.rs r) (P.bs b)
  · exact h5 (P.rs r) (P.bs b)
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
theorem bad8_16_17 (ebiq : P.b 8 16) (ebqr : P.b 16 17) (eriq : P.r 8 16) (erqr : P.r 16 17) : False :=
  P.one 16 8 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs eriq) (P.bs ebiq) erqr ebqr
theorem bad16_9_17 (ebjq : P.b 9 16) (ebjr : P.b 9 17) (erjq : P.r 9 16) (erjr : P.r 9 17) : False :=
  P.one 9 16 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erjq ebjq erjr ebjr
theorem bad9_16_17 (ebjq : P.b 9 16) (ebqr : P.b 16 17) (erjq : P.r 9 16) (erqr : P.r 16 17) : False :=
  P.one 16 9 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erjq) (P.bs ebjq) erqr ebqr
theorem bad16_11_17 (eblq : P.b 11 16) (eblr : P.b 11 17) (erlq : P.r 11 16) (erlr : P.r 11 17) : False :=
  P.one 11 16 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erlq eblq erlr eblr
theorem bad11_16_17 (eblq : P.b 11 16) (ebqr : P.b 16 17) (erlq : P.r 11 16) (erqr : P.r 16 17) : False :=
  P.one 16 11 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erlq) (P.bs eblq) erqr ebqr
theorem bad16_12_17 (ebmq : P.b 12 16) (ebmr : P.b 12 17) (ermq : P.r 12 16) (ermr : P.r 12 17) : False :=
  P.one 12 16 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ermq ebmq ermr ebmr
theorem bad12_16_17 (ebmq : P.b 12 16) (ebqr : P.b 16 17) (ermq : P.r 12 16) (erqr : P.r 16 17) : False :=
  P.one 16 12 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ermq) (P.bs ebmq) erqr ebqr
theorem fork0_11 (l : P.r 0 11 → False) (r : P.b 0 11 → False) : False :=
  (P.casesAt 0 11 (by decide) (by decide) (by decide)).elim l r
theorem bad15_5_17 (ebfp : P.b 5 15) (ebfr : P.b 5 17) (erfp : P.r 5 15) (erfr : P.r 5 17) : False :=
  P.one 5 15 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erfp ebfp erfr ebfr
theorem bad5_15_17 (ebfp : P.b 5 15) (ebpr : P.b 15 17) (erfp : P.r 5 15) (erpr : P.r 15 17) : False :=
  P.one 15 5 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erfp) (P.bs ebfp) erpr ebpr
theorem fork1_6 (l : P.r 1 6 → False) (r : P.b 1 6 → False) : False :=
  (P.casesAt 1 6 (by decide) (by decide) (by decide)).elim l r
theorem deg15_2_4_6_8_10_12 (ebcp : P.b 2 15) (ebep : P.b 4 15) (ebgp : P.b 6 15) (ebip : P.b 8 15) (ebkp : P.b 10 15) (ebmp : P.b 12 15) : False :=
  forbid6 P 15 2 4 6 8 10 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebcp) (P.bs ebep) (P.bs ebgp) (P.bs ebip) (P.bs ebkp) (P.bs ebmp)
theorem deg17_0_2_4_6_10_12 (ebar : P.b 0 17) (ebcr : P.b 2 17) (eber : P.b 4 17) (ebgr : P.b 6 17) (ebkr : P.b 10 17) (ebmr : P.b 12 17) : False :=
  forbid6 P 17 0 2 4 6 10 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebcr) (P.bs eber) (P.bs ebgr) (P.bs ebkr) (P.bs ebmr)
theorem bad3_8_7 (ebdi : P.b 3 8) (ebhi : P.b 7 8) (erdi : P.r 3 8) (erhi : P.r 7 8) : False :=
  P.one 8 3 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdi) (P.bs ebdi) (P.rs erhi) (P.bs ebhi)
theorem bad5_11_7 (ebfl : P.b 5 11) (ebhl : P.b 7 11) (erfl : P.r 5 11) (erhl : P.r 7 11) : False :=
  P.one 11 5 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erfl) (P.bs ebfl) (P.rs erhl) (P.bs ebhl)
theorem bad1_9_3 (ebbj : P.b 1 9) (ebdj : P.b 3 9) (erbj : P.r 1 9) (erdj : P.r 3 9) : False :=
  P.one 9 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbj) (P.bs ebbj) (P.rs erdj) (P.bs ebdj)
theorem bad3_1_8 (ebbd : P.b 1 3) (ebbi : P.b 1 8) (erbd : P.r 1 3) (erbi : P.r 1 8) : False :=
  P.one 1 3 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erbd ebbd erbi ebbi
theorem bad5_12_7 (ebfm : P.b 5 12) (ebhm : P.b 7 12) (erfm : P.r 5 12) (erhm : P.r 7 12) : False :=
  P.one 12 5 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erfm) (P.bs ebfm) (P.rs erhm) (P.bs ebhm)
theorem bad7_8_9 (ebhi : P.b 7 8) (ebij : P.b 8 9) (erhi : P.r 7 8) (erij : P.r 8 9) : False :=
  P.one 8 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erhi) (P.bs ebhi) erij ebij
theorem bad5_11_9 (ebfl : P.b 5 11) (ebjl : P.b 9 11) (erfl : P.r 5 11) (erjl : P.r 9 11) : False :=
  P.one 11 5 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erfl) (P.bs ebfl) (P.rs erjl) (P.bs ebjl)
theorem deg14_0_2_4_6_9_10 (ebao : P.b 0 14) (ebco : P.b 2 14) (ebeo : P.b 4 14) (ebgo : P.b 6 14) (ebjo : P.b 9 14) (ebko : P.b 10 14) : False :=
  forbid6 P 14 0 2 4 6 9 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebao) (P.bs ebco) (P.bs ebeo) (P.bs ebgo) (P.bs ebjo) (P.bs ebko)
theorem deg15_0_2_4_6_9_10 (ebap : P.b 0 15) (ebcp : P.b 2 15) (ebep : P.b 4 15) (ebgp : P.b 6 15) (ebjp : P.b 9 15) (ebkp : P.b 10 15) : False :=
  forbid6 P 15 0 2 4 6 9 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebap) (P.bs ebcp) (P.bs ebep) (P.bs ebgp) (P.bs ebjp) (P.bs ebkp)
theorem deg16_0_2_4_6_9_10 (ebaq : P.b 0 16) (ebcq : P.b 2 16) (ebeq : P.b 4 16) (ebgq : P.b 6 16) (ebjq : P.b 9 16) (ebkq : P.b 10 16) : False :=
  forbid6 P 16 0 2 4 6 9 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebcq) (P.bs ebeq) (P.bs ebgq) (P.bs ebjq) (P.bs ebkq)
theorem deg17_0_2_4_6_9_10 (ebar : P.b 0 17) (ebcr : P.b 2 17) (eber : P.b 4 17) (ebgr : P.b 6 17) (ebjr : P.b 9 17) (ebkr : P.b 10 17) : False :=
  forbid6 P 17 0 2 4 6 9 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebcr) (P.bs eber) (P.bs ebgr) (P.bs ebjr) (P.bs ebkr)
theorem star9
    (h0 : P.r 0 9 → P.b 0 9 → False)
    (h1 : P.r 1 9 → P.b 1 9 → False)
    (h2 : P.r 2 9 → P.b 2 9 → False)
    (h3 : P.r 3 9 → P.b 3 9 → False)
    (h4 : P.r 4 9 → P.b 4 9 → False)
    (h5 : P.r 5 9 → P.b 5 9 → False)
    (h6 : P.r 6 9 → P.b 6 9 → False)
    (h7 : P.r 7 9 → P.b 7 9 → False)
    (h8 : P.r 8 9 → P.b 8 9 → False)
    (h10 : P.r 9 10 → P.b 9 10 → False)
    (h11 : P.r 9 11 → P.b 9 11 → False)
    (h12 : P.r 9 12 → P.b 9 12 → False)
    (h13 : P.r 9 13 → P.b 9 13 → False)
    (h14 : P.r 9 14 → P.b 9 14 → False)
    (h15 : P.r 9 15 → P.b 9 15 → False)
    (h16 : P.r 9 16 → P.b 9 16 → False)
    (h17 : P.r 9 17 → P.b 9 17 → False) : False := by
  obtain ⟨j,hi,ne,r,b⟩ := P.matched 9 (by decide)
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 := by omega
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
  · exact h10 r b
  · exact h11 r b
  · exact h12 r b
  · exact h13 r b
  · exact h14 r b
  · exact h15 r b
  · exact h16 r b
  · exact h17 r b
theorem bad5_12_9 (ebfm : P.b 5 12) (ebjm : P.b 9 12) (erfm : P.r 5 12) (erjm : P.r 9 12) : False :=
  P.one 12 5 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erfm) (P.bs ebfm) (P.rs erjm) (P.bs ebjm)
theorem fork7_10 (l : P.r 7 10 → False) (r : P.b 7 10 → False) : False :=
  (P.casesAt 7 10 (by decide) (by decide) (by decide)).elim l r
theorem star4
    (h0 : P.r 0 4 → P.b 0 4 → False)
    (h1 : P.r 1 4 → P.b 1 4 → False)
    (h2 : P.r 2 4 → P.b 2 4 → False)
    (h3 : P.r 3 4 → P.b 3 4 → False)
    (h5 : P.r 4 5 → P.b 4 5 → False)
    (h6 : P.r 4 6 → P.b 4 6 → False)
    (h7 : P.r 4 7 → P.b 4 7 → False)
    (h8 : P.r 4 8 → P.b 4 8 → False)
    (h9 : P.r 4 9 → P.b 4 9 → False)
    (h10 : P.r 4 10 → P.b 4 10 → False)
    (h11 : P.r 4 11 → P.b 4 11 → False)
    (h12 : P.r 4 12 → P.b 4 12 → False)
    (h13 : P.r 4 13 → P.b 4 13 → False)
    (h14 : P.r 4 14 → P.b 4 14 → False)
    (h15 : P.r 4 15 → P.b 4 15 → False)
    (h16 : P.r 4 16 → P.b 4 16 → False)
    (h17 : P.r 4 17 → P.b 4 17 → False) : False := by
  obtain ⟨j,hi,ne,r,b⟩ := P.matched 4 (by decide)
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h0 (P.rs r) (P.bs b)
  · exact h1 (P.rs r) (P.bs b)
  · exact h2 (P.rs r) (P.bs b)
  · exact h3 (P.rs r) (P.bs b)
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
theorem fork5_15 (l : P.r 5 15 → False) (r : P.b 5 15 → False) : False :=
  (P.casesAt 5 15 (by decide) (by decide) (by decide)).elim l r
theorem bad15_7_17 (ebhp : P.b 7 15) (ebhr : P.b 7 17) (erhp : P.r 7 15) (erhr : P.r 7 17) : False :=
  P.one 7 15 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erhp ebhp erhr ebhr
theorem bad7_15_17 (ebhp : P.b 7 15) (ebpr : P.b 15 17) (erhp : P.r 7 15) (erpr : P.r 15 17) : False :=
  P.one 15 7 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erhp) (P.bs ebhp) erpr ebpr
theorem fork1_10 (l : P.r 1 10 → False) (r : P.b 1 10 → False) : False :=
  (P.casesAt 1 10 (by decide) (by decide) (by decide)).elim l r
theorem fork4_11 (l : P.r 4 11 → False) (r : P.b 4 11 → False) : False :=
  (P.casesAt 4 11 (by decide) (by decide) (by decide)).elim l r
theorem bad15_8_17 (ebip : P.b 8 15) (ebir : P.b 8 17) (erip : P.r 8 15) (erir : P.r 8 17) : False :=
  P.one 8 15 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erip ebip erir ebir
theorem bad8_15_17 (ebip : P.b 8 15) (ebpr : P.b 15 17) (erip : P.r 8 15) (erpr : P.r 15 17) : False :=
  P.one 15 8 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erip) (P.bs ebip) erpr ebpr
theorem bad15_9_17 (ebjp : P.b 9 15) (ebjr : P.b 9 17) (erjp : P.r 9 15) (erjr : P.r 9 17) : False :=
  P.one 9 15 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erjp ebjp erjr ebjr
theorem bad9_15_17 (ebjp : P.b 9 15) (ebpr : P.b 15 17) (erjp : P.r 9 15) (erpr : P.r 15 17) : False :=
  P.one 15 9 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erjp) (P.bs ebjp) erpr ebpr
theorem fork7_16 (l : P.r 7 16 → False) (r : P.b 7 16 → False) : False :=
  (P.casesAt 7 16 (by decide) (by decide) (by decide)).elim l r
theorem bad15_11_17 (eblp : P.b 11 15) (eblr : P.b 11 17) (erlp : P.r 11 15) (erlr : P.r 11 17) : False :=
  P.one 11 15 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erlp eblp erlr eblr
theorem bad11_15_17 (eblp : P.b 11 15) (ebpr : P.b 15 17) (erlp : P.r 11 15) (erpr : P.r 15 17) : False :=
  P.one 15 11 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erlp) (P.bs eblp) erpr ebpr
theorem bad1_17_16 (ebbr : P.b 1 17) (ebqr : P.b 16 17) (erbr : P.r 1 17) (erqr : P.r 16 17) : False :=
  P.one 17 1 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbr) (P.bs ebbr) (P.rs erqr) (P.bs ebqr)
theorem bad12_0_13 (ebam : P.b 0 12) (eban : P.b 0 13) (eram : P.r 0 12) (eran : P.r 0 13) : False :=
  P.one 0 12 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) eram ebam eran eban
theorem bad12_11_15 (eblm : P.b 11 12) (eblp : P.b 11 15) (erlm : P.r 11 12) (erlp : P.r 11 15) : False :=
  P.one 11 12 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erlm eblm erlp eblp
theorem bad12_17_16 (ebmr : P.b 12 17) (ebqr : P.b 16 17) (ermr : P.r 12 17) (erqr : P.r 16 17) : False :=
  P.one 17 12 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ermr) (P.bs ebmr) (P.rs erqr) (P.bs ebqr)
theorem star12
    (h0 : P.r 0 12 → P.b 0 12 → False)
    (h1 : P.r 1 12 → P.b 1 12 → False)
    (h2 : P.r 2 12 → P.b 2 12 → False)
    (h3 : P.r 3 12 → P.b 3 12 → False)
    (h4 : P.r 4 12 → P.b 4 12 → False)
    (h5 : P.r 5 12 → P.b 5 12 → False)
    (h6 : P.r 6 12 → P.b 6 12 → False)
    (h7 : P.r 7 12 → P.b 7 12 → False)
    (h8 : P.r 8 12 → P.b 8 12 → False)
    (h9 : P.r 9 12 → P.b 9 12 → False)
    (h10 : P.r 10 12 → P.b 10 12 → False)
    (h11 : P.r 11 12 → P.b 11 12 → False)
    (h13 : P.r 12 13 → P.b 12 13 → False)
    (h14 : P.r 12 14 → P.b 12 14 → False)
    (h15 : P.r 12 15 → P.b 12 15 → False)
    (h16 : P.r 12 16 → P.b 12 16 → False)
    (h17 : P.r 12 17 → P.b 12 17 → False) : False := by
  obtain ⟨j,hi,ne,r,b⟩ := P.matched 12 (by decide)
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 := by omega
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
  · exact h13 r b
  · exact h14 r b
  · exact h15 r b
  · exact h16 r b
  · exact h17 r b
theorem bad15_12_17 (ebmp : P.b 12 15) (ebmr : P.b 12 17) (ermp : P.r 12 15) (ermr : P.r 12 17) : False :=
  P.one 12 15 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ermp ebmp ermr ebmr
theorem bad12_15_17 (ebmp : P.b 12 15) (ebpr : P.b 15 17) (ermp : P.r 12 15) (erpr : P.r 15 17) : False :=
  P.one 15 12 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ermp) (P.bs ebmp) erpr ebpr
theorem bad2_14_15 (ebco : P.b 2 14) (ebop : P.b 14 15) (erco : P.r 2 14) (erop : P.r 14 15) : False :=
  P.one 14 2 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erco) (P.bs ebco) erop ebop
theorem fork5_17 (l : P.r 5 17 → False) (r : P.b 5 17 → False) : False :=
  (P.casesAt 5 17 (by decide) (by decide) (by decide)).elim l r
theorem fork5_16 (l : P.r 5 16 → False) (r : P.b 5 16 → False) : False :=
  (P.casesAt 5 16 (by decide) (by decide) (by decide)).elim l r
theorem fork13_14 (l : P.r 13 14 → False) (r : P.b 13 14 → False) : False :=
  (P.casesAt 13 14 (by decide) (by decide) (by decide)).elim l r
theorem fork9_14 (l : P.r 9 14 → False) (r : P.b 9 14 → False) : False :=
  (P.casesAt 9 14 (by decide) (by decide) (by decide)).elim l r
theorem fork7_14 (l : P.r 7 14 → False) (r : P.b 7 14 → False) : False :=
  (P.casesAt 7 14 (by decide) (by decide) (by decide)).elim l r
theorem fork3_14 (l : P.r 3 14 → False) (r : P.b 3 14 → False) : False :=
  (P.casesAt 3 14 (by decide) (by decide) (by decide)).elim l r
theorem fork1_14 (l : P.r 1 14 → False) (r : P.b 1 14 → False) : False :=
  (P.casesAt 1 14 (by decide) (by decide) (by decide)).elim l r
theorem bad14_3_16 (ebdo : P.b 3 14) (ebdq : P.b 3 16) (erdo : P.r 3 14) (erdq : P.r 3 16) : False :=
  P.one 3 14 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erdo ebdo erdq ebdq
theorem bad3_14_16 (ebdo : P.b 3 14) (eboq : P.b 14 16) (erdo : P.r 3 14) (eroq : P.r 14 16) : False :=
  P.one 14 3 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdo) (P.bs ebdo) eroq eboq
theorem bad14_3_17 (ebdo : P.b 3 14) (ebdr : P.b 3 17) (erdo : P.r 3 14) (erdr : P.r 3 17) : False :=
  P.one 3 14 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erdo ebdo erdr ebdr
theorem bad3_14_17 (ebdo : P.b 3 14) (ebor : P.b 14 17) (erdo : P.r 3 14) (eror : P.r 14 17) : False :=
  P.one 14 3 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdo) (P.bs ebdo) eror ebor
theorem bad14_3_15 (ebdo : P.b 3 14) (ebdp : P.b 3 15) (erdo : P.r 3 14) (erdp : P.r 3 15) : False :=
  P.one 3 14 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erdo ebdo erdp ebdp
theorem bad3_14_15 (ebdo : P.b 3 14) (ebop : P.b 14 15) (erdo : P.r 3 14) (erop : P.r 14 15) : False :=
  P.one 14 3 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdo) (P.bs ebdo) erop ebop
theorem fork7_17 (l : P.r 7 17 → False) (r : P.b 7 17 → False) : False :=
  (P.casesAt 7 17 (by decide) (by decide) (by decide)).elim l r
theorem bad14_4_17 (ebeo : P.b 4 14) (eber : P.b 4 17) (ereo : P.r 4 14) (erer : P.r 4 17) : False :=
  P.one 4 14 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ereo ebeo erer eber
theorem bad4_14_17 (ebeo : P.b 4 14) (ebor : P.b 14 17) (ereo : P.r 4 14) (eror : P.r 14 17) : False :=
  P.one 14 4 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ereo) (P.bs ebeo) eror ebor
theorem fork4_9 (l : P.r 4 9 → False) (r : P.b 4 9 → False) : False :=
  (P.casesAt 4 9 (by decide) (by decide) (by decide)).elim l r
theorem bad14_4_16 (ebeo : P.b 4 14) (ebeq : P.b 4 16) (ereo : P.r 4 14) (ereq : P.r 4 16) : False :=
  P.one 4 14 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ereo ebeo ereq ebeq
theorem bad4_14_16 (ebeo : P.b 4 14) (eboq : P.b 14 16) (ereo : P.r 4 14) (eroq : P.r 14 16) : False :=
  P.one 14 4 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ereo) (P.bs ebeo) eroq eboq
theorem bad14_4_15 (ebeo : P.b 4 14) (ebep : P.b 4 15) (ereo : P.r 4 14) (erep : P.r 4 15) : False :=
  P.one 4 14 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ereo ebeo erep ebep
theorem star2
    (h0 : P.r 0 2 → P.b 0 2 → False)
    (h1 : P.r 1 2 → P.b 1 2 → False)
    (h3 : P.r 2 3 → P.b 2 3 → False)
    (h4 : P.r 2 4 → P.b 2 4 → False)
    (h5 : P.r 2 5 → P.b 2 5 → False)
    (h6 : P.r 2 6 → P.b 2 6 → False)
    (h7 : P.r 2 7 → P.b 2 7 → False)
    (h8 : P.r 2 8 → P.b 2 8 → False)
    (h9 : P.r 2 9 → P.b 2 9 → False)
    (h10 : P.r 2 10 → P.b 2 10 → False)
    (h11 : P.r 2 11 → P.b 2 11 → False)
    (h12 : P.r 2 12 → P.b 2 12 → False)
    (h13 : P.r 2 13 → P.b 2 13 → False)
    (h14 : P.r 2 14 → P.b 2 14 → False)
    (h15 : P.r 2 15 → P.b 2 15 → False)
    (h16 : P.r 2 16 → P.b 2 16 → False)
    (h17 : P.r 2 17 → P.b 2 17 → False) : False := by
  obtain ⟨j,hi,ne,r,b⟩ := P.matched 2 (by decide)
  have cases : j=0 ∨ j=1 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h0 (P.rs r) (P.bs b)
  · exact h1 (P.rs r) (P.bs b)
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
theorem bad4_14_15 (ebeo : P.b 4 14) (ebop : P.b 14 15) (ereo : P.r 4 14) (erop : P.r 14 15) : False :=
  P.one 14 4 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ereo) (P.bs ebeo) erop ebop
theorem bad14_5_16 (ebfo : P.b 5 14) (ebfq : P.b 5 16) (erfo : P.r 5 14) (erfq : P.r 5 16) : False :=
  P.one 5 14 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erfo ebfo erfq ebfq
theorem bad5_14_16 (ebfo : P.b 5 14) (eboq : P.b 14 16) (erfo : P.r 5 14) (eroq : P.r 14 16) : False :=
  P.one 14 5 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erfo) (P.bs ebfo) eroq eboq
theorem bad14_5_17 (ebfo : P.b 5 14) (ebfr : P.b 5 17) (erfo : P.r 5 14) (erfr : P.r 5 17) : False :=
  P.one 5 14 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erfo ebfo erfr ebfr
theorem bad5_14_17 (ebfo : P.b 5 14) (ebor : P.b 14 17) (erfo : P.r 5 14) (eror : P.r 14 17) : False :=
  P.one 14 5 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erfo) (P.bs ebfo) eror ebor
theorem bad14_5_15 (ebfo : P.b 5 14) (ebfp : P.b 5 15) (erfo : P.r 5 14) (erfp : P.r 5 15) : False :=
  P.one 5 14 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erfo ebfo erfp ebfp
theorem bad5_14_15 (ebfo : P.b 5 14) (ebop : P.b 14 15) (erfo : P.r 5 14) (erop : P.r 14 15) : False :=
  P.one 14 5 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erfo) (P.bs ebfo) erop ebop
theorem bad14_6_17 (ebgo : P.b 6 14) (ebgr : P.b 6 17) (ergo : P.r 6 14) (ergr : P.r 6 17) : False :=
  P.one 6 14 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ergo ebgo ergr ebgr
theorem bad6_14_17 (ebgo : P.b 6 14) (ebor : P.b 14 17) (ergo : P.r 6 14) (eror : P.r 14 17) : False :=
  P.one 14 6 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ergo) (P.bs ebgo) eror ebor
theorem bad14_6_16 (ebgo : P.b 6 14) (ebgq : P.b 6 16) (ergo : P.r 6 14) (ergq : P.r 6 16) : False :=
  P.one 6 14 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ergo ebgo ergq ebgq
theorem bad6_14_16 (ebgo : P.b 6 14) (eboq : P.b 14 16) (ergo : P.r 6 14) (eroq : P.r 14 16) : False :=
  P.one 14 6 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ergo) (P.bs ebgo) eroq eboq
theorem deg14_2_4_6_8_10_12 (ebco : P.b 2 14) (ebeo : P.b 4 14) (ebgo : P.b 6 14) (ebio : P.b 8 14) (ebko : P.b 10 14) (ebmo : P.b 12 14) : False :=
  forbid6 P 14 2 4 6 8 10 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebco) (P.bs ebeo) (P.bs ebgo) (P.bs ebio) (P.bs ebko) (P.bs ebmo)
theorem bad14_6_15 (ebgo : P.b 6 14) (ebgp : P.b 6 15) (ergo : P.r 6 14) (ergp : P.r 6 15) : False :=
  P.one 6 14 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ergo ebgo ergp ebgp
theorem deg14_0_2_4_6_10_12 (ebao : P.b 0 14) (ebco : P.b 2 14) (ebeo : P.b 4 14) (ebgo : P.b 6 14) (ebko : P.b 10 14) (ebmo : P.b 12 14) : False :=
  forbid6 P 14 0 2 4 6 10 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebao) (P.bs ebco) (P.bs ebeo) (P.bs ebgo) (P.bs ebko) (P.bs ebmo)
theorem bad6_14_15 (ebgo : P.b 6 14) (ebop : P.b 14 15) (ergo : P.r 6 14) (erop : P.r 14 15) : False :=
  P.one 14 6 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ergo) (P.bs ebgo) erop ebop
theorem fork5_14 (l : P.r 5 14 → False) (r : P.b 5 14 → False) : False :=
  (P.casesAt 5 14 (by decide) (by decide) (by decide)).elim l r
theorem bad14_7_16 (ebho : P.b 7 14) (ebhq : P.b 7 16) (erho : P.r 7 14) (erhq : P.r 7 16) : False :=
  P.one 7 14 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erho ebho erhq ebhq
theorem bad7_14_16 (ebho : P.b 7 14) (eboq : P.b 14 16) (erho : P.r 7 14) (eroq : P.r 14 16) : False :=
  P.one 14 7 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erho) (P.bs ebho) eroq eboq
theorem bad14_7_17 (ebho : P.b 7 14) (ebhr : P.b 7 17) (erho : P.r 7 14) (erhr : P.r 7 17) : False :=
  P.one 7 14 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erho ebho erhr ebhr
theorem bad7_14_17 (ebho : P.b 7 14) (ebor : P.b 14 17) (erho : P.r 7 14) (eror : P.r 14 17) : False :=
  P.one 14 7 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erho) (P.bs ebho) eror ebor
theorem bad14_7_15 (ebho : P.b 7 14) (ebhp : P.b 7 15) (erho : P.r 7 14) (erhp : P.r 7 15) : False :=
  P.one 7 14 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erho ebho erhp ebhp
theorem fork0_6 (l : P.r 0 6 → False) (r : P.b 0 6 → False) : False :=
  (P.casesAt 0 6 (by decide) (by decide) (by decide)).elim l r
theorem fork2_10 (l : P.r 2 10 → False) (r : P.b 2 10 → False) : False :=
  (P.casesAt 2 10 (by decide) (by decide) (by decide)).elim l r
theorem bad7_14_15 (ebho : P.b 7 14) (ebop : P.b 14 15) (erho : P.r 7 14) (erop : P.r 14 15) : False :=
  P.one 14 7 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erho) (P.bs ebho) erop ebop
theorem bad14_8_16 (ebio : P.b 8 14) (ebiq : P.b 8 16) (erio : P.r 8 14) (eriq : P.r 8 16) : False :=
  P.one 8 14 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erio ebio eriq ebiq
theorem bad8_14_16 (ebio : P.b 8 14) (eboq : P.b 14 16) (erio : P.r 8 14) (eroq : P.r 14 16) : False :=
  P.one 14 8 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erio) (P.bs ebio) eroq eboq
theorem bad14_8_17 (ebio : P.b 8 14) (ebir : P.b 8 17) (erio : P.r 8 14) (erir : P.r 8 17) : False :=
  P.one 8 14 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erio ebio erir ebir
theorem bad8_14_17 (ebio : P.b 8 14) (ebor : P.b 14 17) (erio : P.r 8 14) (eror : P.r 14 17) : False :=
  P.one 14 8 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erio) (P.bs ebio) eror ebor
theorem bad14_8_15 (ebio : P.b 8 14) (ebip : P.b 8 15) (erio : P.r 8 14) (erip : P.r 8 15) : False :=
  P.one 8 14 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erio ebio erip ebip
theorem bad1_14_8 (ebbo : P.b 1 14) (ebio : P.b 8 14) (erbo : P.r 1 14) (erio : P.r 8 14) : False :=
  P.one 14 1 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbo) (P.bs ebbo) (P.rs erio) (P.bs ebio)
theorem bad1_11_15 (ebbl : P.b 1 11) (eblp : P.b 11 15) (erbl : P.r 1 11) (erlp : P.r 11 15) : False :=
  P.one 11 1 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbl) (P.bs ebbl) erlp eblp
theorem deg17_0_1_2_3_4_5 (ebar : P.b 0 17) (ebbr : P.b 1 17) (ebcr : P.b 2 17) (ebdr : P.b 3 17) (eber : P.b 4 17) (ebfr : P.b 5 17) : False :=
  forbid6 P 17 0 1 2 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebbr) (P.bs ebcr) (P.bs ebdr) (P.bs eber) (P.bs ebfr)
theorem deg17_1_2_3_4_5_6 (ebbr : P.b 1 17) (ebcr : P.b 2 17) (ebdr : P.b 3 17) (eber : P.b 4 17) (ebfr : P.b 5 17) (ebgr : P.b 6 17) : False :=
  forbid6 P 17 1 2 3 4 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebbr) (P.bs ebcr) (P.bs ebdr) (P.bs eber) (P.bs ebfr) (P.bs ebgr)
theorem deg17_0_1_2_4_5_6 (ebar : P.b 0 17) (ebbr : P.b 1 17) (ebcr : P.b 2 17) (eber : P.b 4 17) (ebfr : P.b 5 17) (ebgr : P.b 6 17) : False :=
  forbid6 P 17 0 1 2 4 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebbr) (P.bs ebcr) (P.bs eber) (P.bs ebfr) (P.bs ebgr)
theorem bad8_14_15 (ebio : P.b 8 14) (ebop : P.b 14 15) (erio : P.r 8 14) (erop : P.r 14 15) : False :=
  P.one 14 8 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erio) (P.bs ebio) erop ebop
theorem deg16_0_2_4_6_10_12 (ebaq : P.b 0 16) (ebcq : P.b 2 16) (ebeq : P.b 4 16) (ebgq : P.b 6 16) (ebkq : P.b 10 16) (ebmq : P.b 12 16) : False :=
  forbid6 P 16 0 2 4 6 10 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebcq) (P.bs ebeq) (P.bs ebgq) (P.bs ebkq) (P.bs ebmq)
theorem bad14_9_16 (ebjo : P.b 9 14) (ebjq : P.b 9 16) (erjo : P.r 9 14) (erjq : P.r 9 16) : False :=
  P.one 9 14 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erjo ebjo erjq ebjq
theorem bad9_14_16 (ebjo : P.b 9 14) (eboq : P.b 14 16) (erjo : P.r 9 14) (eroq : P.r 14 16) : False :=
  P.one 14 9 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erjo) (P.bs ebjo) eroq eboq
theorem bad14_9_17 (ebjo : P.b 9 14) (ebjr : P.b 9 17) (erjo : P.r 9 14) (erjr : P.r 9 17) : False :=
  P.one 9 14 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erjo ebjo erjr ebjr
theorem bad9_14_17 (ebjo : P.b 9 14) (ebor : P.b 14 17) (erjo : P.r 9 14) (eror : P.r 14 17) : False :=
  P.one 14 9 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erjo) (P.bs ebjo) eror ebor
theorem bad14_9_15 (ebjo : P.b 9 14) (ebjp : P.b 9 15) (erjo : P.r 9 14) (erjp : P.r 9 15) : False :=
  P.one 9 14 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erjo ebjo erjp ebjp
theorem bad9_14_15 (ebjo : P.b 9 14) (ebop : P.b 14 15) (erjo : P.r 9 14) (erop : P.r 14 15) : False :=
  P.one 14 9 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erjo) (P.bs ebjo) erop ebop
theorem bad14_10_17 (ebko : P.b 10 14) (ebkr : P.b 10 17) (erko : P.r 10 14) (erkr : P.r 10 17) : False :=
  P.one 10 14 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erko ebko erkr ebkr
theorem bad10_14_17 (ebko : P.b 10 14) (ebor : P.b 14 17) (erko : P.r 10 14) (eror : P.r 14 17) : False :=
  P.one 14 10 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erko) (P.bs ebko) eror ebor
theorem bad14_10_16 (ebko : P.b 10 14) (ebkq : P.b 10 16) (erko : P.r 10 14) (erkq : P.r 10 16) : False :=
  P.one 10 14 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erko ebko erkq ebkq
theorem bad10_14_16 (ebko : P.b 10 14) (eboq : P.b 14 16) (erko : P.r 10 14) (eroq : P.r 14 16) : False :=
  P.one 14 10 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erko) (P.bs ebko) eroq eboq
theorem deg14_1_2_4_6_8_10 (ebbo : P.b 1 14) (ebco : P.b 2 14) (ebeo : P.b 4 14) (ebgo : P.b 6 14) (ebio : P.b 8 14) (ebko : P.b 10 14) : False :=
  forbid6 P 14 1 2 4 6 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebbo) (P.bs ebco) (P.bs ebeo) (P.bs ebgo) (P.bs ebio) (P.bs ebko)
theorem deg17_0_2_4_6_8_12 (ebar : P.b 0 17) (ebcr : P.b 2 17) (eber : P.b 4 17) (ebgr : P.b 6 17) (ebir : P.b 8 17) (ebmr : P.b 12 17) : False :=
  forbid6 P 17 0 2 4 6 8 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebcr) (P.bs eber) (P.bs ebgr) (P.bs ebir) (P.bs ebmr)
theorem bad14_10_15 (ebko : P.b 10 14) (ebkp : P.b 10 15) (erko : P.r 10 14) (erkp : P.r 10 15) : False :=
  P.one 10 14 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erko ebko erkp ebkp
theorem bad1_14_10 (ebbo : P.b 1 14) (ebko : P.b 10 14) (erbo : P.r 1 14) (erko : P.r 10 14) : False :=
  P.one 14 1 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbo) (P.bs ebbo) (P.rs erko) (P.bs ebko)
theorem bad10_14_15 (ebko : P.b 10 14) (ebop : P.b 14 15) (erko : P.r 10 14) (erop : P.r 14 15) : False :=
  P.one 14 10 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erko) (P.bs ebko) erop ebop
theorem bad14_11_16 (eblo : P.b 11 14) (eblq : P.b 11 16) (erlo : P.r 11 14) (erlq : P.r 11 16) : False :=
  P.one 11 14 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erlo eblo erlq eblq
theorem bad11_14_16 (eblo : P.b 11 14) (eboq : P.b 14 16) (erlo : P.r 11 14) (eroq : P.r 14 16) : False :=
  P.one 14 11 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erlo) (P.bs eblo) eroq eboq
theorem bad14_11_17 (eblo : P.b 11 14) (eblr : P.b 11 17) (erlo : P.r 11 14) (erlr : P.r 11 17) : False :=
  P.one 11 14 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erlo eblo erlr eblr
theorem bad11_14_17 (eblo : P.b 11 14) (ebor : P.b 14 17) (erlo : P.r 11 14) (eror : P.r 14 17) : False :=
  P.one 14 11 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erlo) (P.bs eblo) eror ebor
theorem bad12_11_14 (eblm : P.b 11 12) (eblo : P.b 11 14) (erlm : P.r 11 12) (erlo : P.r 11 14) : False :=
  P.one 11 12 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erlm eblm erlo eblo
theorem deg15_0_2_4_6_10_12 (ebap : P.b 0 15) (ebcp : P.b 2 15) (ebep : P.b 4 15) (ebgp : P.b 6 15) (ebkp : P.b 10 15) (ebmp : P.b 12 15) : False :=
  forbid6 P 15 0 2 4 6 10 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebap) (P.bs ebcp) (P.bs ebep) (P.bs ebgp) (P.bs ebkp) (P.bs ebmp)
theorem bad14_11_15 (eblo : P.b 11 14) (eblp : P.b 11 15) (erlo : P.r 11 14) (erlp : P.r 11 15) : False :=
  P.one 11 14 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erlo eblo erlp eblp
theorem bad11_14_15 (eblo : P.b 11 14) (ebop : P.b 14 15) (erlo : P.r 11 14) (erop : P.r 14 15) : False :=
  P.one 14 11 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erlo) (P.bs eblo) erop ebop
theorem bad12_16_15 (ebmq : P.b 12 16) (ebpq : P.b 15 16) (ermq : P.r 12 16) (erpq : P.r 15 16) : False :=
  P.one 16 12 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ermq) (P.bs ebmq) (P.rs erpq) (P.bs ebpq)
theorem bad1_16_15 (ebbq : P.b 1 16) (ebpq : P.b 15 16) (erbq : P.r 1 16) (erpq : P.r 15 16) : False :=
  P.one 16 1 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbq) (P.bs ebbq) (P.rs erpq) (P.bs ebpq)
theorem bad12_17_15 (ebmr : P.b 12 17) (ebpr : P.b 15 17) (ermr : P.r 12 17) (erpr : P.r 15 17) : False :=
  P.one 17 12 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ermr) (P.bs ebmr) (P.rs erpr) (P.bs ebpr)
theorem bad1_17_15 (ebbr : P.b 1 17) (ebpr : P.b 15 17) (erbr : P.r 1 17) (erpr : P.r 15 17) : False :=
  P.one 17 1 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbr) (P.bs ebbr) (P.rs erpr) (P.bs ebpr)
theorem bad14_12_16 (ebmo : P.b 12 14) (ebmq : P.b 12 16) (ermo : P.r 12 14) (ermq : P.r 12 16) : False :=
  P.one 12 14 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ermo ebmo ermq ebmq
theorem bad12_14_16 (ebmo : P.b 12 14) (eboq : P.b 14 16) (ermo : P.r 12 14) (eroq : P.r 14 16) : False :=
  P.one 14 12 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ermo) (P.bs ebmo) eroq eboq
theorem bad14_12_17 (ebmo : P.b 12 14) (ebmr : P.b 12 17) (ermo : P.r 12 14) (ermr : P.r 12 17) : False :=
  P.one 12 14 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ermo ebmo ermr ebmr
theorem bad12_14_17 (ebmo : P.b 12 14) (ebor : P.b 14 17) (ermo : P.r 12 14) (eror : P.r 14 17) : False :=
  P.one 14 12 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ermo) (P.bs ebmo) eror ebor
theorem bad14_12_15 (ebmo : P.b 12 14) (ebmp : P.b 12 15) (ermo : P.r 12 14) (ermp : P.r 12 15) : False :=
  P.one 12 14 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ermo ebmo ermp ebmp
theorem bad12_14_15 (ebmo : P.b 12 14) (ebop : P.b 14 15) (ermo : P.r 12 14) (erop : P.r 14 15) : False :=
  P.one 14 12 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ermo) (P.bs ebmo) erop ebop
theorem bad0_13_14 (eban : P.b 0 13) (ebno : P.b 13 14) (eran : P.r 0 13) (erno : P.r 13 14) : False :=
  P.one 13 0 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs eran) (P.bs eban) erno ebno
theorem bad15_14_17 (ebop : P.b 14 15) (ebor : P.b 14 17) (erop : P.r 14 15) (eror : P.r 14 17) : False :=
  P.one 14 15 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erop ebop eror ebor
theorem bad14_15_17 (ebop : P.b 14 15) (ebpr : P.b 15 17) (erop : P.r 14 15) (erpr : P.r 15 17) : False :=
  P.one 15 14 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erop) (P.bs ebop) erpr ebpr
theorem bad15_14_16 (ebop : P.b 14 15) (eboq : P.b 14 16) (erop : P.r 14 15) (eroq : P.r 14 16) : False :=
  P.one 14 15 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erop ebop eroq eboq
theorem bad14_15_16 (ebop : P.b 14 15) (ebpq : P.b 15 16) (erop : P.r 14 15) (erpq : P.r 15 16) : False :=
  P.one 15 14 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erop) (P.bs ebop) erpq ebpq
theorem deg17_1_3_5_7_9_11 (ebbr : P.b 1 17) (ebdr : P.b 3 17) (ebfr : P.b 5 17) (ebhr : P.b 7 17) (ebjr : P.b 9 17) (eblr : P.b 11 17) : False :=
  forbid6 P 17 1 3 5 7 9 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebbr) (P.bs ebdr) (P.bs ebfr) (P.bs ebhr) (P.bs ebjr) (P.bs eblr)
theorem bad16_14_17 (eboq : P.b 14 16) (ebor : P.b 14 17) (eroq : P.r 14 16) (eror : P.r 14 17) : False :=
  P.one 14 16 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) eroq eboq eror ebor
theorem bad14_16_17 (eboq : P.b 14 16) (ebqr : P.b 16 17) (eroq : P.r 14 16) (erqr : P.r 16 17) : False :=
  P.one 16 14 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs eroq) (P.bs eboq) erqr ebqr
theorem bad14_16_15 (eboq : P.b 14 16) (ebpq : P.b 15 16) (eroq : P.r 14 16) (erpq : P.r 15 16) : False :=
  P.one 16 14 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs eroq) (P.bs eboq) (P.rs erpq) (P.bs ebpq)
theorem bad14_17_16 (ebor : P.b 14 17) (ebqr : P.b 16 17) (eror : P.r 14 17) (erqr : P.r 16 17) : False :=
  P.one 17 14 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs eror) (P.bs ebor) (P.rs erqr) (P.bs ebqr)
theorem bad14_17_15 (ebor : P.b 14 17) (ebpr : P.b 15 17) (eror : P.r 14 17) (erpr : P.r 15 17) : False :=
  P.one 17 14 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs eror) (P.bs ebor) (P.rs erpr) (P.bs ebpr)
theorem star14
    (h0 : P.r 0 14 → P.b 0 14 → False)
    (h1 : P.r 1 14 → P.b 1 14 → False)
    (h2 : P.r 2 14 → P.b 2 14 → False)
    (h3 : P.r 3 14 → P.b 3 14 → False)
    (h4 : P.r 4 14 → P.b 4 14 → False)
    (h5 : P.r 5 14 → P.b 5 14 → False)
    (h6 : P.r 6 14 → P.b 6 14 → False)
    (h7 : P.r 7 14 → P.b 7 14 → False)
    (h8 : P.r 8 14 → P.b 8 14 → False)
    (h9 : P.r 9 14 → P.b 9 14 → False)
    (h10 : P.r 10 14 → P.b 10 14 → False)
    (h11 : P.r 11 14 → P.b 11 14 → False)
    (h12 : P.r 12 14 → P.b 12 14 → False)
    (h13 : P.r 13 14 → P.b 13 14 → False)
    (h15 : P.r 14 15 → P.b 14 15 → False)
    (h16 : P.r 14 16 → P.b 14 16 → False)
    (h17 : P.r 14 17 → P.b 14 17 → False) : False := by
  obtain ⟨j,hi,ne,r,b⟩ := P.matched 14 (by decide)
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=15 ∨ j=16 ∨ j=17 := by omega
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
  · exact h15 r b
  · exact h16 r b
  · exact h17 r b
theorem bad14_0_15 (ebao : P.b 0 14) (ebap : P.b 0 15) (erao : P.r 0 14) (erap : P.r 0 15) : False :=
  P.one 0 14 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erao ebao erap ebap
theorem bad14_0_16 (ebao : P.b 0 14) (ebaq : P.b 0 16) (erao : P.r 0 14) (eraq : P.r 0 16) : False :=
  P.one 0 14 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erao ebao eraq ebaq
theorem bad13_2_16 (ebcn : P.b 2 13) (ebcq : P.b 2 16) (ercn : P.r 2 13) (ercq : P.r 2 16) : False :=
  P.one 2 13 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ercn ebcn ercq ebcq
theorem bad14_0_17 (ebao : P.b 0 14) (ebar : P.b 0 17) (erao : P.r 0 14) (erar : P.r 0 17) : False :=
  P.one 0 14 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erao ebao erar ebar
theorem bad13_2_17 (ebcn : P.b 2 13) (ebcr : P.b 2 17) (ercn : P.r 2 13) (ercr : P.r 2 17) : False :=
  P.one 2 13 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ercn ebcn ercr ebcr
theorem bad2_13_17 (ebcn : P.b 2 13) (ebnr : P.b 13 17) (ercn : P.r 2 13) (ernr : P.r 13 17) : False :=
  P.one 13 2 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ercn) (P.bs ebcn) ernr ebnr
theorem bad0_14_17 (ebao : P.b 0 14) (ebor : P.b 14 17) (erao : P.r 0 14) (eror : P.r 14 17) : False :=
  P.one 14 0 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erao) (P.bs ebao) eror ebor
theorem bad2_13_16 (ebcn : P.b 2 13) (ebnq : P.b 13 16) (ercn : P.r 2 13) (ernq : P.r 13 16) : False :=
  P.one 13 2 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ercn) (P.bs ebcn) ernq ebnq
theorem bad0_14_16 (ebao : P.b 0 14) (eboq : P.b 14 16) (erao : P.r 0 14) (eroq : P.r 14 16) : False :=
  P.one 14 0 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erao) (P.bs ebao) eroq eboq
theorem bad13_2_15 (ebcn : P.b 2 13) (ebcp : P.b 2 15) (ercn : P.r 2 13) (ercp : P.r 2 15) : False :=
  P.one 2 13 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ercn ebcn ercp ebcp
theorem deg14_0_4_6_8_10_11 (ebao : P.b 0 14) (ebeo : P.b 4 14) (ebgo : P.b 6 14) (ebio : P.b 8 14) (ebko : P.b 10 14) (eblo : P.b 11 14) : False :=
  forbid6 P 14 0 4 6 8 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebao) (P.bs ebeo) (P.bs ebgo) (P.bs ebio) (P.bs ebko) (P.bs eblo)
theorem deg15_0_4_6_8_10_12 (ebap : P.b 0 15) (ebep : P.b 4 15) (ebgp : P.b 6 15) (ebip : P.b 8 15) (ebkp : P.b 10 15) (ebmp : P.b 12 15) : False :=
  forbid6 P 15 0 4 6 8 10 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebap) (P.bs ebep) (P.bs ebgp) (P.bs ebip) (P.bs ebkp) (P.bs ebmp)
theorem bad5_2_13 (ebcf : P.b 2 5) (ebcn : P.b 2 13) (ercf : P.r 2 5) (ercn : P.r 2 13) : False :=
  P.one 2 5 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ercf ebcf ercn ebcn
theorem bad5_17_16 (ebfr : P.b 5 17) (ebqr : P.b 16 17) (erfr : P.r 5 17) (erqr : P.r 16 17) : False :=
  P.one 17 5 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erfr) (P.bs ebfr) (P.rs erqr) (P.bs ebqr)
theorem fork0_2 (l : P.r 0 2 → False) (r : P.b 0 2 → False) : False :=
  (P.casesAt 0 2 (by decide) (by decide) (by decide)).elim l r
theorem bad12_0_14 (ebam : P.b 0 12) (ebao : P.b 0 14) (eram : P.r 0 12) (erao : P.r 0 14) : False :=
  P.one 0 12 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) eram ebam erao ebao
theorem fork0_8 (l : P.r 0 8 → False) (r : P.b 0 8 → False) : False :=
  (P.casesAt 0 8 (by decide) (by decide) (by decide)).elim l r
theorem bad2_13_15 (ebcn : P.b 2 13) (ebnp : P.b 13 15) (ercn : P.r 2 13) (ernp : P.r 13 15) : False :=
  P.one 13 2 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ercn) (P.bs ebcn) ernp ebnp
theorem bad0_14_15 (ebao : P.b 0 14) (ebop : P.b 14 15) (erao : P.r 0 14) (erop : P.r 14 15) : False :=
  P.one 14 0 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erao) (P.bs ebao) erop ebop
theorem bad15_0_16 (ebap : P.b 0 15) (ebaq : P.b 0 16) (erap : P.r 0 15) (eraq : P.r 0 16) : False :=
  P.one 0 15 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erap ebap eraq ebaq
theorem bad15_0_17 (ebap : P.b 0 15) (ebar : P.b 0 17) (erap : P.r 0 15) (erar : P.r 0 17) : False :=
  P.one 0 15 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erap ebap erar ebar
theorem bad0_15_17 (ebap : P.b 0 15) (ebpr : P.b 15 17) (erap : P.r 0 15) (erpr : P.r 15 17) : False :=
  P.one 15 0 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erap) (P.bs ebap) erpr ebpr
theorem bad0_15_16 (ebap : P.b 0 15) (ebpq : P.b 15 16) (erap : P.r 0 15) (erpq : P.r 15 16) : False :=
  P.one 15 0 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erap) (P.bs ebap) erpq ebpq
theorem deg16_0_4_6_8_10_11 (ebaq : P.b 0 16) (ebeq : P.b 4 16) (ebgq : P.b 6 16) (ebiq : P.b 8 16) (ebkq : P.b 10 16) (eblq : P.b 11 16) : False :=
  forbid6 P 16 0 4 6 8 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebeq) (P.bs ebgq) (P.bs ebiq) (P.bs ebkq) (P.bs eblq)
theorem bad16_0_17 (ebaq : P.b 0 16) (ebar : P.b 0 17) (eraq : P.r 0 16) (erar : P.r 0 17) : False :=
  P.one 0 16 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) eraq ebaq erar ebar
theorem bad0_16_17 (ebaq : P.b 0 16) (ebqr : P.b 16 17) (eraq : P.r 0 16) (erqr : P.r 16 17) : False :=
  P.one 16 0 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs eraq) (P.bs ebaq) erqr ebqr
theorem bad3_17_16 (ebdr : P.b 3 17) (ebqr : P.b 16 17) (erdr : P.r 3 17) (erqr : P.r 16 17) : False :=
  P.one 17 3 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdr) (P.bs ebdr) (P.rs erqr) (P.bs ebqr)
theorem bad13_2_14 (ebcn : P.b 2 13) (ebco : P.b 2 14) (ercn : P.r 2 13) (erco : P.r 2 14) : False :=
  P.one 2 13 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ercn ebcn erco ebco
theorem deg15_0_4_6_8_10_11 (ebap : P.b 0 15) (ebep : P.b 4 15) (ebgp : P.b 6 15) (ebip : P.b 8 15) (ebkp : P.b 10 15) (eblp : P.b 11 15) : False :=
  forbid6 P 15 0 4 6 8 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebap) (P.bs ebep) (P.bs ebgp) (P.bs ebip) (P.bs ebkp) (P.bs eblp)
theorem deg16_0_2_4_8_10_11 (ebaq : P.b 0 16) (ebcq : P.b 2 16) (ebeq : P.b 4 16) (ebiq : P.b 8 16) (ebkq : P.b 10 16) (eblq : P.b 11 16) : False :=
  forbid6 P 16 0 2 4 8 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebcq) (P.bs ebeq) (P.bs ebiq) (P.bs ebkq) (P.bs eblq)
theorem deg16_0_2_6_8_10_11 (ebaq : P.b 0 16) (ebcq : P.b 2 16) (ebgq : P.b 6 16) (ebiq : P.b 8 16) (ebkq : P.b 10 16) (eblq : P.b 11 16) : False :=
  forbid6 P 16 0 2 6 8 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebcq) (P.bs ebgq) (P.bs ebiq) (P.bs ebkq) (P.bs eblq)
theorem star0
    (h1 : P.r 0 1 → P.b 0 1 → False)
    (h2 : P.r 0 2 → P.b 0 2 → False)
    (h3 : P.r 0 3 → P.b 0 3 → False)
    (h4 : P.r 0 4 → P.b 0 4 → False)
    (h5 : P.r 0 5 → P.b 0 5 → False)
    (h6 : P.r 0 6 → P.b 0 6 → False)
    (h7 : P.r 0 7 → P.b 0 7 → False)
    (h8 : P.r 0 8 → P.b 0 8 → False)
    (h9 : P.r 0 9 → P.b 0 9 → False)
    (h10 : P.r 0 10 → P.b 0 10 → False)
    (h11 : P.r 0 11 → P.b 0 11 → False)
    (h12 : P.r 0 12 → P.b 0 12 → False)
    (h13 : P.r 0 13 → P.b 0 13 → False)
    (h14 : P.r 0 14 → P.b 0 14 → False)
    (h15 : P.r 0 15 → P.b 0 15 → False)
    (h16 : P.r 0 16 → P.b 0 16 → False)
    (h17 : P.r 0 17 → P.b 0 17 → False) : False := by
  obtain ⟨j,hi,ne,r,b⟩ := P.matched 0 (by decide)
  have cases : j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h1 r b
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
theorem fork2_6 (l : P.r 2 6 → False) (r : P.b 2 6 → False) : False :=
  (P.casesAt 2 6 (by decide) (by decide) (by decide)).elim l r
theorem deg17_0_2_6_8_10_11 (ebar : P.b 0 17) (ebcr : P.b 2 17) (ebgr : P.b 6 17) (ebir : P.b 8 17) (ebkr : P.b 10 17) (eblr : P.b 11 17) : False :=
  forbid6 P 17 0 2 6 8 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebcr) (P.bs ebgr) (P.bs ebir) (P.bs ebkr) (P.bs eblr)
theorem deg17_0_4_6_8_10_11 (ebar : P.b 0 17) (eber : P.b 4 17) (ebgr : P.b 6 17) (ebir : P.b 8 17) (ebkr : P.b 10 17) (eblr : P.b 11 17) : False :=
  forbid6 P 17 0 4 6 8 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs eber) (P.bs ebgr) (P.bs ebir) (P.bs ebkr) (P.bs eblr)
theorem deg17_0_2_4_6_8_11 (ebar : P.b 0 17) (ebcr : P.b 2 17) (eber : P.b 4 17) (ebgr : P.b 6 17) (ebir : P.b 8 17) (eblr : P.b 11 17) : False :=
  forbid6 P 17 0 2 4 6 8 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebcr) (P.bs eber) (P.bs ebgr) (P.bs ebir) (P.bs eblr)
theorem fork3_10 (l : P.r 3 10 → False) (r : P.b 3 10 → False) : False :=
  (P.casesAt 3 10 (by decide) (by decide) (by decide)).elim l r
theorem fork5_10 (l : P.r 5 10 → False) (r : P.b 5 10 → False) : False :=
  (P.casesAt 5 10 (by decide) (by decide) (by decide)).elim l r
theorem deg16_0_2_4_6_8_12 (ebaq : P.b 0 16) (ebcq : P.b 2 16) (ebeq : P.b 4 16) (ebgq : P.b 6 16) (ebiq : P.b 8 16) (ebmq : P.b 12 16) : False :=
  forbid6 P 16 0 2 4 6 8 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebcq) (P.bs ebeq) (P.bs ebgq) (P.bs ebiq) (P.bs ebmq)
end WildCycles.Table.Fourteen
