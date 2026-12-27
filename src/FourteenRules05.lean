import TagsTwelveXI
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Table.Fourteen
variable (P : Desk 18 13 14 5)
theorem bad10_17_16 (ebkr : P.b 10 17) (ebqr : P.b 16 17) (erkr : P.r 10 17) (erqr : P.r 16 17) : False :=
  P.one 17 10 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erkr) (P.bs ebkr) (P.rs erqr) (P.bs ebqr)
theorem deg16_0_2_4_7_11_12 (ebaq : P.b 0 16) (ebcq : P.b 2 16) (ebeq : P.b 4 16) (ebhq : P.b 7 16) (eblq : P.b 11 16) (ebmq : P.b 12 16) : False :=
  forbid6 P 16 0 2 4 7 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebcq) (P.bs ebeq) (P.bs ebhq) (P.bs eblq) (P.bs ebmq)
theorem deg15_0_4_7_9_11_12 (ebap : P.b 0 15) (ebep : P.b 4 15) (ebhp : P.b 7 15) (ebjp : P.b 9 15) (eblp : P.b 11 15) (ebmp : P.b 12 15) : False :=
  forbid6 P 15 0 4 7 9 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebap) (P.bs ebep) (P.bs ebhp) (P.bs ebjp) (P.bs eblp) (P.bs ebmp)
theorem bad5_9_15 (ebfj : P.b 5 9) (ebjp : P.b 9 15) (erfj : P.r 5 9) (erjp : P.r 9 15) : False :=
  P.one 9 5 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erfj) (P.bs ebfj) erjp ebjp
theorem deg17_0_1_3_4_5_6 (ebar : P.b 0 17) (ebbr : P.b 1 17) (ebdr : P.b 3 17) (eber : P.b 4 17) (ebfr : P.b 5 17) (ebgr : P.b 6 17) : False :=
  forbid6 P 17 0 1 3 4 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebbr) (P.bs ebdr) (P.bs eber) (P.bs ebfr) (P.bs ebgr)
theorem deg17_0_1_2_3_4_6 (ebar : P.b 0 17) (ebbr : P.b 1 17) (ebcr : P.b 2 17) (ebdr : P.b 3 17) (eber : P.b 4 17) (ebgr : P.b 6 17) : False :=
  forbid6 P 17 0 1 2 3 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebbr) (P.bs ebcr) (P.bs ebdr) (P.bs eber) (P.bs ebgr)
theorem deg14_0_2_4_7_9_12 (ebao : P.b 0 14) (ebco : P.b 2 14) (ebeo : P.b 4 14) (ebho : P.b 7 14) (ebjo : P.b 9 14) (ebmo : P.b 12 14) : False :=
  forbid6 P 14 0 2 4 7 9 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebao) (P.bs ebco) (P.bs ebeo) (P.bs ebho) (P.bs ebjo) (P.bs ebmo)
theorem deg17_0_2_4_7_11_12 (ebar : P.b 0 17) (ebcr : P.b 2 17) (eber : P.b 4 17) (ebhr : P.b 7 17) (eblr : P.b 11 17) (ebmr : P.b 12 17) : False :=
  forbid6 P 17 0 2 4 7 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebcr) (P.bs eber) (P.bs ebhr) (P.bs eblr) (P.bs ebmr)
theorem bad5_9_13 (ebfj : P.b 5 9) (ebjn : P.b 9 13) (erfj : P.r 5 9) (erjn : P.r 9 13) : False :=
  P.one 9 5 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erfj) (P.bs ebfj) erjn ebjn
theorem deg13_0_1_2_4_8_10 (eban : P.b 0 13) (ebbn : P.b 1 13) (ebcn : P.b 2 13) (eben : P.b 4 13) (ebin : P.b 8 13) (ebkn : P.b 10 13) : False :=
  forbid6 P 13 0 1 2 4 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs eban) (P.bs ebbn) (P.bs ebcn) (P.bs eben) (P.bs ebin) (P.bs ebkn)
theorem deg13_0_2_3_4_8_10 (eban : P.b 0 13) (ebcn : P.b 2 13) (ebdn : P.b 3 13) (eben : P.b 4 13) (ebin : P.b 8 13) (ebkn : P.b 10 13) : False :=
  forbid6 P 13 0 2 3 4 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs eban) (P.bs ebcn) (P.bs ebdn) (P.bs eben) (P.bs ebin) (P.bs ebkn)
theorem deg13_0_2_4_5_8_10 (eban : P.b 0 13) (ebcn : P.b 2 13) (eben : P.b 4 13) (ebfn : P.b 5 13) (ebin : P.b 8 13) (ebkn : P.b 10 13) : False :=
  forbid6 P 13 0 2 4 5 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs eban) (P.bs ebcn) (P.bs eben) (P.bs ebfn) (P.bs ebin) (P.bs ebkn)
theorem deg13_0_2_4_8_9_10 (eban : P.b 0 13) (ebcn : P.b 2 13) (eben : P.b 4 13) (ebin : P.b 8 13) (ebjn : P.b 9 13) (ebkn : P.b 10 13) : False :=
  forbid6 P 13 0 2 4 8 9 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs eban) (P.bs ebcn) (P.bs eben) (P.bs ebin) (P.bs ebjn) (P.bs ebkn)
theorem deg13_0_2_4_8_10_11 (eban : P.b 0 13) (ebcn : P.b 2 13) (eben : P.b 4 13) (ebin : P.b 8 13) (ebkn : P.b 10 13) (ebln : P.b 11 13) : False :=
  forbid6 P 13 0 2 4 8 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs eban) (P.bs ebcn) (P.bs eben) (P.bs ebin) (P.bs ebkn) (P.bs ebln)
theorem deg13_0_2_4_8_10_12 (eban : P.b 0 13) (ebcn : P.b 2 13) (eben : P.b 4 13) (ebin : P.b 8 13) (ebkn : P.b 10 13) (ebmn : P.b 12 13) : False :=
  forbid6 P 13 0 2 4 8 10 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs eban) (P.bs ebcn) (P.bs eben) (P.bs ebin) (P.bs ebkn) (P.bs ebmn)
theorem bad1_5_9 (ebbf : P.b 1 5) (ebfj : P.b 5 9) (erbf : P.r 1 5) (erfj : P.r 5 9) : False :=
  P.one 5 1 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbf) (P.bs ebbf) erfj ebfj
theorem deg14_0_2_3_4_8_10 (ebao : P.b 0 14) (ebco : P.b 2 14) (ebdo : P.b 3 14) (ebeo : P.b 4 14) (ebio : P.b 8 14) (ebko : P.b 10 14) : False :=
  forbid6 P 14 0 2 3 4 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebao) (P.bs ebco) (P.bs ebdo) (P.bs ebeo) (P.bs ebio) (P.bs ebko)
theorem deg15_0_2_3_4_8_10 (ebap : P.b 0 15) (ebcp : P.b 2 15) (ebdp : P.b 3 15) (ebep : P.b 4 15) (ebip : P.b 8 15) (ebkp : P.b 10 15) : False :=
  forbid6 P 15 0 2 3 4 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebap) (P.bs ebcp) (P.bs ebdp) (P.bs ebep) (P.bs ebip) (P.bs ebkp)
theorem deg16_0_2_3_4_8_10 (ebaq : P.b 0 16) (ebcq : P.b 2 16) (ebdq : P.b 3 16) (ebeq : P.b 4 16) (ebiq : P.b 8 16) (ebkq : P.b 10 16) : False :=
  forbid6 P 16 0 2 3 4 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebcq) (P.bs ebdq) (P.bs ebeq) (P.bs ebiq) (P.bs ebkq)
theorem deg17_0_2_3_4_8_10 (ebar : P.b 0 17) (ebcr : P.b 2 17) (ebdr : P.b 3 17) (eber : P.b 4 17) (ebir : P.b 8 17) (ebkr : P.b 10 17) : False :=
  forbid6 P 17 0 2 3 4 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebcr) (P.bs ebdr) (P.bs eber) (P.bs ebir) (P.bs ebkr)
theorem deg14_0_1_2_4_8_10 (ebao : P.b 0 14) (ebbo : P.b 1 14) (ebco : P.b 2 14) (ebeo : P.b 4 14) (ebio : P.b 8 14) (ebko : P.b 10 14) : False :=
  forbid6 P 14 0 1 2 4 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebao) (P.bs ebbo) (P.bs ebco) (P.bs ebeo) (P.bs ebio) (P.bs ebko)
theorem deg15_0_1_2_4_8_10 (ebap : P.b 0 15) (ebbp : P.b 1 15) (ebcp : P.b 2 15) (ebep : P.b 4 15) (ebip : P.b 8 15) (ebkp : P.b 10 15) : False :=
  forbid6 P 15 0 1 2 4 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebap) (P.bs ebbp) (P.bs ebcp) (P.bs ebep) (P.bs ebip) (P.bs ebkp)
theorem deg16_0_1_2_4_8_10 (ebaq : P.b 0 16) (ebbq : P.b 1 16) (ebcq : P.b 2 16) (ebeq : P.b 4 16) (ebiq : P.b 8 16) (ebkq : P.b 10 16) : False :=
  forbid6 P 16 0 1 2 4 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebbq) (P.bs ebcq) (P.bs ebeq) (P.bs ebiq) (P.bs ebkq)
theorem deg17_0_1_2_4_8_10 (ebar : P.b 0 17) (ebbr : P.b 1 17) (ebcr : P.b 2 17) (eber : P.b 4 17) (ebir : P.b 8 17) (ebkr : P.b 10 17) : False :=
  forbid6 P 17 0 1 2 4 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebbr) (P.bs ebcr) (P.bs eber) (P.bs ebir) (P.bs ebkr)
theorem deg14_0_2_4_5_8_10 (ebao : P.b 0 14) (ebco : P.b 2 14) (ebeo : P.b 4 14) (ebfo : P.b 5 14) (ebio : P.b 8 14) (ebko : P.b 10 14) : False :=
  forbid6 P 14 0 2 4 5 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebao) (P.bs ebco) (P.bs ebeo) (P.bs ebfo) (P.bs ebio) (P.bs ebko)
theorem deg15_0_2_4_5_8_10 (ebap : P.b 0 15) (ebcp : P.b 2 15) (ebep : P.b 4 15) (ebfp : P.b 5 15) (ebip : P.b 8 15) (ebkp : P.b 10 15) : False :=
  forbid6 P 15 0 2 4 5 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebap) (P.bs ebcp) (P.bs ebep) (P.bs ebfp) (P.bs ebip) (P.bs ebkp)
theorem deg16_0_2_4_5_8_10 (ebaq : P.b 0 16) (ebcq : P.b 2 16) (ebeq : P.b 4 16) (ebfq : P.b 5 16) (ebiq : P.b 8 16) (ebkq : P.b 10 16) : False :=
  forbid6 P 16 0 2 4 5 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebcq) (P.bs ebeq) (P.bs ebfq) (P.bs ebiq) (P.bs ebkq)
theorem deg17_0_2_4_5_8_10 (ebar : P.b 0 17) (ebcr : P.b 2 17) (eber : P.b 4 17) (ebfr : P.b 5 17) (ebir : P.b 8 17) (ebkr : P.b 10 17) : False :=
  forbid6 P 17 0 2 4 5 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebcr) (P.bs eber) (P.bs ebfr) (P.bs ebir) (P.bs ebkr)
theorem bad3_7_9 (ebdh : P.b 3 7) (ebhj : P.b 7 9) (erdh : P.r 3 7) (erhj : P.r 7 9) : False :=
  P.one 7 3 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdh) (P.bs ebdh) erhj ebhj
theorem bad1_7_9 (ebbh : P.b 1 7) (ebhj : P.b 7 9) (erbh : P.r 1 7) (erhj : P.r 7 9) : False :=
  P.one 7 1 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbh) (P.bs ebbh) erhj ebhj
theorem deg14_0_2_4_8_9_10 (ebao : P.b 0 14) (ebco : P.b 2 14) (ebeo : P.b 4 14) (ebio : P.b 8 14) (ebjo : P.b 9 14) (ebko : P.b 10 14) : False :=
  forbid6 P 14 0 2 4 8 9 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebao) (P.bs ebco) (P.bs ebeo) (P.bs ebio) (P.bs ebjo) (P.bs ebko)
theorem deg15_0_2_4_8_9_10 (ebap : P.b 0 15) (ebcp : P.b 2 15) (ebep : P.b 4 15) (ebip : P.b 8 15) (ebjp : P.b 9 15) (ebkp : P.b 10 15) : False :=
  forbid6 P 15 0 2 4 8 9 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebap) (P.bs ebcp) (P.bs ebep) (P.bs ebip) (P.bs ebjp) (P.bs ebkp)
theorem deg16_0_2_4_8_9_10 (ebaq : P.b 0 16) (ebcq : P.b 2 16) (ebeq : P.b 4 16) (ebiq : P.b 8 16) (ebjq : P.b 9 16) (ebkq : P.b 10 16) : False :=
  forbid6 P 16 0 2 4 8 9 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebcq) (P.bs ebeq) (P.bs ebiq) (P.bs ebjq) (P.bs ebkq)
theorem deg17_0_2_4_8_9_10 (ebar : P.b 0 17) (ebcr : P.b 2 17) (eber : P.b 4 17) (ebir : P.b 8 17) (ebjr : P.b 9 17) (ebkr : P.b 10 17) : False :=
  forbid6 P 17 0 2 4 8 9 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebcr) (P.bs eber) (P.bs ebir) (P.bs ebjr) (P.bs ebkr)
theorem bad7_6_9 (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ergh : P.r 6 7) (ergj : P.r 6 9) : False :=
  P.one 6 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ergh ebgh ergj ebgj
theorem bad5_6_7 (ebfg : P.b 5 6) (ebgh : P.b 6 7) (erfg : P.r 5 6) (ergh : P.r 6 7) : False :=
  P.one 6 5 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erfg) (P.bs ebfg) ergh ebgh
theorem bad3_6_7 (ebdg : P.b 3 6) (ebgh : P.b 6 7) (erdg : P.r 3 6) (ergh : P.r 6 7) : False :=
  P.one 6 3 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdg) (P.bs ebdg) ergh ebgh
theorem deg14_0_2_4_8_10_12 (ebao : P.b 0 14) (ebco : P.b 2 14) (ebeo : P.b 4 14) (ebio : P.b 8 14) (ebko : P.b 10 14) (ebmo : P.b 12 14) : False :=
  forbid6 P 14 0 2 4 8 10 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebao) (P.bs ebco) (P.bs ebeo) (P.bs ebio) (P.bs ebko) (P.bs ebmo)
theorem bad12_8_14 (ebim : P.b 8 12) (ebio : P.b 8 14) (erim : P.r 8 12) (erio : P.r 8 14) : False :=
  P.one 8 12 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erim ebim erio ebio
theorem bad1_15_6 (ebbp : P.b 1 15) (ebgp : P.b 6 15) (erbp : P.r 1 15) (ergp : P.r 6 15) : False :=
  P.one 15 1 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbp) (P.bs ebbp) (P.rs ergp) (P.bs ebgp)
theorem bad12_8_15 (ebim : P.b 8 12) (ebip : P.b 8 15) (erim : P.r 8 12) (erip : P.r 8 15) : False :=
  P.one 8 12 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erim ebim erip ebip
theorem bad12_8_17 (ebim : P.b 8 12) (ebir : P.b 8 17) (erim : P.r 8 12) (erir : P.r 8 17) : False :=
  P.one 8 12 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erim ebim erir ebir
theorem bad12_8_16 (ebim : P.b 8 12) (ebiq : P.b 8 16) (erim : P.r 8 12) (eriq : P.r 8 16) : False :=
  P.one 8 12 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erim ebim eriq ebiq
theorem deg15_0_2_4_8_10_12 (ebap : P.b 0 15) (ebcp : P.b 2 15) (ebep : P.b 4 15) (ebip : P.b 8 15) (ebkp : P.b 10 15) (ebmp : P.b 12 15) : False :=
  forbid6 P 15 0 2 4 8 10 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebap) (P.bs ebcp) (P.bs ebep) (P.bs ebip) (P.bs ebkp) (P.bs ebmp)
theorem bad1_6_14 (ebbg : P.b 1 6) (ebgo : P.b 6 14) (erbg : P.r 1 6) (ergo : P.r 6 14) : False :=
  P.one 6 1 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbg) (P.bs ebbg) ergo ebgo
theorem bad1_6_15 (ebbg : P.b 1 6) (ebgp : P.b 6 15) (erbg : P.r 1 6) (ergp : P.r 6 15) : False :=
  P.one 6 1 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbg) (P.bs ebbg) ergp ebgp
theorem bad12_8_13 (ebim : P.b 8 12) (ebin : P.b 8 13) (erim : P.r 8 12) (erin : P.r 8 13) : False :=
  P.one 8 12 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erim ebim erin ebin
theorem bad1_14_4 (ebbo : P.b 1 14) (ebeo : P.b 4 14) (erbo : P.r 1 14) (ereo : P.r 4 14) : False :=
  P.one 14 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbo) (P.bs ebbo) (P.rs ereo) (P.bs ebeo)
theorem deg13_0_1_2_5_7_10 (eban : P.b 0 13) (ebbn : P.b 1 13) (ebcn : P.b 2 13) (ebfn : P.b 5 13) (ebhn : P.b 7 13) (ebkn : P.b 10 13) : False :=
  forbid6 P 13 0 1 2 5 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs eban) (P.bs ebbn) (P.bs ebcn) (P.bs ebfn) (P.bs ebhn) (P.bs ebkn)
theorem deg13_0_2_3_5_7_10 (eban : P.b 0 13) (ebcn : P.b 2 13) (ebdn : P.b 3 13) (ebfn : P.b 5 13) (ebhn : P.b 7 13) (ebkn : P.b 10 13) : False :=
  forbid6 P 13 0 2 3 5 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs eban) (P.bs ebcn) (P.bs ebdn) (P.bs ebfn) (P.bs ebhn) (P.bs ebkn)
theorem deg13_0_2_5_6_7_10 (eban : P.b 0 13) (ebcn : P.b 2 13) (ebfn : P.b 5 13) (ebgn : P.b 6 13) (ebhn : P.b 7 13) (ebkn : P.b 10 13) : False :=
  forbid6 P 13 0 2 5 6 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs eban) (P.bs ebcn) (P.bs ebfn) (P.bs ebgn) (P.bs ebhn) (P.bs ebkn)
theorem deg13_0_2_5_7_8_10 (eban : P.b 0 13) (ebcn : P.b 2 13) (ebfn : P.b 5 13) (ebhn : P.b 7 13) (ebin : P.b 8 13) (ebkn : P.b 10 13) : False :=
  forbid6 P 13 0 2 5 7 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs eban) (P.bs ebcn) (P.bs ebfn) (P.bs ebhn) (P.bs ebin) (P.bs ebkn)
theorem deg13_0_2_5_7_9_10 (eban : P.b 0 13) (ebcn : P.b 2 13) (ebfn : P.b 5 13) (ebhn : P.b 7 13) (ebjn : P.b 9 13) (ebkn : P.b 10 13) : False :=
  forbid6 P 13 0 2 5 7 9 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs eban) (P.bs ebcn) (P.bs ebfn) (P.bs ebhn) (P.bs ebjn) (P.bs ebkn)
theorem deg13_0_2_5_7_10_11 (eban : P.b 0 13) (ebcn : P.b 2 13) (ebfn : P.b 5 13) (ebhn : P.b 7 13) (ebkn : P.b 10 13) (ebln : P.b 11 13) : False :=
  forbid6 P 13 0 2 5 7 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs eban) (P.bs ebcn) (P.bs ebfn) (P.bs ebhn) (P.bs ebkn) (P.bs ebln)
theorem deg13_0_2_5_7_10_12 (eban : P.b 0 13) (ebcn : P.b 2 13) (ebfn : P.b 5 13) (ebhn : P.b 7 13) (ebkn : P.b 10 13) (ebmn : P.b 12 13) : False :=
  forbid6 P 13 0 2 5 7 10 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs eban) (P.bs ebcn) (P.bs ebfn) (P.bs ebhn) (P.bs ebkn) (P.bs ebmn)
theorem bad6_0_13 (ebag : P.b 0 6) (eban : P.b 0 13) (erag : P.r 0 6) (eran : P.r 0 13) : False :=
  P.one 0 6 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erag ebag eran eban
theorem bad6_2_15 (ebcg : P.b 2 6) (ebcp : P.b 2 15) (ercg : P.r 2 6) (ercp : P.r 2 15) : False :=
  P.one 2 6 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ercg ebcg ercp ebcp
theorem bad6_17_16 (ebgr : P.b 6 17) (ebqr : P.b 16 17) (ergr : P.r 6 17) (erqr : P.r 16 17) : False :=
  P.one 17 6 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ergr) (P.bs ebgr) (P.rs erqr) (P.bs ebqr)
theorem deg16_0_1_2_3_4_5 (ebaq : P.b 0 16) (ebbq : P.b 1 16) (ebcq : P.b 2 16) (ebdq : P.b 3 16) (ebeq : P.b 4 16) (ebfq : P.b 5 16) : False :=
  forbid6 P 16 0 1 2 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebbq) (P.bs ebcq) (P.bs ebdq) (P.bs ebeq) (P.bs ebfq)
theorem deg16_0_1_2_3_4_7 (ebaq : P.b 0 16) (ebbq : P.b 1 16) (ebcq : P.b 2 16) (ebdq : P.b 3 16) (ebeq : P.b 4 16) (ebhq : P.b 7 16) : False :=
  forbid6 P 16 0 1 2 3 4 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebbq) (P.bs ebcq) (P.bs ebdq) (P.bs ebeq) (P.bs ebhq)
theorem deg16_0_1_2_3_4_8 (ebaq : P.b 0 16) (ebbq : P.b 1 16) (ebcq : P.b 2 16) (ebdq : P.b 3 16) (ebeq : P.b 4 16) (ebiq : P.b 8 16) : False :=
  forbid6 P 16 0 1 2 3 4 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebbq) (P.bs ebcq) (P.bs ebdq) (P.bs ebeq) (P.bs ebiq)
theorem deg16_0_1_2_3_4_9 (ebaq : P.b 0 16) (ebbq : P.b 1 16) (ebcq : P.b 2 16) (ebdq : P.b 3 16) (ebeq : P.b 4 16) (ebjq : P.b 9 16) : False :=
  forbid6 P 16 0 1 2 3 4 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebbq) (P.bs ebcq) (P.bs ebdq) (P.bs ebeq) (P.bs ebjq)
theorem deg16_0_1_2_3_4_10 (ebaq : P.b 0 16) (ebbq : P.b 1 16) (ebcq : P.b 2 16) (ebdq : P.b 3 16) (ebeq : P.b 4 16) (ebkq : P.b 10 16) : False :=
  forbid6 P 16 0 1 2 3 4 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebbq) (P.bs ebcq) (P.bs ebdq) (P.bs ebeq) (P.bs ebkq)
theorem deg16_0_1_2_3_4_11 (ebaq : P.b 0 16) (ebbq : P.b 1 16) (ebcq : P.b 2 16) (ebdq : P.b 3 16) (ebeq : P.b 4 16) (eblq : P.b 11 16) : False :=
  forbid6 P 16 0 1 2 3 4 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebbq) (P.bs ebcq) (P.bs ebdq) (P.bs ebeq) (P.bs eblq)
theorem deg16_0_1_2_3_4_12 (ebaq : P.b 0 16) (ebbq : P.b 1 16) (ebcq : P.b 2 16) (ebdq : P.b 3 16) (ebeq : P.b 4 16) (ebmq : P.b 12 16) : False :=
  forbid6 P 16 0 1 2 3 4 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebbq) (P.bs ebcq) (P.bs ebdq) (P.bs ebeq) (P.bs ebmq)
theorem bad2_17_12 (ebcr : P.b 2 17) (ebmr : P.b 12 17) (ercr : P.r 2 17) (ermr : P.r 12 17) : False :=
  P.one 17 2 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ercr) (P.bs ebcr) (P.rs ermr) (P.bs ebmr)
theorem bad2_16_12 (ebcq : P.b 2 16) (ebmq : P.b 12 16) (ercq : P.r 2 16) (ermq : P.r 12 16) : False :=
  P.one 16 2 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ercq) (P.bs ebcq) (P.rs ermq) (P.bs ebmq)
theorem bad0_13_5 (eban : P.b 0 13) (ebfn : P.b 5 13) (eran : P.r 0 13) (erfn : P.r 5 13) : False :=
  P.one 13 0 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs eran) (P.bs eban) (P.rs erfn) (P.bs ebfn)
theorem bad3_15_5 (ebdp : P.b 3 15) (ebfp : P.b 5 15) (erdp : P.r 3 15) (erfp : P.r 5 15) : False :=
  P.one 15 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdp) (P.bs ebdp) (P.rs erfp) (P.bs ebfp)
theorem deg17_0_2_5_7_8_10 (ebar : P.b 0 17) (ebcr : P.b 2 17) (ebfr : P.b 5 17) (ebhr : P.b 7 17) (ebir : P.b 8 17) (ebkr : P.b 10 17) : False :=
  forbid6 P 17 0 2 5 7 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebcr) (P.bs ebfr) (P.bs ebhr) (P.bs ebir) (P.bs ebkr)
theorem deg17_0_2_5_7_10_11 (ebar : P.b 0 17) (ebcr : P.b 2 17) (ebfr : P.b 5 17) (ebhr : P.b 7 17) (ebkr : P.b 10 17) (eblr : P.b 11 17) : False :=
  forbid6 P 17 0 2 5 7 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebcr) (P.bs ebfr) (P.bs ebhr) (P.bs ebkr) (P.bs eblr)
theorem deg17_0_2_5_7_10_12 (ebar : P.b 0 17) (ebcr : P.b 2 17) (ebfr : P.b 5 17) (ebhr : P.b 7 17) (ebkr : P.b 10 17) (ebmr : P.b 12 17) : False :=
  forbid6 P 17 0 2 5 7 10 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebcr) (P.bs ebfr) (P.bs ebhr) (P.bs ebkr) (P.bs ebmr)
theorem deg16_0_2_5_7_10_12 (ebaq : P.b 0 16) (ebcq : P.b 2 16) (ebfq : P.b 5 16) (ebhq : P.b 7 16) (ebkq : P.b 10 16) (ebmq : P.b 12 16) : False :=
  forbid6 P 16 0 2 5 7 10 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebcq) (P.bs ebfq) (P.bs ebhq) (P.bs ebkq) (P.bs ebmq)
theorem deg15_0_2_5_7_10_11 (ebap : P.b 0 15) (ebcp : P.b 2 15) (ebfp : P.b 5 15) (ebhp : P.b 7 15) (ebkp : P.b 10 15) (eblp : P.b 11 15) : False :=
  forbid6 P 15 0 2 5 7 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebap) (P.bs ebcp) (P.bs ebfp) (P.bs ebhp) (P.bs ebkp) (P.bs eblp)
theorem deg14_0_2_5_7_10_12 (ebao : P.b 0 14) (ebco : P.b 2 14) (ebfo : P.b 5 14) (ebho : P.b 7 14) (ebko : P.b 10 14) (ebmo : P.b 12 14) : False :=
  forbid6 P 14 0 2 5 7 10 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebao) (P.bs ebco) (P.bs ebfo) (P.bs ebho) (P.bs ebko) (P.bs ebmo)
theorem deg14_0_2_5_6_7_10 (ebao : P.b 0 14) (ebco : P.b 2 14) (ebfo : P.b 5 14) (ebgo : P.b 6 14) (ebho : P.b 7 14) (ebko : P.b 10 14) : False :=
  forbid6 P 14 0 2 5 6 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebao) (P.bs ebco) (P.bs ebfo) (P.bs ebgo) (P.bs ebho) (P.bs ebko)
theorem deg15_0_2_5_6_7_10 (ebap : P.b 0 15) (ebcp : P.b 2 15) (ebfp : P.b 5 15) (ebgp : P.b 6 15) (ebhp : P.b 7 15) (ebkp : P.b 10 15) : False :=
  forbid6 P 15 0 2 5 6 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebap) (P.bs ebcp) (P.bs ebfp) (P.bs ebgp) (P.bs ebhp) (P.bs ebkp)
theorem deg16_0_2_5_6_7_10 (ebaq : P.b 0 16) (ebcq : P.b 2 16) (ebfq : P.b 5 16) (ebgq : P.b 6 16) (ebhq : P.b 7 16) (ebkq : P.b 10 16) : False :=
  forbid6 P 16 0 2 5 6 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebcq) (P.bs ebfq) (P.bs ebgq) (P.bs ebhq) (P.bs ebkq)
theorem deg17_0_2_5_6_7_10 (ebar : P.b 0 17) (ebcr : P.b 2 17) (ebfr : P.b 5 17) (ebgr : P.b 6 17) (ebhr : P.b 7 17) (ebkr : P.b 10 17) : False :=
  forbid6 P 17 0 2 5 6 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebcr) (P.bs ebfr) (P.bs ebgr) (P.bs ebhr) (P.bs ebkr)
theorem bad4_3_6 (ebde : P.b 3 4) (ebdg : P.b 3 6) (erde : P.r 3 4) (erdg : P.r 3 6) : False :=
  P.one 3 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erde ebde erdg ebdg
theorem bad3_4_6 (ebde : P.b 3 4) (ebeg : P.b 4 6) (erde : P.r 3 4) (ereg : P.r 4 6) : False :=
  P.one 4 3 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erde) (P.bs ebde) ereg ebeg
theorem bad4_3_11 (ebde : P.b 3 4) (ebdl : P.b 3 11) (erde : P.r 3 4) (erdl : P.r 3 11) : False :=
  P.one 3 4 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erde ebde erdl ebdl
theorem bad3_4_11 (ebde : P.b 3 4) (ebel : P.b 4 11) (erde : P.r 3 4) (erel : P.r 4 11) : False :=
  P.one 4 3 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erde) (P.bs ebde) erel ebel
theorem deg14_0_2_5_7_10_11 (ebao : P.b 0 14) (ebco : P.b 2 14) (ebfo : P.b 5 14) (ebho : P.b 7 14) (ebko : P.b 10 14) (eblo : P.b 11 14) : False :=
  forbid6 P 14 0 2 5 7 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebao) (P.bs ebco) (P.bs ebfo) (P.bs ebho) (P.bs ebko) (P.bs eblo)
theorem deg16_0_2_5_7_10_11 (ebaq : P.b 0 16) (ebcq : P.b 2 16) (ebfq : P.b 5 16) (ebhq : P.b 7 16) (ebkq : P.b 10 16) (eblq : P.b 11 16) : False :=
  forbid6 P 16 0 2 5 7 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebcq) (P.bs ebfq) (P.bs ebhq) (P.bs ebkq) (P.bs eblq)
theorem bad4_3_9 (ebde : P.b 3 4) (ebdj : P.b 3 9) (erde : P.r 3 4) (erdj : P.r 3 9) : False :=
  P.one 3 4 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erde ebde erdj ebdj
theorem bad3_4_9 (ebde : P.b 3 4) (ebej : P.b 4 9) (erde : P.r 3 4) (erej : P.r 4 9) : False :=
  P.one 4 3 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erde) (P.bs ebde) erej ebej
theorem deg14_0_2_5_7_9_10 (ebao : P.b 0 14) (ebco : P.b 2 14) (ebfo : P.b 5 14) (ebho : P.b 7 14) (ebjo : P.b 9 14) (ebko : P.b 10 14) : False :=
  forbid6 P 14 0 2 5 7 9 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebao) (P.bs ebco) (P.bs ebfo) (P.bs ebho) (P.bs ebjo) (P.bs ebko)
theorem deg15_0_2_5_7_9_10 (ebap : P.b 0 15) (ebcp : P.b 2 15) (ebfp : P.b 5 15) (ebhp : P.b 7 15) (ebjp : P.b 9 15) (ebkp : P.b 10 15) : False :=
  forbid6 P 15 0 2 5 7 9 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebap) (P.bs ebcp) (P.bs ebfp) (P.bs ebhp) (P.bs ebjp) (P.bs ebkp)
theorem deg16_0_2_5_7_9_10 (ebaq : P.b 0 16) (ebcq : P.b 2 16) (ebfq : P.b 5 16) (ebhq : P.b 7 16) (ebjq : P.b 9 16) (ebkq : P.b 10 16) : False :=
  forbid6 P 16 0 2 5 7 9 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebcq) (P.bs ebfq) (P.bs ebhq) (P.bs ebjq) (P.bs ebkq)
theorem deg17_0_2_5_7_9_10 (ebar : P.b 0 17) (ebcr : P.b 2 17) (ebfr : P.b 5 17) (ebhr : P.b 7 17) (ebjr : P.b 9 17) (ebkr : P.b 10 17) : False :=
  forbid6 P 17 0 2 5 7 9 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebcr) (P.bs ebfr) (P.bs ebhr) (P.bs ebjr) (P.bs ebkr)
theorem bad4_1_8 (ebbe : P.b 1 4) (ebbi : P.b 1 8) (erbe : P.r 1 4) (erbi : P.r 1 8) : False :=
  P.one 1 4 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erbe ebbe erbi ebbi
theorem bad3_6_4 (ebdg : P.b 3 6) (ebeg : P.b 4 6) (erdg : P.r 3 6) (ereg : P.r 4 6) : False :=
  P.one 6 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdg) (P.bs ebdg) (P.rs ereg) (P.bs ebeg)
theorem bad9_4_11 (ebej : P.b 4 9) (ebel : P.b 4 11) (erej : P.r 4 9) (erel : P.r 4 11) : False :=
  P.one 4 9 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erej ebej erel ebel
theorem bad4_9_11 (ebej : P.b 4 9) (ebjl : P.b 9 11) (erej : P.r 4 9) (erjl : P.r 9 11) : False :=
  P.one 9 4 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erej) (P.bs ebej) erjl ebjl
theorem bad4_11_9 (ebel : P.b 4 11) (ebjl : P.b 9 11) (erel : P.r 4 11) (erjl : P.r 9 11) : False :=
  P.one 11 4 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erel) (P.bs ebel) (P.rs erjl) (P.bs ebjl)
theorem bad9_4_12 (ebej : P.b 4 9) (ebem : P.b 4 12) (erej : P.r 4 9) (erem : P.r 4 12) : False :=
  P.one 4 9 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erej ebej erem ebem
theorem bad4_12_9 (ebem : P.b 4 12) (ebjm : P.b 9 12) (erem : P.r 4 12) (erjm : P.r 9 12) : False :=
  P.one 12 4 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erem) (P.bs ebem) (P.rs erjm) (P.bs ebjm)
theorem deg14_0_2_3_5_7_10 (ebao : P.b 0 14) (ebco : P.b 2 14) (ebdo : P.b 3 14) (ebfo : P.b 5 14) (ebho : P.b 7 14) (ebko : P.b 10 14) : False :=
  forbid6 P 14 0 2 3 5 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebao) (P.bs ebco) (P.bs ebdo) (P.bs ebfo) (P.bs ebho) (P.bs ebko)
theorem deg15_0_2_3_5_7_10 (ebap : P.b 0 15) (ebcp : P.b 2 15) (ebdp : P.b 3 15) (ebfp : P.b 5 15) (ebhp : P.b 7 15) (ebkp : P.b 10 15) : False :=
  forbid6 P 15 0 2 3 5 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebap) (P.bs ebcp) (P.bs ebdp) (P.bs ebfp) (P.bs ebhp) (P.bs ebkp)
theorem deg16_0_2_3_5_7_10 (ebaq : P.b 0 16) (ebcq : P.b 2 16) (ebdq : P.b 3 16) (ebfq : P.b 5 16) (ebhq : P.b 7 16) (ebkq : P.b 10 16) : False :=
  forbid6 P 16 0 2 3 5 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebcq) (P.bs ebdq) (P.bs ebfq) (P.bs ebhq) (P.bs ebkq)
theorem deg17_0_2_3_5_7_10 (ebar : P.b 0 17) (ebcr : P.b 2 17) (ebdr : P.b 3 17) (ebfr : P.b 5 17) (ebhr : P.b 7 17) (ebkr : P.b 10 17) : False :=
  forbid6 P 17 0 2 3 5 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebcr) (P.bs ebdr) (P.bs ebfr) (P.bs ebhr) (P.bs ebkr)
theorem bad4_3_8 (ebde : P.b 3 4) (ebdi : P.b 3 8) (erde : P.r 3 4) (erdi : P.r 3 8) : False :=
  P.one 3 4 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erde ebde erdi ebdi
theorem bad3_4_8 (ebde : P.b 3 4) (ebei : P.b 4 8) (erde : P.r 3 4) (erei : P.r 4 8) : False :=
  P.one 4 3 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erde) (P.bs ebde) erei ebei
theorem deg14_0_2_5_7_8_10 (ebao : P.b 0 14) (ebco : P.b 2 14) (ebfo : P.b 5 14) (ebho : P.b 7 14) (ebio : P.b 8 14) (ebko : P.b 10 14) : False :=
  forbid6 P 14 0 2 5 7 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebao) (P.bs ebco) (P.bs ebfo) (P.bs ebho) (P.bs ebio) (P.bs ebko)
theorem deg15_0_2_5_7_8_10 (ebap : P.b 0 15) (ebcp : P.b 2 15) (ebfp : P.b 5 15) (ebhp : P.b 7 15) (ebip : P.b 8 15) (ebkp : P.b 10 15) : False :=
  forbid6 P 15 0 2 5 7 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebap) (P.bs ebcp) (P.bs ebfp) (P.bs ebhp) (P.bs ebip) (P.bs ebkp)
theorem deg16_0_2_5_7_8_10 (ebaq : P.b 0 16) (ebcq : P.b 2 16) (ebfq : P.b 5 16) (ebhq : P.b 7 16) (ebiq : P.b 8 16) (ebkq : P.b 10 16) : False :=
  forbid6 P 16 0 2 5 7 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebcq) (P.bs ebfq) (P.bs ebhq) (P.bs ebiq) (P.bs ebkq)
theorem bad4_1_9 (ebbe : P.b 1 4) (ebbj : P.b 1 9) (erbe : P.r 1 4) (erbj : P.r 1 9) : False :=
  P.one 1 4 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erbe ebbe erbj ebbj
theorem bad8_4_11 (ebei : P.b 4 8) (ebel : P.b 4 11) (erei : P.r 4 8) (erel : P.r 4 11) : False :=
  P.one 4 8 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erei ebei erel ebel
theorem bad4_8_11 (ebei : P.b 4 8) (ebil : P.b 8 11) (erei : P.r 4 8) (eril : P.r 8 11) : False :=
  P.one 8 4 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erei) (P.bs ebei) eril ebil
theorem bad4_11_8 (ebel : P.b 4 11) (ebil : P.b 8 11) (erel : P.r 4 11) (eril : P.r 8 11) : False :=
  P.one 11 4 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erel) (P.bs ebel) (P.rs eril) (P.bs ebil)
theorem bad8_4_12 (ebei : P.b 4 8) (ebem : P.b 4 12) (erei : P.r 4 8) (erem : P.r 4 12) : False :=
  P.one 4 8 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erei ebei erem ebem
theorem bad4_12_8 (ebem : P.b 4 12) (ebim : P.b 8 12) (erem : P.r 4 12) (erim : P.r 8 12) : False :=
  P.one 12 4 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erem) (P.bs ebem) (P.rs erim) (P.bs ebim)
theorem bad4_1_11 (ebbe : P.b 1 4) (ebbl : P.b 1 11) (erbe : P.r 1 4) (erbl : P.r 1 11) : False :=
  P.one 1 4 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erbe ebbe erbl ebbl
theorem bad8_4_9 (ebei : P.b 4 8) (ebej : P.b 4 9) (erei : P.r 4 8) (erej : P.r 4 9) : False :=
  P.one 4 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erei ebei erej ebej
theorem bad4_8_9 (ebei : P.b 4 8) (ebij : P.b 8 9) (erei : P.r 4 8) (erij : P.r 8 9) : False :=
  P.one 8 4 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erei) (P.bs ebei) erij ebij
theorem bad4_9_8 (ebej : P.b 4 9) (ebij : P.b 8 9) (erej : P.r 4 9) (erij : P.r 8 9) : False :=
  P.one 9 4 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erej) (P.bs ebej) (P.rs erij) (P.bs ebij)
theorem bad4_1_12 (ebbe : P.b 1 4) (ebbm : P.b 1 12) (erbe : P.r 1 4) (erbm : P.r 1 12) : False :=
  P.one 1 4 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erbe ebbe erbm ebbm
theorem deg14_0_1_2_5_7_10 (ebao : P.b 0 14) (ebbo : P.b 1 14) (ebco : P.b 2 14) (ebfo : P.b 5 14) (ebho : P.b 7 14) (ebko : P.b 10 14) : False :=
  forbid6 P 14 0 1 2 5 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebao) (P.bs ebbo) (P.bs ebco) (P.bs ebfo) (P.bs ebho) (P.bs ebko)
theorem deg15_0_1_2_5_7_10 (ebap : P.b 0 15) (ebbp : P.b 1 15) (ebcp : P.b 2 15) (ebfp : P.b 5 15) (ebhp : P.b 7 15) (ebkp : P.b 10 15) : False :=
  forbid6 P 15 0 1 2 5 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebap) (P.bs ebbp) (P.bs ebcp) (P.bs ebfp) (P.bs ebhp) (P.bs ebkp)
theorem deg16_0_1_2_5_7_10 (ebaq : P.b 0 16) (ebbq : P.b 1 16) (ebcq : P.b 2 16) (ebfq : P.b 5 16) (ebhq : P.b 7 16) (ebkq : P.b 10 16) : False :=
  forbid6 P 16 0 1 2 5 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebbq) (P.bs ebcq) (P.bs ebfq) (P.bs ebhq) (P.bs ebkq)
theorem deg17_0_1_2_5_7_10 (ebar : P.b 0 17) (ebbr : P.b 1 17) (ebcr : P.b 2 17) (ebfr : P.b 5 17) (ebhr : P.b 7 17) (ebkr : P.b 10 17) : False :=
  forbid6 P 17 0 1 2 5 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebbr) (P.bs ebcr) (P.bs ebfr) (P.bs ebhr) (P.bs ebkr)
theorem bad6_12_11 (ebgm : P.b 6 12) (eblm : P.b 11 12) (ergm : P.r 6 12) (erlm : P.r 11 12) : False :=
  P.one 12 6 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ergm) (P.bs ebgm) (P.rs erlm) (P.bs eblm)
theorem bad6_11_12 (ebgl : P.b 6 11) (eblm : P.b 11 12) (ergl : P.r 6 11) (erlm : P.r 11 12) : False :=
  P.one 11 6 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ergl) (P.bs ebgl) erlm eblm
theorem deg15_0_2_5_7_10_12 (ebap : P.b 0 15) (ebcp : P.b 2 15) (ebfp : P.b 5 15) (ebhp : P.b 7 15) (ebkp : P.b 10 15) (ebmp : P.b 12 15) : False :=
  forbid6 P 15 0 2 5 7 10 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebap) (P.bs ebcp) (P.bs ebfp) (P.bs ebhp) (P.bs ebkp) (P.bs ebmp)
theorem bad6_4_8 (ebeg : P.b 4 6) (ebei : P.b 4 8) (ereg : P.r 4 6) (erei : P.r 4 8) : False :=
  P.one 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ereg ebeg erei ebei
theorem bad6_4_11 (ebeg : P.b 4 6) (ebel : P.b 4 11) (ereg : P.r 4 6) (erel : P.r 4 11) : False :=
  P.one 4 6 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ereg ebeg erel ebel
theorem bad1_4_6 (ebbe : P.b 1 4) (ebeg : P.b 4 6) (erbe : P.r 1 4) (ereg : P.r 4 6) : False :=
  P.one 4 1 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbe) (P.bs ebbe) ereg ebeg
theorem bad1_8_6 (ebbi : P.b 1 8) (ebgi : P.b 6 8) (erbi : P.r 1 8) (ergi : P.r 6 8) : False :=
  P.one 8 1 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbi) (P.bs ebbi) (P.rs ergi) (P.bs ebgi)
theorem bad5_15_11 (ebfp : P.b 5 15) (eblp : P.b 11 15) (erfp : P.r 5 15) (erlp : P.r 11 15) : False :=
  P.one 15 5 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erfp) (P.bs ebfp) (P.rs erlp) (P.bs eblp)
theorem bad6_16_15 (ebgq : P.b 6 16) (ebpq : P.b 15 16) (ergq : P.r 6 16) (erpq : P.r 15 16) : False :=
  P.one 16 6 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ergq) (P.bs ebgq) (P.rs erpq) (P.bs ebpq)
theorem bad6_17_15 (ebgr : P.b 6 17) (ebpr : P.b 15 17) (ergr : P.r 6 17) (erpr : P.r 15 17) : False :=
  P.one 17 6 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ergr) (P.bs ebgr) (P.rs erpr) (P.bs ebpr)
theorem bad6_3_14 (ebdg : P.b 3 6) (ebdo : P.b 3 14) (erdg : P.r 3 6) (erdo : P.r 3 14) : False :=
  P.one 3 6 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erdg ebdg erdo ebdo
theorem bad6_5_15 (ebfg : P.b 5 6) (ebfp : P.b 5 15) (erfg : P.r 5 6) (erfp : P.r 5 15) : False :=
  P.one 5 6 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erfg ebfg erfp ebfp
theorem bad2_14_3 (ebco : P.b 2 14) (ebdo : P.b 3 14) (erco : P.r 2 14) (erdo : P.r 3 14) : False :=
  P.one 14 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erco) (P.bs ebco) (P.rs erdo) (P.bs ebdo)
theorem bad12_5_14 (ebfm : P.b 5 12) (ebfo : P.b 5 14) (erfm : P.r 5 12) (erfo : P.r 5 14) : False :=
  P.one 5 12 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erfm ebfm erfo ebfo
theorem bad2_17_4 (ebcr : P.b 2 17) (eber : P.b 4 17) (ercr : P.r 2 17) (erer : P.r 4 17) : False :=
  P.one 17 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ercr) (P.bs ebcr) (P.rs erer) (P.bs eber)
theorem bad5_14_7 (ebfo : P.b 5 14) (ebho : P.b 7 14) (erfo : P.r 5 14) (erho : P.r 7 14) : False :=
  P.one 14 5 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erfo) (P.bs ebfo) (P.rs erho) (P.bs ebho)
theorem bad1_15_5 (ebbp : P.b 1 15) (ebfp : P.b 5 15) (erbp : P.r 1 15) (erfp : P.r 5 15) : False :=
  P.one 15 1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbp) (P.bs ebbp) (P.rs erfp) (P.bs ebfp)
theorem bad4_15_5 (ebep : P.b 4 15) (ebfp : P.b 5 15) (erep : P.r 4 15) (erfp : P.r 5 15) : False :=
  P.one 15 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erep) (P.bs ebep) (P.rs erfp) (P.bs ebfp)
theorem bad6_7_14 (ebgh : P.b 6 7) (ebho : P.b 7 14) (ergh : P.r 6 7) (erho : P.r 7 14) : False :=
  P.one 7 6 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ergh) (P.bs ebgh) erho ebho
theorem bad6_8_15 (ebgi : P.b 6 8) (ebip : P.b 8 15) (ergi : P.r 6 8) (erip : P.r 8 15) : False :=
  P.one 8 6 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ergi) (P.bs ebgi) erip ebip
theorem bad5_15_9 (ebfp : P.b 5 15) (ebjp : P.b 9 15) (erfp : P.r 5 15) (erjp : P.r 9 15) : False :=
  P.one 15 5 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erfp) (P.bs ebfp) (P.rs erjp) (P.bs ebjp)
theorem bad5_7_14 (ebfh : P.b 5 7) (ebho : P.b 7 14) (erfh : P.r 5 7) (erho : P.r 7 14) : False :=
  P.one 7 5 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erfh) (P.bs ebfh) erho ebho
theorem bad5_15_10 (ebfp : P.b 5 15) (ebkp : P.b 10 15) (erfp : P.r 5 15) (erkp : P.r 10 15) : False :=
  P.one 15 5 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erfp) (P.bs ebfp) (P.rs erkp) (P.bs ebkp)
theorem bad5_15_12 (ebfp : P.b 5 15) (ebmp : P.b 12 15) (erfp : P.r 5 15) (ermp : P.r 12 15) : False :=
  P.one 15 5 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erfp) (P.bs ebfp) (P.rs ermp) (P.bs ebmp)
theorem bad6_8_17 (ebgi : P.b 6 8) (ebir : P.b 8 17) (ergi : P.r 6 8) (erir : P.r 8 17) : False :=
  P.one 8 6 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ergi) (P.bs ebgi) erir ebir
theorem bad6_8_16 (ebgi : P.b 6 8) (ebiq : P.b 8 16) (ergi : P.r 6 8) (eriq : P.r 8 16) : False :=
  P.one 8 6 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ergi) (P.bs ebgi) eriq ebiq
theorem bad6_7_15 (ebgh : P.b 6 7) (ebhp : P.b 7 15) (ergh : P.r 6 7) (erhp : P.r 7 15) : False :=
  P.one 7 6 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ergh) (P.bs ebgh) erhp ebhp
theorem bad5_14_10 (ebfo : P.b 5 14) (ebko : P.b 10 14) (erfo : P.r 5 14) (erko : P.r 10 14) : False :=
  P.one 14 5 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erfo) (P.bs ebfo) (P.rs erko) (P.bs ebko)
theorem bad5_10_14 (ebfk : P.b 5 10) (ebko : P.b 10 14) (erfk : P.r 5 10) (erko : P.r 10 14) : False :=
  P.one 10 5 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erfk) (P.bs ebfk) erko ebko
theorem bad5_15_7 (ebfp : P.b 5 15) (ebhp : P.b 7 15) (erfp : P.r 5 15) (erhp : P.r 7 15) : False :=
  P.one 15 5 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erfp) (P.bs ebfp) (P.rs erhp) (P.bs ebhp)
theorem bad5_15_8 (ebfp : P.b 5 15) (ebip : P.b 8 15) (erfp : P.r 5 15) (erip : P.r 8 15) : False :=
  P.one 15 5 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erfp) (P.bs ebfp) (P.rs erip) (P.bs ebip)
theorem bad12_5_15 (ebfm : P.b 5 12) (ebfp : P.b 5 15) (erfm : P.r 5 12) (erfp : P.r 5 15) : False :=
  P.one 5 12 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erfm ebfm erfp ebfp
theorem bad12_5_17 (ebfm : P.b 5 12) (ebfr : P.b 5 17) (erfm : P.r 5 12) (erfr : P.r 5 17) : False :=
  P.one 5 12 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erfm ebfm erfr ebfr
theorem bad12_5_16 (ebfm : P.b 5 12) (ebfq : P.b 5 16) (erfm : P.r 5 12) (erfq : P.r 5 16) : False :=
  P.one 5 12 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erfm ebfm erfq ebfq
theorem bad6_2_13 (ebcg : P.b 2 6) (ebcn : P.b 2 13) (ercg : P.r 2 6) (ercn : P.r 2 13) : False :=
  P.one 2 6 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ercg ebcg ercn ebcn
theorem bad2_13_5 (ebcn : P.b 2 13) (ebfn : P.b 5 13) (ercn : P.r 2 13) (erfn : P.r 5 13) : False :=
  P.one 13 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ercn) (P.bs ebcn) (P.rs erfn) (P.bs ebfn)
theorem bad6_0_15 (ebag : P.b 0 6) (ebap : P.b 0 15) (erag : P.r 0 6) (erap : P.r 0 15) : False :=
  P.one 0 6 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erag ebag erap ebap
theorem bad0_15_3 (ebap : P.b 0 15) (ebdp : P.b 3 15) (erap : P.r 0 15) (erdp : P.r 3 15) : False :=
  P.one 15 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erap) (P.bs ebap) (P.rs erdp) (P.bs ebdp)
theorem bad0_17_3 (ebar : P.b 0 17) (ebdr : P.b 3 17) (erar : P.r 0 17) (erdr : P.r 3 17) : False :=
  P.one 17 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erar) (P.bs ebar) (P.rs erdr) (P.bs ebdr)
theorem bad0_16_3 (ebaq : P.b 0 16) (ebdq : P.b 3 16) (eraq : P.r 0 16) (erdq : P.r 3 16) : False :=
  P.one 16 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs eraq) (P.bs ebaq) (P.rs erdq) (P.bs ebdq)
theorem bad0_14_3 (ebao : P.b 0 14) (ebdo : P.b 3 14) (erao : P.r 0 14) (erdo : P.r 3 14) : False :=
  P.one 14 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erao) (P.bs ebao) (P.rs erdo) (P.bs ebdo)
theorem bad1_3_14 (ebbd : P.b 1 3) (ebdo : P.b 3 14) (erbd : P.r 1 3) (erdo : P.r 3 14) : False :=
  P.one 3 1 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbd) (P.bs ebbd) erdo ebdo
theorem bad1_5_15 (ebbf : P.b 1 5) (ebfp : P.b 5 15) (erbf : P.r 1 5) (erfp : P.r 5 15) : False :=
  P.one 5 1 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbf) (P.bs ebbf) erfp ebfp
theorem bad6_4_14 (ebeg : P.b 4 6) (ebeo : P.b 4 14) (ereg : P.r 4 6) (ereo : P.r 4 14) : False :=
  P.one 4 6 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ereg ebeg ereo ebeo
theorem bad6_4_15 (ebeg : P.b 4 6) (ebep : P.b 4 15) (ereg : P.r 4 6) (erep : P.r 4 15) : False :=
  P.one 4 6 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ereg ebeg erep ebep
theorem bad6_5_14 (ebfg : P.b 5 6) (ebfo : P.b 5 14) (erfg : P.r 5 6) (erfo : P.r 5 14) : False :=
  P.one 5 6 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erfg ebfg erfo ebfo
theorem bad6_4_17 (ebeg : P.b 4 6) (eber : P.b 4 17) (ereg : P.r 4 6) (erer : P.r 4 17) : False :=
  P.one 4 6 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ereg ebeg erer eber
theorem bad6_4_16 (ebeg : P.b 4 6) (ebeq : P.b 4 16) (ereg : P.r 4 6) (ereq : P.r 4 16) : False :=
  P.one 4 6 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ereg ebeg ereq ebeq
theorem bad3_2_13 (ebcd : P.b 2 3) (ebcn : P.b 2 13) (ercd : P.r 2 3) (ercn : P.r 2 13) : False :=
  P.one 2 3 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ercd ebcd ercn ebcn
theorem bad3_10_14 (ebdk : P.b 3 10) (ebko : P.b 10 14) (erdk : P.r 3 10) (erko : P.r 10 14) : False :=
  P.one 10 3 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdk) (P.bs ebdk) erko ebko
theorem bad6_10_14 (ebgk : P.b 6 10) (ebko : P.b 10 14) (ergk : P.r 6 10) (erko : P.r 10 14) : False :=
  P.one 10 6 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ergk) (P.bs ebgk) erko ebko
theorem bad6_11_15 (ebgl : P.b 6 11) (eblp : P.b 11 15) (ergl : P.r 6 11) (erlp : P.r 11 15) : False :=
  P.one 11 6 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ergl) (P.bs ebgl) erlp eblp
theorem bad6_11_17 (ebgl : P.b 6 11) (eblr : P.b 11 17) (ergl : P.r 6 11) (erlr : P.r 11 17) : False :=
  P.one 11 6 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ergl) (P.bs ebgl) erlr eblr
theorem bad6_11_16 (ebgl : P.b 6 11) (eblq : P.b 11 16) (ergl : P.r 6 11) (erlq : P.r 11 16) : False :=
  P.one 11 6 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ergl) (P.bs ebgl) erlq eblq
theorem bad6_10_15 (ebgk : P.b 6 10) (ebkp : P.b 10 15) (ergk : P.r 6 10) (erkp : P.r 10 15) : False :=
  P.one 10 6 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ergk) (P.bs ebgk) erkp ebkp
theorem bad6_11_14 (ebgl : P.b 6 11) (eblo : P.b 11 14) (ergl : P.r 6 11) (erlo : P.r 11 14) : False :=
  P.one 11 6 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ergl) (P.bs ebgl) erlo eblo
theorem bad5_15_14 (ebfp : P.b 5 15) (ebop : P.b 14 15) (erfp : P.r 5 15) (erop : P.r 14 15) : False :=
  P.one 15 5 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erfp) (P.bs ebfp) (P.rs erop) (P.bs ebop)
theorem bad13_5_16 (ebfn : P.b 5 13) (ebfq : P.b 5 16) (erfn : P.r 5 13) (erfq : P.r 5 16) : False :=
  P.one 5 13 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erfn ebfn erfq ebfq
theorem bad5_13_16 (ebfn : P.b 5 13) (ebnq : P.b 13 16) (erfn : P.r 5 13) (ernq : P.r 13 16) : False :=
  P.one 13 5 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erfn) (P.bs ebfn) ernq ebnq
theorem bad13_5_17 (ebfn : P.b 5 13) (ebfr : P.b 5 17) (erfn : P.r 5 13) (erfr : P.r 5 17) : False :=
  P.one 5 13 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erfn ebfn erfr ebfr
theorem bad5_13_17 (ebfn : P.b 5 13) (ebnr : P.b 13 17) (erfn : P.r 5 13) (ernr : P.r 13 17) : False :=
  P.one 13 5 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erfn) (P.bs ebfn) ernr ebnr
theorem bad2_15_3 (ebcp : P.b 2 15) (ebdp : P.b 3 15) (ercp : P.r 2 15) (erdp : P.r 3 15) : False :=
  P.one 15 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ercp) (P.bs ebcp) (P.rs erdp) (P.bs ebdp)
theorem bad13_5_15 (ebfn : P.b 5 13) (ebfp : P.b 5 15) (erfn : P.r 5 13) (erfp : P.r 5 15) : False :=
  P.one 5 13 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erfn ebfn erfp ebfp
theorem bad12_5_13 (ebfm : P.b 5 12) (ebfn : P.b 5 13) (erfm : P.r 5 12) (erfn : P.r 5 13) : False :=
  P.one 5 12 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erfm ebfm erfn ebfn
theorem bad5_13_15 (ebfn : P.b 5 13) (ebnp : P.b 13 15) (erfn : P.r 5 13) (ernp : P.r 13 15) : False :=
  P.one 13 5 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erfn) (P.bs ebfn) ernp ebnp
theorem bad0_17_4 (ebar : P.b 0 17) (eber : P.b 4 17) (erar : P.r 0 17) (erer : P.r 4 17) : False :=
  P.one 17 0 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erar) (P.bs ebar) (P.rs erer) (P.bs eber)
theorem bad1_2_14 (ebbc : P.b 1 2) (ebco : P.b 2 14) (erbc : P.r 1 2) (erco : P.r 2 14) : False :=
  P.one 2 1 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbc) (P.bs ebbc) erco ebco
theorem bad1_3_15 (ebbd : P.b 1 3) (ebdp : P.b 3 15) (erbd : P.r 1 3) (erdp : P.r 3 15) : False :=
  P.one 3 1 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbd) (P.bs ebbd) erdp ebdp
theorem bad1_5_13 (ebbf : P.b 1 5) (ebfn : P.b 5 13) (erbf : P.r 1 5) (erfn : P.r 5 13) : False :=
  P.one 5 1 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbf) (P.bs ebbf) erfn ebfn
theorem bad6_5_13 (ebfg : P.b 5 6) (ebfn : P.b 5 13) (erfg : P.r 5 6) (erfn : P.r 5 13) : False :=
  P.one 5 6 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erfg ebfg erfn ebfn
theorem deg14_0_3_5_8_10_11 (ebao : P.b 0 14) (ebdo : P.b 3 14) (ebfo : P.b 5 14) (ebio : P.b 8 14) (ebko : P.b 10 14) (eblo : P.b 11 14) : False :=
  forbid6 P 14 0 3 5 8 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebao) (P.bs ebdo) (P.bs ebfo) (P.bs ebio) (P.bs ebko) (P.bs eblo)
theorem deg16_0_1_3_4_5_6 (ebaq : P.b 0 16) (ebbq : P.b 1 16) (ebdq : P.b 3 16) (ebeq : P.b 4 16) (ebfq : P.b 5 16) (ebgq : P.b 6 16) : False :=
  forbid6 P 16 0 1 3 4 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebbq) (P.bs ebdq) (P.bs ebeq) (P.bs ebfq) (P.bs ebgq)
theorem bad13_5_14 (ebfn : P.b 5 13) (ebfo : P.b 5 14) (erfn : P.r 5 13) (erfo : P.r 5 14) : False :=
  P.one 5 13 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erfn ebfn erfo ebfo
theorem bad0_7_15 (ebah : P.b 0 7) (ebhp : P.b 7 15) (erah : P.r 0 7) (erhp : P.r 7 15) : False :=
  P.one 7 0 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erah) (P.bs ebah) erhp ebhp
theorem bad2_10_14 (ebck : P.b 2 10) (ebko : P.b 10 14) (erck : P.r 2 10) (erko : P.r 10 14) : False :=
  P.one 10 2 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erck) (P.bs ebck) erko ebko
theorem bad5_13_14 (ebfn : P.b 5 13) (ebno : P.b 13 14) (erfn : P.r 5 13) (erno : P.r 13 14) : False :=
  P.one 13 5 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erfn) (P.bs ebfn) erno ebno
theorem bad5_13_7 (ebfn : P.b 5 13) (ebhn : P.b 7 13) (erfn : P.r 5 13) (erhn : P.r 7 13) : False :=
  P.one 13 5 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erfn) (P.bs ebfn) (P.rs erhn) (P.bs ebhn)
theorem bad5_13_10 (ebfn : P.b 5 13) (ebkn : P.b 10 13) (erfn : P.r 5 13) (erkn : P.r 10 13) : False :=
  P.one 13 5 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erfn) (P.bs ebfn) (P.rs erkn) (P.bs ebkn)
theorem bad3_2_14 (ebcd : P.b 2 3) (ebco : P.b 2 14) (ercd : P.r 2 3) (erco : P.r 2 14) : False :=
  P.one 2 3 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ercd ebcd erco ebco
theorem bad3_10_13 (ebdk : P.b 3 10) (ebkn : P.b 10 13) (erdk : P.r 3 10) (erkn : P.r 10 13) : False :=
  P.one 10 3 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdk) (P.bs ebdk) erkn ebkn
theorem bad4_3_14 (ebde : P.b 3 4) (ebdo : P.b 3 14) (erde : P.r 3 4) (erdo : P.r 3 14) : False :=
  P.one 3 4 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erde ebde erdo ebdo
theorem bad4_5_15 (ebef : P.b 4 5) (ebfp : P.b 5 15) (eref : P.r 4 5) (erfp : P.r 5 15) : False :=
  P.one 5 4 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs eref) (P.bs ebef) erfp ebfp
theorem bad4_10_13 (ebek : P.b 4 10) (ebkn : P.b 10 13) (erek : P.r 4 10) (erkn : P.r 10 13) : False :=
  P.one 10 4 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erek) (P.bs ebek) erkn ebkn
theorem fork4_13 (l : P.r 4 13 → False) (r : P.b 4 13 → False) : False :=
  (P.casesAt 4 13 (by decide) (by decide) (by decide)).elim l r
end WildCycles.Table.Fourteen
