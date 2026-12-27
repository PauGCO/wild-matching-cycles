import TagsTwelveXI
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Table.Fourteen
variable (P : Desk 18 13 14 5)
theorem fork6_10 (l : P.r 6 10 → False) (r : P.b 6 10 → False) : False :=
  (P.casesAt 6 10 (by decide) (by decide) (by decide)).elim l r
theorem fork4_10 (l : P.r 4 10 → False) (r : P.b 4 10 → False) : False :=
  (P.casesAt 4 10 (by decide) (by decide) (by decide)).elim l r
theorem bad1_2_13 (ebbc : P.b 1 2) (ebcn : P.b 2 13) (erbc : P.r 1 2) (ercn : P.r 2 13) : False :=
  P.one 2 1 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbc) (P.bs ebbc) ercn ebcn
theorem bad1_8_14 (ebbi : P.b 1 8) (ebio : P.b 8 14) (erbi : P.r 1 8) (erio : P.r 8 14) : False :=
  P.one 8 1 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbi) (P.bs ebbi) erio ebio
theorem bad12_0_15 (ebam : P.b 0 12) (ebap : P.b 0 15) (eram : P.r 0 12) (erap : P.r 0 15) : False :=
  P.one 0 12 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) eram ebam erap ebap
theorem bad1_8_15 (ebbi : P.b 1 8) (ebip : P.b 8 15) (erbi : P.r 1 8) (erip : P.r 8 15) : False :=
  P.one 8 1 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbi) (P.bs ebbi) erip ebip
theorem bad1_15_8 (ebbp : P.b 1 15) (ebip : P.b 8 15) (erbp : P.r 1 15) (erip : P.r 8 15) : False :=
  P.one 15 1 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbp) (P.bs ebbp) (P.rs erip) (P.bs ebip)
theorem bad0_12_15 (ebam : P.b 0 12) (ebmp : P.b 12 15) (eram : P.r 0 12) (ermp : P.r 12 15) : False :=
  P.one 12 0 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs eram) (P.bs ebam) ermp ebmp
theorem bad0_13_2 (eban : P.b 0 13) (ebcn : P.b 2 13) (eran : P.r 0 13) (ercn : P.r 2 13) : False :=
  P.one 13 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs eran) (P.bs eban) (P.rs ercn) (P.bs ebcn)
theorem bad0_14_11 (ebao : P.b 0 14) (eblo : P.b 11 14) (erao : P.r 0 14) (erlo : P.r 11 14) : False :=
  P.one 14 0 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erao) (P.bs ebao) (P.rs erlo) (P.bs eblo)
theorem bad0_17_16 (ebar : P.b 0 17) (ebqr : P.b 16 17) (erar : P.r 0 17) (erqr : P.r 16 17) : False :=
  P.one 17 0 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erar) (P.bs ebar) (P.rs erqr) (P.bs ebqr)
theorem bad12_0_17 (ebam : P.b 0 12) (ebar : P.b 0 17) (eram : P.r 0 12) (erar : P.r 0 17) : False :=
  P.one 0 12 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) eram ebam erar ebar
theorem bad3_16_15 (ebdq : P.b 3 16) (ebpq : P.b 15 16) (erdq : P.r 3 16) (erpq : P.r 15 16) : False :=
  P.one 16 3 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdq) (P.bs ebdq) (P.rs erpq) (P.bs ebpq)
theorem bad0_12_17 (ebam : P.b 0 12) (ebmr : P.b 12 17) (eram : P.r 0 12) (ermr : P.r 12 17) : False :=
  P.one 12 0 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs eram) (P.bs ebam) ermr ebmr
theorem bad0_16_15 (ebaq : P.b 0 16) (ebpq : P.b 15 16) (eraq : P.r 0 16) (erpq : P.r 15 16) : False :=
  P.one 16 0 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs eraq) (P.bs ebaq) (P.rs erpq) (P.bs ebpq)
theorem bad12_0_16 (ebam : P.b 0 12) (ebaq : P.b 0 16) (eram : P.r 0 12) (eraq : P.r 0 16) : False :=
  P.one 0 12 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) eram ebam eraq ebaq
theorem bad3_17_15 (ebdr : P.b 3 17) (ebpr : P.b 15 17) (erdr : P.r 3 17) (erpr : P.r 15 17) : False :=
  P.one 17 3 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdr) (P.bs ebdr) (P.rs erpr) (P.bs ebpr)
theorem bad0_12_16 (ebam : P.b 0 12) (ebmq : P.b 12 16) (eram : P.r 0 12) (ermq : P.r 12 16) : False :=
  P.one 12 0 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs eram) (P.bs ebam) ermq ebmq
theorem bad0_17_15 (ebar : P.b 0 17) (ebpr : P.b 15 17) (erar : P.r 0 17) (erpr : P.r 15 17) : False :=
  P.one 17 0 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erar) (P.bs ebar) (P.rs erpr) (P.bs ebpr)
theorem bad0_12_14 (ebam : P.b 0 12) (ebmo : P.b 12 14) (eram : P.r 0 12) (ermo : P.r 12 14) : False :=
  P.one 12 0 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs eram) (P.bs ebam) ermo ebmo
theorem bad0_15_11 (ebap : P.b 0 15) (eblp : P.b 11 15) (erap : P.r 0 15) (erlp : P.r 11 15) : False :=
  P.one 15 0 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erap) (P.bs ebap) (P.rs erlp) (P.bs eblp)
theorem bad2_13_14 (ebcn : P.b 2 13) (ebno : P.b 13 14) (ercn : P.r 2 13) (erno : P.r 13 14) : False :=
  P.one 13 2 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ercn) (P.bs ebcn) erno ebno
theorem deg15_0_2_6_8_10_12 (ebap : P.b 0 15) (ebcp : P.b 2 15) (ebgp : P.b 6 15) (ebip : P.b 8 15) (ebkp : P.b 10 15) (ebmp : P.b 12 15) : False :=
  forbid6 P 15 0 2 6 8 10 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebap) (P.bs ebcp) (P.bs ebgp) (P.bs ebip) (P.bs ebkp) (P.bs ebmp)
theorem bad13_4_17 (eben : P.b 4 13) (eber : P.b 4 17) (eren : P.r 4 13) (erer : P.r 4 17) : False :=
  P.one 4 13 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) eren eben erer eber
theorem bad4_13_17 (eben : P.b 4 13) (ebnr : P.b 13 17) (eren : P.r 4 13) (ernr : P.r 13 17) : False :=
  P.one 13 4 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs eren) (P.bs eben) ernr ebnr
theorem bad13_4_16 (eben : P.b 4 13) (ebeq : P.b 4 16) (eren : P.r 4 13) (ereq : P.r 4 16) : False :=
  P.one 4 13 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) eren eben ereq ebeq
theorem bad4_13_16 (eben : P.b 4 13) (ebnq : P.b 13 16) (eren : P.r 4 13) (ernq : P.r 13 16) : False :=
  P.one 13 4 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs eren) (P.bs eben) ernq ebnq
theorem bad13_4_15 (eben : P.b 4 13) (ebep : P.b 4 15) (eren : P.r 4 13) (erep : P.r 4 15) : False :=
  P.one 4 13 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) eren eben erep ebep
theorem bad1_4_13 (ebbe : P.b 1 4) (eben : P.b 4 13) (erbe : P.r 1 4) (eren : P.r 4 13) : False :=
  P.one 4 1 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbe) (P.bs ebbe) eren eben
theorem bad4_13_15 (eben : P.b 4 13) (ebnp : P.b 13 15) (eren : P.r 4 13) (ernp : P.r 13 15) : False :=
  P.one 13 4 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs eren) (P.bs eben) ernp ebnp
theorem deg15_0_2_6_8_10_11 (ebap : P.b 0 15) (ebcp : P.b 2 15) (ebgp : P.b 6 15) (ebip : P.b 8 15) (ebkp : P.b 10 15) (eblp : P.b 11 15) : False :=
  forbid6 P 15 0 2 6 8 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebap) (P.bs ebcp) (P.bs ebgp) (P.bs ebip) (P.bs ebkp) (P.bs eblp)
theorem bad13_4_14 (eben : P.b 4 13) (ebeo : P.b 4 14) (eren : P.r 4 13) (ereo : P.r 4 14) : False :=
  P.one 4 13 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) eren eben ereo ebeo
theorem deg17_0_1_2_3_4_8 (ebar : P.b 0 17) (ebbr : P.b 1 17) (ebcr : P.b 2 17) (ebdr : P.b 3 17) (eber : P.b 4 17) (ebir : P.b 8 17) : False :=
  forbid6 P 17 0 1 2 3 4 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebbr) (P.bs ebcr) (P.bs ebdr) (P.bs eber) (P.bs ebir)
theorem deg17_0_1_2_3_4_11 (ebar : P.b 0 17) (ebbr : P.b 1 17) (ebcr : P.b 2 17) (ebdr : P.b 3 17) (eber : P.b 4 17) (eblr : P.b 11 17) : False :=
  forbid6 P 17 0 1 2 3 4 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebbr) (P.bs ebcr) (P.bs ebdr) (P.bs eber) (P.bs eblr)
theorem deg17_0_1_2_3_4_12 (ebar : P.b 0 17) (ebbr : P.b 1 17) (ebcr : P.b 2 17) (ebdr : P.b 3 17) (eber : P.b 4 17) (ebmr : P.b 12 17) : False :=
  forbid6 P 17 0 1 2 3 4 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebbr) (P.bs ebcr) (P.bs ebdr) (P.bs eber) (P.bs ebmr)
theorem bad1_14_6 (ebbo : P.b 1 14) (ebgo : P.b 6 14) (erbo : P.r 1 14) (ergo : P.r 6 14) : False :=
  P.one 14 1 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbo) (P.bs ebbo) (P.rs ergo) (P.bs ebgo)
theorem deg16_2_4_6_8_10_11 (ebcq : P.b 2 16) (ebeq : P.b 4 16) (ebgq : P.b 6 16) (ebiq : P.b 8 16) (ebkq : P.b 10 16) (eblq : P.b 11 16) : False :=
  forbid6 P 16 2 4 6 8 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebcq) (P.bs ebeq) (P.bs ebgq) (P.bs ebiq) (P.bs ebkq) (P.bs eblq)
theorem deg16_0_2_4_8_10_12 (ebaq : P.b 0 16) (ebcq : P.b 2 16) (ebeq : P.b 4 16) (ebiq : P.b 8 16) (ebkq : P.b 10 16) (ebmq : P.b 12 16) : False :=
  forbid6 P 16 0 2 4 8 10 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebcq) (P.bs ebeq) (P.bs ebiq) (P.bs ebkq) (P.bs ebmq)
theorem bad3_4_13 (ebde : P.b 3 4) (eben : P.b 4 13) (erde : P.r 3 4) (eren : P.r 4 13) : False :=
  P.one 4 3 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erde) (P.bs ebde) eren eben
theorem bad3_8_15 (ebdi : P.b 3 8) (ebip : P.b 8 15) (erdi : P.r 3 8) (erip : P.r 8 15) : False :=
  P.one 8 3 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdi) (P.bs ebdi) erip ebip
theorem bad3_15_8 (ebdp : P.b 3 15) (ebip : P.b 8 15) (erdp : P.r 3 15) (erip : P.r 8 15) : False :=
  P.one 15 3 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdp) (P.bs ebdp) (P.rs erip) (P.bs ebip)
theorem bad0_13_4 (eban : P.b 0 13) (eben : P.b 4 13) (eran : P.r 0 13) (eren : P.r 4 13) : False :=
  P.one 13 0 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs eran) (P.bs eban) (P.rs eren) (P.bs eben)
theorem bad4_13_14 (eben : P.b 4 13) (ebno : P.b 13 14) (eren : P.r 4 13) (erno : P.r 13 14) : False :=
  P.one 13 4 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs eren) (P.bs eben) erno ebno
theorem bad13_6_17 (ebgn : P.b 6 13) (ebgr : P.b 6 17) (ergn : P.r 6 13) (ergr : P.r 6 17) : False :=
  P.one 6 13 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ergn ebgn ergr ebgr
theorem bad6_13_17 (ebgn : P.b 6 13) (ebnr : P.b 13 17) (ergn : P.r 6 13) (ernr : P.r 13 17) : False :=
  P.one 13 6 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ergn) (P.bs ebgn) ernr ebnr
theorem bad13_6_16 (ebgn : P.b 6 13) (ebgq : P.b 6 16) (ergn : P.r 6 13) (ergq : P.r 6 16) : False :=
  P.one 6 13 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ergn ebgn ergq ebgq
theorem bad6_13_16 (ebgn : P.b 6 13) (ebnq : P.b 13 16) (ergn : P.r 6 13) (ernq : P.r 13 16) : False :=
  P.one 13 6 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ergn) (P.bs ebgn) ernq ebnq
theorem bad13_6_15 (ebgn : P.b 6 13) (ebgp : P.b 6 15) (ergn : P.r 6 13) (ergp : P.r 6 15) : False :=
  P.one 6 13 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ergn ebgn ergp ebgp
theorem bad6_13_15 (ebgn : P.b 6 13) (ebnp : P.b 13 15) (ergn : P.r 6 13) (ernp : P.r 13 15) : False :=
  P.one 13 6 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ergn) (P.bs ebgn) ernp ebnp
theorem bad13_6_14 (ebgn : P.b 6 13) (ebgo : P.b 6 14) (ergn : P.r 6 13) (ergo : P.r 6 14) : False :=
  P.one 6 13 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ergn ebgn ergo ebgo
theorem bad1_6_13 (ebbg : P.b 1 6) (ebgn : P.b 6 13) (erbg : P.r 1 6) (ergn : P.r 6 13) : False :=
  P.one 6 1 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbg) (P.bs ebbg) ergn ebgn
theorem bad1_11_14 (ebbl : P.b 1 11) (eblo : P.b 11 14) (erbl : P.r 1 11) (erlo : P.r 11 14) : False :=
  P.one 11 1 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbl) (P.bs ebbl) erlo eblo
theorem bad0_13_6 (eban : P.b 0 13) (ebgn : P.b 6 13) (eran : P.r 0 13) (ergn : P.r 6 13) : False :=
  P.one 13 0 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs eran) (P.bs eban) (P.rs ergn) (P.bs ebgn)
theorem bad6_13_14 (ebgn : P.b 6 13) (ebno : P.b 13 14) (ergn : P.r 6 13) (erno : P.r 13 14) : False :=
  P.one 13 6 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ergn) (P.bs ebgn) erno ebno
theorem bad13_10_17 (ebkn : P.b 10 13) (ebkr : P.b 10 17) (erkn : P.r 10 13) (erkr : P.r 10 17) : False :=
  P.one 10 13 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erkn ebkn erkr ebkr
theorem bad10_13_17 (ebkn : P.b 10 13) (ebnr : P.b 13 17) (erkn : P.r 10 13) (ernr : P.r 13 17) : False :=
  P.one 13 10 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erkn) (P.bs ebkn) ernr ebnr
theorem bad13_10_16 (ebkn : P.b 10 13) (ebkq : P.b 10 16) (erkn : P.r 10 13) (erkq : P.r 10 16) : False :=
  P.one 10 13 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erkn ebkn erkq ebkq
theorem bad10_13_16 (ebkn : P.b 10 13) (ebnq : P.b 13 16) (erkn : P.r 10 13) (ernq : P.r 13 16) : False :=
  P.one 13 10 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erkn) (P.bs ebkn) ernq ebnq
theorem bad13_10_15 (ebkn : P.b 10 13) (ebkp : P.b 10 15) (erkn : P.r 10 13) (erkp : P.r 10 15) : False :=
  P.one 10 13 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erkn ebkn erkp ebkp
theorem bad10_13_15 (ebkn : P.b 10 13) (ebnp : P.b 13 15) (erkn : P.r 10 13) (ernp : P.r 13 15) : False :=
  P.one 13 10 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erkn) (P.bs ebkn) ernp ebnp
theorem bad1_10_13 (ebbk : P.b 1 10) (ebkn : P.b 10 13) (erbk : P.r 1 10) (erkn : P.r 10 13) : False :=
  P.one 10 1 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbk) (P.bs ebbk) erkn ebkn
theorem bad13_10_14 (ebkn : P.b 10 13) (ebko : P.b 10 14) (erkn : P.r 10 13) (erko : P.r 10 14) : False :=
  P.one 10 13 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erkn ebkn erko ebko
theorem bad0_13_10 (eban : P.b 0 13) (ebkn : P.b 10 13) (eran : P.r 0 13) (erkn : P.r 10 13) : False :=
  P.one 13 0 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs eran) (P.bs eban) (P.rs erkn) (P.bs ebkn)
theorem bad10_13_14 (ebkn : P.b 10 13) (ebno : P.b 13 14) (erkn : P.r 10 13) (erno : P.r 13 14) : False :=
  P.one 13 10 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erkn) (P.bs ebkn) erno ebno
theorem bad14_13_17 (ebno : P.b 13 14) (ebnr : P.b 13 17) (erno : P.r 13 14) (ernr : P.r 13 17) : False :=
  P.one 13 14 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erno ebno ernr ebnr
theorem bad13_14_17 (ebno : P.b 13 14) (ebor : P.b 14 17) (erno : P.r 13 14) (eror : P.r 14 17) : False :=
  P.one 14 13 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erno) (P.bs ebno) eror ebor
theorem bad14_13_16 (ebno : P.b 13 14) (ebnq : P.b 13 16) (erno : P.r 13 14) (ernq : P.r 13 16) : False :=
  P.one 13 14 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erno ebno ernq ebnq
theorem bad13_14_16 (ebno : P.b 13 14) (eboq : P.b 14 16) (erno : P.r 13 14) (eroq : P.r 14 16) : False :=
  P.one 14 13 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erno) (P.bs ebno) eroq eboq
theorem bad14_13_15 (ebno : P.b 13 14) (ebnp : P.b 13 15) (erno : P.r 13 14) (ernp : P.r 13 15) : False :=
  P.one 13 14 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erno ebno ernp ebnp
theorem bad13_14_15 (ebno : P.b 13 14) (ebop : P.b 14 15) (erno : P.r 13 14) (erop : P.r 14 15) : False :=
  P.one 14 13 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erno) (P.bs ebno) erop ebop
theorem bad15_13_17 (ebnp : P.b 13 15) (ebnr : P.b 13 17) (ernp : P.r 13 15) (ernr : P.r 13 17) : False :=
  P.one 13 15 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ernp ebnp ernr ebnr
theorem bad13_15_17 (ebnp : P.b 13 15) (ebpr : P.b 15 17) (ernp : P.r 13 15) (erpr : P.r 15 17) : False :=
  P.one 15 13 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ernp) (P.bs ebnp) erpr ebpr
theorem bad15_13_16 (ebnp : P.b 13 15) (ebnq : P.b 13 16) (ernp : P.r 13 15) (ernq : P.r 13 16) : False :=
  P.one 13 15 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ernp ebnp ernq ebnq
theorem bad13_15_16 (ebnp : P.b 13 15) (ebpq : P.b 15 16) (ernp : P.r 13 15) (erpq : P.r 15 16) : False :=
  P.one 15 13 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ernp) (P.bs ebnp) erpq ebpq
theorem bad13_15_14 (ebnp : P.b 13 15) (ebop : P.b 14 15) (ernp : P.r 13 15) (erop : P.r 14 15) : False :=
  P.one 15 13 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ernp) (P.bs ebnp) (P.rs erop) (P.bs ebop)
theorem bad16_13_17 (ebnq : P.b 13 16) (ebnr : P.b 13 17) (ernq : P.r 13 16) (ernr : P.r 13 17) : False :=
  P.one 13 16 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ernq ebnq ernr ebnr
theorem bad13_16_17 (ebnq : P.b 13 16) (ebqr : P.b 16 17) (ernq : P.r 13 16) (erqr : P.r 16 17) : False :=
  P.one 16 13 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ernq) (P.bs ebnq) erqr ebqr
theorem bad13_16_15 (ebnq : P.b 13 16) (ebpq : P.b 15 16) (ernq : P.r 13 16) (erpq : P.r 15 16) : False :=
  P.one 16 13 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ernq) (P.bs ebnq) (P.rs erpq) (P.bs ebpq)
theorem bad13_16_14 (ebnq : P.b 13 16) (eboq : P.b 14 16) (ernq : P.r 13 16) (eroq : P.r 14 16) : False :=
  P.one 16 13 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ernq) (P.bs ebnq) (P.rs eroq) (P.bs eboq)
theorem bad13_17_16 (ebnr : P.b 13 17) (ebqr : P.b 16 17) (ernr : P.r 13 17) (erqr : P.r 16 17) : False :=
  P.one 17 13 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ernr) (P.bs ebnr) (P.rs erqr) (P.bs ebqr)
theorem bad13_17_15 (ebnr : P.b 13 17) (ebpr : P.b 15 17) (ernr : P.r 13 17) (erpr : P.r 15 17) : False :=
  P.one 17 13 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ernr) (P.bs ebnr) (P.rs erpr) (P.bs ebpr)
theorem bad13_17_14 (ebnr : P.b 13 17) (ebor : P.b 14 17) (ernr : P.r 13 17) (eror : P.r 14 17) : False :=
  P.one 17 13 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ernr) (P.bs ebnr) (P.rs eror) (P.bs ebor)
theorem star13
    (h0 : P.r 0 13 → P.b 0 13 → False)
    (h1 : P.r 1 13 → P.b 1 13 → False)
    (h2 : P.r 2 13 → P.b 2 13 → False)
    (h3 : P.r 3 13 → P.b 3 13 → False)
    (h4 : P.r 4 13 → P.b 4 13 → False)
    (h5 : P.r 5 13 → P.b 5 13 → False)
    (h6 : P.r 6 13 → P.b 6 13 → False)
    (h7 : P.r 7 13 → P.b 7 13 → False)
    (h8 : P.r 8 13 → P.b 8 13 → False)
    (h9 : P.r 9 13 → P.b 9 13 → False)
    (h10 : P.r 10 13 → P.b 10 13 → False)
    (h11 : P.r 11 13 → P.b 11 13 → False)
    (h12 : P.r 12 13 → P.b 12 13 → False)
    (h14 : P.r 13 14 → P.b 13 14 → False)
    (h15 : P.r 13 15 → P.b 13 15 → False)
    (h16 : P.r 13 16 → P.b 13 16 → False)
    (h17 : P.r 13 17 → P.b 13 17 → False) : False := by
  obtain ⟨j,hi,ne,r,b⟩ := P.matched 13 (by decide)
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 := by omega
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
  · exact h14 r b
  · exact h15 r b
  · exact h16 r b
  · exact h17 r b
theorem fork1_3 (l : P.r 1 3 → False) (r : P.b 1 3 → False) : False :=
  (P.casesAt 1 3 (by decide) (by decide) (by decide)).elim l r
theorem fork3_5 (l : P.r 3 5 → False) (r : P.b 3 5 → False) : False :=
  (P.casesAt 3 5 (by decide) (by decide) (by decide)).elim l r
theorem fork1_5 (l : P.r 1 5 → False) (r : P.b 1 5 → False) : False :=
  (P.casesAt 1 5 (by decide) (by decide) (by decide)).elim l r
theorem fork5_7 (l : P.r 5 7 → False) (r : P.b 5 7 → False) : False :=
  (P.casesAt 5 7 (by decide) (by decide) (by decide)).elim l r
theorem fork3_7 (l : P.r 3 7 → False) (r : P.b 3 7 → False) : False :=
  (P.casesAt 3 7 (by decide) (by decide) (by decide)).elim l r
theorem fork1_7 (l : P.r 1 7 → False) (r : P.b 1 7 → False) : False :=
  (P.casesAt 1 7 (by decide) (by decide) (by decide)).elim l r
theorem fork5_9 (l : P.r 5 9 → False) (r : P.b 5 9 → False) : False :=
  (P.casesAt 5 9 (by decide) (by decide) (by decide)).elim l r
theorem fork3_9 (l : P.r 3 9 → False) (r : P.b 3 9 → False) : False :=
  (P.casesAt 3 9 (by decide) (by decide) (by decide)).elim l r
theorem fork1_9 (l : P.r 1 9 → False) (r : P.b 1 9 → False) : False :=
  (P.casesAt 1 9 (by decide) (by decide) (by decide)).elim l r
theorem fork7_11 (l : P.r 7 11 → False) (r : P.b 7 11 → False) : False :=
  (P.casesAt 7 11 (by decide) (by decide) (by decide)).elim l r
theorem fork5_11 (l : P.r 5 11 → False) (r : P.b 5 11 → False) : False :=
  (P.casesAt 5 11 (by decide) (by decide) (by decide)).elim l r
theorem fork3_11 (l : P.r 3 11 → False) (r : P.b 3 11 → False) : False :=
  (P.casesAt 3 11 (by decide) (by decide) (by decide)).elim l r
theorem fork1_11 (l : P.r 1 11 → False) (r : P.b 1 11 → False) : False :=
  (P.casesAt 1 11 (by decide) (by decide) (by decide)).elim l r
theorem fork9_12 (l : P.r 9 12 → False) (r : P.b 9 12 → False) : False :=
  (P.casesAt 9 12 (by decide) (by decide) (by decide)).elim l r
theorem fork5_12 (l : P.r 5 12 → False) (r : P.b 5 12 → False) : False :=
  (P.casesAt 5 12 (by decide) (by decide) (by decide)).elim l r
theorem fork3_12 (l : P.r 3 12 → False) (r : P.b 3 12 → False) : False :=
  (P.casesAt 3 12 (by decide) (by decide) (by decide)).elim l r
theorem fork1_12 (l : P.r 1 12 → False) (r : P.b 1 12 → False) : False :=
  (P.casesAt 1 12 (by decide) (by decide) (by decide)).elim l r
theorem fork12_13 (l : P.r 12 13 → False) (r : P.b 12 13 → False) : False :=
  (P.casesAt 12 13 (by decide) (by decide) (by decide)).elim l r
theorem fork11_13 (l : P.r 11 13 → False) (r : P.b 11 13 → False) : False :=
  (P.casesAt 11 13 (by decide) (by decide) (by decide)).elim l r
theorem fork9_13 (l : P.r 9 13 → False) (r : P.b 9 13 → False) : False :=
  (P.casesAt 9 13 (by decide) (by decide) (by decide)).elim l r
theorem fork8_13 (l : P.r 8 13 → False) (r : P.b 8 13 → False) : False :=
  (P.casesAt 8 13 (by decide) (by decide) (by decide)).elim l r
theorem fork7_13 (l : P.r 7 13 → False) (r : P.b 7 13 → False) : False :=
  (P.casesAt 7 13 (by decide) (by decide) (by decide)).elim l r
theorem fork5_13 (l : P.r 5 13 → False) (r : P.b 5 13 → False) : False :=
  (P.casesAt 5 13 (by decide) (by decide) (by decide)).elim l r
theorem fork3_13 (l : P.r 3 13 → False) (r : P.b 3 13 → False) : False :=
  (P.casesAt 3 13 (by decide) (by decide) (by decide)).elim l r
theorem fork1_13 (l : P.r 1 13 → False) (r : P.b 1 13 → False) : False :=
  (P.casesAt 1 13 (by decide) (by decide) (by decide)).elim l r
theorem deg13_0_1_2_4_6_8 (eban : P.b 0 13) (ebbn : P.b 1 13) (ebcn : P.b 2 13) (eben : P.b 4 13) (ebgn : P.b 6 13) (ebin : P.b 8 13) : False :=
  forbid6 P 13 0 1 2 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs eban) (P.bs ebbn) (P.bs ebcn) (P.bs eben) (P.bs ebgn) (P.bs ebin)
theorem deg13_0_2_3_4_6_8 (eban : P.b 0 13) (ebcn : P.b 2 13) (ebdn : P.b 3 13) (eben : P.b 4 13) (ebgn : P.b 6 13) (ebin : P.b 8 13) : False :=
  forbid6 P 13 0 2 3 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs eban) (P.bs ebcn) (P.bs ebdn) (P.bs eben) (P.bs ebgn) (P.bs ebin)
theorem deg13_0_2_4_5_6_8 (eban : P.b 0 13) (ebcn : P.b 2 13) (eben : P.b 4 13) (ebfn : P.b 5 13) (ebgn : P.b 6 13) (ebin : P.b 8 13) : False :=
  forbid6 P 13 0 2 4 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs eban) (P.bs ebcn) (P.bs eben) (P.bs ebfn) (P.bs ebgn) (P.bs ebin)
theorem deg13_0_2_4_6_7_8 (eban : P.b 0 13) (ebcn : P.b 2 13) (eben : P.b 4 13) (ebgn : P.b 6 13) (ebhn : P.b 7 13) (ebin : P.b 8 13) : False :=
  forbid6 P 13 0 2 4 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs eban) (P.bs ebcn) (P.bs eben) (P.bs ebgn) (P.bs ebhn) (P.bs ebin)
theorem deg13_0_2_4_6_8_9 (eban : P.b 0 13) (ebcn : P.b 2 13) (eben : P.b 4 13) (ebgn : P.b 6 13) (ebin : P.b 8 13) (ebjn : P.b 9 13) : False :=
  forbid6 P 13 0 2 4 6 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs eban) (P.bs ebcn) (P.bs eben) (P.bs ebgn) (P.bs ebin) (P.bs ebjn)
theorem deg13_0_2_4_6_8_11 (eban : P.b 0 13) (ebcn : P.b 2 13) (eben : P.b 4 13) (ebgn : P.b 6 13) (ebin : P.b 8 13) (ebln : P.b 11 13) : False :=
  forbid6 P 13 0 2 4 6 8 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs eban) (P.bs ebcn) (P.bs eben) (P.bs ebgn) (P.bs ebin) (P.bs ebln)
theorem deg13_0_2_4_6_8_12 (eban : P.b 0 13) (ebcn : P.b 2 13) (eben : P.b 4 13) (ebgn : P.b 6 13) (ebin : P.b 8 13) (ebmn : P.b 12 13) : False :=
  forbid6 P 13 0 2 4 6 8 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs eban) (P.bs ebcn) (P.bs eben) (P.bs ebgn) (P.bs ebin) (P.bs ebmn)
theorem deg17_0_2_4_6_10_11 (ebar : P.b 0 17) (ebcr : P.b 2 17) (eber : P.b 4 17) (ebgr : P.b 6 17) (ebkr : P.b 10 17) (eblr : P.b 11 17) : False :=
  forbid6 P 17 0 2 4 6 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebcr) (P.bs eber) (P.bs ebgr) (P.bs ebkr) (P.bs eblr)
theorem deg17_0_2_4_8_10_11 (ebar : P.b 0 17) (ebcr : P.b 2 17) (eber : P.b 4 17) (ebir : P.b 8 17) (ebkr : P.b 10 17) (eblr : P.b 11 17) : False :=
  forbid6 P 17 0 2 4 8 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebcr) (P.bs eber) (P.bs ebir) (P.bs ebkr) (P.bs eblr)
theorem deg16_0_2_4_6_10_11 (ebaq : P.b 0 16) (ebcq : P.b 2 16) (ebeq : P.b 4 16) (ebgq : P.b 6 16) (ebkq : P.b 10 16) (eblq : P.b 11 16) : False :=
  forbid6 P 16 0 2 4 6 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebcq) (P.bs ebeq) (P.bs ebgq) (P.bs ebkq) (P.bs eblq)
theorem deg17_2_4_6_8_10_11 (ebcr : P.b 2 17) (eber : P.b 4 17) (ebgr : P.b 6 17) (ebir : P.b 8 17) (ebkr : P.b 10 17) (eblr : P.b 11 17) : False :=
  forbid6 P 17 2 4 6 8 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebcr) (P.bs eber) (P.bs ebgr) (P.bs ebir) (P.bs ebkr) (P.bs eblr)
theorem deg17_2_4_8_10_11_12 (ebcr : P.b 2 17) (eber : P.b 4 17) (ebir : P.b 8 17) (ebkr : P.b 10 17) (eblr : P.b 11 17) (ebmr : P.b 12 17) : False :=
  forbid6 P 17 2 4 8 10 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebcr) (P.bs eber) (P.bs ebir) (P.bs ebkr) (P.bs eblr) (P.bs ebmr)
theorem deg17_2_6_8_10_11_12 (ebcr : P.b 2 17) (ebgr : P.b 6 17) (ebir : P.b 8 17) (ebkr : P.b 10 17) (eblr : P.b 11 17) (ebmr : P.b 12 17) : False :=
  forbid6 P 17 2 6 8 10 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebcr) (P.bs ebgr) (P.bs ebir) (P.bs ebkr) (P.bs eblr) (P.bs ebmr)
theorem deg17_4_6_8_10_11_12 (eber : P.b 4 17) (ebgr : P.b 6 17) (ebir : P.b 8 17) (ebkr : P.b 10 17) (eblr : P.b 11 17) (ebmr : P.b 12 17) : False :=
  forbid6 P 17 4 6 8 10 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs eber) (P.bs ebgr) (P.bs ebir) (P.bs ebkr) (P.bs eblr) (P.bs ebmr)
theorem deg17_2_4_6_8_11_12 (ebcr : P.b 2 17) (eber : P.b 4 17) (ebgr : P.b 6 17) (ebir : P.b 8 17) (eblr : P.b 11 17) (ebmr : P.b 12 17) : False :=
  forbid6 P 17 2 4 6 8 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebcr) (P.bs eber) (P.bs ebgr) (P.bs ebir) (P.bs eblr) (P.bs ebmr)
theorem deg15_2_4_6_8_10_11 (ebcp : P.b 2 15) (ebep : P.b 4 15) (ebgp : P.b 6 15) (ebip : P.b 8 15) (ebkp : P.b 10 15) (eblp : P.b 11 15) : False :=
  forbid6 P 15 2 4 6 8 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebcp) (P.bs ebep) (P.bs ebgp) (P.bs ebip) (P.bs ebkp) (P.bs eblp)
theorem star11
    (h0 : P.r 0 11 → P.b 0 11 → False)
    (h1 : P.r 1 11 → P.b 1 11 → False)
    (h2 : P.r 2 11 → P.b 2 11 → False)
    (h3 : P.r 3 11 → P.b 3 11 → False)
    (h4 : P.r 4 11 → P.b 4 11 → False)
    (h5 : P.r 5 11 → P.b 5 11 → False)
    (h6 : P.r 6 11 → P.b 6 11 → False)
    (h7 : P.r 7 11 → P.b 7 11 → False)
    (h8 : P.r 8 11 → P.b 8 11 → False)
    (h9 : P.r 9 11 → P.b 9 11 → False)
    (h10 : P.r 10 11 → P.b 10 11 → False)
    (h12 : P.r 11 12 → P.b 11 12 → False)
    (h13 : P.r 11 13 → P.b 11 13 → False)
    (h14 : P.r 11 14 → P.b 11 14 → False)
    (h15 : P.r 11 15 → P.b 11 15 → False)
    (h16 : P.r 11 16 → P.b 11 16 → False)
    (h17 : P.r 11 17 → P.b 11 17 → False) : False := by
  obtain ⟨j,hi,ne,r,b⟩ := P.matched 11 (by decide)
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 := by omega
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
  · exact h12 r b
  · exact h13 r b
  · exact h14 r b
  · exact h15 r b
  · exact h16 r b
  · exact h17 r b
theorem deg14_2_4_6_8_10_11 (ebco : P.b 2 14) (ebeo : P.b 4 14) (ebgo : P.b 6 14) (ebio : P.b 8 14) (ebko : P.b 10 14) (eblo : P.b 11 14) : False :=
  forbid6 P 14 2 4 6 8 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebco) (P.bs ebeo) (P.bs ebgo) (P.bs ebio) (P.bs ebko) (P.bs eblo)
theorem deg16_0_2_4_6_8_11 (ebaq : P.b 0 16) (ebcq : P.b 2 16) (ebeq : P.b 4 16) (ebgq : P.b 6 16) (ebiq : P.b 8 16) (eblq : P.b 11 16) : False :=
  forbid6 P 16 0 2 4 6 8 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebcq) (P.bs ebeq) (P.bs ebgq) (P.bs ebiq) (P.bs eblq)
theorem deg15_0_2_4_6_8_11 (ebap : P.b 0 15) (ebcp : P.b 2 15) (ebep : P.b 4 15) (ebgp : P.b 6 15) (ebip : P.b 8 15) (eblp : P.b 11 15) : False :=
  forbid6 P 15 0 2 4 6 8 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebap) (P.bs ebcp) (P.bs ebep) (P.bs ebgp) (P.bs ebip) (P.bs eblp)
theorem deg14_0_2_4_6_8_11 (ebao : P.b 0 14) (ebco : P.b 2 14) (ebeo : P.b 4 14) (ebgo : P.b 6 14) (ebio : P.b 8 14) (eblo : P.b 11 14) : False :=
  forbid6 P 14 0 2 4 6 8 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebao) (P.bs ebco) (P.bs ebeo) (P.bs ebgo) (P.bs ebio) (P.bs eblo)
theorem deg17_0_6_8_10_11_12 (ebar : P.b 0 17) (ebgr : P.b 6 17) (ebir : P.b 8 17) (ebkr : P.b 10 17) (eblr : P.b 11 17) (ebmr : P.b 12 17) : False :=
  forbid6 P 17 0 6 8 10 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebgr) (P.bs ebir) (P.bs ebkr) (P.bs eblr) (P.bs ebmr)
theorem deg17_0_2_8_10_11_12 (ebar : P.b 0 17) (ebcr : P.b 2 17) (ebir : P.b 8 17) (ebkr : P.b 10 17) (eblr : P.b 11 17) (ebmr : P.b 12 17) : False :=
  forbid6 P 17 0 2 8 10 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebcr) (P.bs ebir) (P.bs ebkr) (P.bs eblr) (P.bs ebmr)
theorem deg17_0_2_6_8_11_12 (ebar : P.b 0 17) (ebcr : P.b 2 17) (ebgr : P.b 6 17) (ebir : P.b 8 17) (eblr : P.b 11 17) (ebmr : P.b 12 17) : False :=
  forbid6 P 17 0 2 6 8 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebcr) (P.bs ebgr) (P.bs ebir) (P.bs eblr) (P.bs ebmr)
theorem deg17_0_4_6_8_11_12 (ebar : P.b 0 17) (eber : P.b 4 17) (ebgr : P.b 6 17) (ebir : P.b 8 17) (eblr : P.b 11 17) (ebmr : P.b 12 17) : False :=
  forbid6 P 17 0 4 6 8 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs eber) (P.bs ebgr) (P.bs ebir) (P.bs eblr) (P.bs ebmr)
theorem deg17_0_4_8_10_11_12 (ebar : P.b 0 17) (eber : P.b 4 17) (ebir : P.b 8 17) (ebkr : P.b 10 17) (eblr : P.b 11 17) (ebmr : P.b 12 17) : False :=
  forbid6 P 17 0 4 8 10 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs eber) (P.bs ebir) (P.bs ebkr) (P.bs eblr) (P.bs ebmr)
theorem deg17_0_2_4_8_11_12 (ebar : P.b 0 17) (ebcr : P.b 2 17) (eber : P.b 4 17) (ebir : P.b 8 17) (eblr : P.b 11 17) (ebmr : P.b 12 17) : False :=
  forbid6 P 17 0 2 4 8 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebcr) (P.bs eber) (P.bs ebir) (P.bs eblr) (P.bs ebmr)
theorem bad1_10_3 (ebbk : P.b 1 10) (ebdk : P.b 3 10) (erbk : P.r 1 10) (erdk : P.r 3 10) : False :=
  P.one 10 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbk) (P.bs ebbk) (P.rs erdk) (P.bs ebdk)
theorem bad5_9_7 (ebfj : P.b 5 9) (ebhj : P.b 7 9) (erfj : P.r 5 9) (erhj : P.r 7 9) : False :=
  P.one 9 5 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erfj) (P.bs ebfj) (P.rs erhj) (P.bs ebhj)
theorem deg14_0_2_4_6_7_8 (ebao : P.b 0 14) (ebco : P.b 2 14) (ebeo : P.b 4 14) (ebgo : P.b 6 14) (ebho : P.b 7 14) (ebio : P.b 8 14) : False :=
  forbid6 P 14 0 2 4 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebao) (P.bs ebco) (P.bs ebeo) (P.bs ebgo) (P.bs ebho) (P.bs ebio)
theorem deg15_0_2_4_6_7_8 (ebap : P.b 0 15) (ebcp : P.b 2 15) (ebep : P.b 4 15) (ebgp : P.b 6 15) (ebhp : P.b 7 15) (ebip : P.b 8 15) : False :=
  forbid6 P 15 0 2 4 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebap) (P.bs ebcp) (P.bs ebep) (P.bs ebgp) (P.bs ebhp) (P.bs ebip)
theorem deg16_0_2_4_6_7_8 (ebaq : P.b 0 16) (ebcq : P.b 2 16) (ebeq : P.b 4 16) (ebgq : P.b 6 16) (ebhq : P.b 7 16) (ebiq : P.b 8 16) : False :=
  forbid6 P 16 0 2 4 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebcq) (P.bs ebeq) (P.bs ebgq) (P.bs ebhq) (P.bs ebiq)
theorem deg17_0_2_4_6_7_8 (ebar : P.b 0 17) (ebcr : P.b 2 17) (eber : P.b 4 17) (ebgr : P.b 6 17) (ebhr : P.b 7 17) (ebir : P.b 8 17) : False :=
  forbid6 P 17 0 2 4 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebcr) (P.bs eber) (P.bs ebgr) (P.bs ebhr) (P.bs ebir)
theorem deg14_0_2_3_4_6_8 (ebao : P.b 0 14) (ebco : P.b 2 14) (ebdo : P.b 3 14) (ebeo : P.b 4 14) (ebgo : P.b 6 14) (ebio : P.b 8 14) : False :=
  forbid6 P 14 0 2 3 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebao) (P.bs ebco) (P.bs ebdo) (P.bs ebeo) (P.bs ebgo) (P.bs ebio)
theorem deg15_0_2_3_4_6_8 (ebap : P.b 0 15) (ebcp : P.b 2 15) (ebdp : P.b 3 15) (ebep : P.b 4 15) (ebgp : P.b 6 15) (ebip : P.b 8 15) : False :=
  forbid6 P 15 0 2 3 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebap) (P.bs ebcp) (P.bs ebdp) (P.bs ebep) (P.bs ebgp) (P.bs ebip)
theorem deg16_0_2_3_4_6_8 (ebaq : P.b 0 16) (ebcq : P.b 2 16) (ebdq : P.b 3 16) (ebeq : P.b 4 16) (ebgq : P.b 6 16) (ebiq : P.b 8 16) : False :=
  forbid6 P 16 0 2 3 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebcq) (P.bs ebdq) (P.bs ebeq) (P.bs ebgq) (P.bs ebiq)
theorem deg17_0_2_3_4_6_8 (ebar : P.b 0 17) (ebcr : P.b 2 17) (ebdr : P.b 3 17) (eber : P.b 4 17) (ebgr : P.b 6 17) (ebir : P.b 8 17) : False :=
  forbid6 P 17 0 2 3 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebcr) (P.bs ebdr) (P.bs eber) (P.bs ebgr) (P.bs ebir)
theorem bad3_10_7 (ebdk : P.b 3 10) (ebhk : P.b 7 10) (erdk : P.r 3 10) (erhk : P.r 7 10) : False :=
  P.one 10 3 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdk) (P.bs ebdk) (P.rs erhk) (P.bs ebhk)
theorem deg14_0_1_2_4_6_8 (ebao : P.b 0 14) (ebbo : P.b 1 14) (ebco : P.b 2 14) (ebeo : P.b 4 14) (ebgo : P.b 6 14) (ebio : P.b 8 14) : False :=
  forbid6 P 14 0 1 2 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebao) (P.bs ebbo) (P.bs ebco) (P.bs ebeo) (P.bs ebgo) (P.bs ebio)
theorem deg15_0_1_2_4_6_8 (ebap : P.b 0 15) (ebbp : P.b 1 15) (ebcp : P.b 2 15) (ebep : P.b 4 15) (ebgp : P.b 6 15) (ebip : P.b 8 15) : False :=
  forbid6 P 15 0 1 2 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebap) (P.bs ebbp) (P.bs ebcp) (P.bs ebep) (P.bs ebgp) (P.bs ebip)
theorem deg16_0_1_2_4_6_8 (ebaq : P.b 0 16) (ebbq : P.b 1 16) (ebcq : P.b 2 16) (ebeq : P.b 4 16) (ebgq : P.b 6 16) (ebiq : P.b 8 16) : False :=
  forbid6 P 16 0 1 2 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebbq) (P.bs ebcq) (P.bs ebeq) (P.bs ebgq) (P.bs ebiq)
theorem deg17_0_1_2_4_6_8 (ebar : P.b 0 17) (ebbr : P.b 1 17) (ebcr : P.b 2 17) (eber : P.b 4 17) (ebgr : P.b 6 17) (ebir : P.b 8 17) : False :=
  forbid6 P 17 0 1 2 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebbr) (P.bs ebcr) (P.bs eber) (P.bs ebgr) (P.bs ebir)
theorem bad5_10_7 (ebfk : P.b 5 10) (ebhk : P.b 7 10) (erfk : P.r 5 10) (erhk : P.r 7 10) : False :=
  P.one 10 5 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erfk) (P.bs ebfk) (P.rs erhk) (P.bs ebhk)
theorem bad1_10_5 (ebbk : P.b 1 10) (ebfk : P.b 5 10) (erbk : P.r 1 10) (erfk : P.r 5 10) : False :=
  P.one 10 1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbk) (P.bs ebbk) (P.rs erfk) (P.bs ebfk)
theorem bad1_9_7 (ebbj : P.b 1 9) (ebhj : P.b 7 9) (erbj : P.r 1 9) (erhj : P.r 7 9) : False :=
  P.one 9 1 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbj) (P.bs ebbj) (P.rs erhj) (P.bs ebhj)
theorem bad1_10_7 (ebbk : P.b 1 10) (ebhk : P.b 7 10) (erbk : P.r 1 10) (erhk : P.r 7 10) : False :=
  P.one 10 1 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbk) (P.bs ebbk) (P.rs erhk) (P.bs ebhk)
theorem deg14_0_2_4_5_6_8 (ebao : P.b 0 14) (ebco : P.b 2 14) (ebeo : P.b 4 14) (ebfo : P.b 5 14) (ebgo : P.b 6 14) (ebio : P.b 8 14) : False :=
  forbid6 P 14 0 2 4 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebao) (P.bs ebco) (P.bs ebeo) (P.bs ebfo) (P.bs ebgo) (P.bs ebio)
theorem deg15_0_2_4_5_6_8 (ebap : P.b 0 15) (ebcp : P.b 2 15) (ebep : P.b 4 15) (ebfp : P.b 5 15) (ebgp : P.b 6 15) (ebip : P.b 8 15) : False :=
  forbid6 P 15 0 2 4 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebap) (P.bs ebcp) (P.bs ebep) (P.bs ebfp) (P.bs ebgp) (P.bs ebip)
theorem deg16_0_2_4_5_6_8 (ebaq : P.b 0 16) (ebcq : P.b 2 16) (ebeq : P.b 4 16) (ebfq : P.b 5 16) (ebgq : P.b 6 16) (ebiq : P.b 8 16) : False :=
  forbid6 P 16 0 2 4 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebcq) (P.bs ebeq) (P.bs ebfq) (P.bs ebgq) (P.bs ebiq)
theorem deg17_0_2_4_5_6_8 (ebar : P.b 0 17) (ebcr : P.b 2 17) (eber : P.b 4 17) (ebfr : P.b 5 17) (ebgr : P.b 6 17) (ebir : P.b 8 17) : False :=
  forbid6 P 17 0 2 4 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebcr) (P.bs eber) (P.bs ebfr) (P.bs ebgr) (P.bs ebir)
theorem bad3_10_5 (ebdk : P.b 3 10) (ebfk : P.b 5 10) (erdk : P.r 3 10) (erfk : P.r 5 10) : False :=
  P.one 10 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdk) (P.bs ebdk) (P.rs erfk) (P.bs ebfk)
theorem deg15_0_2_4_6_10_11 (ebap : P.b 0 15) (ebcp : P.b 2 15) (ebep : P.b 4 15) (ebgp : P.b 6 15) (ebkp : P.b 10 15) (eblp : P.b 11 15) : False :=
  forbid6 P 15 0 2 4 6 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebap) (P.bs ebcp) (P.bs ebep) (P.bs ebgp) (P.bs ebkp) (P.bs eblp)
theorem deg14_0_2_4_6_10_11 (ebao : P.b 0 14) (ebco : P.b 2 14) (ebeo : P.b 4 14) (ebgo : P.b 6 14) (ebko : P.b 10 14) (eblo : P.b 11 14) : False :=
  forbid6 P 14 0 2 4 6 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebao) (P.bs ebco) (P.bs ebeo) (P.bs ebgo) (P.bs ebko) (P.bs eblo)
theorem deg15_0_2_4_8_10_11 (ebap : P.b 0 15) (ebcp : P.b 2 15) (ebep : P.b 4 15) (ebip : P.b 8 15) (ebkp : P.b 10 15) (eblp : P.b 11 15) : False :=
  forbid6 P 15 0 2 4 8 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebap) (P.bs ebcp) (P.bs ebep) (P.bs ebip) (P.bs ebkp) (P.bs eblp)
theorem deg14_0_2_4_8_10_11 (ebao : P.b 0 14) (ebco : P.b 2 14) (ebeo : P.b 4 14) (ebio : P.b 8 14) (ebko : P.b 10 14) (eblo : P.b 11 14) : False :=
  forbid6 P 14 0 2 4 8 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebao) (P.bs ebco) (P.bs ebeo) (P.bs ebio) (P.bs ebko) (P.bs eblo)
theorem deg16_2_4_6_8_11_12 (ebcq : P.b 2 16) (ebeq : P.b 4 16) (ebgq : P.b 6 16) (ebiq : P.b 8 16) (eblq : P.b 11 16) (ebmq : P.b 12 16) : False :=
  forbid6 P 16 2 4 6 8 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebcq) (P.bs ebeq) (P.bs ebgq) (P.bs ebiq) (P.bs eblq) (P.bs ebmq)
theorem deg14_0_2_6_8_10_11 (ebao : P.b 0 14) (ebco : P.b 2 14) (ebgo : P.b 6 14) (ebio : P.b 8 14) (ebko : P.b 10 14) (eblo : P.b 11 14) : False :=
  forbid6 P 14 0 2 6 8 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebao) (P.bs ebco) (P.bs ebgo) (P.bs ebio) (P.bs ebko) (P.bs eblo)
theorem deg17_0_2_4_6_8_9 (ebar : P.b 0 17) (ebcr : P.b 2 17) (eber : P.b 4 17) (ebgr : P.b 6 17) (ebir : P.b 8 17) (ebjr : P.b 9 17) : False :=
  forbid6 P 17 0 2 4 6 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebcr) (P.bs eber) (P.bs ebgr) (P.bs ebir) (P.bs ebjr)
theorem deg16_0_2_4_6_8_9 (ebaq : P.b 0 16) (ebcq : P.b 2 16) (ebeq : P.b 4 16) (ebgq : P.b 6 16) (ebiq : P.b 8 16) (ebjq : P.b 9 16) : False :=
  forbid6 P 16 0 2 4 6 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebcq) (P.bs ebeq) (P.bs ebgq) (P.bs ebiq) (P.bs ebjq)
theorem deg17_1_3_5_7_9_12 (ebbr : P.b 1 17) (ebdr : P.b 3 17) (ebfr : P.b 5 17) (ebhr : P.b 7 17) (ebjr : P.b 9 17) (ebmr : P.b 12 17) : False :=
  forbid6 P 17 1 3 5 7 9 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebbr) (P.bs ebdr) (P.bs ebfr) (P.bs ebhr) (P.bs ebjr) (P.bs ebmr)
theorem fork0_10 (l : P.r 0 10 → False) (r : P.b 0 10 → False) : False :=
  (P.casesAt 0 10 (by decide) (by decide) (by decide)).elim l r
theorem deg17_1_3_5_7_9_10 (ebbr : P.b 1 17) (ebdr : P.b 3 17) (ebfr : P.b 5 17) (ebhr : P.b 7 17) (ebjr : P.b 9 17) (ebkr : P.b 10 17) : False :=
  forbid6 P 17 1 3 5 7 9 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebbr) (P.bs ebdr) (P.bs ebfr) (P.bs ebhr) (P.bs ebjr) (P.bs ebkr)
theorem deg16_1_3_5_7_9_10 (ebbq : P.b 1 16) (ebdq : P.b 3 16) (ebfq : P.b 5 16) (ebhq : P.b 7 16) (ebjq : P.b 9 16) (ebkq : P.b 10 16) : False :=
  forbid6 P 16 1 3 5 7 9 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebbq) (P.bs ebdq) (P.bs ebfq) (P.bs ebhq) (P.bs ebjq) (P.bs ebkq)
theorem deg15_0_2_4_6_8_9 (ebap : P.b 0 15) (ebcp : P.b 2 15) (ebep : P.b 4 15) (ebgp : P.b 6 15) (ebip : P.b 8 15) (ebjp : P.b 9 15) : False :=
  forbid6 P 15 0 2 4 6 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebap) (P.bs ebcp) (P.bs ebep) (P.bs ebgp) (P.bs ebip) (P.bs ebjp)
theorem deg17_0_4_6_8_9_10 (ebar : P.b 0 17) (eber : P.b 4 17) (ebgr : P.b 6 17) (ebir : P.b 8 17) (ebjr : P.b 9 17) (ebkr : P.b 10 17) : False :=
  forbid6 P 17 0 4 6 8 9 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs eber) (P.bs ebgr) (P.bs ebir) (P.bs ebjr) (P.bs ebkr)
theorem deg16_1_3_5_7_9_12 (ebbq : P.b 1 16) (ebdq : P.b 3 16) (ebfq : P.b 5 16) (ebhq : P.b 7 16) (ebjq : P.b 9 16) (ebmq : P.b 12 16) : False :=
  forbid6 P 16 1 3 5 7 9 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebbq) (P.bs ebdq) (P.bs ebfq) (P.bs ebhq) (P.bs ebjq) (P.bs ebmq)
theorem deg15_0_4_6_8_9_10 (ebap : P.b 0 15) (ebep : P.b 4 15) (ebgp : P.b 6 15) (ebip : P.b 8 15) (ebjp : P.b 9 15) (ebkp : P.b 10 15) : False :=
  forbid6 P 15 0 4 6 8 9 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebap) (P.bs ebep) (P.bs ebgp) (P.bs ebip) (P.bs ebjp) (P.bs ebkp)
theorem deg16_0_4_6_8_9_11 (ebaq : P.b 0 16) (ebeq : P.b 4 16) (ebgq : P.b 6 16) (ebiq : P.b 8 16) (ebjq : P.b 9 16) (eblq : P.b 11 16) : False :=
  forbid6 P 16 0 4 6 8 9 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebeq) (P.bs ebgq) (P.bs ebiq) (P.bs ebjq) (P.bs eblq)
theorem deg16_0_2_4_8_9_11 (ebaq : P.b 0 16) (ebcq : P.b 2 16) (ebeq : P.b 4 16) (ebiq : P.b 8 16) (ebjq : P.b 9 16) (eblq : P.b 11 16) : False :=
  forbid6 P 16 0 2 4 8 9 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebcq) (P.bs ebeq) (P.bs ebiq) (P.bs ebjq) (P.bs eblq)
theorem deg17_0_4_8_9_10_11 (ebar : P.b 0 17) (eber : P.b 4 17) (ebir : P.b 8 17) (ebjr : P.b 9 17) (ebkr : P.b 10 17) (eblr : P.b 11 17) : False :=
  forbid6 P 17 0 4 8 9 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs eber) (P.bs ebir) (P.bs ebjr) (P.bs ebkr) (P.bs eblr)
theorem deg16_4_6_8_10_11_12 (ebeq : P.b 4 16) (ebgq : P.b 6 16) (ebiq : P.b 8 16) (ebkq : P.b 10 16) (eblq : P.b 11 16) (ebmq : P.b 12 16) : False :=
  forbid6 P 16 4 6 8 10 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebeq) (P.bs ebgq) (P.bs ebiq) (P.bs ebkq) (P.bs eblq) (P.bs ebmq)
theorem bad0_16_10 (ebaq : P.b 0 16) (ebkq : P.b 10 16) (eraq : P.r 0 16) (erkq : P.r 10 16) : False :=
  P.one 16 0 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs eraq) (P.bs ebaq) (P.rs erkq) (P.bs ebkq)
theorem bad0_17_8 (ebar : P.b 0 17) (ebir : P.b 8 17) (erar : P.r 0 17) (erir : P.r 8 17) : False :=
  P.one 17 0 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erar) (P.bs ebar) (P.rs erir) (P.bs ebir)
theorem deg15_0_4_6_8_9_11 (ebap : P.b 0 15) (ebep : P.b 4 15) (ebgp : P.b 6 15) (ebip : P.b 8 15) (ebjp : P.b 9 15) (eblp : P.b 11 15) : False :=
  forbid6 P 15 0 4 6 8 9 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebap) (P.bs ebep) (P.bs ebgp) (P.bs ebip) (P.bs ebjp) (P.bs eblp)
theorem bad0_6_14 (ebag : P.b 0 6) (ebgo : P.b 6 14) (erag : P.r 0 6) (ergo : P.r 6 14) : False :=
  P.one 6 0 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erag) (P.bs ebag) ergo ebgo
theorem bad0_14_6 (ebao : P.b 0 14) (ebgo : P.b 6 14) (erao : P.r 0 14) (ergo : P.r 6 14) : False :=
  P.one 14 0 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erao) (P.bs ebao) (P.rs ergo) (P.bs ebgo)
theorem bad0_4_15 (ebae : P.b 0 4) (ebep : P.b 4 15) (erae : P.r 0 4) (erep : P.r 4 15) : False :=
  P.one 4 0 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erae) (P.bs ebae) erep ebep
theorem bad0_15_4 (ebap : P.b 0 15) (ebep : P.b 4 15) (erap : P.r 0 15) (erep : P.r 4 15) : False :=
  P.one 15 0 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erap) (P.bs ebap) (P.rs erep) (P.bs ebep)
theorem bad4_6_14 (ebeg : P.b 4 6) (ebgo : P.b 6 14) (ereg : P.r 4 6) (ergo : P.r 6 14) : False :=
  P.one 6 4 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ereg) (P.bs ebeg) ergo ebgo
theorem bad2_13_4 (ebcn : P.b 2 13) (eben : P.b 4 13) (ercn : P.r 2 13) (eren : P.r 4 13) : False :=
  P.one 13 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ercn) (P.bs ebcn) (P.rs eren) (P.bs eben)
theorem bad4_14_6 (ebeo : P.b 4 14) (ebgo : P.b 6 14) (ereo : P.r 4 14) (ergo : P.r 6 14) : False :=
  P.one 14 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ereo) (P.bs ebeo) (P.rs ergo) (P.bs ebgo)
theorem bad0_8_14 (ebai : P.b 0 8) (ebio : P.b 8 14) (erai : P.r 0 8) (erio : P.r 8 14) : False :=
  P.one 8 0 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erai) (P.bs ebai) erio ebio
theorem bad0_14_8 (ebao : P.b 0 14) (ebio : P.b 8 14) (erao : P.r 0 14) (erio : P.r 8 14) : False :=
  P.one 14 0 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erao) (P.bs ebao) (P.rs erio) (P.bs ebio)
theorem bad4_8_14 (ebei : P.b 4 8) (ebio : P.b 8 14) (erei : P.r 4 8) (erio : P.r 8 14) : False :=
  P.one 8 4 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erei) (P.bs ebei) erio ebio
theorem bad4_14_8 (ebeo : P.b 4 14) (ebio : P.b 8 14) (ereo : P.r 4 14) (erio : P.r 8 14) : False :=
  P.one 14 4 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ereo) (P.bs ebeo) (P.rs erio) (P.bs ebio)
theorem deg15_0_2_4_6_8_12 (ebap : P.b 0 15) (ebcp : P.b 2 15) (ebep : P.b 4 15) (ebgp : P.b 6 15) (ebip : P.b 8 15) (ebmp : P.b 12 15) : False :=
  forbid6 P 15 0 2 4 6 8 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebap) (P.bs ebcp) (P.bs ebep) (P.bs ebgp) (P.bs ebip) (P.bs ebmp)
theorem bad1_10_14 (ebbk : P.b 1 10) (ebko : P.b 10 14) (erbk : P.r 1 10) (erko : P.r 10 14) : False :=
  P.one 10 1 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbk) (P.bs ebbk) erko ebko
theorem bad1_10_15 (ebbk : P.b 1 10) (ebkp : P.b 10 15) (erbk : P.r 1 10) (erkp : P.r 10 15) : False :=
  P.one 10 1 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbk) (P.bs ebbk) erkp ebkp
theorem bad6_0_14 (ebag : P.b 0 6) (ebao : P.b 0 14) (erag : P.r 0 6) (erao : P.r 0 14) : False :=
  P.one 0 6 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erag ebag erao ebao
theorem bad4_13_6 (eben : P.b 4 13) (ebgn : P.b 6 13) (eren : P.r 4 13) (ergn : P.r 6 13) : False :=
  P.one 13 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs eren) (P.bs eben) (P.rs ergn) (P.bs ebgn)
theorem bad2_0_14 (ebac : P.b 0 2) (ebao : P.b 0 14) (erac : P.r 0 2) (erao : P.r 0 14) : False :=
  P.one 0 2 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erac ebac erao ebao
theorem bad0_14_2 (ebao : P.b 0 14) (ebco : P.b 2 14) (erao : P.r 0 14) (erco : P.r 2 14) : False :=
  P.one 14 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erao) (P.bs ebao) (P.rs erco) (P.bs ebco)
theorem bad6_2_14 (ebcg : P.b 2 6) (ebco : P.b 2 14) (ercg : P.r 2 6) (erco : P.r 2 14) : False :=
  P.one 2 6 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ercg ebcg erco ebco
theorem bad2_14_6 (ebco : P.b 2 14) (ebgo : P.b 6 14) (erco : P.r 2 14) (ergo : P.r 6 14) : False :=
  P.one 14 2 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erco) (P.bs ebco) (P.rs ergo) (P.bs ebgo)
theorem bad0_2_14 (ebac : P.b 0 2) (ebco : P.b 2 14) (erac : P.r 0 2) (erco : P.r 2 14) : False :=
  P.one 2 0 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erac) (P.bs ebac) erco ebco
theorem bad2_6_14 (ebcg : P.b 2 6) (ebgo : P.b 6 14) (ercg : P.r 2 6) (ergo : P.r 6 14) : False :=
  P.one 6 2 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ercg) (P.bs ebcg) ergo ebgo
theorem bad6_8_14 (ebgi : P.b 6 8) (ebio : P.b 8 14) (ergi : P.r 6 8) (erio : P.r 8 14) : False :=
  P.one 8 6 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ergi) (P.bs ebgi) erio ebio
theorem bad6_14_8 (ebgo : P.b 6 14) (ebio : P.b 8 14) (ergo : P.r 6 14) (erio : P.r 8 14) : False :=
  P.one 14 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ergo) (P.bs ebgo) (P.rs erio) (P.bs ebio)
end WildCycles.Table.Fourteen
