import TagsTwelveXI
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Table.Fourteen
variable (P : Desk 18 13 14 5)
theorem bad2_8_14 (ebci : P.b 2 8) (ebio : P.b 8 14) (erci : P.r 2 8) (erio : P.r 8 14) : False :=
  P.one 8 2 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erci) (P.bs ebci) erio ebio
theorem bad2_14_8 (ebco : P.b 2 14) (ebio : P.b 8 14) (erco : P.r 2 14) (erio : P.r 8 14) : False :=
  P.one 14 2 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erco) (P.bs ebco) (P.rs erio) (P.bs ebio)
theorem deg16_0_2_4_6_9_11 (ebaq : P.b 0 16) (ebcq : P.b 2 16) (ebeq : P.b 4 16) (ebgq : P.b 6 16) (ebjq : P.b 9 16) (eblq : P.b 11 16) : False :=
  forbid6 P 16 0 2 4 6 9 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebcq) (P.bs ebeq) (P.bs ebgq) (P.bs ebjq) (P.bs eblq)
theorem bad8_0_14 (ebai : P.b 0 8) (ebao : P.b 0 14) (erai : P.r 0 8) (erao : P.r 0 14) : False :=
  P.one 0 8 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erai ebai erao ebao
theorem bad6_13_8 (ebgn : P.b 6 13) (ebin : P.b 8 13) (ergn : P.r 6 13) (erin : P.r 8 13) : False :=
  P.one 13 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ergn) (P.bs ebgn) (P.rs erin) (P.bs ebin)
theorem bad2_4_15 (ebce : P.b 2 4) (ebep : P.b 4 15) (erce : P.r 2 4) (erep : P.r 4 15) : False :=
  P.one 4 2 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erce) (P.bs ebce) erep ebep
theorem bad2_13_6 (ebcn : P.b 2 13) (ebgn : P.b 6 13) (ercn : P.r 2 13) (ergn : P.r 6 13) : False :=
  P.one 13 2 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ercn) (P.bs ebcn) (P.rs ergn) (P.bs ebgn)
theorem bad2_15_4 (ebcp : P.b 2 15) (ebep : P.b 4 15) (ercp : P.r 2 15) (erep : P.r 4 15) : False :=
  P.one 15 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ercp) (P.bs ebcp) (P.rs erep) (P.bs ebep)
theorem bad4_0_14 (ebae : P.b 0 4) (ebao : P.b 0 14) (erae : P.r 0 4) (erao : P.r 0 14) : False :=
  P.one 0 4 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erae ebae erao ebao
theorem bad0_14_4 (ebao : P.b 0 14) (ebeo : P.b 4 14) (erao : P.r 0 14) (ereo : P.r 4 14) : False :=
  P.one 14 0 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erao) (P.bs ebao) (P.rs ereo) (P.bs ebeo)
theorem bad2_8_15 (ebci : P.b 2 8) (ebip : P.b 8 15) (erci : P.r 2 8) (erip : P.r 8 15) : False :=
  P.one 8 2 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erci) (P.bs ebci) erip ebip
theorem bad2_15_8 (ebcp : P.b 2 15) (ebip : P.b 8 15) (ercp : P.r 2 15) (erip : P.r 8 15) : False :=
  P.one 15 2 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ercp) (P.bs ebcp) (P.rs erip) (P.bs ebip)
theorem bad0_8_16 (ebai : P.b 0 8) (ebiq : P.b 8 16) (erai : P.r 0 8) (eriq : P.r 8 16) : False :=
  P.one 8 0 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erai) (P.bs ebai) eriq ebiq
theorem bad0_16_8 (ebaq : P.b 0 16) (ebiq : P.b 8 16) (eraq : P.r 0 16) (eriq : P.r 8 16) : False :=
  P.one 16 0 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs eraq) (P.bs ebaq) (P.rs eriq) (P.bs ebiq)
theorem bad4_2_14 (ebce : P.b 2 4) (ebco : P.b 2 14) (erce : P.r 2 4) (erco : P.r 2 14) : False :=
  P.one 2 4 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erce ebce erco ebco
theorem bad2_14_4 (ebco : P.b 2 14) (ebeo : P.b 4 14) (erco : P.r 2 14) (ereo : P.r 4 14) : False :=
  P.one 14 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erco) (P.bs ebco) (P.rs ereo) (P.bs ebeo)
theorem bad0_8_15 (ebai : P.b 0 8) (ebip : P.b 8 15) (erai : P.r 0 8) (erip : P.r 8 15) : False :=
  P.one 8 0 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erai) (P.bs ebai) erip ebip
theorem bad0_15_8 (ebap : P.b 0 15) (ebip : P.b 8 15) (erap : P.r 0 15) (erip : P.r 8 15) : False :=
  P.one 15 0 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erap) (P.bs ebap) (P.rs erip) (P.bs ebip)
theorem bad2_4_14 (ebce : P.b 2 4) (ebeo : P.b 4 14) (erce : P.r 2 4) (ereo : P.r 4 14) : False :=
  P.one 4 2 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erce) (P.bs ebce) ereo ebeo
theorem bad0_4_14 (ebae : P.b 0 4) (ebeo : P.b 4 14) (erae : P.r 0 4) (ereo : P.r 4 14) : False :=
  P.one 4 0 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erae) (P.bs ebae) ereo ebeo
theorem bad2_0_15 (ebac : P.b 0 2) (ebap : P.b 0 15) (erac : P.r 0 2) (erap : P.r 0 15) : False :=
  P.one 0 2 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erac ebac erap ebap
theorem bad0_15_2 (ebap : P.b 0 15) (ebcp : P.b 2 15) (erap : P.r 0 15) (ercp : P.r 2 15) : False :=
  P.one 15 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erap) (P.bs ebap) (P.rs ercp) (P.bs ebcp)
theorem bad0_2_15 (ebac : P.b 0 2) (ebcp : P.b 2 15) (erac : P.r 0 2) (ercp : P.r 2 15) : False :=
  P.one 2 0 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erac) (P.bs ebac) ercp ebcp
theorem bad0_2_16 (ebac : P.b 0 2) (ebcq : P.b 2 16) (erac : P.r 0 2) (ercq : P.r 2 16) : False :=
  P.one 2 0 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erac) (P.bs ebac) ercq ebcq
theorem bad0_16_2 (ebaq : P.b 0 16) (ebcq : P.b 2 16) (eraq : P.r 0 16) (ercq : P.r 2 16) : False :=
  P.one 16 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs eraq) (P.bs ebaq) (P.rs ercq) (P.bs ebcq)
theorem bad13_8_17 (ebin : P.b 8 13) (ebir : P.b 8 17) (erin : P.r 8 13) (erir : P.r 8 17) : False :=
  P.one 8 13 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erin ebin erir ebir
theorem bad8_13_17 (ebin : P.b 8 13) (ebnr : P.b 13 17) (erin : P.r 8 13) (ernr : P.r 13 17) : False :=
  P.one 13 8 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erin) (P.bs ebin) ernr ebnr
theorem bad13_8_16 (ebin : P.b 8 13) (ebiq : P.b 8 16) (erin : P.r 8 13) (eriq : P.r 8 16) : False :=
  P.one 8 13 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erin ebin eriq ebiq
theorem bad8_13_16 (ebin : P.b 8 13) (ebnq : P.b 13 16) (erin : P.r 8 13) (ernq : P.r 13 16) : False :=
  P.one 13 8 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erin) (P.bs ebin) ernq ebnq
theorem bad4_13_8 (eben : P.b 4 13) (ebin : P.b 8 13) (eren : P.r 4 13) (erin : P.r 8 13) : False :=
  P.one 13 4 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs eren) (P.bs eben) (P.rs erin) (P.bs ebin)
theorem bad4_2_15 (ebce : P.b 2 4) (ebcp : P.b 2 15) (erce : P.r 2 4) (ercp : P.r 2 15) : False :=
  P.one 2 4 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erce ebce ercp ebcp
theorem bad2_13_8 (ebcn : P.b 2 13) (ebin : P.b 8 13) (ercn : P.r 2 13) (erin : P.r 8 13) : False :=
  P.one 13 2 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ercn) (P.bs ebcn) (P.rs erin) (P.bs ebin)
theorem bad2_6_16 (ebcg : P.b 2 6) (ebgq : P.b 6 16) (ercg : P.r 2 6) (ergq : P.r 6 16) : False :=
  P.one 6 2 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ercg) (P.bs ebcg) ergq ebgq
theorem bad2_16_6 (ebcq : P.b 2 16) (ebgq : P.b 6 16) (ercq : P.r 2 16) (ergq : P.r 6 16) : False :=
  P.one 16 2 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ercq) (P.bs ebcq) (P.rs ergq) (P.bs ebgq)
theorem bad4_6_15 (ebeg : P.b 4 6) (ebgp : P.b 6 15) (ereg : P.r 4 6) (ergp : P.r 6 15) : False :=
  P.one 6 4 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ereg) (P.bs ebeg) ergp ebgp
theorem bad4_15_6 (ebep : P.b 4 15) (ebgp : P.b 6 15) (erep : P.r 4 15) (ergp : P.r 6 15) : False :=
  P.one 15 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erep) (P.bs ebep) (P.rs ergp) (P.bs ebgp)
theorem bad2_6_15 (ebcg : P.b 2 6) (ebgp : P.b 6 15) (ercg : P.r 2 6) (ergp : P.r 6 15) : False :=
  P.one 6 2 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ercg) (P.bs ebcg) ergp ebgp
theorem bad2_15_6 (ebcp : P.b 2 15) (ebgp : P.b 6 15) (ercp : P.r 2 15) (ergp : P.r 6 15) : False :=
  P.one 15 2 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ercp) (P.bs ebcp) (P.rs ergp) (P.bs ebgp)
theorem bad2_4_16 (ebce : P.b 2 4) (ebeq : P.b 4 16) (erce : P.r 2 4) (ereq : P.r 4 16) : False :=
  P.one 4 2 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erce) (P.bs ebce) ereq ebeq
theorem bad2_16_4 (ebcq : P.b 2 16) (ebeq : P.b 4 16) (ercq : P.r 2 16) (ereq : P.r 4 16) : False :=
  P.one 16 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ercq) (P.bs ebcq) (P.rs ereq) (P.bs ebeq)
theorem bad13_8_15 (ebin : P.b 8 13) (ebip : P.b 8 15) (erin : P.r 8 13) (erip : P.r 8 15) : False :=
  P.one 8 13 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erin ebin erip ebip
theorem bad8_13_15 (ebin : P.b 8 13) (ebnp : P.b 13 15) (erin : P.r 8 13) (ernp : P.r 13 15) : False :=
  P.one 13 8 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erin) (P.bs ebin) ernp ebnp
theorem bad4_0_15 (ebae : P.b 0 4) (ebap : P.b 0 15) (erae : P.r 0 4) (erap : P.r 0 15) : False :=
  P.one 0 4 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erae ebae erap ebap
theorem bad0_13_8 (eban : P.b 0 13) (ebin : P.b 8 13) (eran : P.r 0 13) (erin : P.r 8 13) : False :=
  P.one 13 0 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs eran) (P.bs eban) (P.rs erin) (P.bs ebin)
theorem bad0_6_16 (ebag : P.b 0 6) (ebgq : P.b 6 16) (erag : P.r 0 6) (ergq : P.r 6 16) : False :=
  P.one 6 0 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erag) (P.bs ebag) ergq ebgq
theorem bad0_16_6 (ebaq : P.b 0 16) (ebgq : P.b 6 16) (eraq : P.r 0 16) (ergq : P.r 6 16) : False :=
  P.one 16 0 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs eraq) (P.bs ebaq) (P.rs ergq) (P.bs ebgq)
theorem bad0_6_15 (ebag : P.b 0 6) (ebgp : P.b 6 15) (erag : P.r 0 6) (ergp : P.r 6 15) : False :=
  P.one 6 0 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erag) (P.bs ebag) ergp ebgp
theorem bad0_15_6 (ebap : P.b 0 15) (ebgp : P.b 6 15) (erap : P.r 0 15) (ergp : P.r 6 15) : False :=
  P.one 15 0 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erap) (P.bs ebap) (P.rs ergp) (P.bs ebgp)
theorem bad0_4_16 (ebae : P.b 0 4) (ebeq : P.b 4 16) (erae : P.r 0 4) (ereq : P.r 4 16) : False :=
  P.one 4 0 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erae) (P.bs ebae) ereq ebeq
theorem bad0_16_4 (ebaq : P.b 0 16) (ebeq : P.b 4 16) (eraq : P.r 0 16) (ereq : P.r 4 16) : False :=
  P.one 16 0 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs eraq) (P.bs ebaq) (P.rs ereq) (P.bs ebeq)
theorem bad2_0_16 (ebac : P.b 0 2) (ebaq : P.b 0 16) (erac : P.r 0 2) (eraq : P.r 0 16) : False :=
  P.one 0 2 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erac ebac eraq ebaq
theorem bad13_8_14 (ebin : P.b 8 13) (ebio : P.b 8 14) (erin : P.r 8 13) (erio : P.r 8 14) : False :=
  P.one 8 13 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erin ebin erio ebio
theorem bad1_8_13 (ebbi : P.b 1 8) (ebin : P.b 8 13) (erbi : P.r 1 8) (erin : P.r 8 13) : False :=
  P.one 8 1 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbi) (P.bs ebbi) erin ebin
theorem bad8_13_14 (ebin : P.b 8 13) (ebno : P.b 13 14) (erin : P.r 8 13) (erno : P.r 13 14) : False :=
  P.one 13 8 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erin) (P.bs ebin) erno ebno
theorem fork10_13 (l : P.r 10 13 → False) (r : P.b 10 13 → False) : False :=
  (P.casesAt 10 13 (by decide) (by decide) (by decide)).elim l r
theorem deg13_0_1_2_4_6_9 (eban : P.b 0 13) (ebbn : P.b 1 13) (ebcn : P.b 2 13) (eben : P.b 4 13) (ebgn : P.b 6 13) (ebjn : P.b 9 13) : False :=
  forbid6 P 13 0 1 2 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs eban) (P.bs ebbn) (P.bs ebcn) (P.bs eben) (P.bs ebgn) (P.bs ebjn)
theorem deg13_0_2_3_4_6_9 (eban : P.b 0 13) (ebcn : P.b 2 13) (ebdn : P.b 3 13) (eben : P.b 4 13) (ebgn : P.b 6 13) (ebjn : P.b 9 13) : False :=
  forbid6 P 13 0 2 3 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs eban) (P.bs ebcn) (P.bs ebdn) (P.bs eben) (P.bs ebgn) (P.bs ebjn)
theorem deg13_0_2_4_5_6_9 (eban : P.b 0 13) (ebcn : P.b 2 13) (eben : P.b 4 13) (ebfn : P.b 5 13) (ebgn : P.b 6 13) (ebjn : P.b 9 13) : False :=
  forbid6 P 13 0 2 4 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs eban) (P.bs ebcn) (P.bs eben) (P.bs ebfn) (P.bs ebgn) (P.bs ebjn)
theorem deg13_0_2_4_6_7_9 (eban : P.b 0 13) (ebcn : P.b 2 13) (eben : P.b 4 13) (ebgn : P.b 6 13) (ebhn : P.b 7 13) (ebjn : P.b 9 13) : False :=
  forbid6 P 13 0 2 4 6 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs eban) (P.bs ebcn) (P.bs eben) (P.bs ebgn) (P.bs ebhn) (P.bs ebjn)
theorem deg13_0_2_4_6_9_11 (eban : P.b 0 13) (ebcn : P.b 2 13) (eben : P.b 4 13) (ebgn : P.b 6 13) (ebjn : P.b 9 13) (ebln : P.b 11 13) : False :=
  forbid6 P 13 0 2 4 6 9 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs eban) (P.bs ebcn) (P.bs eben) (P.bs ebgn) (P.bs ebjn) (P.bs ebln)
theorem deg13_0_2_4_6_9_12 (eban : P.b 0 13) (ebcn : P.b 2 13) (eben : P.b 4 13) (ebgn : P.b 6 13) (ebjn : P.b 9 13) (ebmn : P.b 12 13) : False :=
  forbid6 P 13 0 2 4 6 9 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs eban) (P.bs ebcn) (P.bs eben) (P.bs ebgn) (P.bs ebjn) (P.bs ebmn)
theorem deg16_0_2_4_6_7_9 (ebaq : P.b 0 16) (ebcq : P.b 2 16) (ebeq : P.b 4 16) (ebgq : P.b 6 16) (ebhq : P.b 7 16) (ebjq : P.b 9 16) : False :=
  forbid6 P 16 0 2 4 6 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebcq) (P.bs ebeq) (P.bs ebgq) (P.bs ebhq) (P.bs ebjq)
theorem deg15_0_2_4_6_7_9 (ebap : P.b 0 15) (ebcp : P.b 2 15) (ebep : P.b 4 15) (ebgp : P.b 6 15) (ebhp : P.b 7 15) (ebjp : P.b 9 15) : False :=
  forbid6 P 15 0 2 4 6 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebap) (P.bs ebcp) (P.bs ebep) (P.bs ebgp) (P.bs ebhp) (P.bs ebjp)
theorem deg15_0_2_4_6_9_11 (ebap : P.b 0 15) (ebcp : P.b 2 15) (ebep : P.b 4 15) (ebgp : P.b 6 15) (ebjp : P.b 9 15) (eblp : P.b 11 15) : False :=
  forbid6 P 15 0 2 4 6 9 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebap) (P.bs ebcp) (P.bs ebep) (P.bs ebgp) (P.bs ebjp) (P.bs eblp)
theorem deg17_0_2_4_6_9_11 (ebar : P.b 0 17) (ebcr : P.b 2 17) (eber : P.b 4 17) (ebgr : P.b 6 17) (ebjr : P.b 9 17) (eblr : P.b 11 17) : False :=
  forbid6 P 17 0 2 4 6 9 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebcr) (P.bs eber) (P.bs ebgr) (P.bs ebjr) (P.bs eblr)
theorem deg17_2_4_6_9_11_12 (ebcr : P.b 2 17) (eber : P.b 4 17) (ebgr : P.b 6 17) (ebjr : P.b 9 17) (eblr : P.b 11 17) (ebmr : P.b 12 17) : False :=
  forbid6 P 17 2 4 6 9 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebcr) (P.bs eber) (P.bs ebgr) (P.bs ebjr) (P.bs eblr) (P.bs ebmr)
theorem deg16_2_4_6_9_11_12 (ebcq : P.b 2 16) (ebeq : P.b 4 16) (ebgq : P.b 6 16) (ebjq : P.b 9 16) (eblq : P.b 11 16) (ebmq : P.b 12 16) : False :=
  forbid6 P 16 2 4 6 9 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebcq) (P.bs ebeq) (P.bs ebgq) (P.bs ebjq) (P.bs eblq) (P.bs ebmq)
theorem deg14_0_2_4_6_9_11 (ebao : P.b 0 14) (ebco : P.b 2 14) (ebeo : P.b 4 14) (ebgo : P.b 6 14) (ebjo : P.b 9 14) (eblo : P.b 11 14) : False :=
  forbid6 P 14 0 2 4 6 9 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebao) (P.bs ebco) (P.bs ebeo) (P.bs ebgo) (P.bs ebjo) (P.bs eblo)
theorem deg17_0_2_6_9_11_12 (ebar : P.b 0 17) (ebcr : P.b 2 17) (ebgr : P.b 6 17) (ebjr : P.b 9 17) (eblr : P.b 11 17) (ebmr : P.b 12 17) : False :=
  forbid6 P 17 0 2 6 9 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebcr) (P.bs ebgr) (P.bs ebjr) (P.bs eblr) (P.bs ebmr)
theorem deg16_0_2_6_9_11_12 (ebaq : P.b 0 16) (ebcq : P.b 2 16) (ebgq : P.b 6 16) (ebjq : P.b 9 16) (eblq : P.b 11 16) (ebmq : P.b 12 16) : False :=
  forbid6 P 16 0 2 6 9 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebcq) (P.bs ebgq) (P.bs ebjq) (P.bs eblq) (P.bs ebmq)
theorem deg17_0_4_6_9_11_12 (ebar : P.b 0 17) (eber : P.b 4 17) (ebgr : P.b 6 17) (ebjr : P.b 9 17) (eblr : P.b 11 17) (ebmr : P.b 12 17) : False :=
  forbid6 P 17 0 4 6 9 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs eber) (P.bs ebgr) (P.bs ebjr) (P.bs eblr) (P.bs ebmr)
theorem deg16_0_4_6_9_11_12 (ebaq : P.b 0 16) (ebeq : P.b 4 16) (ebgq : P.b 6 16) (ebjq : P.b 9 16) (eblq : P.b 11 16) (ebmq : P.b 12 16) : False :=
  forbid6 P 16 0 4 6 9 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebeq) (P.bs ebgq) (P.bs ebjq) (P.bs eblq) (P.bs ebmq)
theorem deg17_0_2_4_9_11_12 (ebar : P.b 0 17) (ebcr : P.b 2 17) (eber : P.b 4 17) (ebjr : P.b 9 17) (eblr : P.b 11 17) (ebmr : P.b 12 17) : False :=
  forbid6 P 17 0 2 4 9 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebcr) (P.bs eber) (P.bs ebjr) (P.bs eblr) (P.bs ebmr)
theorem deg17_0_2_4_6_7_9 (ebar : P.b 0 17) (ebcr : P.b 2 17) (eber : P.b 4 17) (ebgr : P.b 6 17) (ebhr : P.b 7 17) (ebjr : P.b 9 17) : False :=
  forbid6 P 17 0 2 4 6 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebcr) (P.bs eber) (P.bs ebgr) (P.bs ebhr) (P.bs ebjr)
theorem deg14_0_2_3_4_6_9 (ebao : P.b 0 14) (ebco : P.b 2 14) (ebdo : P.b 3 14) (ebeo : P.b 4 14) (ebgo : P.b 6 14) (ebjo : P.b 9 14) : False :=
  forbid6 P 14 0 2 3 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebao) (P.bs ebco) (P.bs ebdo) (P.bs ebeo) (P.bs ebgo) (P.bs ebjo)
theorem deg15_0_2_3_4_6_9 (ebap : P.b 0 15) (ebcp : P.b 2 15) (ebdp : P.b 3 15) (ebep : P.b 4 15) (ebgp : P.b 6 15) (ebjp : P.b 9 15) : False :=
  forbid6 P 15 0 2 3 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebap) (P.bs ebcp) (P.bs ebdp) (P.bs ebep) (P.bs ebgp) (P.bs ebjp)
theorem deg16_0_2_3_4_6_9 (ebaq : P.b 0 16) (ebcq : P.b 2 16) (ebdq : P.b 3 16) (ebeq : P.b 4 16) (ebgq : P.b 6 16) (ebjq : P.b 9 16) : False :=
  forbid6 P 16 0 2 3 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebcq) (P.bs ebdq) (P.bs ebeq) (P.bs ebgq) (P.bs ebjq)
theorem deg17_0_2_3_4_6_9 (ebar : P.b 0 17) (ebcr : P.b 2 17) (ebdr : P.b 3 17) (eber : P.b 4 17) (ebgr : P.b 6 17) (ebjr : P.b 9 17) : False :=
  forbid6 P 17 0 2 3 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebcr) (P.bs ebdr) (P.bs eber) (P.bs ebgr) (P.bs ebjr)
theorem deg14_0_1_2_4_6_9 (ebao : P.b 0 14) (ebbo : P.b 1 14) (ebco : P.b 2 14) (ebeo : P.b 4 14) (ebgo : P.b 6 14) (ebjo : P.b 9 14) : False :=
  forbid6 P 14 0 1 2 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebao) (P.bs ebbo) (P.bs ebco) (P.bs ebeo) (P.bs ebgo) (P.bs ebjo)
theorem deg15_0_1_2_4_6_9 (ebap : P.b 0 15) (ebbp : P.b 1 15) (ebcp : P.b 2 15) (ebep : P.b 4 15) (ebgp : P.b 6 15) (ebjp : P.b 9 15) : False :=
  forbid6 P 15 0 1 2 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebap) (P.bs ebbp) (P.bs ebcp) (P.bs ebep) (P.bs ebgp) (P.bs ebjp)
theorem deg16_0_1_2_4_6_9 (ebaq : P.b 0 16) (ebbq : P.b 1 16) (ebcq : P.b 2 16) (ebeq : P.b 4 16) (ebgq : P.b 6 16) (ebjq : P.b 9 16) : False :=
  forbid6 P 16 0 1 2 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebbq) (P.bs ebcq) (P.bs ebeq) (P.bs ebgq) (P.bs ebjq)
theorem deg17_0_1_2_4_6_9 (ebar : P.b 0 17) (ebbr : P.b 1 17) (ebcr : P.b 2 17) (eber : P.b 4 17) (ebgr : P.b 6 17) (ebjr : P.b 9 17) : False :=
  forbid6 P 17 0 1 2 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebbr) (P.bs ebcr) (P.bs eber) (P.bs ebgr) (P.bs ebjr)
theorem bad5_11_10 (ebfl : P.b 5 11) (ebkl : P.b 10 11) (erfl : P.r 5 11) (erkl : P.r 10 11) : False :=
  P.one 11 5 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erfl) (P.bs ebfl) (P.rs erkl) (P.bs ebkl)
theorem bad3_1_7 (ebbd : P.b 1 3) (ebbh : P.b 1 7) (erbd : P.r 1 3) (erbh : P.r 1 7) : False :=
  P.one 1 3 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erbd ebbd erbh ebbh
theorem bad1_7_3 (ebbh : P.b 1 7) (ebdh : P.b 3 7) (erbh : P.r 1 7) (erdh : P.r 3 7) : False :=
  P.one 7 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbh) (P.bs ebbh) (P.rs erdh) (P.bs ebdh)
theorem bad3_8_10 (ebdi : P.b 3 8) (ebik : P.b 8 10) (erdi : P.r 3 8) (erik : P.r 8 10) : False :=
  P.one 8 3 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdi) (P.bs ebdi) erik ebik
theorem bad3_7_10 (ebdh : P.b 3 7) (ebhk : P.b 7 10) (erdh : P.r 3 7) (erhk : P.r 7 10) : False :=
  P.one 7 3 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdh) (P.bs ebdh) erhk ebhk
theorem deg14_0_2_4_5_6_9 (ebao : P.b 0 14) (ebco : P.b 2 14) (ebeo : P.b 4 14) (ebfo : P.b 5 14) (ebgo : P.b 6 14) (ebjo : P.b 9 14) : False :=
  forbid6 P 14 0 2 4 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebao) (P.bs ebco) (P.bs ebeo) (P.bs ebfo) (P.bs ebgo) (P.bs ebjo)
theorem deg15_0_2_4_5_6_9 (ebap : P.b 0 15) (ebcp : P.b 2 15) (ebep : P.b 4 15) (ebfp : P.b 5 15) (ebgp : P.b 6 15) (ebjp : P.b 9 15) : False :=
  forbid6 P 15 0 2 4 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebap) (P.bs ebcp) (P.bs ebep) (P.bs ebfp) (P.bs ebgp) (P.bs ebjp)
theorem deg16_0_2_4_5_6_9 (ebaq : P.b 0 16) (ebcq : P.b 2 16) (ebeq : P.b 4 16) (ebfq : P.b 5 16) (ebgq : P.b 6 16) (ebjq : P.b 9 16) : False :=
  forbid6 P 16 0 2 4 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebcq) (P.bs ebeq) (P.bs ebfq) (P.bs ebgq) (P.bs ebjq)
theorem deg17_0_2_4_5_6_9 (ebar : P.b 0 17) (ebcr : P.b 2 17) (eber : P.b 4 17) (ebfr : P.b 5 17) (ebgr : P.b 6 17) (ebjr : P.b 9 17) : False :=
  forbid6 P 17 0 2 4 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebcr) (P.bs eber) (P.bs ebfr) (P.bs ebgr) (P.bs ebjr)
theorem bad1_7_10 (ebbh : P.b 1 7) (ebhk : P.b 7 10) (erbh : P.r 1 7) (erhk : P.r 7 10) : False :=
  P.one 7 1 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbh) (P.bs ebbh) erhk ebhk
theorem bad1_8_10 (ebbi : P.b 1 8) (ebik : P.b 8 10) (erbi : P.r 1 8) (erik : P.r 8 10) : False :=
  P.one 8 1 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbi) (P.bs ebbi) erik ebik
theorem deg14_0_2_4_6_7_9 (ebao : P.b 0 14) (ebco : P.b 2 14) (ebeo : P.b 4 14) (ebgo : P.b 6 14) (ebho : P.b 7 14) (ebjo : P.b 9 14) : False :=
  forbid6 P 14 0 2 4 6 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebao) (P.bs ebco) (P.bs ebeo) (P.bs ebgo) (P.bs ebho) (P.bs ebjo)
theorem deg15_2_4_6_9_11_12 (ebcp : P.b 2 15) (ebep : P.b 4 15) (ebgp : P.b 6 15) (ebjp : P.b 9 15) (eblp : P.b 11 15) (ebmp : P.b 12 15) : False :=
  forbid6 P 15 2 4 6 9 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebcp) (P.bs ebep) (P.bs ebgp) (P.bs ebjp) (P.bs eblp) (P.bs ebmp)
theorem deg17_0_2_4_6_11_12 (ebar : P.b 0 17) (ebcr : P.b 2 17) (eber : P.b 4 17) (ebgr : P.b 6 17) (eblr : P.b 11 17) (ebmr : P.b 12 17) : False :=
  forbid6 P 17 0 2 4 6 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebcr) (P.bs eber) (P.bs ebgr) (P.bs eblr) (P.bs ebmr)
theorem deg14_2_4_6_9_11_12 (ebco : P.b 2 14) (ebeo : P.b 4 14) (ebgo : P.b 6 14) (ebjo : P.b 9 14) (eblo : P.b 11 14) (ebmo : P.b 12 14) : False :=
  forbid6 P 14 2 4 6 9 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebco) (P.bs ebeo) (P.bs ebgo) (P.bs ebjo) (P.bs eblo) (P.bs ebmo)
theorem deg16_0_2_4_9_11_12 (ebaq : P.b 0 16) (ebcq : P.b 2 16) (ebeq : P.b 4 16) (ebjq : P.b 9 16) (eblq : P.b 11 16) (ebmq : P.b 12 16) : False :=
  forbid6 P 16 0 2 4 9 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebcq) (P.bs ebeq) (P.bs ebjq) (P.bs eblq) (P.bs ebmq)
theorem deg14_1_2_4_6_9_11 (ebbo : P.b 1 14) (ebco : P.b 2 14) (ebeo : P.b 4 14) (ebgo : P.b 6 14) (ebjo : P.b 9 14) (eblo : P.b 11 14) : False :=
  forbid6 P 14 1 2 4 6 9 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebbo) (P.bs ebco) (P.bs ebeo) (P.bs ebgo) (P.bs ebjo) (P.bs eblo)
theorem deg14_2_4_6_7_9_11 (ebco : P.b 2 14) (ebeo : P.b 4 14) (ebgo : P.b 6 14) (ebho : P.b 7 14) (ebjo : P.b 9 14) (eblo : P.b 11 14) : False :=
  forbid6 P 14 2 4 6 7 9 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebco) (P.bs ebeo) (P.bs ebgo) (P.bs ebho) (P.bs ebjo) (P.bs eblo)
theorem deg16_0_2_4_6_11_12 (ebaq : P.b 0 16) (ebcq : P.b 2 16) (ebeq : P.b 4 16) (ebgq : P.b 6 16) (eblq : P.b 11 16) (ebmq : P.b 12 16) : False :=
  forbid6 P 16 0 2 4 6 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebcq) (P.bs ebeq) (P.bs ebgq) (P.bs eblq) (P.bs ebmq)
theorem deg15_0_2_4_6_9_12 (ebap : P.b 0 15) (ebcp : P.b 2 15) (ebep : P.b 4 15) (ebgp : P.b 6 15) (ebjp : P.b 9 15) (ebmp : P.b 12 15) : False :=
  forbid6 P 15 0 2 4 6 9 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebap) (P.bs ebcp) (P.bs ebep) (P.bs ebgp) (P.bs ebjp) (P.bs ebmp)
theorem deg14_0_4_6_7_9_11 (ebao : P.b 0 14) (ebeo : P.b 4 14) (ebgo : P.b 6 14) (ebho : P.b 7 14) (ebjo : P.b 9 14) (eblo : P.b 11 14) : False :=
  forbid6 P 14 0 4 6 7 9 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebao) (P.bs ebeo) (P.bs ebgo) (P.bs ebho) (P.bs ebjo) (P.bs eblo)
theorem deg15_0_4_6_9_11_12 (ebap : P.b 0 15) (ebep : P.b 4 15) (ebgp : P.b 6 15) (ebjp : P.b 9 15) (eblp : P.b 11 15) (ebmp : P.b 12 15) : False :=
  forbid6 P 15 0 4 6 9 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebap) (P.bs ebep) (P.bs ebgp) (P.bs ebjp) (P.bs eblp) (P.bs ebmp)
theorem deg15_0_2_6_9_11_12 (ebap : P.b 0 15) (ebcp : P.b 2 15) (ebgp : P.b 6 15) (ebjp : P.b 9 15) (eblp : P.b 11 15) (ebmp : P.b 12 15) : False :=
  forbid6 P 15 0 2 6 9 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebap) (P.bs ebcp) (P.bs ebgp) (P.bs ebjp) (P.bs eblp) (P.bs ebmp)
theorem deg17_0_1_2_3_4_7 (ebar : P.b 0 17) (ebbr : P.b 1 17) (ebcr : P.b 2 17) (ebdr : P.b 3 17) (eber : P.b 4 17) (ebhr : P.b 7 17) : False :=
  forbid6 P 17 0 1 2 3 4 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebbr) (P.bs ebcr) (P.bs ebdr) (P.bs eber) (P.bs ebhr)
theorem deg14_0_2_4_6_9_12 (ebao : P.b 0 14) (ebco : P.b 2 14) (ebeo : P.b 4 14) (ebgo : P.b 6 14) (ebjo : P.b 9 14) (ebmo : P.b 12 14) : False :=
  forbid6 P 14 0 2 4 6 9 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebao) (P.bs ebco) (P.bs ebeo) (P.bs ebgo) (P.bs ebjo) (P.bs ebmo)
theorem bad13_9_17 (ebjn : P.b 9 13) (ebjr : P.b 9 17) (erjn : P.r 9 13) (erjr : P.r 9 17) : False :=
  P.one 9 13 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erjn ebjn erjr ebjr
theorem bad9_13_17 (ebjn : P.b 9 13) (ebnr : P.b 13 17) (erjn : P.r 9 13) (ernr : P.r 13 17) : False :=
  P.one 13 9 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erjn) (P.bs ebjn) ernr ebnr
theorem bad13_9_16 (ebjn : P.b 9 13) (ebjq : P.b 9 16) (erjn : P.r 9 13) (erjq : P.r 9 16) : False :=
  P.one 9 13 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erjn ebjn erjq ebjq
theorem bad9_13_16 (ebjn : P.b 9 13) (ebnq : P.b 13 16) (erjn : P.r 9 13) (ernq : P.r 13 16) : False :=
  P.one 13 9 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erjn) (P.bs ebjn) ernq ebnq
theorem bad13_9_15 (ebjn : P.b 9 13) (ebjp : P.b 9 15) (erjn : P.r 9 13) (erjp : P.r 9 15) : False :=
  P.one 9 13 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erjn ebjn erjp ebjp
theorem bad9_13_15 (ebjn : P.b 9 13) (ebnp : P.b 13 15) (erjn : P.r 9 13) (ernp : P.r 13 15) : False :=
  P.one 13 9 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erjn) (P.bs ebjn) ernp ebnp
theorem bad13_9_14 (ebjn : P.b 9 13) (ebjo : P.b 9 14) (erjn : P.r 9 13) (erjo : P.r 9 14) : False :=
  P.one 9 13 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erjn ebjn erjo ebjo
theorem bad9_13_14 (ebjn : P.b 9 13) (ebno : P.b 13 14) (erjn : P.r 9 13) (erno : P.r 13 14) : False :=
  P.one 13 9 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erjn) (P.bs ebjn) erno ebno
theorem deg13_0_1_2_4_7_10 (eban : P.b 0 13) (ebbn : P.b 1 13) (ebcn : P.b 2 13) (eben : P.b 4 13) (ebhn : P.b 7 13) (ebkn : P.b 10 13) : False :=
  forbid6 P 13 0 1 2 4 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs eban) (P.bs ebbn) (P.bs ebcn) (P.bs eben) (P.bs ebhn) (P.bs ebkn)
theorem deg13_0_2_3_4_7_10 (eban : P.b 0 13) (ebcn : P.b 2 13) (ebdn : P.b 3 13) (eben : P.b 4 13) (ebhn : P.b 7 13) (ebkn : P.b 10 13) : False :=
  forbid6 P 13 0 2 3 4 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs eban) (P.bs ebcn) (P.bs ebdn) (P.bs eben) (P.bs ebhn) (P.bs ebkn)
theorem deg13_0_2_4_5_7_10 (eban : P.b 0 13) (ebcn : P.b 2 13) (eben : P.b 4 13) (ebfn : P.b 5 13) (ebhn : P.b 7 13) (ebkn : P.b 10 13) : False :=
  forbid6 P 13 0 2 4 5 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs eban) (P.bs ebcn) (P.bs eben) (P.bs ebfn) (P.bs ebhn) (P.bs ebkn)
theorem deg13_0_2_4_7_8_10 (eban : P.b 0 13) (ebcn : P.b 2 13) (eben : P.b 4 13) (ebhn : P.b 7 13) (ebin : P.b 8 13) (ebkn : P.b 10 13) : False :=
  forbid6 P 13 0 2 4 7 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs eban) (P.bs ebcn) (P.bs eben) (P.bs ebhn) (P.bs ebin) (P.bs ebkn)
theorem deg13_0_2_4_7_9_10 (eban : P.b 0 13) (ebcn : P.b 2 13) (eben : P.b 4 13) (ebhn : P.b 7 13) (ebjn : P.b 9 13) (ebkn : P.b 10 13) : False :=
  forbid6 P 13 0 2 4 7 9 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs eban) (P.bs ebcn) (P.bs eben) (P.bs ebhn) (P.bs ebjn) (P.bs ebkn)
theorem deg13_0_2_4_7_10_11 (eban : P.b 0 13) (ebcn : P.b 2 13) (eben : P.b 4 13) (ebhn : P.b 7 13) (ebkn : P.b 10 13) (ebln : P.b 11 13) : False :=
  forbid6 P 13 0 2 4 7 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs eban) (P.bs ebcn) (P.bs eben) (P.bs ebhn) (P.bs ebkn) (P.bs ebln)
theorem deg13_0_2_4_7_10_12 (eban : P.b 0 13) (ebcn : P.b 2 13) (eben : P.b 4 13) (ebhn : P.b 7 13) (ebkn : P.b 10 13) (ebmn : P.b 12 13) : False :=
  forbid6 P 13 0 2 4 7 10 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs eban) (P.bs ebcn) (P.bs eben) (P.bs ebhn) (P.bs ebkn) (P.bs ebmn)
theorem bad1_14_2 (ebbo : P.b 1 14) (ebco : P.b 2 14) (erbo : P.r 1 14) (erco : P.r 2 14) : False :=
  P.one 14 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbo) (P.bs ebbo) (P.rs erco) (P.bs ebco)
theorem bad2_17_16 (ebcr : P.b 2 17) (ebqr : P.b 16 17) (ercr : P.r 2 17) (erqr : P.r 16 17) : False :=
  P.one 17 2 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ercr) (P.bs ebcr) (P.rs erqr) (P.bs ebqr)
theorem bad3_0_13 (ebad : P.b 0 3) (eban : P.b 0 13) (erad : P.r 0 3) (eran : P.r 0 13) : False :=
  P.one 0 3 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erad ebad eran eban
theorem bad3_4_15 (ebde : P.b 3 4) (ebep : P.b 4 15) (erde : P.r 3 4) (erep : P.r 4 15) : False :=
  P.one 4 3 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erde) (P.bs ebde) erep ebep
theorem bad2_15_5 (ebcp : P.b 2 15) (ebfp : P.b 5 15) (ercp : P.r 2 15) (erfp : P.r 5 15) : False :=
  P.one 15 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ercp) (P.bs ebcp) (P.rs erfp) (P.bs ebfp)
theorem bad2_15_7 (ebcp : P.b 2 15) (ebhp : P.b 7 15) (ercp : P.r 2 15) (erhp : P.r 7 15) : False :=
  P.one 15 2 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ercp) (P.bs ebcp) (P.rs erhp) (P.bs ebhp)
theorem bad2_15_9 (ebcp : P.b 2 15) (ebjp : P.b 9 15) (ercp : P.r 2 15) (erjp : P.r 9 15) : False :=
  P.one 15 2 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ercp) (P.bs ebcp) (P.rs erjp) (P.bs ebjp)
theorem bad2_15_10 (ebcp : P.b 2 15) (ebkp : P.b 10 15) (ercp : P.r 2 15) (erkp : P.r 10 15) : False :=
  P.one 15 2 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ercp) (P.bs ebcp) (P.rs erkp) (P.bs ebkp)
theorem bad2_15_11 (ebcp : P.b 2 15) (eblp : P.b 11 15) (ercp : P.r 2 15) (erlp : P.r 11 15) : False :=
  P.one 15 2 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ercp) (P.bs ebcp) (P.rs erlp) (P.bs eblp)
theorem bad2_16_15 (ebcq : P.b 2 16) (ebpq : P.b 15 16) (ercq : P.r 2 16) (erpq : P.r 15 16) : False :=
  P.one 16 2 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ercq) (P.bs ebcq) (P.rs erpq) (P.bs ebpq)
theorem bad2_17_6 (ebcr : P.b 2 17) (ebgr : P.b 6 17) (ercr : P.r 2 17) (ergr : P.r 6 17) : False :=
  P.one 17 2 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ercr) (P.bs ebcr) (P.rs ergr) (P.bs ebgr)
theorem bad2_17_8 (ebcr : P.b 2 17) (ebir : P.b 8 17) (ercr : P.r 2 17) (erir : P.r 8 17) : False :=
  P.one 17 2 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ercr) (P.bs ebcr) (P.rs erir) (P.bs ebir)
theorem bad2_17_9 (ebcr : P.b 2 17) (ebjr : P.b 9 17) (ercr : P.r 2 17) (erjr : P.r 9 17) : False :=
  P.one 17 2 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ercr) (P.bs ebcr) (P.rs erjr) (P.bs ebjr)
theorem bad2_17_11 (ebcr : P.b 2 17) (eblr : P.b 11 17) (ercr : P.r 2 17) (erlr : P.r 11 17) : False :=
  P.one 17 2 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ercr) (P.bs ebcr) (P.rs erlr) (P.bs eblr)
theorem bad2_17_15 (ebcr : P.b 2 17) (ebpr : P.b 15 17) (ercr : P.r 2 17) (erpr : P.r 15 17) : False :=
  P.one 17 2 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ercr) (P.bs ebcr) (P.rs erpr) (P.bs ebpr)
theorem bad2_16_8 (ebcq : P.b 2 16) (ebiq : P.b 8 16) (ercq : P.r 2 16) (eriq : P.r 8 16) : False :=
  P.one 16 2 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ercq) (P.bs ebcq) (P.rs eriq) (P.bs ebiq)
theorem bad2_16_9 (ebcq : P.b 2 16) (ebjq : P.b 9 16) (ercq : P.r 2 16) (erjq : P.r 9 16) : False :=
  P.one 16 2 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ercq) (P.bs ebcq) (P.rs erjq) (P.bs ebjq)
theorem bad2_16_11 (ebcq : P.b 2 16) (eblq : P.b 11 16) (ercq : P.r 2 16) (erlq : P.r 11 16) : False :=
  P.one 16 2 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ercq) (P.bs ebcq) (P.rs erlq) (P.bs eblq)
theorem bad1_15_4 (ebbp : P.b 1 15) (ebep : P.b 4 15) (erbp : P.r 1 15) (erep : P.r 4 15) : False :=
  P.one 15 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbp) (P.bs ebbp) (P.rs erep) (P.bs ebep)
theorem bad4_17_16 (eber : P.b 4 17) (ebqr : P.b 16 17) (erer : P.r 4 17) (erqr : P.r 16 17) : False :=
  P.one 17 4 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erer) (P.bs eber) (P.rs erqr) (P.bs ebqr)
theorem deg17_0_2_4_7_8_10 (ebar : P.b 0 17) (ebcr : P.b 2 17) (eber : P.b 4 17) (ebhr : P.b 7 17) (ebir : P.b 8 17) (ebkr : P.b 10 17) : False :=
  forbid6 P 17 0 2 4 7 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebcr) (P.bs eber) (P.bs ebhr) (P.bs ebir) (P.bs ebkr)
theorem deg17_0_2_4_7_10_11 (ebar : P.b 0 17) (ebcr : P.b 2 17) (eber : P.b 4 17) (ebhr : P.b 7 17) (ebkr : P.b 10 17) (eblr : P.b 11 17) : False :=
  forbid6 P 17 0 2 4 7 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebcr) (P.bs eber) (P.bs ebhr) (P.bs ebkr) (P.bs eblr)
theorem deg17_0_2_4_7_10_12 (ebar : P.b 0 17) (ebcr : P.b 2 17) (eber : P.b 4 17) (ebhr : P.b 7 17) (ebkr : P.b 10 17) (ebmr : P.b 12 17) : False :=
  forbid6 P 17 0 2 4 7 10 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebcr) (P.bs eber) (P.bs ebhr) (P.bs ebkr) (P.bs ebmr)
theorem deg16_0_2_4_7_10_11 (ebaq : P.b 0 16) (ebcq : P.b 2 16) (ebeq : P.b 4 16) (ebhq : P.b 7 16) (ebkq : P.b 10 16) (eblq : P.b 11 16) : False :=
  forbid6 P 16 0 2 4 7 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebcq) (P.bs ebeq) (P.bs ebhq) (P.bs ebkq) (P.bs eblq)
theorem deg16_0_2_4_7_10_12 (ebaq : P.b 0 16) (ebcq : P.b 2 16) (ebeq : P.b 4 16) (ebhq : P.b 7 16) (ebkq : P.b 10 16) (ebmq : P.b 12 16) : False :=
  forbid6 P 16 0 2 4 7 10 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebcq) (P.bs ebeq) (P.bs ebhq) (P.bs ebkq) (P.bs ebmq)
theorem deg15_0_2_4_7_10_12 (ebap : P.b 0 15) (ebcp : P.b 2 15) (ebep : P.b 4 15) (ebhp : P.b 7 15) (ebkp : P.b 10 15) (ebmp : P.b 12 15) : False :=
  forbid6 P 15 0 2 4 7 10 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebap) (P.bs ebcp) (P.bs ebep) (P.bs ebhp) (P.bs ebkp) (P.bs ebmp)
theorem bad3_1_5 (ebbd : P.b 1 3) (ebbf : P.b 1 5) (erbd : P.r 1 3) (erbf : P.r 1 5) : False :=
  P.one 1 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erbd ebbd erbf ebbf
theorem bad1_3_5 (ebbd : P.b 1 3) (ebdf : P.b 3 5) (erbd : P.r 1 3) (erdf : P.r 3 5) : False :=
  P.one 3 1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbd) (P.bs ebbd) erdf ebdf
theorem bad1_3_8 (ebbd : P.b 1 3) (ebdi : P.b 3 8) (erbd : P.r 1 3) (erdi : P.r 3 8) : False :=
  P.one 3 1 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbd) (P.bs ebbd) erdi ebdi
theorem bad6_5_8 (ebfg : P.b 5 6) (ebfi : P.b 5 8) (erfg : P.r 5 6) (erfi : P.r 5 8) : False :=
  P.one 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erfg ebfg erfi ebfi
theorem bad5_6_8 (ebfg : P.b 5 6) (ebgi : P.b 6 8) (erfg : P.r 5 6) (ergi : P.r 6 8) : False :=
  P.one 6 5 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erfg) (P.bs ebfg) ergi ebgi
theorem bad1_3_11 (ebbd : P.b 1 3) (ebdl : P.b 3 11) (erbd : P.r 1 3) (erdl : P.r 3 11) : False :=
  P.one 3 1 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbd) (P.bs ebbd) erdl ebdl
theorem bad6_5_11 (ebfg : P.b 5 6) (ebfl : P.b 5 11) (erfg : P.r 5 6) (erfl : P.r 5 11) : False :=
  P.one 5 6 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erfg ebfg erfl ebfl
theorem bad5_6_11 (ebfg : P.b 5 6) (ebgl : P.b 6 11) (erfg : P.r 5 6) (ergl : P.r 6 11) : False :=
  P.one 6 5 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erfg) (P.bs ebfg) ergl ebgl
theorem bad9_8_11 (ebij : P.b 8 9) (ebil : P.b 8 11) (erij : P.r 8 9) (eril : P.r 8 11) : False :=
  P.one 8 9 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erij ebij eril ebil
theorem bad8_9_11 (ebij : P.b 8 9) (ebjl : P.b 9 11) (erij : P.r 8 9) (erjl : P.r 9 11) : False :=
  P.one 9 8 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erij) (P.bs ebij) erjl ebjl
theorem deg14_0_2_4_7_10_11 (ebao : P.b 0 14) (ebco : P.b 2 14) (ebeo : P.b 4 14) (ebho : P.b 7 14) (ebko : P.b 10 14) (eblo : P.b 11 14) : False :=
  forbid6 P 14 0 2 4 7 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebao) (P.bs ebco) (P.bs ebeo) (P.bs ebho) (P.bs ebko) (P.bs eblo)
theorem deg15_0_2_4_7_10_11 (ebap : P.b 0 15) (ebcp : P.b 2 15) (ebep : P.b 4 15) (ebhp : P.b 7 15) (ebkp : P.b 10 15) (eblp : P.b 11 15) : False :=
  forbid6 P 15 0 2 4 7 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebap) (P.bs ebcp) (P.bs ebep) (P.bs ebhp) (P.bs ebkp) (P.bs eblp)
theorem bad8_11_9 (ebil : P.b 8 11) (ebjl : P.b 9 11) (eril : P.r 8 11) (erjl : P.r 9 11) : False :=
  P.one 11 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs eril) (P.bs ebil) (P.rs erjl) (P.bs ebjl)
theorem deg14_0_2_4_7_9_10 (ebao : P.b 0 14) (ebco : P.b 2 14) (ebeo : P.b 4 14) (ebho : P.b 7 14) (ebjo : P.b 9 14) (ebko : P.b 10 14) : False :=
  forbid6 P 14 0 2 4 7 9 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebao) (P.bs ebco) (P.bs ebeo) (P.bs ebho) (P.bs ebjo) (P.bs ebko)
theorem deg15_0_2_4_7_9_10 (ebap : P.b 0 15) (ebcp : P.b 2 15) (ebep : P.b 4 15) (ebhp : P.b 7 15) (ebjp : P.b 9 15) (ebkp : P.b 10 15) : False :=
  forbid6 P 15 0 2 4 7 9 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebap) (P.bs ebcp) (P.bs ebep) (P.bs ebhp) (P.bs ebjp) (P.bs ebkp)
theorem deg16_0_2_4_7_9_10 (ebaq : P.b 0 16) (ebcq : P.b 2 16) (ebeq : P.b 4 16) (ebhq : P.b 7 16) (ebjq : P.b 9 16) (ebkq : P.b 10 16) : False :=
  forbid6 P 16 0 2 4 7 9 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebcq) (P.bs ebeq) (P.bs ebhq) (P.bs ebjq) (P.bs ebkq)
theorem deg17_0_2_4_7_9_10 (ebar : P.b 0 17) (ebcr : P.b 2 17) (eber : P.b 4 17) (ebhr : P.b 7 17) (ebjr : P.b 9 17) (ebkr : P.b 10 17) : False :=
  forbid6 P 17 0 2 4 7 9 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebcr) (P.bs eber) (P.bs ebhr) (P.bs ebjr) (P.bs ebkr)
theorem bad9_8_12 (ebij : P.b 8 9) (ebim : P.b 8 12) (erij : P.r 8 9) (erim : P.r 8 12) : False :=
  P.one 8 9 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erij ebij erim ebim
theorem bad8_12_9 (ebim : P.b 8 12) (ebjm : P.b 9 12) (erim : P.r 8 12) (erjm : P.r 9 12) : False :=
  P.one 12 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erim) (P.bs ebim) (P.rs erjm) (P.bs ebjm)
theorem deg14_0_2_4_7_8_10 (ebao : P.b 0 14) (ebco : P.b 2 14) (ebeo : P.b 4 14) (ebho : P.b 7 14) (ebio : P.b 8 14) (ebko : P.b 10 14) : False :=
  forbid6 P 14 0 2 4 7 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebao) (P.bs ebco) (P.bs ebeo) (P.bs ebho) (P.bs ebio) (P.bs ebko)
theorem deg15_0_2_4_7_8_10 (ebap : P.b 0 15) (ebcp : P.b 2 15) (ebep : P.b 4 15) (ebhp : P.b 7 15) (ebip : P.b 8 15) (ebkp : P.b 10 15) : False :=
  forbid6 P 15 0 2 4 7 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebap) (P.bs ebcp) (P.bs ebep) (P.bs ebhp) (P.bs ebip) (P.bs ebkp)
theorem deg16_0_2_4_7_8_10 (ebaq : P.b 0 16) (ebcq : P.b 2 16) (ebeq : P.b 4 16) (ebhq : P.b 7 16) (ebiq : P.b 8 16) (ebkq : P.b 10 16) : False :=
  forbid6 P 16 0 2 4 7 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebcq) (P.bs ebeq) (P.bs ebhq) (P.bs ebiq) (P.bs ebkq)
theorem bad5_8_6 (ebfi : P.b 5 8) (ebgi : P.b 6 8) (erfi : P.r 5 8) (ergi : P.r 6 8) : False :=
  P.one 8 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erfi) (P.bs ebfi) (P.rs ergi) (P.bs ebgi)
theorem bad6_5_9 (ebfg : P.b 5 6) (ebfj : P.b 5 9) (erfg : P.r 5 6) (erfj : P.r 5 9) : False :=
  P.one 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erfg ebfg erfj ebfj
theorem bad5_9_6 (ebfj : P.b 5 9) (ebgj : P.b 6 9) (erfj : P.r 5 9) (ergj : P.r 6 9) : False :=
  P.one 9 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erfj) (P.bs ebfj) (P.rs ergj) (P.bs ebgj)
theorem bad5_11_6 (ebfl : P.b 5 11) (ebgl : P.b 6 11) (erfl : P.r 5 11) (ergl : P.r 6 11) : False :=
  P.one 11 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erfl) (P.bs ebfl) (P.rs ergl) (P.bs ebgl)
theorem bad6_5_12 (ebfg : P.b 5 6) (ebfm : P.b 5 12) (erfg : P.r 5 6) (erfm : P.r 5 12) : False :=
  P.one 5 6 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erfg ebfg erfm ebfm
theorem bad5_12_6 (ebfm : P.b 5 12) (ebgm : P.b 6 12) (erfm : P.r 5 12) (ergm : P.r 6 12) : False :=
  P.one 12 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erfm) (P.bs ebfm) (P.rs ergm) (P.bs ebgm)
theorem deg14_0_2_4_5_7_10 (ebao : P.b 0 14) (ebco : P.b 2 14) (ebeo : P.b 4 14) (ebfo : P.b 5 14) (ebho : P.b 7 14) (ebko : P.b 10 14) : False :=
  forbid6 P 14 0 2 4 5 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebao) (P.bs ebco) (P.bs ebeo) (P.bs ebfo) (P.bs ebho) (P.bs ebko)
theorem deg15_0_2_4_5_7_10 (ebap : P.b 0 15) (ebcp : P.b 2 15) (ebep : P.b 4 15) (ebfp : P.b 5 15) (ebhp : P.b 7 15) (ebkp : P.b 10 15) : False :=
  forbid6 P 15 0 2 4 5 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebap) (P.bs ebcp) (P.bs ebep) (P.bs ebfp) (P.bs ebhp) (P.bs ebkp)
theorem deg16_0_2_4_5_7_10 (ebaq : P.b 0 16) (ebcq : P.b 2 16) (ebeq : P.b 4 16) (ebfq : P.b 5 16) (ebhq : P.b 7 16) (ebkq : P.b 10 16) : False :=
  forbid6 P 16 0 2 4 5 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebcq) (P.bs ebeq) (P.bs ebfq) (P.bs ebhq) (P.bs ebkq)
theorem deg17_0_2_4_5_7_10 (ebar : P.b 0 17) (ebcr : P.b 2 17) (eber : P.b 4 17) (ebfr : P.b 5 17) (ebhr : P.b 7 17) (ebkr : P.b 10 17) : False :=
  forbid6 P 17 0 2 4 5 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebcr) (P.bs eber) (P.bs ebfr) (P.bs ebhr) (P.bs ebkr)
theorem bad1_5_3 (ebbf : P.b 1 5) (ebdf : P.b 3 5) (erbf : P.r 1 5) (erdf : P.r 3 5) : False :=
  P.one 5 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbf) (P.bs ebbf) (P.rs erdf) (P.bs ebdf)
theorem bad5_1_8 (ebbf : P.b 1 5) (ebbi : P.b 1 8) (erbf : P.r 1 5) (erbi : P.r 1 8) : False :=
  P.one 1 5 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erbf ebbf erbi ebbi
theorem bad6_3_8 (ebdg : P.b 3 6) (ebdi : P.b 3 8) (erdg : P.r 3 6) (erdi : P.r 3 8) : False :=
  P.one 3 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erdg ebdg erdi ebdi
theorem bad3_6_8 (ebdg : P.b 3 6) (ebgi : P.b 6 8) (erdg : P.r 3 6) (ergi : P.r 6 8) : False :=
  P.one 6 3 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdg) (P.bs ebdg) ergi ebgi
theorem bad5_1_11 (ebbf : P.b 1 5) (ebbl : P.b 1 11) (erbf : P.r 1 5) (erbl : P.r 1 11) : False :=
  P.one 1 5 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erbf ebbf erbl ebbl
theorem bad6_3_11 (ebdg : P.b 3 6) (ebdl : P.b 3 11) (erdg : P.r 3 6) (erdl : P.r 3 11) : False :=
  P.one 3 6 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erdg ebdg erdl ebdl
theorem bad3_6_11 (ebdg : P.b 3 6) (ebgl : P.b 6 11) (erdg : P.r 3 6) (ergl : P.r 6 11) : False :=
  P.one 6 3 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdg) (P.bs ebdg) ergl ebgl
theorem bad3_6_9 (ebdg : P.b 3 6) (ebgj : P.b 6 9) (erdg : P.r 3 6) (ergj : P.r 6 9) : False :=
  P.one 6 3 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdg) (P.bs ebdg) ergj ebgj
theorem bad5_1_6 (ebbf : P.b 1 5) (ebbg : P.b 1 6) (erbf : P.r 1 5) (erbg : P.r 1 6) : False :=
  P.one 1 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erbf ebbf erbg ebbg
theorem bad1_5_6 (ebbf : P.b 1 5) (ebfg : P.b 5 6) (erbf : P.r 1 5) (erfg : P.r 5 6) : False :=
  P.one 5 1 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbf) (P.bs ebbf) erfg ebfg
theorem bad3_8_6 (ebdi : P.b 3 8) (ebgi : P.b 6 8) (erdi : P.r 3 8) (ergi : P.r 6 8) : False :=
  P.one 8 3 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdi) (P.bs ebdi) (P.rs ergi) (P.bs ebgi)
theorem bad9_6_11 (ebgj : P.b 6 9) (ebgl : P.b 6 11) (ergj : P.r 6 9) (ergl : P.r 6 11) : False :=
  P.one 6 9 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ergj ebgj ergl ebgl
theorem bad3_8_11 (ebdi : P.b 3 8) (ebil : P.b 8 11) (erdi : P.r 3 8) (eril : P.r 8 11) : False :=
  P.one 8 3 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdi) (P.bs ebdi) eril ebil
theorem bad6_9_11 (ebgj : P.b 6 9) (ebjl : P.b 9 11) (ergj : P.r 6 9) (erjl : P.r 9 11) : False :=
  P.one 9 6 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ergj) (P.bs ebgj) erjl ebjl
theorem bad3_8_9 (ebdi : P.b 3 8) (ebij : P.b 8 9) (erdi : P.r 3 8) (erij : P.r 8 9) : False :=
  P.one 8 3 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdi) (P.bs ebdi) erij ebij
theorem bad6_11_9 (ebgl : P.b 6 11) (ebjl : P.b 9 11) (ergl : P.r 6 11) (erjl : P.r 9 11) : False :=
  P.one 11 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ergl) (P.bs ebgl) (P.rs erjl) (P.bs ebjl)
theorem bad9_6_12 (ebgj : P.b 6 9) (ebgm : P.b 6 12) (ergj : P.r 6 9) (ergm : P.r 6 12) : False :=
  P.one 6 9 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ergj ebgj ergm ebgm
theorem bad6_12_9 (ebgm : P.b 6 12) (ebjm : P.b 9 12) (ergm : P.r 6 12) (erjm : P.r 9 12) : False :=
  P.one 12 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ergm) (P.bs ebgm) (P.rs erjm) (P.bs ebjm)
theorem bad6_3_9 (ebdg : P.b 3 6) (ebdj : P.b 3 9) (erdg : P.r 3 6) (erdj : P.r 3 9) : False :=
  P.one 3 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erdg ebdg erdj ebdj
theorem bad8_6_11 (ebgi : P.b 6 8) (ebgl : P.b 6 11) (ergi : P.r 6 8) (ergl : P.r 6 11) : False :=
  P.one 6 8 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ergi ebgi ergl ebgl
theorem bad6_8_11 (ebgi : P.b 6 8) (ebil : P.b 8 11) (ergi : P.r 6 8) (eril : P.r 8 11) : False :=
  P.one 8 6 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ergi) (P.bs ebgi) eril ebil
theorem bad3_9_11 (ebdj : P.b 3 9) (ebjl : P.b 9 11) (erdj : P.r 3 9) (erjl : P.r 9 11) : False :=
  P.one 9 3 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdj) (P.bs ebdj) erjl ebjl
theorem bad3_9_6 (ebdj : P.b 3 9) (ebgj : P.b 6 9) (erdj : P.r 3 9) (ergj : P.r 6 9) : False :=
  P.one 9 3 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdj) (P.bs ebdj) (P.rs ergj) (P.bs ebgj)
theorem bad3_9_8 (ebdj : P.b 3 9) (ebij : P.b 8 9) (erdj : P.r 3 9) (erij : P.r 8 9) : False :=
  P.one 9 3 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdj) (P.bs ebdj) (P.rs erij) (P.bs ebij)
theorem bad6_11_8 (ebgl : P.b 6 11) (ebil : P.b 8 11) (ergl : P.r 6 11) (eril : P.r 8 11) : False :=
  P.one 11 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ergl) (P.bs ebgl) (P.rs eril) (P.bs ebil)
theorem bad8_6_12 (ebgi : P.b 6 8) (ebgm : P.b 6 12) (ergi : P.r 6 8) (ergm : P.r 6 12) : False :=
  P.one 6 8 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ergi ebgi ergm ebgm
end WildCycles.Table.Fourteen
