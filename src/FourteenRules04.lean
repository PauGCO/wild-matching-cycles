import TagsTwelveXI
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Table.Fourteen
variable (P : Desk 18 13 14 5)
theorem bad6_12_8 (ebgm : P.b 6 12) (ebim : P.b 8 12) (ergm : P.r 6 12) (erim : P.r 8 12) : False :=
  P.one 12 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ergm) (P.bs ebgm) (P.rs erim) (P.bs ebim)
theorem bad8_6_9 (ebgi : P.b 6 8) (ebgj : P.b 6 9) (ergi : P.r 6 8) (ergj : P.r 6 9) : False :=
  P.one 6 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ergi ebgi ergj ebgj
theorem bad6_8_9 (ebgi : P.b 6 8) (ebij : P.b 8 9) (ergi : P.r 6 8) (erij : P.r 8 9) : False :=
  P.one 8 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ergi) (P.bs ebgi) erij ebij
theorem bad3_11_9 (ebdl : P.b 3 11) (ebjl : P.b 9 11) (erdl : P.r 3 11) (erjl : P.r 9 11) : False :=
  P.one 11 3 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdl) (P.bs ebdl) (P.rs erjl) (P.bs ebjl)
theorem bad6_9_8 (ebgj : P.b 6 9) (ebij : P.b 8 9) (ergj : P.r 6 9) (erij : P.r 8 9) : False :=
  P.one 9 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ergj) (P.bs ebgj) (P.rs erij) (P.bs ebij)
theorem bad3_11_8 (ebdl : P.b 3 11) (ebil : P.b 8 11) (erdl : P.r 3 11) (eril : P.r 8 11) : False :=
  P.one 11 3 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdl) (P.bs ebdl) (P.rs eril) (P.bs ebil)
theorem bad3_11_6 (ebdl : P.b 3 11) (ebgl : P.b 6 11) (erdl : P.r 3 11) (ergl : P.r 6 11) : False :=
  P.one 11 3 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdl) (P.bs ebdl) (P.rs ergl) (P.bs ebgl)
theorem bad6_3_12 (ebdg : P.b 3 6) (ebdm : P.b 3 12) (erdg : P.r 3 6) (erdm : P.r 3 12) : False :=
  P.one 3 6 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erdg ebdg erdm ebdm
theorem bad3_12_9 (ebdm : P.b 3 12) (ebjm : P.b 9 12) (erdm : P.r 3 12) (erjm : P.r 9 12) : False :=
  P.one 12 3 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdm) (P.bs ebdm) (P.rs erjm) (P.bs ebjm)
theorem bad3_12_8 (ebdm : P.b 3 12) (ebim : P.b 8 12) (erdm : P.r 3 12) (erim : P.r 8 12) : False :=
  P.one 12 3 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdm) (P.bs ebdm) (P.rs erim) (P.bs ebim)
theorem bad3_12_6 (ebdm : P.b 3 12) (ebgm : P.b 6 12) (erdm : P.r 3 12) (ergm : P.r 6 12) : False :=
  P.one 12 3 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdm) (P.bs ebdm) (P.rs ergm) (P.bs ebgm)
theorem deg14_0_2_3_4_7_10 (ebao : P.b 0 14) (ebco : P.b 2 14) (ebdo : P.b 3 14) (ebeo : P.b 4 14) (ebho : P.b 7 14) (ebko : P.b 10 14) : False :=
  forbid6 P 14 0 2 3 4 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebao) (P.bs ebco) (P.bs ebdo) (P.bs ebeo) (P.bs ebho) (P.bs ebko)
theorem deg15_0_2_3_4_7_10 (ebap : P.b 0 15) (ebcp : P.b 2 15) (ebdp : P.b 3 15) (ebep : P.b 4 15) (ebhp : P.b 7 15) (ebkp : P.b 10 15) : False :=
  forbid6 P 15 0 2 3 4 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebap) (P.bs ebcp) (P.bs ebdp) (P.bs ebep) (P.bs ebhp) (P.bs ebkp)
theorem deg16_0_2_3_4_7_10 (ebaq : P.b 0 16) (ebcq : P.b 2 16) (ebdq : P.b 3 16) (ebeq : P.b 4 16) (ebhq : P.b 7 16) (ebkq : P.b 10 16) : False :=
  forbid6 P 16 0 2 3 4 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebcq) (P.bs ebdq) (P.bs ebeq) (P.bs ebhq) (P.bs ebkq)
theorem deg17_0_2_3_4_7_10 (ebar : P.b 0 17) (ebcr : P.b 2 17) (ebdr : P.b 3 17) (eber : P.b 4 17) (ebhr : P.b 7 17) (ebkr : P.b 10 17) : False :=
  forbid6 P 17 0 2 3 4 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebcr) (P.bs ebdr) (P.bs eber) (P.bs ebhr) (P.bs ebkr)
theorem bad3_1_6 (ebbd : P.b 1 3) (ebbg : P.b 1 6) (erbd : P.r 1 3) (erbg : P.r 1 6) : False :=
  P.one 1 3 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erbd ebbd erbg ebbg
theorem bad6_1_8 (ebbg : P.b 1 6) (ebbi : P.b 1 8) (erbg : P.r 1 6) (erbi : P.r 1 8) : False :=
  P.one 1 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erbg ebbg erbi ebbi
theorem bad5_3_8 (ebdf : P.b 3 5) (ebdi : P.b 3 8) (erdf : P.r 3 5) (erdi : P.r 3 8) : False :=
  P.one 3 5 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erdf ebdf erdi ebdi
theorem bad3_5_8 (ebdf : P.b 3 5) (ebfi : P.b 5 8) (erdf : P.r 3 5) (erfi : P.r 5 8) : False :=
  P.one 5 3 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdf) (P.bs ebdf) erfi ebfi
theorem bad6_1_11 (ebbg : P.b 1 6) (ebbl : P.b 1 11) (erbg : P.r 1 6) (erbl : P.r 1 11) : False :=
  P.one 1 6 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erbg ebbg erbl ebbl
theorem bad5_3_11 (ebdf : P.b 3 5) (ebdl : P.b 3 11) (erdf : P.r 3 5) (erdl : P.r 3 11) : False :=
  P.one 3 5 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erdf ebdf erdl ebdl
theorem bad3_5_11 (ebdf : P.b 3 5) (ebfl : P.b 5 11) (erdf : P.r 3 5) (erfl : P.r 5 11) : False :=
  P.one 5 3 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdf) (P.bs ebdf) erfl ebfl
theorem bad3_5_9 (ebdf : P.b 3 5) (ebfj : P.b 5 9) (erdf : P.r 3 5) (erfj : P.r 5 9) : False :=
  P.one 5 3 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdf) (P.bs ebdf) erfj ebfj
theorem bad1_6_3 (ebbg : P.b 1 6) (ebdg : P.b 3 6) (erbg : P.r 1 6) (erdg : P.r 3 6) : False :=
  P.one 6 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbg) (P.bs ebbg) (P.rs erdg) (P.bs ebdg)
theorem bad1_6_5 (ebbg : P.b 1 6) (ebfg : P.b 5 6) (erbg : P.r 1 6) (erfg : P.r 5 6) : False :=
  P.one 6 1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbg) (P.bs ebbg) (P.rs erfg) (P.bs ebfg)
theorem bad9_5_11 (ebfj : P.b 5 9) (ebfl : P.b 5 11) (erfj : P.r 5 9) (erfl : P.r 5 11) : False :=
  P.one 5 9 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erfj ebfj erfl ebfl
theorem bad5_9_11 (ebfj : P.b 5 9) (ebjl : P.b 9 11) (erfj : P.r 5 9) (erjl : P.r 9 11) : False :=
  P.one 9 5 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erfj) (P.bs ebfj) erjl ebjl
theorem bad9_5_12 (ebfj : P.b 5 9) (ebfm : P.b 5 12) (erfj : P.r 5 9) (erfm : P.r 5 12) : False :=
  P.one 5 9 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erfj ebfj erfm ebfm
theorem bad5_3_9 (ebdf : P.b 3 5) (ebdj : P.b 3 9) (erdf : P.r 3 5) (erdj : P.r 3 9) : False :=
  P.one 3 5 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erdf ebdf erdj ebdj
theorem bad8_5_11 (ebfi : P.b 5 8) (ebfl : P.b 5 11) (erfi : P.r 5 8) (erfl : P.r 5 11) : False :=
  P.one 5 8 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erfi ebfi erfl ebfl
theorem bad5_8_11 (ebfi : P.b 5 8) (ebil : P.b 8 11) (erfi : P.r 5 8) (eril : P.r 8 11) : False :=
  P.one 8 5 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erfi) (P.bs ebfi) eril ebil
theorem bad5_11_8 (ebfl : P.b 5 11) (ebil : P.b 8 11) (erfl : P.r 5 11) (eril : P.r 8 11) : False :=
  P.one 11 5 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erfl) (P.bs ebfl) (P.rs eril) (P.bs ebil)
theorem bad8_5_12 (ebfi : P.b 5 8) (ebfm : P.b 5 12) (erfi : P.r 5 8) (erfm : P.r 5 12) : False :=
  P.one 5 8 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erfi ebfi erfm ebfm
theorem bad5_12_8 (ebfm : P.b 5 12) (ebim : P.b 8 12) (erfm : P.r 5 12) (erim : P.r 8 12) : False :=
  P.one 12 5 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erfm) (P.bs ebfm) (P.rs erim) (P.bs ebim)
theorem bad8_5_9 (ebfi : P.b 5 8) (ebfj : P.b 5 9) (erfi : P.r 5 8) (erfj : P.r 5 9) : False :=
  P.one 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erfi ebfi erfj ebfj
theorem bad5_8_9 (ebfi : P.b 5 8) (ebij : P.b 8 9) (erfi : P.r 5 8) (erij : P.r 8 9) : False :=
  P.one 8 5 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erfi) (P.bs ebfi) erij ebij
theorem bad5_9_8 (ebfj : P.b 5 9) (ebij : P.b 8 9) (erfj : P.r 5 9) (erij : P.r 8 9) : False :=
  P.one 9 5 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erfj) (P.bs ebfj) (P.rs erij) (P.bs ebij)
theorem bad5_3_12 (ebdf : P.b 3 5) (ebdm : P.b 3 12) (erdf : P.r 3 5) (erdm : P.r 3 12) : False :=
  P.one 3 5 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erdf ebdf erdm ebdm
theorem bad5_3_6 (ebdf : P.b 3 5) (ebdg : P.b 3 6) (erdf : P.r 3 5) (erdg : P.r 3 6) : False :=
  P.one 3 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erdf ebdf erdg ebdg
theorem bad3_5_6 (ebdf : P.b 3 5) (ebfg : P.b 5 6) (erdf : P.r 3 5) (erfg : P.r 5 6) : False :=
  P.one 5 3 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdf) (P.bs ebdf) erfg ebfg
theorem bad1_8_9 (ebbi : P.b 1 8) (ebij : P.b 8 9) (erbi : P.r 1 8) (erij : P.r 8 9) : False :=
  P.one 8 1 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbi) (P.bs ebbi) erij ebij
theorem bad3_6_5 (ebdg : P.b 3 6) (ebfg : P.b 5 6) (erdg : P.r 3 6) (erfg : P.r 5 6) : False :=
  P.one 6 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdg) (P.bs ebdg) (P.rs erfg) (P.bs ebfg)
theorem bad8_1_11 (ebbi : P.b 1 8) (ebbl : P.b 1 11) (erbi : P.r 1 8) (erbl : P.r 1 11) : False :=
  P.one 1 8 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erbi ebbi erbl ebbl
theorem bad9_3_11 (ebdj : P.b 3 9) (ebdl : P.b 3 11) (erdj : P.r 3 9) (erdl : P.r 3 11) : False :=
  P.one 3 9 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erdj ebdj erdl ebdl
theorem bad1_8_11 (ebbi : P.b 1 8) (ebil : P.b 8 11) (erbi : P.r 1 8) (eril : P.r 8 11) : False :=
  P.one 8 1 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbi) (P.bs ebbi) eril ebil
theorem bad8_1_9 (ebbi : P.b 1 8) (ebbj : P.b 1 9) (erbi : P.r 1 8) (erbj : P.r 1 9) : False :=
  P.one 1 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erbi ebbi erbj ebbj
theorem bad5_6_9 (ebfg : P.b 5 6) (ebgj : P.b 6 9) (erfg : P.r 5 6) (ergj : P.r 6 9) : False :=
  P.one 6 5 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erfg) (P.bs ebfg) ergj ebgj
theorem bad9_3_12 (ebdj : P.b 3 9) (ebdm : P.b 3 12) (erdj : P.r 3 9) (erdm : P.r 3 12) : False :=
  P.one 3 9 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erdj ebdj erdm ebdm
theorem bad3_1_9 (ebbd : P.b 1 3) (ebbj : P.b 1 9) (erbd : P.r 1 3) (erbj : P.r 1 9) : False :=
  P.one 1 3 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erbd ebbd erbj ebbj
theorem bad6_1_9 (ebbg : P.b 1 6) (ebbj : P.b 1 9) (erbg : P.r 1 6) (erbj : P.r 1 9) : False :=
  P.one 1 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erbg ebbg erbj ebbj
theorem bad1_9_8 (ebbj : P.b 1 9) (ebij : P.b 8 9) (erbj : P.r 1 9) (erij : P.r 8 9) : False :=
  P.one 9 1 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbj) (P.bs ebbj) (P.rs erij) (P.bs ebij)
theorem bad5_1_9 (ebbf : P.b 1 5) (ebbj : P.b 1 9) (erbf : P.r 1 5) (erbj : P.r 1 9) : False :=
  P.one 1 5 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erbf ebbf erbj ebbj
theorem bad9_1_11 (ebbj : P.b 1 9) (ebbl : P.b 1 11) (erbj : P.r 1 9) (erbl : P.r 1 11) : False :=
  P.one 1 9 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erbj ebbj erbl ebbl
theorem bad8_3_11 (ebdi : P.b 3 8) (ebdl : P.b 3 11) (erdi : P.r 3 8) (erdl : P.r 3 11) : False :=
  P.one 3 8 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erdi ebdi erdl ebdl
theorem bad1_9_11 (ebbj : P.b 1 9) (ebjl : P.b 9 11) (erbj : P.r 1 9) (erjl : P.r 9 11) : False :=
  P.one 9 1 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbj) (P.bs ebbj) erjl ebjl
theorem bad8_3_12 (ebdi : P.b 3 8) (ebdm : P.b 3 12) (erdi : P.r 3 8) (erdm : P.r 3 12) : False :=
  P.one 3 8 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erdi ebdi erdm ebdm
theorem bad8_3_9 (ebdi : P.b 3 8) (ebdj : P.b 3 9) (erdi : P.r 3 8) (erdj : P.r 3 9) : False :=
  P.one 3 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erdi ebdi erdj ebdj
theorem bad1_11_9 (ebbl : P.b 1 11) (ebjl : P.b 9 11) (erbl : P.r 1 11) (erjl : P.r 9 11) : False :=
  P.one 11 1 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbl) (P.bs ebbl) (P.rs erjl) (P.bs ebjl)
theorem bad1_11_8 (ebbl : P.b 1 11) (ebil : P.b 8 11) (erbl : P.r 1 11) (eril : P.r 8 11) : False :=
  P.one 11 1 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbl) (P.bs ebbl) (P.rs eril) (P.bs ebil)
theorem bad6_1_12 (ebbg : P.b 1 6) (ebbm : P.b 1 12) (erbg : P.r 1 6) (erbm : P.r 1 12) : False :=
  P.one 1 6 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erbg ebbg erbm ebbm
theorem bad5_1_12 (ebbf : P.b 1 5) (ebbm : P.b 1 12) (erbf : P.r 1 5) (erbm : P.r 1 12) : False :=
  P.one 1 5 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erbf ebbf erbm ebbm
theorem bad9_1_12 (ebbj : P.b 1 9) (ebbm : P.b 1 12) (erbj : P.r 1 9) (erbm : P.r 1 12) : False :=
  P.one 1 9 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erbj ebbj erbm ebbm
theorem bad1_12_9 (ebbm : P.b 1 12) (ebjm : P.b 9 12) (erbm : P.r 1 12) (erjm : P.r 9 12) : False :=
  P.one 12 1 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbm) (P.bs ebbm) (P.rs erjm) (P.bs ebjm)
theorem bad8_1_12 (ebbi : P.b 1 8) (ebbm : P.b 1 12) (erbi : P.r 1 8) (erbm : P.r 1 12) : False :=
  P.one 1 8 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erbi ebbi erbm ebbm
theorem bad1_12_8 (ebbm : P.b 1 12) (ebim : P.b 8 12) (erbm : P.r 1 12) (erim : P.r 8 12) : False :=
  P.one 12 1 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbm) (P.bs ebbm) (P.rs erim) (P.bs ebim)
theorem deg14_0_1_2_4_7_10 (ebao : P.b 0 14) (ebbo : P.b 1 14) (ebco : P.b 2 14) (ebeo : P.b 4 14) (ebho : P.b 7 14) (ebko : P.b 10 14) : False :=
  forbid6 P 14 0 1 2 4 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebao) (P.bs ebbo) (P.bs ebco) (P.bs ebeo) (P.bs ebho) (P.bs ebko)
theorem deg15_0_1_2_4_7_10 (ebap : P.b 0 15) (ebbp : P.b 1 15) (ebcp : P.b 2 15) (ebep : P.b 4 15) (ebhp : P.b 7 15) (ebkp : P.b 10 15) : False :=
  forbid6 P 15 0 1 2 4 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebap) (P.bs ebbp) (P.bs ebcp) (P.bs ebep) (P.bs ebhp) (P.bs ebkp)
theorem deg16_0_1_2_4_7_10 (ebaq : P.b 0 16) (ebbq : P.b 1 16) (ebcq : P.b 2 16) (ebeq : P.b 4 16) (ebhq : P.b 7 16) (ebkq : P.b 10 16) : False :=
  forbid6 P 16 0 1 2 4 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebbq) (P.bs ebcq) (P.bs ebeq) (P.bs ebhq) (P.bs ebkq)
theorem deg17_0_1_2_4_7_10 (ebar : P.b 0 17) (ebbr : P.b 1 17) (ebcr : P.b 2 17) (eber : P.b 4 17) (ebhr : P.b 7 17) (ebkr : P.b 10 17) : False :=
  forbid6 P 17 0 1 2 4 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebbr) (P.bs ebcr) (P.bs eber) (P.bs ebhr) (P.bs ebkr)
theorem bad3_12_11 (ebdm : P.b 3 12) (eblm : P.b 11 12) (erdm : P.r 3 12) (erlm : P.r 11 12) : False :=
  P.one 12 3 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdm) (P.bs ebdm) (P.rs erlm) (P.bs eblm)
theorem bad1_9_12 (ebbj : P.b 1 9) (ebjm : P.b 9 12) (erbj : P.r 1 9) (erjm : P.r 9 12) : False :=
  P.one 9 1 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbj) (P.bs ebbj) erjm ebjm
theorem bad3_11_12 (ebdl : P.b 3 11) (eblm : P.b 11 12) (erdl : P.r 3 11) (erlm : P.r 11 12) : False :=
  P.one 11 3 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdl) (P.bs ebdl) erlm eblm
theorem deg14_0_2_4_7_10_12 (ebao : P.b 0 14) (ebco : P.b 2 14) (ebeo : P.b 4 14) (ebho : P.b 7 14) (ebko : P.b 10 14) (ebmo : P.b 12 14) : False :=
  forbid6 P 14 0 2 4 7 10 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebao) (P.bs ebco) (P.bs ebeo) (P.bs ebho) (P.bs ebko) (P.bs ebmo)
theorem bad1_6_12 (ebbg : P.b 1 6) (ebgm : P.b 6 12) (erbg : P.r 1 6) (ergm : P.r 6 12) : False :=
  P.one 6 1 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbg) (P.bs ebbg) ergm ebgm
theorem bad1_5_8 (ebbf : P.b 1 5) (ebfi : P.b 5 8) (erbf : P.r 1 5) (erfi : P.r 5 8) : False :=
  P.one 5 1 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbf) (P.bs ebbf) erfi ebfi
theorem bad1_6_9 (ebbg : P.b 1 6) (ebgj : P.b 6 9) (erbg : P.r 1 6) (ergj : P.r 6 9) : False :=
  P.one 6 1 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbg) (P.bs ebbg) ergj ebgj
theorem bad4_15_9 (ebep : P.b 4 15) (ebjp : P.b 9 15) (erep : P.r 4 15) (erjp : P.r 9 15) : False :=
  P.one 15 4 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erep) (P.bs ebep) (P.rs erjp) (P.bs ebjp)
theorem bad4_15_11 (ebep : P.b 4 15) (eblp : P.b 11 15) (erep : P.r 4 15) (erlp : P.r 11 15) : False :=
  P.one 15 4 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erep) (P.bs ebep) (P.rs erlp) (P.bs eblp)
theorem bad1_15_2 (ebbp : P.b 1 15) (ebcp : P.b 2 15) (erbp : P.r 1 15) (ercp : P.r 2 15) : False :=
  P.one 15 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbp) (P.bs ebbp) (P.rs ercp) (P.bs ebcp)
theorem bad1_17_2 (ebbr : P.b 1 17) (ebcr : P.b 2 17) (erbr : P.r 1 17) (ercr : P.r 2 17) : False :=
  P.one 17 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbr) (P.bs ebbr) (P.rs ercr) (P.bs ebcr)
theorem bad1_16_2 (ebbq : P.b 1 16) (ebcq : P.b 2 16) (erbq : P.r 1 16) (ercq : P.r 2 16) : False :=
  P.one 16 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbq) (P.bs ebbq) (P.rs ercq) (P.bs ebcq)
theorem bad3_4_14 (ebde : P.b 3 4) (ebeo : P.b 4 14) (erde : P.r 3 4) (ereo : P.r 4 14) : False :=
  P.one 4 3 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erde) (P.bs ebde) ereo ebeo
theorem bad3_5_15 (ebdf : P.b 3 5) (ebfp : P.b 5 15) (erdf : P.r 3 5) (erfp : P.r 5 15) : False :=
  P.one 5 3 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdf) (P.bs ebdf) erfp ebfp
theorem bad3_5_17 (ebdf : P.b 3 5) (ebfr : P.b 5 17) (erdf : P.r 3 5) (erfr : P.r 5 17) : False :=
  P.one 5 3 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdf) (P.bs ebdf) erfr ebfr
theorem bad3_5_16 (ebdf : P.b 3 5) (ebfq : P.b 5 16) (erdf : P.r 3 5) (erfq : P.r 5 16) : False :=
  P.one 5 3 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdf) (P.bs ebdf) erfq ebfq
theorem bad2_14_5 (ebco : P.b 2 14) (ebfo : P.b 5 14) (erco : P.r 2 14) (erfo : P.r 5 14) : False :=
  P.one 14 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erco) (P.bs ebco) (P.rs erfo) (P.bs ebfo)
theorem bad3_5_14 (ebdf : P.b 3 5) (ebfo : P.b 5 14) (erdf : P.r 3 5) (erfo : P.r 5 14) : False :=
  P.one 5 3 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdf) (P.bs ebdf) erfo ebfo
theorem bad3_7_15 (ebdh : P.b 3 7) (ebhp : P.b 7 15) (erdh : P.r 3 7) (erhp : P.r 7 15) : False :=
  P.one 7 3 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdh) (P.bs ebdh) erhp ebhp
theorem bad2_17_5 (ebcr : P.b 2 17) (ebfr : P.b 5 17) (ercr : P.r 2 17) (erfr : P.r 5 17) : False :=
  P.one 17 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ercr) (P.bs ebcr) (P.rs erfr) (P.bs ebfr)
theorem bad2_16_5 (ebcq : P.b 2 16) (ebfq : P.b 5 16) (ercq : P.r 2 16) (erfq : P.r 5 16) : False :=
  P.one 16 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ercq) (P.bs ebcq) (P.rs erfq) (P.bs ebfq)
theorem bad2_14_7 (ebco : P.b 2 14) (ebho : P.b 7 14) (erco : P.r 2 14) (erho : P.r 7 14) : False :=
  P.one 14 2 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erco) (P.bs ebco) (P.rs erho) (P.bs ebho)
theorem bad4_14_7 (ebeo : P.b 4 14) (ebho : P.b 7 14) (ereo : P.r 4 14) (erho : P.r 7 14) : False :=
  P.one 14 4 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ereo) (P.bs ebeo) (P.rs erho) (P.bs ebho)
theorem bad3_7_14 (ebdh : P.b 3 7) (ebho : P.b 7 14) (erdh : P.r 3 7) (erho : P.r 7 14) : False :=
  P.one 7 3 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdh) (P.bs ebdh) erho ebho
theorem bad4_7_14 (ebeh : P.b 4 7) (ebho : P.b 7 14) (ereh : P.r 4 7) (erho : P.r 7 14) : False :=
  P.one 7 4 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ereh) (P.bs ebeh) erho ebho
theorem bad4_15_10 (ebep : P.b 4 15) (ebkp : P.b 10 15) (erep : P.r 4 15) (erkp : P.r 10 15) : False :=
  P.one 15 4 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erep) (P.bs ebep) (P.rs erkp) (P.bs ebkp)
theorem bad12_7_14 (ebhm : P.b 7 12) (ebho : P.b 7 14) (erhm : P.r 7 12) (erho : P.r 7 14) : False :=
  P.one 7 12 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erhm ebhm erho ebho
theorem bad2_14_9 (ebco : P.b 2 14) (ebjo : P.b 9 14) (erco : P.r 2 14) (erjo : P.r 9 14) : False :=
  P.one 14 2 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erco) (P.bs ebco) (P.rs erjo) (P.bs ebjo)
theorem bad2_14_10 (ebco : P.b 2 14) (ebko : P.b 10 14) (erco : P.r 2 14) (erko : P.r 10 14) : False :=
  P.one 14 2 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erco) (P.bs ebco) (P.rs erko) (P.bs ebko)
theorem bad4_14_10 (ebeo : P.b 4 14) (ebko : P.b 10 14) (ereo : P.r 4 14) (erko : P.r 10 14) : False :=
  P.one 14 4 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ereo) (P.bs ebeo) (P.rs erko) (P.bs ebko)
theorem bad4_10_14 (ebek : P.b 4 10) (ebko : P.b 10 14) (erek : P.r 4 10) (erko : P.r 10 14) : False :=
  P.one 10 4 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erek) (P.bs ebek) erko ebko
theorem bad4_15_7 (ebep : P.b 4 15) (ebhp : P.b 7 15) (erep : P.r 4 15) (erhp : P.r 7 15) : False :=
  P.one 15 4 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erep) (P.bs ebep) (P.rs erhp) (P.bs ebhp)
theorem bad2_14_11 (ebco : P.b 2 14) (eblo : P.b 11 14) (erco : P.r 2 14) (erlo : P.r 11 14) : False :=
  P.one 14 2 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erco) (P.bs ebco) (P.rs erlo) (P.bs eblo)
theorem bad12_7_15 (ebhm : P.b 7 12) (ebhp : P.b 7 15) (erhm : P.r 7 12) (erhp : P.r 7 15) : False :=
  P.one 7 12 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erhm ebhm erhp ebhp
theorem bad12_7_17 (ebhm : P.b 7 12) (ebhr : P.b 7 17) (erhm : P.r 7 12) (erhr : P.r 7 17) : False :=
  P.one 7 12 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erhm ebhm erhr ebhr
theorem bad12_7_16 (ebhm : P.b 7 12) (ebhq : P.b 7 16) (erhm : P.r 7 12) (erhq : P.r 7 16) : False :=
  P.one 7 12 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erhm ebhm erhq ebhq
theorem bad2_14_12 (ebco : P.b 2 14) (ebmo : P.b 12 14) (erco : P.r 2 14) (ermo : P.r 12 14) : False :=
  P.one 14 2 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erco) (P.bs ebco) (P.rs ermo) (P.bs ebmo)
theorem bad2_15_14 (ebcp : P.b 2 15) (ebop : P.b 14 15) (ercp : P.r 2 15) (erop : P.r 14 15) : False :=
  P.one 15 2 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ercp) (P.bs ebcp) (P.rs erop) (P.bs ebop)
theorem bad2_16_14 (ebcq : P.b 2 16) (eboq : P.b 14 16) (ercq : P.r 2 16) (eroq : P.r 14 16) : False :=
  P.one 16 2 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ercq) (P.bs ebcq) (P.rs eroq) (P.bs eboq)
theorem bad2_17_14 (ebcr : P.b 2 17) (ebor : P.b 14 17) (ercr : P.r 2 17) (eror : P.r 14 17) : False :=
  P.one 17 2 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ercr) (P.bs ebcr) (P.rs eror) (P.bs ebor)
theorem bad3_15_4 (ebdp : P.b 3 15) (ebep : P.b 4 15) (erdp : P.r 3 15) (erep : P.r 4 15) : False :=
  P.one 15 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdp) (P.bs ebdp) (P.rs erep) (P.bs ebep)
theorem bad0_15_5 (ebap : P.b 0 15) (ebfp : P.b 5 15) (erap : P.r 0 15) (erfp : P.r 5 15) : False :=
  P.one 15 0 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erap) (P.bs ebap) (P.rs erfp) (P.bs ebfp)
theorem bad0_15_7 (ebap : P.b 0 15) (ebhp : P.b 7 15) (erap : P.r 0 15) (erhp : P.r 7 15) : False :=
  P.one 15 0 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erap) (P.bs ebap) (P.rs erhp) (P.bs ebhp)
theorem bad0_15_9 (ebap : P.b 0 15) (ebjp : P.b 9 15) (erap : P.r 0 15) (erjp : P.r 9 15) : False :=
  P.one 15 0 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erap) (P.bs ebap) (P.rs erjp) (P.bs ebjp)
theorem bad0_15_10 (ebap : P.b 0 15) (ebkp : P.b 10 15) (erap : P.r 0 15) (erkp : P.r 10 15) : False :=
  P.one 15 0 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erap) (P.bs ebap) (P.rs erkp) (P.bs ebkp)
theorem bad0_17_6 (ebar : P.b 0 17) (ebgr : P.b 6 17) (erar : P.r 0 17) (ergr : P.r 6 17) : False :=
  P.one 17 0 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erar) (P.bs ebar) (P.rs ergr) (P.bs ebgr)
theorem bad0_17_9 (ebar : P.b 0 17) (ebjr : P.b 9 17) (erar : P.r 0 17) (erjr : P.r 9 17) : False :=
  P.one 17 0 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erar) (P.bs ebar) (P.rs erjr) (P.bs ebjr)
theorem bad0_17_11 (ebar : P.b 0 17) (eblr : P.b 11 17) (erar : P.r 0 17) (erlr : P.r 11 17) : False :=
  P.one 17 0 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erar) (P.bs ebar) (P.rs erlr) (P.bs eblr)
theorem bad0_16_9 (ebaq : P.b 0 16) (ebjq : P.b 9 16) (eraq : P.r 0 16) (erjq : P.r 9 16) : False :=
  P.one 16 0 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs eraq) (P.bs ebaq) (P.rs erjq) (P.bs ebjq)
theorem bad0_16_11 (ebaq : P.b 0 16) (eblq : P.b 11 16) (eraq : P.r 0 16) (erlq : P.r 11 16) : False :=
  P.one 16 0 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs eraq) (P.bs ebaq) (P.rs erlq) (P.bs eblq)
theorem bad0_14_5 (ebao : P.b 0 14) (ebfo : P.b 5 14) (erao : P.r 0 14) (erfo : P.r 5 14) : False :=
  P.one 14 0 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erao) (P.bs ebao) (P.rs erfo) (P.bs ebfo)
theorem bad1_7_15 (ebbh : P.b 1 7) (ebhp : P.b 7 15) (erbh : P.r 1 7) (erhp : P.r 7 15) : False :=
  P.one 7 1 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbh) (P.bs ebbh) erhp ebhp
theorem bad0_14_7 (ebao : P.b 0 14) (ebho : P.b 7 14) (erao : P.r 0 14) (erho : P.r 7 14) : False :=
  P.one 14 0 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erao) (P.bs ebao) (P.rs erho) (P.bs ebho)
theorem bad1_7_14 (ebbh : P.b 1 7) (ebho : P.b 7 14) (erbh : P.r 1 7) (erho : P.r 7 14) : False :=
  P.one 7 1 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbh) (P.bs ebbh) erho ebho
theorem bad0_14_9 (ebao : P.b 0 14) (ebjo : P.b 9 14) (erao : P.r 0 14) (erjo : P.r 9 14) : False :=
  P.one 14 0 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erao) (P.bs ebao) (P.rs erjo) (P.bs ebjo)
theorem bad0_14_10 (ebao : P.b 0 14) (ebko : P.b 10 14) (erao : P.r 0 14) (erko : P.r 10 14) : False :=
  P.one 14 0 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erao) (P.bs ebao) (P.rs erko) (P.bs ebko)
theorem bad0_14_12 (ebao : P.b 0 14) (ebmo : P.b 12 14) (erao : P.r 0 14) (ermo : P.r 12 14) : False :=
  P.one 14 0 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erao) (P.bs ebao) (P.rs ermo) (P.bs ebmo)
theorem bad0_15_14 (ebap : P.b 0 15) (ebop : P.b 14 15) (erap : P.r 0 15) (erop : P.r 14 15) : False :=
  P.one 15 0 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erap) (P.bs ebap) (P.rs erop) (P.bs ebop)
theorem bad0_16_14 (ebaq : P.b 0 16) (eboq : P.b 14 16) (eraq : P.r 0 16) (eroq : P.r 14 16) : False :=
  P.one 16 0 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs eraq) (P.bs ebaq) (P.rs eroq) (P.bs eboq)
theorem bad0_17_14 (ebar : P.b 0 17) (ebor : P.b 14 17) (erar : P.r 0 17) (eror : P.r 14 17) : False :=
  P.one 17 0 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erar) (P.bs ebar) (P.rs eror) (P.bs ebor)
theorem deg17_0_2_3_4_5_6 (ebar : P.b 0 17) (ebcr : P.b 2 17) (ebdr : P.b 3 17) (eber : P.b 4 17) (ebfr : P.b 5 17) (ebgr : P.b 6 17) : False :=
  forbid6 P 17 0 2 3 4 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebcr) (P.bs ebdr) (P.bs eber) (P.bs ebfr) (P.bs ebgr)
theorem bad0_15_12 (ebap : P.b 0 15) (ebmp : P.b 12 15) (erap : P.r 0 15) (ermp : P.r 12 15) : False :=
  P.one 15 0 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erap) (P.bs ebap) (P.rs ermp) (P.bs ebmp)
theorem bad0_17_12 (ebar : P.b 0 17) (ebmr : P.b 12 17) (erar : P.r 0 17) (ermr : P.r 12 17) : False :=
  P.one 17 0 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erar) (P.bs ebar) (P.rs ermr) (P.bs ebmr)
theorem bad0_16_12 (ebaq : P.b 0 16) (ebmq : P.b 12 16) (eraq : P.r 0 16) (ermq : P.r 12 16) : False :=
  P.one 16 0 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs eraq) (P.bs ebaq) (P.rs ermq) (P.bs ebmq)
theorem bad5_4_13 (ebef : P.b 4 5) (eben : P.b 4 13) (eref : P.r 4 5) (eren : P.r 4 13) : False :=
  P.one 4 5 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) eref ebef eren eben
theorem bad5_6_14 (ebfg : P.b 5 6) (ebgo : P.b 6 14) (erfg : P.r 5 6) (ergo : P.r 6 14) : False :=
  P.one 6 5 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erfg) (P.bs ebfg) ergo ebgo
theorem bad5_10_15 (ebfk : P.b 5 10) (ebkp : P.b 10 15) (erfk : P.r 5 10) (erkp : P.r 10 15) : False :=
  P.one 10 5 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erfk) (P.bs ebfk) erkp ebkp
theorem bad2_10_15 (ebck : P.b 2 10) (ebkp : P.b 10 15) (erck : P.r 2 10) (erkp : P.r 10 15) : False :=
  P.one 10 2 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erck) (P.bs ebck) erkp ebkp
theorem bad0_10_15 (ebak : P.b 0 10) (ebkp : P.b 10 15) (erak : P.r 0 10) (erkp : P.r 10 15) : False :=
  P.one 10 0 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erak) (P.bs ebak) erkp ebkp
theorem bad2_15_12 (ebcp : P.b 2 15) (ebmp : P.b 12 15) (ercp : P.r 2 15) (ermp : P.r 12 15) : False :=
  P.one 15 2 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ercp) (P.bs ebcp) (P.rs ermp) (P.bs ebmp)
theorem bad2_7_15 (ebch : P.b 2 7) (ebhp : P.b 7 15) (erch : P.r 2 7) (erhp : P.r 7 15) : False :=
  P.one 7 2 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erch) (P.bs ebch) erhp ebhp
theorem bad0_10_14 (ebak : P.b 0 10) (ebko : P.b 10 14) (erak : P.r 0 10) (erko : P.r 10 14) : False :=
  P.one 10 0 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erak) (P.bs ebak) erko ebko
theorem bad13_7_16 (ebhn : P.b 7 13) (ebhq : P.b 7 16) (erhn : P.r 7 13) (erhq : P.r 7 16) : False :=
  P.one 7 13 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erhn ebhn erhq ebhq
theorem bad7_13_16 (ebhn : P.b 7 13) (ebnq : P.b 13 16) (erhn : P.r 7 13) (ernq : P.r 13 16) : False :=
  P.one 13 7 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erhn) (P.bs ebhn) ernq ebnq
theorem bad13_7_17 (ebhn : P.b 7 13) (ebhr : P.b 7 17) (erhn : P.r 7 13) (erhr : P.r 7 17) : False :=
  P.one 7 13 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erhn ebhn erhr ebhr
theorem bad7_13_17 (ebhn : P.b 7 13) (ebnr : P.b 13 17) (erhn : P.r 7 13) (ernr : P.r 13 17) : False :=
  P.one 13 7 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erhn) (P.bs ebhn) ernr ebnr
theorem bad2_13_7 (ebcn : P.b 2 13) (ebhn : P.b 7 13) (ercn : P.r 2 13) (erhn : P.r 7 13) : False :=
  P.one 13 2 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ercn) (P.bs ebcn) (P.rs erhn) (P.bs ebhn)
theorem bad13_7_15 (ebhn : P.b 7 13) (ebhp : P.b 7 15) (erhn : P.r 7 13) (erhp : P.r 7 15) : False :=
  P.one 7 13 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erhn ebhn erhp ebhp
theorem bad12_7_13 (ebhm : P.b 7 12) (ebhn : P.b 7 13) (erhm : P.r 7 12) (erhn : P.r 7 13) : False :=
  P.one 7 12 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erhm ebhm erhn ebhn
theorem bad7_13_15 (ebhn : P.b 7 13) (ebnp : P.b 13 15) (erhn : P.r 7 13) (ernp : P.r 13 15) : False :=
  P.one 13 7 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erhn) (P.bs ebhn) ernp ebnp
theorem bad0_13_7 (eban : P.b 0 13) (ebhn : P.b 7 13) (eran : P.r 0 13) (erhn : P.r 7 13) : False :=
  P.one 13 0 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs eran) (P.bs eban) (P.rs erhn) (P.bs ebhn)
theorem bad0_17_5 (ebar : P.b 0 17) (ebfr : P.b 5 17) (erar : P.r 0 17) (erfr : P.r 5 17) : False :=
  P.one 17 0 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erar) (P.bs ebar) (P.rs erfr) (P.bs ebfr)
theorem bad0_16_5 (ebaq : P.b 0 16) (ebfq : P.b 5 16) (eraq : P.r 0 16) (erfq : P.r 5 16) : False :=
  P.one 16 0 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs eraq) (P.bs ebaq) (P.rs erfq) (P.bs ebfq)
theorem bad13_7_14 (ebhn : P.b 7 13) (ebho : P.b 7 14) (erhn : P.r 7 13) (erho : P.r 7 14) : False :=
  P.one 7 13 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erhn ebhn erho ebho
theorem bad7_13_14 (ebhn : P.b 7 13) (ebno : P.b 13 14) (erhn : P.r 7 13) (erno : P.r 13 14) : False :=
  P.one 13 7 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erhn) (P.bs ebhn) erno ebno
theorem bad2_13_10 (ebcn : P.b 2 13) (ebkn : P.b 10 13) (ercn : P.r 2 13) (erkn : P.r 10 13) : False :=
  P.one 13 2 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ercn) (P.bs ebcn) (P.rs erkn) (P.bs ebkn)
theorem bad4_13_10 (eben : P.b 4 13) (ebkn : P.b 10 13) (eren : P.r 4 13) (erkn : P.r 10 13) : False :=
  P.one 13 4 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs eren) (P.bs eben) (P.rs erkn) (P.bs ebkn)
theorem bad5_4_15 (ebef : P.b 4 5) (ebep : P.b 4 15) (eref : P.r 4 5) (erep : P.r 4 15) : False :=
  P.one 4 5 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) eref ebef erep ebep
theorem bad5_10_13 (ebfk : P.b 5 10) (ebkn : P.b 10 13) (erfk : P.r 5 10) (erkn : P.r 10 13) : False :=
  P.one 10 5 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erfk) (P.bs ebfk) erkn ebkn
theorem bad0_7_14 (ebah : P.b 0 7) (ebho : P.b 7 14) (erah : P.r 0 7) (erho : P.r 7 14) : False :=
  P.one 7 0 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erah) (P.bs ebah) erho ebho
theorem fork6_13 (l : P.r 6 13 → False) (r : P.b 6 13 → False) : False :=
  (P.casesAt 6 13 (by decide) (by decide) (by decide)).elim l r
theorem deg13_0_1_2_4_7_9 (eban : P.b 0 13) (ebbn : P.b 1 13) (ebcn : P.b 2 13) (eben : P.b 4 13) (ebhn : P.b 7 13) (ebjn : P.b 9 13) : False :=
  forbid6 P 13 0 1 2 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs eban) (P.bs ebbn) (P.bs ebcn) (P.bs eben) (P.bs ebhn) (P.bs ebjn)
theorem deg13_0_2_3_4_7_9 (eban : P.b 0 13) (ebcn : P.b 2 13) (ebdn : P.b 3 13) (eben : P.b 4 13) (ebhn : P.b 7 13) (ebjn : P.b 9 13) : False :=
  forbid6 P 13 0 2 3 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs eban) (P.bs ebcn) (P.bs ebdn) (P.bs eben) (P.bs ebhn) (P.bs ebjn)
theorem deg13_0_2_4_5_7_9 (eban : P.b 0 13) (ebcn : P.b 2 13) (eben : P.b 4 13) (ebfn : P.b 5 13) (ebhn : P.b 7 13) (ebjn : P.b 9 13) : False :=
  forbid6 P 13 0 2 4 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs eban) (P.bs ebcn) (P.bs eben) (P.bs ebfn) (P.bs ebhn) (P.bs ebjn)
theorem deg13_0_2_4_7_8_9 (eban : P.b 0 13) (ebcn : P.b 2 13) (eben : P.b 4 13) (ebhn : P.b 7 13) (ebin : P.b 8 13) (ebjn : P.b 9 13) : False :=
  forbid6 P 13 0 2 4 7 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs eban) (P.bs ebcn) (P.bs eben) (P.bs ebhn) (P.bs ebin) (P.bs ebjn)
theorem deg13_0_2_4_7_9_11 (eban : P.b 0 13) (ebcn : P.b 2 13) (eben : P.b 4 13) (ebhn : P.b 7 13) (ebjn : P.b 9 13) (ebln : P.b 11 13) : False :=
  forbid6 P 13 0 2 4 7 9 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs eban) (P.bs ebcn) (P.bs eben) (P.bs ebhn) (P.bs ebjn) (P.bs ebln)
theorem deg13_0_2_4_7_9_12 (eban : P.b 0 13) (ebcn : P.b 2 13) (eben : P.b 4 13) (ebhn : P.b 7 13) (ebjn : P.b 9 13) (ebmn : P.b 12 13) : False :=
  forbid6 P 13 0 2 4 7 9 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs eban) (P.bs ebcn) (P.bs eben) (P.bs ebhn) (P.bs ebjn) (P.bs ebmn)
theorem deg17_0_2_4_7_9_11 (ebar : P.b 0 17) (ebcr : P.b 2 17) (eber : P.b 4 17) (ebhr : P.b 7 17) (ebjr : P.b 9 17) (eblr : P.b 11 17) : False :=
  forbid6 P 17 0 2 4 7 9 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebcr) (P.bs eber) (P.bs ebhr) (P.bs ebjr) (P.bs eblr)
theorem deg17_2_4_7_9_11_12 (ebcr : P.b 2 17) (eber : P.b 4 17) (ebhr : P.b 7 17) (ebjr : P.b 9 17) (eblr : P.b 11 17) (ebmr : P.b 12 17) : False :=
  forbid6 P 17 2 4 7 9 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebcr) (P.bs eber) (P.bs ebhr) (P.bs ebjr) (P.bs eblr) (P.bs ebmr)
theorem deg16_0_2_4_7_9_11 (ebaq : P.b 0 16) (ebcq : P.b 2 16) (ebeq : P.b 4 16) (ebhq : P.b 7 16) (ebjq : P.b 9 16) (eblq : P.b 11 16) : False :=
  forbid6 P 16 0 2 4 7 9 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebcq) (P.bs ebeq) (P.bs ebhq) (P.bs ebjq) (P.bs eblq)
theorem deg15_0_2_4_7_9_11 (ebap : P.b 0 15) (ebcp : P.b 2 15) (ebep : P.b 4 15) (ebhp : P.b 7 15) (ebjp : P.b 9 15) (eblp : P.b 11 15) : False :=
  forbid6 P 15 0 2 4 7 9 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebap) (P.bs ebcp) (P.bs ebep) (P.bs ebhp) (P.bs ebjp) (P.bs eblp)
theorem deg15_2_4_7_9_11_12 (ebcp : P.b 2 15) (ebep : P.b 4 15) (ebhp : P.b 7 15) (ebjp : P.b 9 15) (eblp : P.b 11 15) (ebmp : P.b 12 15) : False :=
  forbid6 P 15 2 4 7 9 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebcp) (P.bs ebep) (P.bs ebhp) (P.bs ebjp) (P.bs eblp) (P.bs ebmp)
theorem deg14_0_2_4_7_9_11 (ebao : P.b 0 14) (ebco : P.b 2 14) (ebeo : P.b 4 14) (ebho : P.b 7 14) (ebjo : P.b 9 14) (eblo : P.b 11 14) : False :=
  forbid6 P 14 0 2 4 7 9 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebao) (P.bs ebco) (P.bs ebeo) (P.bs ebho) (P.bs ebjo) (P.bs eblo)
theorem deg17_0_2_7_9_11_12 (ebar : P.b 0 17) (ebcr : P.b 2 17) (ebhr : P.b 7 17) (ebjr : P.b 9 17) (eblr : P.b 11 17) (ebmr : P.b 12 17) : False :=
  forbid6 P 17 0 2 7 9 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebcr) (P.bs ebhr) (P.bs ebjr) (P.bs eblr) (P.bs ebmr)
theorem deg17_0_4_7_9_11_12 (ebar : P.b 0 17) (eber : P.b 4 17) (ebhr : P.b 7 17) (ebjr : P.b 9 17) (eblr : P.b 11 17) (ebmr : P.b 12 17) : False :=
  forbid6 P 17 0 4 7 9 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs eber) (P.bs ebhr) (P.bs ebjr) (P.bs eblr) (P.bs ebmr)
theorem deg16_0_2_4_5_7_9 (ebaq : P.b 0 16) (ebcq : P.b 2 16) (ebeq : P.b 4 16) (ebfq : P.b 5 16) (ebhq : P.b 7 16) (ebjq : P.b 9 16) : False :=
  forbid6 P 16 0 2 4 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebcq) (P.bs ebeq) (P.bs ebfq) (P.bs ebhq) (P.bs ebjq)
theorem deg14_0_2_3_4_7_9 (ebao : P.b 0 14) (ebco : P.b 2 14) (ebdo : P.b 3 14) (ebeo : P.b 4 14) (ebho : P.b 7 14) (ebjo : P.b 9 14) : False :=
  forbid6 P 14 0 2 3 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebao) (P.bs ebco) (P.bs ebdo) (P.bs ebeo) (P.bs ebho) (P.bs ebjo)
theorem deg15_0_2_3_4_7_9 (ebap : P.b 0 15) (ebcp : P.b 2 15) (ebdp : P.b 3 15) (ebep : P.b 4 15) (ebhp : P.b 7 15) (ebjp : P.b 9 15) : False :=
  forbid6 P 15 0 2 3 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebap) (P.bs ebcp) (P.bs ebdp) (P.bs ebep) (P.bs ebhp) (P.bs ebjp)
theorem deg16_0_2_3_4_7_9 (ebaq : P.b 0 16) (ebcq : P.b 2 16) (ebdq : P.b 3 16) (ebeq : P.b 4 16) (ebhq : P.b 7 16) (ebjq : P.b 9 16) : False :=
  forbid6 P 16 0 2 3 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebcq) (P.bs ebdq) (P.bs ebeq) (P.bs ebhq) (P.bs ebjq)
theorem deg17_0_2_3_4_7_9 (ebar : P.b 0 17) (ebcr : P.b 2 17) (ebdr : P.b 3 17) (eber : P.b 4 17) (ebhr : P.b 7 17) (ebjr : P.b 9 17) : False :=
  forbid6 P 17 0 2 3 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebcr) (P.bs ebdr) (P.bs eber) (P.bs ebhr) (P.bs ebjr)
theorem deg14_0_1_2_4_7_9 (ebao : P.b 0 14) (ebbo : P.b 1 14) (ebco : P.b 2 14) (ebeo : P.b 4 14) (ebho : P.b 7 14) (ebjo : P.b 9 14) : False :=
  forbid6 P 14 0 1 2 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebao) (P.bs ebbo) (P.bs ebco) (P.bs ebeo) (P.bs ebho) (P.bs ebjo)
theorem deg15_0_1_2_4_7_9 (ebap : P.b 0 15) (ebbp : P.b 1 15) (ebcp : P.b 2 15) (ebep : P.b 4 15) (ebhp : P.b 7 15) (ebjp : P.b 9 15) : False :=
  forbid6 P 15 0 1 2 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebap) (P.bs ebbp) (P.bs ebcp) (P.bs ebep) (P.bs ebhp) (P.bs ebjp)
theorem deg16_0_1_2_4_7_9 (ebaq : P.b 0 16) (ebbq : P.b 1 16) (ebcq : P.b 2 16) (ebeq : P.b 4 16) (ebhq : P.b 7 16) (ebjq : P.b 9 16) : False :=
  forbid6 P 16 0 1 2 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebbq) (P.bs ebcq) (P.bs ebeq) (P.bs ebhq) (P.bs ebjq)
theorem deg17_0_1_2_4_7_9 (ebar : P.b 0 17) (ebbr : P.b 1 17) (ebcr : P.b 2 17) (eber : P.b 4 17) (ebhr : P.b 7 17) (ebjr : P.b 9 17) : False :=
  forbid6 P 17 0 1 2 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebbr) (P.bs ebcr) (P.bs eber) (P.bs ebhr) (P.bs ebjr)
theorem bad1_6_8 (ebbg : P.b 1 6) (ebgi : P.b 6 8) (erbg : P.r 1 6) (ergi : P.r 6 8) : False :=
  P.one 6 1 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbg) (P.bs ebbg) ergi ebgi
theorem bad1_10_8 (ebbk : P.b 1 10) (ebik : P.b 8 10) (erbk : P.r 1 10) (erik : P.r 8 10) : False :=
  P.one 10 1 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbk) (P.bs ebbk) (P.rs erik) (P.bs ebik)
theorem bad3_10_8 (ebdk : P.b 3 10) (ebik : P.b 8 10) (erdk : P.r 3 10) (erik : P.r 8 10) : False :=
  P.one 10 3 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdk) (P.bs ebdk) (P.rs erik) (P.bs ebik)
theorem bad8_11_10 (ebil : P.b 8 11) (ebkl : P.b 10 11) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  P.one 11 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs eril) (P.bs ebil) (P.rs erkl) (P.bs ebkl)
theorem bad3_6_10 (ebdg : P.b 3 6) (ebgk : P.b 6 10) (erdg : P.r 3 6) (ergk : P.r 6 10) : False :=
  P.one 6 3 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdg) (P.bs ebdg) ergk ebgk
theorem bad3_5_10 (ebdf : P.b 3 5) (ebfk : P.b 5 10) (erdf : P.r 3 5) (erfk : P.r 5 10) : False :=
  P.one 5 3 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdf) (P.bs ebdf) erfk ebfk
theorem deg14_0_2_4_7_8_9 (ebao : P.b 0 14) (ebco : P.b 2 14) (ebeo : P.b 4 14) (ebho : P.b 7 14) (ebio : P.b 8 14) (ebjo : P.b 9 14) : False :=
  forbid6 P 14 0 2 4 7 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebao) (P.bs ebco) (P.bs ebeo) (P.bs ebho) (P.bs ebio) (P.bs ebjo)
theorem deg15_0_2_4_7_8_9 (ebap : P.b 0 15) (ebcp : P.b 2 15) (ebep : P.b 4 15) (ebhp : P.b 7 15) (ebip : P.b 8 15) (ebjp : P.b 9 15) : False :=
  forbid6 P 15 0 2 4 7 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebap) (P.bs ebcp) (P.bs ebep) (P.bs ebhp) (P.bs ebip) (P.bs ebjp)
theorem deg16_0_2_4_7_8_9 (ebaq : P.b 0 16) (ebcq : P.b 2 16) (ebeq : P.b 4 16) (ebhq : P.b 7 16) (ebiq : P.b 8 16) (ebjq : P.b 9 16) : False :=
  forbid6 P 16 0 2 4 7 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebcq) (P.bs ebeq) (P.bs ebhq) (P.bs ebiq) (P.bs ebjq)
theorem deg17_0_2_4_7_8_9 (ebar : P.b 0 17) (ebcr : P.b 2 17) (eber : P.b 4 17) (ebhr : P.b 7 17) (ebir : P.b 8 17) (ebjr : P.b 9 17) : False :=
  forbid6 P 17 0 2 4 7 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebcr) (P.bs eber) (P.bs ebhr) (P.bs ebir) (P.bs ebjr)
theorem bad6_5_10 (ebfg : P.b 5 6) (ebfk : P.b 5 10) (erfg : P.r 5 6) (erfk : P.r 5 10) : False :=
  P.one 5 6 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erfg ebfg erfk ebfk
theorem bad5_10_6 (ebfk : P.b 5 10) (ebgk : P.b 6 10) (erfk : P.r 5 10) (ergk : P.r 6 10) : False :=
  P.one 10 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erfk) (P.bs ebfk) (P.rs ergk) (P.bs ebgk)
theorem bad1_6_10 (ebbg : P.b 1 6) (ebgk : P.b 6 10) (erbg : P.r 1 6) (ergk : P.r 6 10) : False :=
  P.one 6 1 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbg) (P.bs ebbg) ergk ebgk
theorem deg14_0_2_4_5_7_9 (ebao : P.b 0 14) (ebco : P.b 2 14) (ebeo : P.b 4 14) (ebfo : P.b 5 14) (ebho : P.b 7 14) (ebjo : P.b 9 14) : False :=
  forbid6 P 14 0 2 4 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebao) (P.bs ebco) (P.bs ebeo) (P.bs ebfo) (P.bs ebho) (P.bs ebjo)
theorem deg15_0_2_4_5_7_9 (ebap : P.b 0 15) (ebcp : P.b 2 15) (ebep : P.b 4 15) (ebfp : P.b 5 15) (ebhp : P.b 7 15) (ebjp : P.b 9 15) : False :=
  forbid6 P 15 0 2 4 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebap) (P.bs ebcp) (P.bs ebep) (P.bs ebfp) (P.bs ebhp) (P.bs ebjp)
theorem deg17_0_2_4_5_7_9 (ebar : P.b 0 17) (ebcr : P.b 2 17) (eber : P.b 4 17) (ebfr : P.b 5 17) (ebhr : P.b 7 17) (ebjr : P.b 9 17) : False :=
  forbid6 P 17 0 2 4 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebcr) (P.bs eber) (P.bs ebfr) (P.bs ebhr) (P.bs ebjr)
theorem deg16_2_4_7_9_11_12 (ebcq : P.b 2 16) (ebeq : P.b 4 16) (ebhq : P.b 7 16) (ebjq : P.b 9 16) (eblq : P.b 11 16) (ebmq : P.b 12 16) : False :=
  forbid6 P 16 2 4 7 9 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebcq) (P.bs ebeq) (P.bs ebhq) (P.bs ebjq) (P.bs eblq) (P.bs ebmq)
theorem deg16_0_2_7_9_11_12 (ebaq : P.b 0 16) (ebcq : P.b 2 16) (ebhq : P.b 7 16) (ebjq : P.b 9 16) (eblq : P.b 11 16) (ebmq : P.b 12 16) : False :=
  forbid6 P 16 0 2 7 9 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebcq) (P.bs ebhq) (P.bs ebjq) (P.bs eblq) (P.bs ebmq)
theorem deg16_0_4_7_9_11_12 (ebaq : P.b 0 16) (ebeq : P.b 4 16) (ebhq : P.b 7 16) (ebjq : P.b 9 16) (eblq : P.b 11 16) (ebmq : P.b 12 16) : False :=
  forbid6 P 16 0 4 7 9 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebeq) (P.bs ebhq) (P.bs ebjq) (P.bs eblq) (P.bs ebmq)
theorem deg17_0_2_4_7_9_12 (ebar : P.b 0 17) (ebcr : P.b 2 17) (eber : P.b 4 17) (ebhr : P.b 7 17) (ebjr : P.b 9 17) (ebmr : P.b 12 17) : False :=
  forbid6 P 17 0 2 4 7 9 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebar) (P.bs ebcr) (P.bs eber) (P.bs ebhr) (P.bs ebjr) (P.bs ebmr)
theorem deg14_2_4_7_9_11_12 (ebco : P.b 2 14) (ebeo : P.b 4 14) (ebho : P.b 7 14) (ebjo : P.b 9 14) (eblo : P.b 11 14) (ebmo : P.b 12 14) : False :=
  forbid6 P 14 2 4 7 9 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebco) (P.bs ebeo) (P.bs ebho) (P.bs ebjo) (P.bs eblo) (P.bs ebmo)
theorem deg16_0_2_4_7_9_12 (ebaq : P.b 0 16) (ebcq : P.b 2 16) (ebeq : P.b 4 16) (ebhq : P.b 7 16) (ebjq : P.b 9 16) (ebmq : P.b 12 16) : False :=
  forbid6 P 16 0 2 4 7 9 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebaq) (P.bs ebcq) (P.bs ebeq) (P.bs ebhq) (P.bs ebjq) (P.bs ebmq)
theorem bad8_17_16 (ebir : P.b 8 17) (ebqr : P.b 16 17) (erir : P.r 8 17) (erqr : P.r 16 17) : False :=
  P.one 17 8 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erir) (P.bs ebir) (P.rs erqr) (P.bs ebqr)
end WildCycles.Table.Fourteen
