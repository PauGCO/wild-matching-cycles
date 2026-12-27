import TagsTwelveXI
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Table.Twelve
variable (P : Desk 16 12 12 5)
theorem deg12_0_1_2_4_6_8 (ebam : P.b 0 12) (ebbm : P.b 1 12) (ebcm : P.b 2 12) (ebem : P.b 4 12) (ebgm : P.b 6 12) (ebim : P.b 8 12) : False :=
  forbid6 P 12 0 1 2 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebam) (P.bs ebbm) (P.bs ebcm) (P.bs ebem) (P.bs ebgm) (P.bs ebim)
theorem deg12_0_2_3_4_6_8 (ebam : P.b 0 12) (ebcm : P.b 2 12) (ebdm : P.b 3 12) (ebem : P.b 4 12) (ebgm : P.b 6 12) (ebim : P.b 8 12) : False :=
  forbid6 P 12 0 2 3 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebam) (P.bs ebcm) (P.bs ebdm) (P.bs ebem) (P.bs ebgm) (P.bs ebim)
theorem deg12_0_2_4_5_6_8 (ebam : P.b 0 12) (ebcm : P.b 2 12) (ebem : P.b 4 12) (ebfm : P.b 5 12) (ebgm : P.b 6 12) (ebim : P.b 8 12) : False :=
  forbid6 P 12 0 2 4 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebam) (P.bs ebcm) (P.bs ebem) (P.bs ebfm) (P.bs ebgm) (P.bs ebim)
theorem deg12_0_2_4_6_7_8 (ebam : P.b 0 12) (ebcm : P.b 2 12) (ebem : P.b 4 12) (ebgm : P.b 6 12) (ebhm : P.b 7 12) (ebim : P.b 8 12) : False :=
  forbid6 P 12 0 2 4 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebam) (P.bs ebcm) (P.bs ebem) (P.bs ebgm) (P.bs ebhm) (P.bs ebim)
theorem deg12_0_2_4_6_8_9 (ebam : P.b 0 12) (ebcm : P.b 2 12) (ebem : P.b 4 12) (ebgm : P.b 6 12) (ebim : P.b 8 12) (ebjm : P.b 9 12) : False :=
  forbid6 P 12 0 2 4 6 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebam) (P.bs ebcm) (P.bs ebem) (P.bs ebgm) (P.bs ebim) (P.bs ebjm)
theorem deg12_0_2_4_6_8_10 (ebam : P.b 0 12) (ebcm : P.b 2 12) (ebem : P.b 4 12) (ebgm : P.b 6 12) (ebim : P.b 8 12) (ebkm : P.b 10 12) : False :=
  forbid6 P 12 0 2 4 6 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebam) (P.bs ebcm) (P.bs ebem) (P.bs ebgm) (P.bs ebim) (P.bs ebkm)
theorem deg12_0_2_4_6_8_11 (ebam : P.b 0 12) (ebcm : P.b 2 12) (ebem : P.b 4 12) (ebgm : P.b 6 12) (ebim : P.b 8 12) (eblm : P.b 11 12) : False :=
  forbid6 P 12 0 2 4 6 8 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebam) (P.bs ebcm) (P.bs ebem) (P.bs ebgm) (P.bs ebim) (P.bs eblm)
theorem cybablkjihgfedcm (ebab : P.b 0 1) (ebam : P.b 0 12) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 3716720692476961 0 1 11 10 9 8 7 6 5 4 3 2 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl (P.bs ebkl) (P.bs ebjk) (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcm (P.bs ebam))
theorem cybabcdlkjihgfem (ebab : P.b 0 1) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdl : P.b 3 11) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 3754250689332001 0 1 2 3 11 10 9 8 7 6 5 4 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdl (P.bs ebkl) (P.bs ebjk) (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebem (P.bs ebam))
theorem cybabcdeflkjihgm (ebab : P.b 0 1) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 3791780678288161 0 1 2 3 4 5 11 10 9 8 7 6 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfl (P.bs ebkl) (P.bs ebjk) (P.bs ebij) (P.bs ebhi) (P.bs ebgh) ebgm (P.bs ebam))
theorem cybabcdefghlkjim (ebab : P.b 0 1) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebim : P.b 8 12) (ebjk : P.b 9 10) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 3829309213328161 0 1 2 3 4 5 6 7 11 10 9 8 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgh ebhl (P.bs ebkl) (P.bs ebjk) (P.bs ebij) ebim (P.bs ebam))
theorem cybalkjbcdefghim (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebim : P.b 8 12) (ebjk : P.b 9 10) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 3697987152279121 0 11 10 9 1 2 3 4 5 6 7 8 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebal (P.bs ebkl) (P.bs ebjk) (P.bs ebbj) ebbc ebcd ebde ebef ebfg ebgh ebhi ebim (P.bs ebam))
theorem cybabcmihgfedjkl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdj : P.b 3 9) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebim : P.b 8 12) (ebjk : P.b 9 10) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 1368571591107361 0 1 2 12 8 7 6 5 4 3 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcm (P.bs ebim) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) ebdj ebjk ebkl (P.bs ebal))
theorem cybabcdemihgfjkl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebim : P.b 8 12) (ebjk : P.b 9 10) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 1931530706699041 0 1 2 3 4 12 8 7 6 5 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebem (P.bs ebim) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) ebfj ebjk ebkl (P.bs ebal))
theorem cybabcdefgmihjkl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebhj : P.b 7 9) (ebim : P.b 8 12) (ebjk : P.b 9 10) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 2494489749177121 0 1 2 3 4 5 6 12 8 7 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgm (P.bs ebim) (P.bs ebhi) ebhj ebjk ebkl (P.bs ebal))
theorem cybabhgfedcmijkl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbh : P.b 1 7) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebij : P.b 8 9) (ebim : P.b 8 12) (ebjk : P.b 9 10) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 2775967090505761 0 1 7 6 5 4 3 2 12 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbh (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcm (P.bs ebim) ebij ebjk ebkl (P.bs ebal))
theorem cybabcdhgfemijkl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdh : P.b 3 7) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebij : P.b 8 9) (ebim : P.b 8 12) (ebjk : P.b 9 10) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 2775967663145761 0 1 2 3 7 6 5 4 12 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdh (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebem (P.bs ebim) ebij ebjk ebkl (P.bs ebal))
theorem cybabcdefhgmijkl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfh : P.b 5 7) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebij : P.b 8 9) (ebim : P.b 8 12) (ebjk : P.b 9 10) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 2775968232325921 0 1 2 3 4 5 7 6 12 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfh (P.bs ebgh) ebgm (P.bs ebim) ebij ebjk ebkl (P.bs ebal))
theorem cybabfedcmghijkl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbf : P.b 1 5) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 2213018812569121 0 1 5 4 3 2 12 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbf (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcm (P.bs ebgm) ebgh ebhi ebij ebjk ebkl (P.bs ebal))
theorem cybabcdfemghijkl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdf : P.b 3 5) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 2213018814792481 0 1 2 3 5 4 12 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdf (P.bs ebef) ebem (P.bs ebgm) ebgh ebhi ebij ebjk ebkl (P.bs ebal))
theorem cybabdcmefghijkl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbd : P.b 1 3) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 1650068863464481 0 1 3 2 12 4 5 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbd (P.bs ebcd) ebcm (P.bs ebem) ebef ebfg ebgh ebhi ebij ebjk ebkl (P.bs ebal))
theorem bad12_0_13 (ebam : P.b 0 12) (eban : P.b 0 13) (eram : P.r 0 12) (eran : P.r 0 13) : False :=
  P.one 0 12 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) eram ebam eran eban
theorem cybalkjihgfedcbn (ebal : P.b 0 11) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 58585576152607681 0 11 10 9 8 7 6 5 4 3 2 1 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebal (P.bs ebkl) (P.bs ebjk) (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) (P.bs ebbc) ebbn (P.bs eban))
theorem cybabncdefghijkl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 13753492862030881 0 1 13 2 3 4 5 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbn (P.bs ebcn) ebcd ebde ebef ebfg ebgh ebhi ebij ebjk ebkl (P.bs ebal))
theorem cybabnedcmghijkl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebde : P.b 3 4) (eben : P.b 4 13) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 15723817691534881 0 1 13 4 3 2 12 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbn (P.bs eben) (P.bs ebde) (P.bs ebcd) ebcm (P.bs ebgm) ebgh ebhi ebij ebjk ebkl (P.bs ebal))
theorem cybabngfedcmijkl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgn : P.b 6 13) (ebij : P.b 8 9) (ebim : P.b 8 12) (ebjk : P.b 9 10) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 16286765167310881 0 1 13 6 5 4 3 2 12 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbn (P.bs ebgn) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcm (P.bs ebim) ebij ebjk ebkl (P.bs ebal))
theorem cybalkjinbcdefgm (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgm : P.b 6 12) (ebij : P.b 8 9) (ebin : P.b 8 13) (ebjk : P.b 9 10) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 30719551934732401 0 11 10 9 8 13 1 2 3 4 5 6 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebal (P.bs ebkl) (P.bs ebjk) (P.bs ebij) ebin (P.bs ebbn) ebbc ebcd ebde ebef ebfg ebgm (P.bs ebam))
theorem cybabnkjihgfedcm (ebab : P.b 0 1) (ebam : P.b 0 12) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkn : P.b 10 13) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 17174743016455201 0 1 13 10 9 8 7 6 5 4 3 2 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbn (P.bs ebkn) (P.bs ebjk) (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcm (P.bs ebam))
theorem bad12_0_14 (ebam : P.b 0 12) (ebao : P.b 0 14) (eram : P.r 0 12) (erao : P.r 0 14) : False :=
  P.one 0 12 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) eram ebam erao ebao
theorem bad13_1_14 (ebbn : P.b 1 13) (ebbo : P.b 1 14) (erbn : P.r 1 13) (erbo : P.r 1 14) : False :=
  P.one 1 13 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erbn ebbn erbo ebbo
theorem cybabocdefghijkl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbo : P.b 1 14) (ebcd : P.b 2 3) (ebco : P.b 2 14) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 216415476093703201 0 1 14 2 3 4 5 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbo (P.bs ebco) ebcd ebde ebef ebfg ebgh ebhi ebij ebjk ebkl (P.bs ebal))
theorem cybabcodefghijkl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebco : P.b 2 14) (ebde : P.b 3 4) (ebdo : P.b 3 14) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 288473070131630881 0 1 2 14 3 4 5 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebco (P.bs ebdo) ebde ebef ebfg ebgh ebhi ebij ebjk ebkl (P.bs ebal))
theorem cybabcofemghijkl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebco : P.b 2 14) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfo : P.b 5 14) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 290443394966487841 0 1 2 14 5 4 12 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebco (P.bs ebfo) (P.bs ebef) ebem (P.bs ebgm) ebgh ebhi ebij ebjk ebkl (P.bs ebal))
theorem cybabcohgfemijkl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebco : P.b 2 14) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebho : P.b 7 14) (ebij : P.b 8 9) (ebim : P.b 8 12) (ebjk : P.b 9 10) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 291006343814841121 0 1 2 14 7 6 5 4 12 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebco (P.bs ebho) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebem (P.bs ebim) ebij ebjk ebkl (P.bs ebal))
theorem cybalkjocdefghim (ebal : P.b 0 11) (ebam : P.b 0 12) (ebcd : P.b 2 3) (ebco : P.b 2 14) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebim : P.b 8 12) (ebjk : P.b 9 10) (ebjo : P.b 9 14) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 363985957341918721 0 11 10 9 14 2 3 4 5 6 7 8 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebal (P.bs ebkl) (P.bs ebjk) ebjo (P.bs ebco) ebcd ebde ebef ebfg ebgh ebhi ebim (P.bs ebam))
theorem cybabcolkjihgfem (ebab : P.b 0 1) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebco : P.b 2 14) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkl : P.b 10 11) (eblo : P.b 11 14) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 291984626841027361 0 1 2 14 11 10 9 8 7 6 5 4 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebco (P.bs eblo) (P.bs ebkl) (P.bs ebjk) (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebem (P.bs ebam))
theorem cybabcomefghijkl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebco : P.b 2 14) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkl : P.b 10 11) (ebmo : P.b 12 14) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 289880445015163681 0 1 2 14 12 4 5 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebco (P.bs ebmo) (P.bs ebem) ebef ebfg ebgh ebhi ebij ebjk ebkl (P.bs ebal))
theorem cyrakncolhjfdbm (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbm : P.r 1 12) (ercn : P.r 2 13) (erco : P.r 2 14) (erdf : P.r 3 5) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhl : P.r 7 11) (erkn : P.r 10 13) (erlo : P.r 11 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 377284772576142513 0 10 13 2 14 11 7 9 5 3 1 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak erkn (P.rs ercn) erco (P.rs erlo) (P.rs erhl) erhj (P.rs erfj) (P.rs erdf) (P.rs erbd) erbm (P.rs eram))
theorem cybabnocdefghijk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebco : P.b 2 14) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebno : P.b 13 14) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 301756343407568161 0 1 13 14 2 3 4 5 6 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbn ebno (P.bs ebco) ebcd ebde ebef ebfg ebgh ebhi ebij ebjk (P.bs ebak))
theorem cybabndcmefghijk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebdn : P.b 3 13) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 15214817116112161 0 1 13 3 2 12 4 5 6 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbn (P.bs ebdn) (P.bs ebcd) ebcm (P.bs ebem) ebef ebfg ebgh ebhi ebij ebjk (P.bs ebak))
theorem cybabnfedcmghijk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfn : P.b 5 13) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 15777767065216801 0 1 13 5 4 3 2 12 6 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbn (P.bs ebfn) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcm (P.bs ebgm) ebgh ebhi ebij ebjk (P.bs ebak))
theorem cybabnhgfedcmijk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhn : P.b 7 13) (ebij : P.b 8 9) (ebim : P.b 8 12) (ebjk : P.b 9 10) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 16340715343153441 0 1 13 7 6 5 4 3 2 12 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbn (P.bs ebhn) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcm (P.bs ebim) ebij ebjk (P.bs ebak))
theorem cybakjnbcdefghim (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebim : P.b 8 12) (ebjk : P.b 9 10) (ebjn : P.b 9 13) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 21676033058567761 0 10 9 13 1 2 3 4 5 6 7 8 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebjk) ebjn (P.bs ebbn) ebbc ebcd ebde ebef ebfg ebgh ebhi ebim (P.bs ebam))
theorem cybakjihgfedcbnl (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebln : P.b 11 13) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 54274317759322801 0 10 9 8 7 6 5 4 3 2 1 13 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebjk) (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) (P.bs ebbc) ebbn (P.bs ebln) (P.bs ebal))
theorem cybabnmcdefghijk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebmn : P.b 12 13) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 14651867162699041 0 1 13 12 2 3 4 5 6 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbn (P.bs ebmn) (P.bs ebcm) ebcd ebde ebef ebfg ebgh ebhi ebij ebjk (P.bs ebak))
theorem cyramkbdfjhlocn (eram : P.r 0 12) (eran : P.r 0 13) (erbd : P.r 1 3) (erbk : P.r 1 10) (ercn : P.r 2 13) (erco : P.r 2 14) (erdf : P.r 3 5) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhl : P.r 7 11) (erkm : P.r 10 12) (erlo : P.r 11 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 775344197260565313 0 12 10 1 3 5 9 7 11 14 2 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erkm) (P.rs erbk) erbd erdf erfj (P.rs erhj) erhl erlo (P.rs erco) ercn (P.rs eran))
theorem cybabkljihgfedcm (ebab : P.b 0 1) (ebam : P.b 0 12) (ebbk : P.b 1 10) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjl : P.b 9 11) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 3733213366893601 0 1 10 11 9 8 7 6 5 4 3 2 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbk ebkl (P.bs ebjl) (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcm (P.bs ebam))
theorem cyramkfbdhjlocn (eram : P.r 0 12) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (ercn : P.r 2 13) (erco : P.r 2 14) (erdh : P.r 3 7) (erfk : P.r 5 10) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkm : P.r 10 12) (erlo : P.r 11 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 775344265709513553 0 12 10 5 1 3 7 9 11 14 2 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erkm) (P.rs erfk) (P.rs erbf) erbd erdh erhj erjl erlo (P.rs erco) ercn (P.rs eran))
theorem cyramkhbdfjlocn (eram : P.r 0 12) (eran : P.r 0 13) (erbd : P.r 1 3) (erbh : P.r 1 7) (ercn : P.r 2 13) (erco : P.r 2 14) (erdf : P.r 3 5) (erfj : P.r 5 9) (erhk : P.r 7 10) (erjl : P.r 9 11) (erkm : P.r 10 12) (erlo : P.r 11 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 775344264907352913 0 12 10 7 1 3 5 9 11 14 2 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erkm) (P.rs erhk) (P.rs erbh) erbd erdf erfj erjl erlo (P.rs erco) ercn (P.rs eran))
theorem cyrajbdfhlocnkm (eraj : P.r 0 9) (eram : P.r 0 12) (erbd : P.r 1 3) (erbj : P.r 1 9) (ercn : P.r 2 13) (erco : P.r 2 14) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhl : P.r 7 11) (erkm : P.r 10 12) (erkn : P.r 10 13) (erlo : P.r 11 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 625009827282700593 0 9 1 3 5 7 11 14 2 13 10 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eraj (P.rs erbj) erbd erdf erfh erhl erlo (P.rs erco) ercn (P.rs erkn) erkm (P.rs eram))
theorem bad12_0_15 (ebam : P.b 0 12) (ebap : P.b 0 15) (eram : P.r 0 12) (erap : P.r 0 15) : False :=
  P.one 0 12 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) eram ebam erap ebap
theorem bad13_1_15 (ebbn : P.b 1 13) (ebbp : P.b 1 15) (erbn : P.r 1 13) (erbp : P.r 1 15) : False :=
  P.one 1 13 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erbn ebbn erbp ebbp
theorem bad14_2_15 (ebco : P.b 2 14) (ebcp : P.b 2 15) (erco : P.r 2 14) (ercp : P.r 2 15) : False :=
  P.one 2 14 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erco ebco ercp ebcp
theorem cybajihgmefkbcdp (ebaj : P.b 0 9) (ebap : P.b 0 15) (ebbc : P.b 1 2) (ebbk : P.b 1 10) (ebcd : P.b 2 3) (ebdp : P.b 3 15) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfk : P.b 5 10) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 14989678456844307361 0 9 8 7 6 12 4 5 10 1 2 3 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) (P.bs ebhi) (P.bs ebgh) ebgm (P.bs ebem) ebef ebfk (P.bs ebbk) ebbc ebcd ebdp (P.bs ebap))
theorem cyramocnljhfbdp (eram : P.r 0 12) (erap : P.r 0 15) (erbd : P.r 1 3) (erbf : P.r 1 5) (ercn : P.r 2 13) (erco : P.r 2 14) (erdp : P.r 3 15) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erln : P.r 11 13) (ermo : P.r 12 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14074417821795792033 0 12 14 2 13 11 9 7 5 1 3 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram ermo (P.rs erco) ercn (P.rs erln) (P.rs erjl) (P.rs erhj) (P.rs erfh) (P.rs erbf) erbd erdp (P.rs erap))
theorem fork0_15 (l : P.r 0 15 → False) (r : P.b 0 15 → False) : False :=
  (P.casesAt 0 15 (by decide) (by decide) (by decide)).elim l r
theorem cyrambdfhjlonep (eram : P.r 0 12) (erap : P.r 0 15) (erbd : P.r 1 3) (erbm : P.r 1 12) (erdf : P.r 3 5) (eren : P.r 4 13) (erep : P.r 4 15) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erlo : P.r 11 14) (erno : P.r 13 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14529316567991926833 0 12 1 3 5 7 9 11 14 13 4 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erbm) erbd erdf erfh erhj erjl erlo (P.rs erno) (P.rs eren) erep (P.rs erap))
theorem cybalkjihgfedcbp (ebal : P.b 0 11) (ebap : P.b 0 15) (ebbc : P.b 1 2) (ebbp : P.b 1 15) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 14988018340885801921 0 11 10 9 8 7 6 5 4 3 2 1 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebal (P.bs ebkl) (P.bs ebjk) (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) (P.bs ebbc) ebbp (P.bs ebap))
theorem cyrbdfhjlmocnep (erbd : P.r 1 3) (erbp : P.r 1 15) (ercn : P.r 2 13) (erco : P.r 2 14) (erdf : P.r 3 5) (eren : P.r 4 13) (erep : P.r 4 15) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erlm : P.r 11 12) (ermo : P.r 12 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14458631026487535888 1 3 5 7 9 11 12 14 2 13 4 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj erjl erlm ermo (P.rs erco) ercn (P.rs eren) erep (P.rs erbp))
theorem fork1_15 (l : P.r 1 15 → False) (r : P.b 1 15 → False) : False :=
  (P.casesAt 1 15 (by decide) (by decide) (by decide)).elim l r
theorem cybajimghkbcdefp (ebaj : P.b 0 9) (ebap : P.b 0 15) (ebbc : P.b 1 2) (ebbk : P.b 1 10) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfp : P.b 5 15) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhk : P.b 7 10) (ebij : P.b 8 9) (ebim : P.b 8 12) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 14989113308408949121 0 9 8 12 6 7 10 1 2 3 4 5 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) ebim (P.bs ebgm) ebgh ebhk (P.bs ebbk) ebbc ebcd ebde ebef ebfp (P.bs ebap))
theorem cyramocnljhdbfp (eram : P.r 0 12) (erap : P.r 0 15) (erbd : P.r 1 3) (erbf : P.r 1 5) (ercn : P.r 2 13) (erco : P.r 2 14) (erdh : P.r 3 7) (erfp : P.r 5 15) (erhj : P.r 7 9) (erjl : P.r 9 11) (erln : P.r 11 13) (ermo : P.r 12 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14074417821797880993 0 12 14 2 13 11 9 7 3 1 5 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram ermo (P.rs erco) ercn (P.rs erln) (P.rs erjl) (P.rs erhj) (P.rs erdh) (P.rs erbd) erbf erfp (P.rs erap))
theorem cyrambdfhjlongp (eram : P.r 0 12) (erap : P.r 0 15) (erbd : P.r 1 3) (erbm : P.r 1 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergn : P.r 6 13) (ergp : P.r 6 15) (erhj : P.r 7 9) (erjl : P.r 9 11) (erlo : P.r 11 14) (erno : P.r 13 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14529316568175755313 0 12 1 3 5 7 9 11 14 13 6 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erbm) erbd erdf erfh erhj erjl erlo (P.rs erno) (P.rs ergn) ergp (P.rs erap))
theorem cyrbdfhjlmocngp (erbd : P.r 1 3) (erbp : P.r 1 15) (ercn : P.r 2 13) (erco : P.r 2 14) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergn : P.r 6 13) (ergp : P.r 6 15) (erhj : P.r 7 9) (erjl : P.r 9 11) (erlm : P.r 11 12) (ermo : P.r 12 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14458631026671364368 1 3 5 7 9 11 12 14 2 13 6 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj erjl erlm ermo (P.rs erco) ercn (P.rs ergn) ergp (P.rs erbp))
theorem cybamijkbcdefghp (ebam : P.b 0 12) (ebap : P.b 0 15) (ebbc : P.b 1 2) (ebbk : P.b 1 10) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhp : P.b 7 15) (ebij : P.b 8 9) (ebim : P.b 8 12) (ebjk : P.b 9 10) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 14988548298580264801 0 12 8 9 10 1 2 3 4 5 6 7 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebam (P.bs ebim) ebij ebjk (P.bs ebbk) ebbc ebcd ebde ebef ebfg ebgh ebhp (P.bs ebap))
theorem cyramocnljfdbhp (eram : P.r 0 12) (erap : P.r 0 15) (erbd : P.r 1 3) (erbh : P.r 1 7) (ercn : P.r 2 13) (erco : P.r 2 14) (erdf : P.r 3 5) (erfj : P.r 5 9) (erhp : P.r 7 15) (erjl : P.r 9 11) (erln : P.r 11 13) (ermo : P.r 12 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14074417822600041633 0 12 14 2 13 11 9 5 3 1 7 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram ermo (P.rs erco) ercn (P.rs erln) (P.rs erjl) (P.rs erfj) (P.rs erdf) (P.rs erbd) erbh erhp (P.rs erap))
theorem cyrambdfhjlonip (eram : P.r 0 12) (erap : P.r 0 15) (erbd : P.r 1 3) (erbm : P.r 1 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erin : P.r 8 13) (erip : P.r 8 15) (erjl : P.r 9 11) (erlo : P.r 11 14) (erno : P.r 13 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14529316615235846193 0 12 1 3 5 7 9 11 14 13 8 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erbm) erbd erdf erfh erhj erjl erlo (P.rs erno) (P.rs erin) erip (P.rs erap))
theorem cyrbdfhjlmocnip (erbd : P.r 1 3) (erbp : P.r 1 15) (ercn : P.r 2 13) (erco : P.r 2 14) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erin : P.r 8 13) (erip : P.r 8 15) (erjl : P.r 9 11) (erlm : P.r 11 12) (ermo : P.r 12 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14458631073731455248 1 3 5 7 9 11 12 14 2 13 8 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj erjl erlm ermo (P.rs erco) ercn (P.rs erin) erip (P.rs erbp))
theorem cybalkbcdefghijp (ebal : P.b 0 11) (ebap : P.b 0 15) (ebbc : P.b 1 2) (ebbk : P.b 1 10) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjp : P.b 9 15) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 14988018917518566721 0 11 10 1 2 3 4 5 6 7 8 9 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebal (P.bs ebkl) (P.bs ebbk) ebbc ebcd ebde ebef ebfg ebgh ebhi ebij ebjp (P.bs ebap))
theorem cyramocnlhfdbjp (eram : P.r 0 12) (erap : P.r 0 15) (erbd : P.r 1 3) (erbj : P.r 1 9) (ercn : P.r 2 13) (erco : P.r 2 14) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhl : P.r 7 11) (erjp : P.r 9 15) (erln : P.r 11 13) (ermo : P.r 12 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14074418096404206753 0 12 14 2 13 11 7 5 3 1 9 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram ermo (P.rs erco) ercn (P.rs erln) (P.rs erhl) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbj erjp (P.rs erap))
theorem cyrambdfhjlonkp (eram : P.r 0 12) (erap : P.r 0 15) (erbd : P.r 1 3) (erbm : P.r 1 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkn : P.r 10 13) (erkp : P.r 10 15) (erlo : P.r 11 14) (erno : P.r 13 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14529328662619111473 0 12 1 3 5 7 9 11 14 13 10 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erbm) erbd erdf erfh erhj erjl erlo (P.rs erno) (P.rs erkn) erkp (P.rs erap))
theorem cyrbdfhjlncomkp (erbd : P.r 1 3) (erbp : P.r 1 15) (ercn : P.r 2 13) (erco : P.r 2 14) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkm : P.r 10 12) (erkp : P.r 10 15) (erln : P.r 11 13) (ermo : P.r 12 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14518034341200668688 1 3 5 7 9 11 13 2 14 12 10 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj erjl erln (P.rs ercn) erco (P.rs ermo) (P.rs erkm) erkp (P.rs erbp))
theorem cybajihgfedcbklp (ebaj : P.b 0 9) (ebap : P.b 0 15) (ebbc : P.b 1 2) (ebbk : P.b 1 10) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebkl : P.b 10 11) (eblp : P.b 11 15) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 14988202912237717921 0 9 8 7 6 5 4 3 2 1 10 11 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) (P.bs ebbc) ebbk ebkl eblp (P.bs ebap))
theorem cyramocnjhfdblp (eram : P.r 0 12) (erap : P.r 0 15) (erbd : P.r 1 3) (erbl : P.r 1 11) (ercn : P.r 2 13) (erco : P.r 2 14) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjn : P.r 9 13) (erlp : P.r 11 15) (ermo : P.r 12 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14074505713737045153 0 12 14 2 13 9 7 5 3 1 11 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram ermo (P.rs erco) ercn (P.rs erjn) (P.rs erhj) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbl erlp (P.rs erap))
theorem bad0_12_15 (ebam : P.b 0 12) (ebmp : P.b 12 15) (eram : P.r 0 12) (ermp : P.r 12 15) : False :=
  P.one 12 0 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs eram) (P.bs ebam) ermp ebmp
theorem bad1_13_15 (ebbn : P.b 1 13) (ebnp : P.b 13 15) (erbn : P.r 1 13) (ernp : P.r 13 15) : False :=
  P.one 13 1 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbn) (P.bs ebbn) ernp ebnp
theorem bad2_14_15 (ebco : P.b 2 14) (ebop : P.b 14 15) (erco : P.r 2 14) (erop : P.r 14 15) : False :=
  P.one 14 2 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erco) (P.bs ebco) erop ebop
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
    (h14 : P.r 14 15 → P.b 14 15 → False) : False := by
  obtain ⟨j,hi,ne,r,b⟩ := P.matched 15 (by decide)
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
theorem fork0_9 (l : P.r 0 9 → False) (r : P.b 0 9 → False) : False :=
  (P.casesAt 0 9 (by decide) (by decide) (by decide)).elim l r
theorem fork7_10 (l : P.r 7 10 → False) (r : P.b 7 10 → False) : False :=
  (P.casesAt 7 10 (by decide) (by decide) (by decide)).elim l r
theorem fork5_10 (l : P.r 5 10 → False) (r : P.b 5 10 → False) : False :=
  (P.casesAt 5 10 (by decide) (by decide) (by decide)).elim l r
theorem fork9_11 (l : P.r 9 11 → False) (r : P.b 9 11 → False) : False :=
  (P.casesAt 9 11 (by decide) (by decide) (by decide)).elim l r
theorem fork1_10 (l : P.r 1 10 → False) (r : P.b 1 10 → False) : False :=
  (P.casesAt 1 10 (by decide) (by decide) (by decide)).elim l r
theorem fork11_13 (l : P.r 11 13 → False) (r : P.b 11 13 → False) : False :=
  (P.casesAt 11 13 (by decide) (by decide) (by decide)).elim l r
theorem fork9_13 (l : P.r 9 13 → False) (r : P.b 9 13 → False) : False :=
  (P.casesAt 9 13 (by decide) (by decide) (by decide)).elim l r
theorem fork13_14 (l : P.r 13 14 → False) (r : P.b 13 14 → False) : False :=
  (P.casesAt 13 14 (by decide) (by decide) (by decide)).elim l r
theorem fork0_10 (l : P.r 0 10 → False) (r : P.b 0 10 → False) : False :=
  (P.casesAt 0 10 (by decide) (by decide) (by decide)).elim l r
theorem fork12_14 (l : P.r 12 14 → False) (r : P.b 12 14 → False) : False :=
  (P.casesAt 12 14 (by decide) (by decide) (by decide)).elim l r
theorem fork11_14 (l : P.r 11 14 → False) (r : P.b 11 14 → False) : False :=
  (P.casesAt 11 14 (by decide) (by decide) (by decide)).elim l r
theorem cybalkjihgfemcdo (ebal : P.b 0 11) (ebao : P.b 0 14) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebdo : P.b 3 14) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 939602253256968961 0 11 10 9 8 7 6 5 4 12 2 3 14 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebal (P.bs ebkl) (P.bs ebjk) (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebem (P.bs ebcm) ebcd ebdo (P.bs ebao))
theorem cybabcdoefghijkl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdo : P.b 3 14) (ebef : P.b 4 5) (ebeo : P.b 4 14) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 360530664169554721 0 1 2 3 14 4 5 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdo (P.bs ebeo) ebef ebfg ebgh ebhi ebij ebjk ebkl (P.bs ebal))
theorem cybabcdogfemijkl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdo : P.b 3 14) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgo : P.b 6 14) (ebij : P.b 8 9) (ebim : P.b 8 12) (ebjk : P.b 9 10) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 363063936510608161 0 1 2 3 14 6 5 4 12 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdo (P.bs ebgo) (P.bs ebfg) (P.bs ebef) ebem (P.bs ebim) ebij ebjk ebkl (P.bs ebal))
theorem cybabcmgfedoijkl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdo : P.b 3 14) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgm : P.b 6 12) (ebij : P.b 8 9) (ebio : P.b 8 14) (ebjk : P.b 9 10) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 649886937760891681 0 1 2 12 6 5 4 3 14 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcm (P.bs ebgm) (P.bs ebfg) (P.bs ebef) (P.bs ebde) ebdo (P.bs ebio) ebij ebjk ebkl (P.bs ebal))
theorem cybabcdokjihgfem (ebab : P.b 0 1) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdo : P.b 3 14) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebko : P.b 10 14) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 363954259948749601 0 1 2 3 14 10 9 8 7 6 5 4 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdo (P.bs ebko) (P.bs ebjk) (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebem (P.bs ebam))
theorem cybabnodefghijkl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbn : P.b 1 13) (ebde : P.b 3 4) (ebdo : P.b 3 14) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkl : P.b 10 11) (ebno : P.b 13 14) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 301983869013741601 0 1 13 14 3 4 5 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbn ebno (P.bs ebdo) ebde ebef ebfg ebgh ebhi ebij ebjk ebkl (P.bs ebal))
theorem cyramjhfdblcneo (eram : P.r 0 12) (erao : P.r 0 14) (erbd : P.r 1 3) (erbl : P.r 1 11) (ercl : P.r 2 11) (ercn : P.r 2 13) (erdf : P.r 3 5) (eren : P.r 4 13) (ereo : P.r 4 14) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjm : P.r 9 12) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 910431019408779633 0 12 9 7 5 3 1 11 2 13 4 14 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erjm) (P.rs erhj) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbl (P.rs ercl) ercn (P.rs eren) ereo (P.rs erao))
theorem cyramjhfdblenco (eram : P.r 0 12) (erao : P.r 0 14) (erbd : P.r 1 3) (erbl : P.r 1 11) (ercn : P.r 2 13) (erco : P.r 2 14) (erdf : P.r 3 5) (erel : P.r 4 11) (eren : P.r 4 13) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjm : P.r 9 12) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 910431019408649073 0 12 9 7 5 3 1 11 4 13 2 14 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erjm) (P.rs erhj) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbl (P.rs erel) eren (P.rs ercn) erco (P.rs erao))
theorem cyramjhfdblgnco (eram : P.r 0 12) (erao : P.r 0 14) (erbd : P.r 1 3) (erbl : P.r 1 11) (ercn : P.r 2 13) (erco : P.r 2 14) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergl : P.r 6 11) (ergn : P.r 6 13) (erhj : P.r 7 9) (erjm : P.r 9 12) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 910431019559054193 0 12 9 7 5 3 1 11 6 13 2 14 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erjm) (P.rs erhj) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbl (P.rs ergl) ergn (P.rs ercn) erco (P.rs erao))
theorem cyramjhfdblinco (eram : P.r 0 12) (erao : P.r 0 14) (erbd : P.r 1 3) (erbl : P.r 1 11) (ercn : P.r 2 13) (erco : P.r 2 14) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (eril : P.r 8 11) (erin : P.r 8 13) (erjm : P.r 9 12) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 910431058062764913 0 12 9 7 5 3 1 11 8 13 2 14 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erjm) (P.rs erhj) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbl (P.rs eril) erin (P.rs ercn) erco (P.rs erao))
theorem cyrakncodlhjfbm (erak : P.r 0 10) (eram : P.r 0 12) (erbf : P.r 1 5) (erbm : P.r 1 12) (ercn : P.r 2 13) (erco : P.r 2 14) (erdl : P.r 3 11) (erdo : P.r 3 14) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhl : P.r 7 11) (erkn : P.r 10 13) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 377302433751131313 0 10 13 2 14 3 11 7 9 5 1 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak erkn (P.rs ercn) erco (P.rs erdo) erdl (P.rs erhl) erhj (P.rs erfj) (P.rs erbf) erbm (P.rs eram))
theorem cybabcdojihgfelk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdo : P.b 3 14) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjo : P.b 9 14) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 360513814764667681 0 1 2 3 14 9 8 7 6 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdo (P.bs ebjo) (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebel (P.bs ebkl) (P.bs ebak))
theorem cybabcdolefghijk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdo : P.b 3 14) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eblo : P.b 11 14) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 360408691679642401 0 1 2 3 14 11 4 5 6 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdo (P.bs eblo) (P.bs ebel) ebef ebfg ebgh ebhi ebij ebjk (P.bs ebak))
theorem cybabcdomefghijk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdo : P.b 3 14) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebmo : P.b 12 14) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 361991988423639841 0 1 2 3 14 12 4 5 6 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdo (P.bs ebmo) (P.bs ebem) ebef ebfg ebgh ebhi ebij ebjk (P.bs ebak))
theorem cybabndclefghijk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebdn : P.b 3 13) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 13631520372114721 0 1 13 3 2 11 4 5 6 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbn (P.bs ebdn) (P.bs ebcd) ebcl (P.bs ebel) ebef ebfg ebgh ebhi ebij ebjk (P.bs ebak))
theorem cybabnfedclghijk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfn : P.b 5 13) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 13666704739886881 0 1 13 5 4 3 2 11 6 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbn (P.bs ebfn) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcl (P.bs ebgl) ebgh ebhi ebij ebjk (P.bs ebak))
theorem cybabnhgfedclijk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhn : P.b 7 13) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 13701887436491041 0 1 13 7 6 5 4 3 2 11 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbn (P.bs ebhn) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcl (P.bs ebil) ebij ebjk (P.bs ebak))
theorem cybabnjihgfedclk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjn : P.b 9 13) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 13736496855624481 0 1 13 9 8 7 6 5 4 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbn (P.bs ebjn) (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcl (P.bs ebkl) (P.bs ebak))
theorem cybabnlcdefghijk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebln : P.b 11 13) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 13596336000034081 0 1 13 11 2 3 4 5 6 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbn (P.bs ebln) (P.bs ebcl) ebcd ebde ebef ebfg ebgh ebhi ebij ebjk (P.bs ebak))
theorem cyramkbdfjhlnco (eram : P.r 0 12) (erao : P.r 0 14) (erbd : P.r 1 3) (erbk : P.r 1 10) (ercn : P.r 2 13) (erco : P.r 2 14) (erdf : P.r 3 5) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhl : P.r 7 11) (erkm : P.r 10 12) (erln : P.r 11 13) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 910452186081680193 0 12 10 1 3 5 9 7 11 13 2 14 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erkm) (P.rs erbk) erbd erdf erfj (P.rs erhj) erhl erln (P.rs ercn) erco (P.rs erao))
theorem cyramkfbdhjlnco (eram : P.r 0 12) (erao : P.r 0 14) (erbd : P.r 1 3) (erbf : P.r 1 5) (ercn : P.r 2 13) (erco : P.r 2 14) (erdh : P.r 3 7) (erfk : P.r 5 10) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkm : P.r 10 12) (erln : P.r 11 13) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 910452254530628433 0 12 10 5 1 3 7 9 11 13 2 14 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erkm) (P.rs erfk) (P.rs erbf) erbd erdh erhj erjl erln (P.rs ercn) erco (P.rs erao))
theorem cyramkhbdfjlnco (eram : P.r 0 12) (erao : P.r 0 14) (erbd : P.r 1 3) (erbh : P.r 1 7) (ercn : P.r 2 13) (erco : P.r 2 14) (erdf : P.r 3 5) (erfj : P.r 5 9) (erhk : P.r 7 10) (erjl : P.r 9 11) (erkm : P.r 10 12) (erln : P.r 11 13) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 910452253728467793 0 12 10 7 1 3 5 9 11 13 2 14 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erkm) (P.rs erhk) (P.rs erbh) erbd erdf erfj erjl erln (P.rs ercn) erco (P.rs erao))
theorem cyrajbdfhlncokm (eraj : P.r 0 9) (eram : P.r 0 12) (erbd : P.r 1 3) (erbj : P.r 1 9) (ercn : P.r 2 13) (erco : P.r 2 14) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhl : P.r 7 11) (erkm : P.r 10 12) (erko : P.r 10 14) (erln : P.r 11 13) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 760117816103815473 0 9 1 3 5 7 11 13 2 14 10 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eraj (P.rs erbj) erbd erdf erfh erhl erln (P.rs ercn) erco (P.rs erko) erkm (P.rs eram))
theorem cyramlhfdbjcneo (eram : P.r 0 12) (erao : P.r 0 14) (erbd : P.r 1 3) (erbj : P.r 1 9) (ercj : P.r 2 9) (ercn : P.r 2 13) (erdf : P.r 3 5) (eren : P.r 4 13) (ereo : P.r 4 14) (erfh : P.r 5 7) (erhl : P.r 7 11) (erlm : P.r 11 12) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 910343402075941233 0 12 11 7 5 3 1 9 2 13 4 14 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erlm) (P.rs erhl) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbj (P.rs ercj) ercn (P.rs eren) ereo (P.rs erao))
theorem cyramljhdbfinco (eram : P.r 0 12) (erao : P.r 0 14) (erbd : P.r 1 3) (erbf : P.r 1 5) (ercn : P.r 2 13) (erco : P.r 2 14) (erdh : P.r 3 7) (erfi : P.r 5 8) (erhj : P.r 7 9) (erin : P.r 8 13) (erjl : P.r 9 11) (erlm : P.r 11 12) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 910343166123600753 0 12 11 9 7 3 1 5 8 13 2 14 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erlm) (P.rs erjl) (P.rs erhj) (P.rs erdh) (P.rs erbd) erbf erfi erin (P.rs ercn) erco (P.rs erao))
theorem cyramljfdbhcneo (eram : P.r 0 12) (erao : P.r 0 14) (erbd : P.r 1 3) (erbh : P.r 1 7) (erch : P.r 2 7) (ercn : P.r 2 13) (erdf : P.r 3 5) (eren : P.r 4 13) (ereo : P.r 4 14) (erfj : P.r 5 9) (erjl : P.r 9 11) (erlm : P.r 11 12) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 910343128271776113 0 12 11 9 5 3 1 7 2 13 4 14 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erlm) (P.rs erjl) (P.rs erfj) (P.rs erdf) (P.rs erbd) erbh (P.rs erch) ercn (P.rs eren) ereo (P.rs erao))
theorem cyramljhfbdgnco (eram : P.r 0 12) (erao : P.r 0 14) (erbd : P.r 1 3) (erbf : P.r 1 5) (ercn : P.r 2 13) (erco : P.r 2 14) (erdg : P.r 3 6) (erfh : P.r 5 7) (ergn : P.r 6 13) (erhj : P.r 7 9) (erjl : P.r 9 11) (erlm : P.r 11 12) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 910343127617801073 0 12 11 9 7 5 1 3 6 13 2 14 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erlm) (P.rs erjl) (P.rs erhj) (P.rs erfh) (P.rs erbf) erbd erdg ergn (P.rs ercn) erco (P.rs erao))
theorem cyramljhdbfcneo (eram : P.r 0 12) (erao : P.r 0 14) (erbd : P.r 1 3) (erbf : P.r 1 5) (ercf : P.r 2 5) (ercn : P.r 2 13) (erdh : P.r 3 7) (eren : P.r 4 13) (ereo : P.r 4 14) (erhj : P.r 7 9) (erjl : P.r 9 11) (erlm : P.r 11 12) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 910343127469615473 0 12 11 9 7 3 1 5 2 13 4 14 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erlm) (P.rs erjl) (P.rs erhj) (P.rs erdh) (P.rs erbd) erbf (P.rs ercf) ercn (P.rs eren) ereo (P.rs erao))
theorem cyramljhfdbenco (eram : P.r 0 12) (erao : P.r 0 14) (erbd : P.r 1 3) (erbe : P.r 1 4) (ercn : P.r 2 13) (erco : P.r 2 14) (erdf : P.r 3 5) (eren : P.r 4 13) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erlm : P.r 11 12) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 910343127467391873 0 12 11 9 7 5 3 1 4 13 2 14 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erlm) (P.rs erjl) (P.rs erhj) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbe eren (P.rs ercn) erco (P.rs erao))
theorem cyradbfhjlncokm (erad : P.r 0 3) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (ercn : P.r 2 13) (erco : P.r 2 14) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkm : P.r 10 12) (erko : P.r 10 14) (erln : P.r 11 13) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 760118090712230193 0 3 1 5 7 9 11 13 2 14 10 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erad (P.rs erbd) erbf erfh erhj erjl erln (P.rs ercn) erco (P.rs erko) erkm (P.rs eram))
theorem cyrambdfhjloncp (eram : P.r 0 12) (erap : P.r 0 15) (erbd : P.r 1 3) (erbm : P.r 1 12) (ercn : P.r 2 13) (ercp : P.r 2 15) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erlo : P.r 11 14) (erno : P.r 13 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14529316567991208753 0 12 1 3 5 7 9 11 14 13 2 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erbm) erbd erdf erfh erhj erjl erlo (P.rs erno) (P.rs ercn) ercp (P.rs erap))
theorem cyramljhfdbpcno (eram : P.r 0 12) (erao : P.r 0 14) (erbd : P.r 1 3) (erbp : P.r 1 15) (ercn : P.r 2 13) (ercp : P.r 2 15) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erlm : P.r 11 12) (erno : P.r 13 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 11291140268555795073 0 12 11 9 7 5 3 1 15 2 13 14 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erlm) (P.rs erjl) (P.rs erhj) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbp (P.rs ercp) ercn erno (P.rs erao))
theorem bad14_3_15 (ebdo : P.b 3 14) (ebdp : P.b 3 15) (erdo : P.r 3 14) (erdp : P.r 3 15) : False :=
  P.one 3 14 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erdo ebdo erdp ebdp
theorem cyramljhfdbpeno (eram : P.r 0 12) (erao : P.r 0 14) (erbd : P.r 1 3) (erbp : P.r 1 15) (erdf : P.r 3 5) (eren : P.r 4 13) (erep : P.r 4 15) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erlm : P.r 11 12) (erno : P.r 13 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 11291140268556447873 0 12 11 9 7 5 3 1 15 4 13 14 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erlm) (P.rs erjl) (P.rs erhj) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbp (P.rs erep) eren erno (P.rs erao))
theorem cybabedghijklcfp (ebab : P.b 0 1) (ebap : P.b 0 15) (ebbe : P.b 1 4) (ebcf : P.b 2 5) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebfp : P.b 5 15) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 14988165958881987361 0 1 4 3 6 7 8 9 10 11 2 5 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbe (P.bs ebde) ebdg ebgh ebhi ebij ebjk ebkl (P.bs ebcl) ebcf ebfp (P.bs ebap))
theorem cyramkonljhdbfp (eram : P.r 0 12) (erap : P.r 0 15) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (erfp : P.r 5 15) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkm : P.r 10 12) (erko : P.r 10 14) (erln : P.r 11 13) (erno : P.r 13 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14146478714370691233 0 12 10 14 13 11 9 7 3 1 5 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erkm) erko (P.rs erno) (P.rs erln) (P.rs erjl) (P.rs erhj) (P.rs erdh) (P.rs erbd) erbf erfp (P.rs erap))
theorem cyramljhfdbpgno (eram : P.r 0 12) (erao : P.r 0 14) (erbd : P.r 1 3) (erbp : P.r 1 15) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergn : P.r 6 13) (ergp : P.r 6 15) (erhj : P.r 7 9) (erjl : P.r 9 11) (erlm : P.r 11 12) (erno : P.r 13 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 11291140268723564673 0 12 11 9 7 5 3 1 15 6 13 14 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erlm) (P.rs erjl) (P.rs erhj) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbp (P.rs ergp) ergn erno (P.rs erao))
theorem cybabedgfijklchp (ebab : P.b 0 1) (ebap : P.b 0 15) (ebbe : P.b 1 4) (ebch : P.b 2 7) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebhp : P.b 7 15) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 14988165960486308641 0 1 4 3 6 5 8 9 10 11 2 7 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbe (P.bs ebde) ebdg (P.bs ebfg) ebfi ebij ebjk ebkl (P.bs ebcl) ebch ebhp (P.bs ebap))
theorem cyramkonljfdbhp (eram : P.r 0 12) (erap : P.r 0 15) (erbd : P.r 1 3) (erbh : P.r 1 7) (erdf : P.r 3 5) (erfj : P.r 5 9) (erhp : P.r 7 15) (erjl : P.r 9 11) (erkm : P.r 10 12) (erko : P.r 10 14) (erln : P.r 11 13) (erno : P.r 13 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14146478715172851873 0 12 10 14 13 11 9 5 3 1 7 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erkm) erko (P.rs erno) (P.rs erln) (P.rs erjl) (P.rs erfj) (P.rs erdf) (P.rs erbd) erbh erhp (P.rs erap))
theorem cyramljhfdbpino (eram : P.r 0 12) (erao : P.r 0 14) (erbd : P.r 1 3) (erbp : P.r 1 15) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erin : P.r 8 13) (erip : P.r 8 15) (erjl : P.r 9 11) (erlm : P.r 11 12) (erno : P.r 13 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 11291140311505465473 0 12 11 9 7 5 3 1 15 8 13 14 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erlm) (P.rs erjl) (P.rs erhj) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbp (P.rs erip) erin erno (P.rs erao))
theorem cybabedgfihklcjp (ebab : P.b 0 1) (ebap : P.b 0 15) (ebbe : P.b 1 4) (ebcj : P.b 2 9) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (ebjp : P.b 9 15) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 14988166234290473761 0 1 4 3 6 5 8 7 10 11 2 9 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbe (P.bs ebde) ebdg (P.bs ebfg) ebfi (P.bs ebhi) ebhk ebkl (P.bs ebcl) ebcj ebjp (P.bs ebap))
theorem cyramkonlhfdbjp (eram : P.r 0 12) (erap : P.r 0 15) (erbd : P.r 1 3) (erbj : P.r 1 9) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhl : P.r 7 11) (erjp : P.r 9 15) (erkm : P.r 10 12) (erko : P.r 10 14) (erln : P.r 11 13) (erno : P.r 13 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14146478988977016993 0 12 10 14 13 11 7 5 3 1 9 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erkm) erko (P.rs erno) (P.rs erln) (P.rs erhl) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbj erjp (P.rs erap))
theorem cyramkpbdfhjlno (eram : P.r 0 12) (erao : P.r 0 14) (erbd : P.r 1 3) (erbp : P.r 1 15) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkm : P.r 10 12) (erkp : P.r 10 15) (erln : P.r 11 13) (erno : P.r 13 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 5526659533762486353 0 12 10 15 1 3 5 7 9 11 13 14 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erkm) erkp (P.rs erbp) erbd erdf erfh erhj erjl erln erno (P.rs erao))
theorem cybabedgfihkjclp (ebab : P.b 0 1) (ebap : P.b 0 15) (ebbe : P.b 1 4) (ebcj : P.b 2 9) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (ebjk : P.b 9 10) (eblp : P.b 11 15) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 14988201281223609121 0 1 4 3 6 5 8 7 10 9 2 11 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbe (P.bs ebde) ebdg (P.bs ebfg) ebfi (P.bs ebhi) ebhk (P.bs ebjk) (P.bs ebcj) ebcl eblp (P.bs ebap))
theorem cyramkonjhfdblp (eram : P.r 0 12) (erap : P.r 0 15) (erbd : P.r 1 3) (erbl : P.r 1 11) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjn : P.r 9 13) (erkm : P.r 10 12) (erko : P.r 10 14) (erlp : P.r 11 15) (erno : P.r 13 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14146566606309855393 0 12 10 14 13 9 7 5 3 1 11 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erkm) erko (P.rs erno) (P.rs erjn) (P.rs erhj) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbl erlp (P.rs erap))
theorem bad3_14_15 (ebdo : P.b 3 14) (ebop : P.b 14 15) (erdo : P.r 3 14) (erop : P.r 14 15) : False :=
  P.one 14 3 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdo) (P.bs ebdo) erop ebop
theorem fork1_4 (l : P.r 1 4 → False) (r : P.b 1 4 → False) : False :=
  (P.casesAt 1 4 (by decide) (by decide) (by decide)).elim l r
theorem fork2_5 (l : P.r 2 5 → False) (r : P.b 2 5 → False) : False :=
  (P.casesAt 2 5 (by decide) (by decide) (by decide)).elim l r
theorem fork3_6 (l : P.r 3 6 → False) (r : P.b 3 6 → False) : False :=
  (P.casesAt 3 6 (by decide) (by decide) (by decide)).elim l r
theorem fork2_7 (l : P.r 2 7 → False) (r : P.b 2 7 → False) : False :=
  (P.casesAt 2 7 (by decide) (by decide) (by decide)).elim l r
theorem fork5_8 (l : P.r 5 8 → False) (r : P.b 5 8 → False) : False :=
  (P.casesAt 5 8 (by decide) (by decide) (by decide)).elim l r
theorem fork2_9 (l : P.r 2 9 → False) (r : P.b 2 9 → False) : False :=
  (P.casesAt 2 9 (by decide) (by decide) (by decide)).elim l r
theorem fork4_11 (l : P.r 4 11 → False) (r : P.b 4 11 → False) : False :=
  (P.casesAt 4 11 (by decide) (by decide) (by decide)).elim l r
theorem fork2_11 (l : P.r 2 11 → False) (r : P.b 2 11 → False) : False :=
  (P.casesAt 2 11 (by decide) (by decide) (by decide)).elim l r
theorem fork10_14 (l : P.r 10 14 → False) (r : P.b 10 14 → False) : False :=
  (P.casesAt 10 14 (by decide) (by decide) (by decide)).elim l r
theorem fork4_14 (l : P.r 4 14 → False) (r : P.b 4 14 → False) : False :=
  (P.casesAt 4 14 (by decide) (by decide) (by decide)).elim l r
theorem fork2_14 (l : P.r 2 14 → False) (r : P.b 2 14 → False) : False :=
  (P.casesAt 2 14 (by decide) (by decide) (by decide)).elim l r
theorem fork0_14 (l : P.r 0 14 → False) (r : P.b 0 14 → False) : False :=
  (P.casesAt 0 14 (by decide) (by decide) (by decide)).elim l r
theorem cybaboedcmghijkl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbo : P.b 1 14) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebeo : P.b 4 14) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 218385800923207201 0 1 14 4 3 2 12 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbo (P.bs ebeo) (P.bs ebde) (P.bs ebcd) ebcm (P.bs ebgm) ebgh ebhi ebij ebjk ebkl (P.bs ebal))
theorem cybabcdeofghijkl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebeo : P.b 4 14) (ebfg : P.b 5 6) (ebfo : P.b 5 14) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 432588258207417121 0 1 2 3 4 14 5 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebeo (P.bs ebfo) ebfg ebgh ebhi ebij ebjk ebkl (P.bs ebal))
theorem cybabcdeohgmijkl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebeo : P.b 4 14) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebho : P.b 7 14) (ebij : P.b 8 9) (ebim : P.b 8 12) (ebjk : P.b 9 10) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 435121532453602081 0 1 2 3 4 14 7 6 12 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebeo (P.bs ebho) (P.bs ebgh) ebgm (P.bs ebim) ebij ebjk ebkl (P.bs ebal))
theorem cybabcmihgfeojkl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcm : P.b 2 12) (ebef : P.b 4 5) (ebeo : P.b 4 14) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebim : P.b 8 12) (ebjk : P.b 9 10) (ebjo : P.b 9 14) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 721944511970345761 0 1 2 12 8 7 6 5 4 14 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcm (P.bs ebim) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebeo (P.bs ebjo) ebjk ebkl (P.bs ebal))
theorem cybabcdeolkjihgm (ebab : P.b 0 1) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebeo : P.b 4 14) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkl : P.b 10 11) (eblo : P.b 11 14) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 436137344899564321 0 1 2 3 4 14 11 10 9 8 7 6 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebeo (P.bs eblo) (P.bs ebkl) (P.bs ebjk) (P.bs ebij) (P.bs ebhi) (P.bs ebgh) ebgm (P.bs ebam))
theorem cybabcdeomghijkl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebeo : P.b 4 14) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkl : P.b 10 11) (ebmo : P.b 12 14) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 434558583037051681 0 1 2 3 4 14 12 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebeo (P.bs ebmo) (P.bs ebgm) ebgh ebhi ebij ebjk ebkl (P.bs ebal))
theorem cyrakneolhjfdbm (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbm : P.r 1 12) (erdf : P.r 3 5) (eren : P.r 4 13) (ereo : P.r 4 14) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhl : P.r 7 11) (erkn : P.r 10 13) (erlo : P.r 11 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 377284772576403633 0 10 13 4 14 11 7 9 5 3 1 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak erkn (P.rs eren) ereo (P.rs erlo) (P.rs erhl) erhj (P.rs erfj) (P.rs erdf) (P.rs erbd) erbm (P.rs eram))
theorem cybabnoedcmghijk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebeo : P.b 4 14) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebno : P.b 13 14) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 304008143212734241 0 1 13 14 4 3 2 12 6 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbn ebno (P.bs ebeo) (P.bs ebde) (P.bs ebcd) ebcm (P.bs ebgm) ebgh ebhi ebij ebjk (P.bs ebak))
theorem cyramkbdfjhloen (eram : P.r 0 12) (eran : P.r 0 13) (erbd : P.r 1 3) (erbk : P.r 1 10) (erdf : P.r 3 5) (eren : P.r 4 13) (ereo : P.r 4 14) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhl : P.r 7 11) (erkm : P.r 10 12) (erlo : P.r 11 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 775344197261283393 0 12 10 1 3 5 9 7 11 14 4 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erkm) (P.rs erbk) erbd erdf erfj (P.rs erhj) erhl erlo (P.rs ereo) eren (P.rs eran))
theorem cyramkfbdhjloen (eram : P.r 0 12) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (eren : P.r 4 13) (ereo : P.r 4 14) (erfk : P.r 5 10) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkm : P.r 10 12) (erlo : P.r 11 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 775344265710231633 0 12 10 5 1 3 7 9 11 14 4 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erkm) (P.rs erfk) (P.rs erbf) erbd erdh erhj erjl erlo (P.rs ereo) eren (P.rs eran))
theorem cyramkhbdfjloen (eram : P.r 0 12) (eran : P.r 0 13) (erbd : P.r 1 3) (erbh : P.r 1 7) (erdf : P.r 3 5) (eren : P.r 4 13) (ereo : P.r 4 14) (erfj : P.r 5 9) (erhk : P.r 7 10) (erjl : P.r 9 11) (erkm : P.r 10 12) (erlo : P.r 11 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 775344264908070993 0 12 10 7 1 3 5 9 11 14 4 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erkm) (P.rs erhk) (P.rs erbh) erbd erdf erfj erjl erlo (P.rs ereo) eren (P.rs eran))
theorem cyrajbdfhloenkm (eraj : P.r 0 9) (eram : P.r 0 12) (erbd : P.r 1 3) (erbj : P.r 1 9) (erdf : P.r 3 5) (eren : P.r 4 13) (ereo : P.r 4 14) (erfh : P.r 5 7) (erhl : P.r 7 11) (erkm : P.r 10 12) (erkn : P.r 10 13) (erlo : P.r 11 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 625009827283288113 0 9 1 3 5 7 11 14 4 13 10 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eraj (P.rs erbj) erbd erdf erfh erhl erlo (P.rs ereo) eren (P.rs erkn) erkm (P.rs eram))
theorem cyrbdfhjlmoencp (erbd : P.r 1 3) (erbp : P.r 1 15) (ercn : P.r 2 13) (ercp : P.r 2 15) (erdf : P.r 3 5) (eren : P.r 4 13) (ereo : P.r 4 14) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erlm : P.r 11 12) (ermo : P.r 12 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14458631026487405328 1 3 5 7 9 11 12 14 4 13 2 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj erjl erlm ermo (P.rs ereo) eren (P.rs ercn) ercp (P.rs erbp))
theorem cyramoenljhfbdp (eram : P.r 0 12) (erap : P.r 0 15) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdp : P.r 3 15) (eren : P.r 4 13) (ereo : P.r 4 14) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erln : P.r 11 13) (ermo : P.r 12 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14074417821796053153 0 12 14 4 13 11 9 7 5 1 3 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram ermo (P.rs ereo) eren (P.rs erln) (P.rs erjl) (P.rs erhj) (P.rs erfh) (P.rs erbf) erbd erdp (P.rs erap))
theorem bad14_4_15 (ebeo : P.b 4 14) (ebep : P.b 4 15) (ereo : P.r 4 14) (erep : P.r 4 15) : False :=
  P.one 4 14 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ereo ebeo erep ebep
theorem cyramoenljhdbfp (eram : P.r 0 12) (erap : P.r 0 15) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (eren : P.r 4 13) (ereo : P.r 4 14) (erfp : P.r 5 15) (erhj : P.r 7 9) (erjl : P.r 9 11) (erln : P.r 11 13) (ermo : P.r 12 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14074417821798142113 0 12 14 4 13 11 9 7 3 1 5 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram ermo (P.rs ereo) eren (P.rs erln) (P.rs erjl) (P.rs erhj) (P.rs erdh) (P.rs erbd) erbf erfp (P.rs erap))
theorem cyrbdfhjlmoengp (erbd : P.r 1 3) (erbp : P.r 1 15) (erdf : P.r 3 5) (eren : P.r 4 13) (ereo : P.r 4 14) (erfh : P.r 5 7) (ergn : P.r 6 13) (ergp : P.r 6 15) (erhj : P.r 7 9) (erjl : P.r 9 11) (erlm : P.r 11 12) (ermo : P.r 12 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14458631026671951888 1 3 5 7 9 11 12 14 4 13 6 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj erjl erlm ermo (P.rs ereo) eren (P.rs ergn) ergp (P.rs erbp))
theorem cyramoenljfdbhp (eram : P.r 0 12) (erap : P.r 0 15) (erbd : P.r 1 3) (erbh : P.r 1 7) (erdf : P.r 3 5) (eren : P.r 4 13) (ereo : P.r 4 14) (erfj : P.r 5 9) (erhp : P.r 7 15) (erjl : P.r 9 11) (erln : P.r 11 13) (ermo : P.r 12 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14074417822600302753 0 12 14 4 13 11 9 5 3 1 7 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram ermo (P.rs ereo) eren (P.rs erln) (P.rs erjl) (P.rs erfj) (P.rs erdf) (P.rs erbd) erbh erhp (P.rs erap))
theorem cyrbdfhjlmoenip (erbd : P.r 1 3) (erbp : P.r 1 15) (erdf : P.r 3 5) (eren : P.r 4 13) (ereo : P.r 4 14) (erfh : P.r 5 7) (erhj : P.r 7 9) (erin : P.r 8 13) (erip : P.r 8 15) (erjl : P.r 9 11) (erlm : P.r 11 12) (ermo : P.r 12 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14458631073732042768 1 3 5 7 9 11 12 14 4 13 8 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj erjl erlm ermo (P.rs ereo) eren (P.rs erin) erip (P.rs erbp))
theorem cyramoenlhfdbjp (eram : P.r 0 12) (erap : P.r 0 15) (erbd : P.r 1 3) (erbj : P.r 1 9) (erdf : P.r 3 5) (eren : P.r 4 13) (ereo : P.r 4 14) (erfh : P.r 5 7) (erhl : P.r 7 11) (erjp : P.r 9 15) (erln : P.r 11 13) (ermo : P.r 12 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14074418096404467873 0 12 14 4 13 11 7 5 3 1 9 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram ermo (P.rs ereo) eren (P.rs erln) (P.rs erhl) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbj erjp (P.rs erap))
theorem cyrbdfhjlneomkp (erbd : P.r 1 3) (erbp : P.r 1 15) (erdf : P.r 3 5) (eren : P.r 4 13) (ereo : P.r 4 14) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkm : P.r 10 12) (erkp : P.r 10 15) (erln : P.r 11 13) (ermo : P.r 12 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14518034341201190928 1 3 5 7 9 11 13 4 14 12 10 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj erjl erln (P.rs eren) ereo (P.rs ermo) (P.rs erkm) erkp (P.rs erbp))
theorem cyramoenjhfdblp (eram : P.r 0 12) (erap : P.r 0 15) (erbd : P.r 1 3) (erbl : P.r 1 11) (erdf : P.r 3 5) (eren : P.r 4 13) (ereo : P.r 4 14) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjn : P.r 9 13) (erlp : P.r 11 15) (ermo : P.r 12 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14074505713737306273 0 12 14 4 13 9 7 5 3 1 11 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram ermo (P.rs ereo) eren (P.rs erjn) (P.rs erhj) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbl erlp (P.rs erap))
theorem bad4_14_15 (ebeo : P.b 4 14) (ebop : P.b 14 15) (ereo : P.r 4 14) (erop : P.r 14 15) : False :=
  P.one 14 4 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ereo) (P.bs ebeo) erop ebop
theorem cybalkjihgmcdefo (ebal : P.b 0 11) (ebao : P.b 0 14) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfo : P.b 5 14) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 939039303307864321 0 11 10 9 8 7 6 12 2 3 4 5 14 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebal (P.bs ebkl) (P.bs ebjk) (P.bs ebij) (P.bs ebhi) (P.bs ebgh) ebgm (P.bs ebcm) ebcd ebde ebef ebfo (P.bs ebao))
theorem cybabcdefoghijkl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfo : P.b 5 14) (ebgh : P.b 6 7) (ebgo : P.b 6 14) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 504645852244296481 0 1 2 3 4 5 14 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfo (P.bs ebgo) ebgh ebhi ebij ebjk ebkl (P.bs ebal))
theorem cybabcdemgfoijkl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfo : P.b 5 14) (ebgm : P.b 6 12) (ebij : P.b 8 9) (ebio : P.b 8 14) (ebjk : P.b 9 10) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 650449887749817121 0 1 2 3 4 12 6 5 14 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebem (P.bs ebgm) (P.bs ebfg) ebfo (P.bs ebio) ebij ebjk ebkl (P.bs ebal))
theorem cybabcdefokjihgm (ebab : P.b 0 1) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfo : P.b 5 14) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebko : P.b 10 14) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 508071793641472801 0 1 2 3 4 5 14 10 9 8 7 6 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfo (P.bs ebko) (P.bs ebjk) (P.bs ebij) (P.bs ebhi) (P.bs ebgh) ebgm (P.bs ebam))
theorem cybabnofemghijkl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbn : P.b 1 13) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfo : P.b 5 14) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkl : P.b 10 11) (ebno : P.b 13 14) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 303954193848598561 0 1 13 14 5 4 12 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbn ebno (P.bs ebfo) (P.bs ebef) ebem (P.bs ebgm) ebgh ebhi ebij ebjk ebkl (P.bs ebal))
theorem cyrakncoflhjdbm (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbm : P.r 1 12) (ercn : P.r 2 13) (erco : P.r 2 14) (erdj : P.r 3 9) (erfl : P.r 5 11) (erfo : P.r 5 14) (erhj : P.r 7 9) (erhl : P.r 7 11) (erkn : P.r 10 13) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 377302433746953393 0 10 13 2 14 5 11 7 9 3 1 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak erkn (P.rs ercn) erco (P.rs erfo) erfl (P.rs erhl) erhj (P.rs erdj) (P.rs erbd) erbm (P.rs eram))
theorem cybabcdefojihglk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfo : P.b 5 14) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjo : P.b 9 14) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 504629149435249441 0 1 2 3 4 5 14 9 8 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfo (P.bs ebjo) (P.bs ebij) (P.bs ebhi) (P.bs ebgh) ebgl (P.bs ebkl) (P.bs ebak))
theorem cybabcdefolghijk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfo : P.b 5 14) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eblo : P.b 11 14) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 504559064125358881 0 1 2 3 4 5 14 11 6 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfo (P.bs eblo) (P.bs ebgl) ebgh ebhi ebij ebjk (P.bs ebak))
theorem cybabcdefomghijk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfo : P.b 5 14) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebmo : P.b 12 14) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 506670126450688801 0 1 2 3 4 5 14 12 6 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfo (P.bs ebmo) (P.bs ebgm) ebgh ebhi ebij ebjk (P.bs ebak))
theorem cybabefghijklcdp (ebab : P.b 0 1) (ebap : P.b 0 15) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebdp : P.b 3 15) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 14988165958873631521 0 1 4 5 6 7 8 9 10 11 2 3 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbe ebef ebfg ebgh ebhi ebij ebjk ebkl (P.bs ebcl) ebcd ebdp (P.bs ebap))
theorem cyramkonljhfbdp (eram : P.r 0 12) (erap : P.r 0 15) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdp : P.r 3 15) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkm : P.r 10 12) (erko : P.r 10 14) (erln : P.r 11 13) (erno : P.r 13 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14146478714368602273 0 12 10 14 13 11 9 7 5 1 3 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erkm) erko (P.rs erno) (P.rs erln) (P.rs erjl) (P.rs erhj) (P.rs erfh) (P.rs erbf) erbd erdp (P.rs erap))
theorem bad14_5_15 (ebfo : P.b 5 14) (ebfp : P.b 5 15) (erfo : P.r 5 14) (erfp : P.r 5 15) : False :=
  P.one 5 14 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erfo ebfo erfp ebfp
theorem bad5_14_15 (ebfo : P.b 5 14) (ebop : P.b 14 15) (erfo : P.r 5 14) (erop : P.r 14 15) : False :=
  P.one 14 5 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erfo) (P.bs ebfo) erop ebop
theorem fork6_11 (l : P.r 6 11 → False) (r : P.b 6 11 → False) : False :=
  (P.casesAt 6 11 (by decide) (by decide) (by decide)).elim l r
theorem cybabogfedcmijkl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbo : P.b 1 14) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgo : P.b 6 14) (ebij : P.b 8 9) (ebim : P.b 8 12) (ebjk : P.b 9 10) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 218948748398983201 0 1 14 6 5 4 3 2 12 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbo (P.bs ebgo) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcm (P.bs ebim) ebij ebjk ebkl (P.bs ebal))
theorem cybabcdefgohijkl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgo : P.b 6 14) (ebhi : P.b 7 8) (ebho : P.b 7 14) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 576703446265447201 0 1 2 3 4 5 6 14 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgo (P.bs ebho) ebhi ebij ebjk ebkl (P.bs ebal))
theorem cybabcdemihgojkl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebem : P.b 4 12) (ebgh : P.b 6 7) (ebgo : P.b 6 14) (ebhi : P.b 7 8) (ebim : P.b 8 12) (ebjk : P.b 9 10) (ebjo : P.b 9 14) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 722507471075492641 0 1 2 3 4 12 8 7 6 14 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebem (P.bs ebim) (P.bs ebhi) (P.bs ebgh) ebgo (P.bs ebjo) ebjk ebkl (P.bs ebal))
theorem cybabcdefgolkjim (ebab : P.b 0 1) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgo : P.b 6 14) (ebij : P.b 8 9) (ebim : P.b 8 12) (ebjk : P.b 9 10) (ebkl : P.b 10 11) (eblo : P.b 11 14) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 580290059369268001 0 1 2 3 4 5 6 14 11 10 9 8 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgo (P.bs eblo) (P.bs ebkl) (P.bs ebjk) (P.bs ebij) ebim (P.bs ebam))
theorem cybabcdefgomijkl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgo : P.b 6 14) (ebij : P.b 8 9) (ebim : P.b 8 12) (ebjk : P.b 9 10) (ebkl : P.b 10 11) (ebmo : P.b 12 14) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 579236718639924001 0 1 2 3 4 5 6 14 12 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgo (P.bs ebmo) (P.bs ebim) ebij ebjk ebkl (P.bs ebal))
theorem cyrakngolhjfdbm (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbm : P.r 1 12) (erdf : P.r 3 5) (erfj : P.r 5 9) (ergn : P.r 6 13) (ergo : P.r 6 14) (erhj : P.r 7 9) (erhl : P.r 7 11) (erkn : P.r 10 13) (erlo : P.r 11 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 377284772643250353 0 10 13 6 14 11 7 9 5 3 1 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak erkn (P.rs ergn) ergo (P.rs erlo) (P.rs erhl) erhj (P.rs erfj) (P.rs erdf) (P.rs erbd) erbm (P.rs eram))
theorem cybabnogfedcmijk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgo : P.b 6 14) (ebij : P.b 8 9) (ebim : P.b 8 12) (ebjk : P.b 9 10) (ebno : P.b 13 14) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 304571090421123361 0 1 13 14 6 5 4 3 2 12 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbn ebno (P.bs ebgo) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcm (P.bs ebim) ebij ebjk (P.bs ebak))
theorem cyramkbdfjhlogn (eram : P.r 0 12) (eran : P.r 0 13) (erbd : P.r 1 3) (erbk : P.r 1 10) (erdf : P.r 3 5) (erfj : P.r 5 9) (ergn : P.r 6 13) (ergo : P.r 6 14) (erhj : P.r 7 9) (erhl : P.r 7 11) (erkm : P.r 10 12) (erlo : P.r 11 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 775344197445111873 0 12 10 1 3 5 9 7 11 14 6 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erkm) (P.rs erbk) erbd erdf erfj (P.rs erhj) erhl erlo (P.rs ergo) ergn (P.rs eran))
theorem cyramkfbdhjlogn (eram : P.r 0 12) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (erfk : P.r 5 10) (ergn : P.r 6 13) (ergo : P.r 6 14) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkm : P.r 10 12) (erlo : P.r 11 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 775344265894060113 0 12 10 5 1 3 7 9 11 14 6 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erkm) (P.rs erfk) (P.rs erbf) erbd erdh erhj erjl erlo (P.rs ergo) ergn (P.rs eran))
theorem cyramkhbdfjlogn (eram : P.r 0 12) (eran : P.r 0 13) (erbd : P.r 1 3) (erbh : P.r 1 7) (erdf : P.r 3 5) (erfj : P.r 5 9) (ergn : P.r 6 13) (ergo : P.r 6 14) (erhk : P.r 7 10) (erjl : P.r 9 11) (erkm : P.r 10 12) (erlo : P.r 11 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 775344265091899473 0 12 10 7 1 3 5 9 11 14 6 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erkm) (P.rs erhk) (P.rs erbh) erbd erdf erfj erjl erlo (P.rs ergo) ergn (P.rs eran))
theorem cyrajbdfhlognkm (eraj : P.r 0 9) (eram : P.r 0 12) (erbd : P.r 1 3) (erbj : P.r 1 9) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergn : P.r 6 13) (ergo : P.r 6 14) (erhl : P.r 7 11) (erkm : P.r 10 12) (erkn : P.r 10 13) (erlo : P.r 11 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 625009827433693233 0 9 1 3 5 7 11 14 6 13 10 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eraj (P.rs erbj) erbd erdf erfh erhl erlo (P.rs ergo) ergn (P.rs erkn) erkm (P.rs eram))
theorem cyrbdfhjlmogncp (erbd : P.r 1 3) (erbp : P.r 1 15) (ercn : P.r 2 13) (ercp : P.r 2 15) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergn : P.r 6 13) (ergo : P.r 6 14) (erhj : P.r 7 9) (erjl : P.r 9 11) (erlm : P.r 11 12) (ermo : P.r 12 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14458631026637810448 1 3 5 7 9 11 12 14 6 13 2 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj erjl erlm ermo (P.rs ergo) ergn (P.rs ercn) ercp (P.rs erbp))
theorem cyramognljhfbdp (eram : P.r 0 12) (erap : P.r 0 15) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdp : P.r 3 15) (erfh : P.r 5 7) (ergn : P.r 6 13) (ergo : P.r 6 14) (erhj : P.r 7 9) (erjl : P.r 9 11) (erln : P.r 11 13) (ermo : P.r 12 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14074417821862899873 0 12 14 6 13 11 9 7 5 1 3 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram ermo (P.rs ergo) ergn (P.rs erln) (P.rs erjl) (P.rs erhj) (P.rs erfh) (P.rs erbf) erbd erdp (P.rs erap))
theorem cyrbdfhjlmognep (erbd : P.r 1 3) (erbp : P.r 1 15) (erdf : P.r 3 5) (eren : P.r 4 13) (erep : P.r 4 15) (erfh : P.r 5 7) (ergn : P.r 6 13) (ergo : P.r 6 14) (erhj : P.r 7 9) (erjl : P.r 9 11) (erlm : P.r 11 12) (ermo : P.r 12 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14458631026638528528 1 3 5 7 9 11 12 14 6 13 4 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj erjl erlm ermo (P.rs ergo) ergn (P.rs eren) erep (P.rs erbp))
theorem cyramognljhdbfp (eram : P.r 0 12) (erap : P.r 0 15) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (erfp : P.r 5 15) (ergn : P.r 6 13) (ergo : P.r 6 14) (erhj : P.r 7 9) (erjl : P.r 9 11) (erln : P.r 11 13) (ermo : P.r 12 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14074417821864988833 0 12 14 6 13 11 9 7 3 1 5 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram ermo (P.rs ergo) ergn (P.rs erln) (P.rs erjl) (P.rs erhj) (P.rs erdh) (P.rs erbd) erbf erfp (P.rs erap))
theorem bad14_6_15 (ebgo : P.b 6 14) (ebgp : P.b 6 15) (ergo : P.r 6 14) (ergp : P.r 6 15) : False :=
  P.one 6 14 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ergo ebgo ergp ebgp
theorem cyramognljfdbhp (eram : P.r 0 12) (erap : P.r 0 15) (erbd : P.r 1 3) (erbh : P.r 1 7) (erdf : P.r 3 5) (erfj : P.r 5 9) (ergn : P.r 6 13) (ergo : P.r 6 14) (erhp : P.r 7 15) (erjl : P.r 9 11) (erln : P.r 11 13) (ermo : P.r 12 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14074417822667149473 0 12 14 6 13 11 9 5 3 1 7 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram ermo (P.rs ergo) ergn (P.rs erln) (P.rs erjl) (P.rs erfj) (P.rs erdf) (P.rs erbd) erbh erhp (P.rs erap))
theorem cyrbdfhjlmognip (erbd : P.r 1 3) (erbp : P.r 1 15) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergn : P.r 6 13) (ergo : P.r 6 14) (erhj : P.r 7 9) (erin : P.r 8 13) (erip : P.r 8 15) (erjl : P.r 9 11) (erlm : P.r 11 12) (ermo : P.r 12 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14458631073882447888 1 3 5 7 9 11 12 14 6 13 8 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj erjl erlm ermo (P.rs ergo) ergn (P.rs erin) erip (P.rs erbp))
theorem cyramognlhfdbjp (eram : P.r 0 12) (erap : P.r 0 15) (erbd : P.r 1 3) (erbj : P.r 1 9) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergn : P.r 6 13) (ergo : P.r 6 14) (erhl : P.r 7 11) (erjp : P.r 9 15) (erln : P.r 11 13) (ermo : P.r 12 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14074418096471314593 0 12 14 6 13 11 7 5 3 1 9 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram ermo (P.rs ergo) ergn (P.rs erln) (P.rs erhl) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbj erjp (P.rs erap))
theorem cyrbdfhjlngomkp (erbd : P.r 1 3) (erbp : P.r 1 15) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergn : P.r 6 13) (ergo : P.r 6 14) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkm : P.r 10 12) (erkp : P.r 10 15) (erln : P.r 11 13) (ermo : P.r 12 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14518034341334884368 1 3 5 7 9 11 13 6 14 12 10 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj erjl erln (P.rs ergn) ergo (P.rs ermo) (P.rs erkm) erkp (P.rs erbp))
theorem cyramognjhfdblp (eram : P.r 0 12) (erap : P.r 0 15) (erbd : P.r 1 3) (erbl : P.r 1 11) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergn : P.r 6 13) (ergo : P.r 6 14) (erhj : P.r 7 9) (erjn : P.r 9 13) (erlp : P.r 11 15) (ermo : P.r 12 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14074505713804152993 0 12 14 6 13 9 7 5 3 1 11 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram ermo (P.rs ergo) ergn (P.rs erjn) (P.rs erhj) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbl erlp (P.rs erap))
theorem bad6_14_15 (ebgo : P.b 6 14) (ebop : P.b 14 15) (ergo : P.r 6 14) (erop : P.r 14 15) : False :=
  P.one 14 6 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ergo) (P.bs ebgo) erop ebop
theorem cybalkjimcdefgho (ebal : P.b 0 11) (ebao : P.b 0 14) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebho : P.b 7 14) (ebij : P.b 8 9) (ebim : P.b 8 12) (ebjk : P.b 9 10) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 938476355029927681 0 11 10 9 8 12 2 3 4 5 6 7 14 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebal (P.bs ebkl) (P.bs ebjk) (P.bs ebij) ebim (P.bs ebcm) ebcd ebde ebef ebfg ebgh ebho (P.bs ebao))
theorem cybabcdefghoijkl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebho : P.b 7 14) (ebij : P.b 8 9) (ebio : P.b 8 14) (ebjk : P.b 9 10) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 648761040034939681 0 1 2 3 4 5 6 7 14 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgh ebho (P.bs ebio) ebij ebjk ebkl (P.bs ebal))
theorem cybabcdefghokjim (ebab : P.b 0 1) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebho : P.b 7 14) (ebij : P.b 8 9) (ebim : P.b 8 12) (ebjk : P.b 9 10) (ebko : P.b 10 14) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 652189325880279841 0 1 2 3 4 5 6 7 14 10 9 8 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgh ebho (P.bs ebko) (P.bs ebjk) (P.bs ebij) ebim (P.bs ebam))
theorem cybabnohgfemijkl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbn : P.b 1 13) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebho : P.b 7 14) (ebij : P.b 8 9) (ebim : P.b 8 12) (ebjk : P.b 9 10) (ebkl : P.b 10 11) (ebno : P.b 13 14) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 304517142696951841 0 1 13 14 7 6 5 4 12 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbn ebno (P.bs ebho) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebem (P.bs ebim) ebij ebjk ebkl (P.bs ebal))
theorem cyrakncohlfjdbm (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbm : P.r 1 12) (ercn : P.r 2 13) (erco : P.r 2 14) (erdj : P.r 3 9) (erfj : P.r 5 9) (erfl : P.r 5 11) (erhl : P.r 7 11) (erho : P.r 7 14) (erkn : P.r 10 13) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 377302433212179633 0 10 13 2 14 7 11 5 9 3 1 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak erkn (P.rs ercn) erco (P.rs erho) erhl (P.rs erfl) erfj (P.rs erdj) (P.rs erbd) erbm (P.rs eram))
theorem cybabcdefghojilk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebho : P.b 7 14) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjo : P.b 9 14) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 648744482936013601 0 1 2 3 4 5 6 7 14 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgh ebho (P.bs ebjo) (P.bs ebij) ebil (P.bs ebkl) (P.bs ebak))
theorem cybabcdefgholijk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebho : P.b 7 14) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) (eblo : P.b 11 14) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 648709436002878241 0 1 2 3 4 5 6 7 14 11 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgh ebho (P.bs eblo) (P.bs ebil) ebij ebjk (P.bs ebak))
theorem cybakjilcdefghom (ebak : P.b 0 10) (ebam : P.b 0 12) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebho : P.b 7 14) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) (ebmo : P.b 12 14) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 868440689574704641 0 10 9 8 11 2 3 4 5 6 7 14 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebjk) (P.bs ebij) ebil (P.bs ebcl) ebcd ebde ebef ebfg ebgh ebho (P.bs ebmo) (P.bs ebam))
theorem bad14_7_15 (ebho : P.b 7 14) (ebhp : P.b 7 15) (erho : P.r 7 14) (erhp : P.r 7 15) : False :=
  P.one 7 14 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erho ebho erhp ebhp
theorem bad7_14_15 (ebho : P.b 7 14) (ebop : P.b 14 15) (erho : P.r 7 14) (erop : P.r 14 15) : False :=
  P.one 14 7 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erho) (P.bs ebho) erop ebop
theorem fork8_11 (l : P.r 8 11 → False) (r : P.b 8 11 → False) : False :=
  (P.casesAt 8 11 (by decide) (by decide) (by decide)).elim l r
theorem cybalkjiobcdefgm (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbo : P.b 1 14) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgm : P.b 6 12) (ebij : P.b 8 9) (ebio : P.b 8 14) (ebjk : P.b 9 10) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 436043518398077041 0 11 10 9 8 14 1 2 3 4 5 6 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebal (P.bs ebkl) (P.bs ebjk) (P.bs ebij) ebio (P.bs ebbo) ebbc ebcd ebde ebef ebfg ebgm (P.bs ebam))
theorem cybabcdefghiojkl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebio : P.b 8 14) (ebjk : P.b 9 10) (ebjo : P.b 9 14) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 720818629777900321 0 1 2 3 4 5 6 7 8 14 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgh ebhi ebio (P.bs ebjo) ebjk ebkl (P.bs ebal))
theorem cybabcdefgmoijkl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgm : P.b 6 12) (ebij : P.b 8 9) (ebio : P.b 8 14) (ebjk : P.b 9 10) (ebkl : P.b 10 11) (ebmo : P.b 12 14) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 651012837701141281 0 1 2 3 4 5 6 12 14 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgm ebmo (P.bs ebio) ebij ebjk ebkl (P.bs ebal))
theorem cyraknioblhjfdm (erak : P.r 0 10) (eram : P.r 0 12) (erbl : P.r 1 11) (erbo : P.r 1 14) (erdf : P.r 3 5) (erdm : P.r 3 12) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhl : P.r 7 11) (erin : P.r 8 13) (erio : P.r 8 14) (erkn : P.r 10 13) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 377302450931019873 0 10 13 8 14 1 11 7 9 5 3 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak erkn (P.rs erin) erio (P.rs erbo) erbl (P.rs erhl) erhj (P.rs erfj) (P.rs erdf) erdm (P.rs eram))
theorem cybakjionbcdefgm (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgm : P.b 6 12) (ebij : P.b 8 9) (ebio : P.b 8 14) (ebjk : P.b 9 10) (ebno : P.b 13 14) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 390971165226211441 0 10 9 8 14 13 1 2 3 4 5 6 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebjk) (P.bs ebij) ebio (P.bs ebno) (P.bs ebbn) ebbc ebcd ebde ebef ebfg ebgm (P.bs ebam))
theorem cyramkbdflhjoin (eram : P.r 0 12) (eran : P.r 0 13) (erbd : P.r 1 3) (erbk : P.r 1 10) (erdf : P.r 3 5) (erfl : P.r 5 11) (erhj : P.r 7 9) (erhl : P.r 7 11) (erin : P.r 8 13) (erio : P.r 8 14) (erjo : P.r 9 14) (erkm : P.r 10 12) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 775309197572067393 0 12 10 1 3 5 11 7 9 14 8 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erkm) (P.rs erbk) erbd erdf erfl (P.rs erhl) erhj erjo (P.rs erio) erin (P.rs eran))
theorem cybaloijkbcdefgm (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbk : P.b 1 10) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgm : P.b 6 12) (ebij : P.b 8 9) (ebio : P.b 8 14) (ebjk : P.b 9 10) (eblo : P.b 11 14) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 219874099243686001 0 11 14 8 9 10 1 2 3 4 5 6 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebal eblo (P.bs ebio) ebij ebjk (P.bs ebbk) ebbc ebcd ebde ebef ebfg ebgm (P.bs ebam))
theorem cyramkfbdhjloin (eram : P.r 0 12) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (erfk : P.r 5 10) (erhj : P.r 7 9) (erin : P.r 8 13) (erio : P.r 8 14) (erjl : P.r 9 11) (erkm : P.r 10 12) (erlo : P.r 11 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 775344312954150993 0 12 10 5 1 3 7 9 11 14 8 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erkm) (P.rs erfk) (P.rs erbf) erbd erdh erhj erjl erlo (P.rs erio) erin (P.rs eran))
theorem cyramkhbdfjloin (eram : P.r 0 12) (eran : P.r 0 13) (erbd : P.r 1 3) (erbh : P.r 1 7) (erdf : P.r 3 5) (erfj : P.r 5 9) (erhk : P.r 7 10) (erin : P.r 8 13) (erio : P.r 8 14) (erjl : P.r 9 11) (erkm : P.r 10 12) (erlo : P.r 11 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 775344312151990353 0 12 10 7 1 3 5 9 11 14 8 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erkm) (P.rs erhk) (P.rs erbh) erbd erdf erfj erjl erlo (P.rs erio) erin (P.rs eran))
theorem cyrajbdfhloinkm (eraj : P.r 0 9) (eram : P.r 0 12) (erbd : P.r 1 3) (erbj : P.r 1 9) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhl : P.r 7 11) (erin : P.r 8 13) (erio : P.r 8 14) (erkm : P.r 10 12) (erkn : P.r 10 13) (erlo : P.r 11 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 625009865937403953 0 9 1 3 5 7 11 14 8 13 10 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eraj (P.rs erbj) erbd erdf erfh erhl erlo (P.rs erio) erin (P.rs erkn) erkm (P.rs eram))
theorem cyrbdfhjlmoincp (erbd : P.r 1 3) (erbp : P.r 1 15) (ercn : P.r 2 13) (ercp : P.r 2 15) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erin : P.r 8 13) (erio : P.r 8 14) (erjl : P.r 9 11) (erlm : P.r 11 12) (ermo : P.r 12 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14458631065141521168 1 3 5 7 9 11 12 14 8 13 2 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj erjl erlm ermo (P.rs erio) erin (P.rs ercn) ercp (P.rs erbp))
theorem cyramoinljhfbdp (eram : P.r 0 12) (erap : P.r 0 15) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdp : P.r 3 15) (erfh : P.r 5 7) (erhj : P.r 7 9) (erin : P.r 8 13) (erio : P.r 8 14) (erjl : P.r 9 11) (erln : P.r 11 13) (ermo : P.r 12 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14074417838975660193 0 12 14 8 13 11 9 7 5 1 3 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram ermo (P.rs erio) erin (P.rs erln) (P.rs erjl) (P.rs erhj) (P.rs erfh) (P.rs erbf) erbd erdp (P.rs erap))
theorem cyrbdfhjlmoinep (erbd : P.r 1 3) (erbp : P.r 1 15) (erdf : P.r 3 5) (eren : P.r 4 13) (erep : P.r 4 15) (erfh : P.r 5 7) (erhj : P.r 7 9) (erin : P.r 8 13) (erio : P.r 8 14) (erjl : P.r 9 11) (erlm : P.r 11 12) (ermo : P.r 12 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14458631065142239248 1 3 5 7 9 11 12 14 8 13 4 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj erjl erlm ermo (P.rs erio) erin (P.rs eren) erep (P.rs erbp))
theorem cyramoinljhdbfp (eram : P.r 0 12) (erap : P.r 0 15) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (erfp : P.r 5 15) (erhj : P.r 7 9) (erin : P.r 8 13) (erio : P.r 8 14) (erjl : P.r 9 11) (erln : P.r 11 13) (ermo : P.r 12 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14074417838977749153 0 12 14 8 13 11 9 7 3 1 5 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram ermo (P.rs erio) erin (P.rs erln) (P.rs erjl) (P.rs erhj) (P.rs erdh) (P.rs erbd) erbf erfp (P.rs erap))
theorem cyrbdfhjlmoingp (erbd : P.r 1 3) (erbp : P.r 1 15) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergn : P.r 6 13) (ergp : P.r 6 15) (erhj : P.r 7 9) (erin : P.r 8 13) (erio : P.r 8 14) (erjl : P.r 9 11) (erlm : P.r 11 12) (ermo : P.r 12 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14458631065326067728 1 3 5 7 9 11 12 14 8 13 6 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj erjl erlm ermo (P.rs erio) erin (P.rs ergn) ergp (P.rs erbp))
theorem cyramoinljfdbhp (eram : P.r 0 12) (erap : P.r 0 15) (erbd : P.r 1 3) (erbh : P.r 1 7) (erdf : P.r 3 5) (erfj : P.r 5 9) (erhp : P.r 7 15) (erin : P.r 8 13) (erio : P.r 8 14) (erjl : P.r 9 11) (erln : P.r 11 13) (ermo : P.r 12 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14074417839779909793 0 12 14 8 13 11 9 5 3 1 7 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram ermo (P.rs erio) erin (P.rs erln) (P.rs erjl) (P.rs erfj) (P.rs erdf) (P.rs erbd) erbh erhp (P.rs erap))
theorem bad14_8_15 (ebio : P.b 8 14) (ebip : P.b 8 15) (erio : P.r 8 14) (erip : P.r 8 15) : False :=
  P.one 8 14 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erio ebio erip ebip
theorem cyramoinlhfdbjp (eram : P.r 0 12) (erap : P.r 0 15) (erbd : P.r 1 3) (erbj : P.r 1 9) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhl : P.r 7 11) (erin : P.r 8 13) (erio : P.r 8 14) (erjp : P.r 9 15) (erln : P.r 11 13) (ermo : P.r 12 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14074418113584074913 0 12 14 8 13 11 7 5 3 1 9 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram ermo (P.rs erio) erin (P.rs erln) (P.rs erhl) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbj erjp (P.rs erap))
theorem cyrbdfhjlniomkp (erbd : P.r 1 3) (erbp : P.r 1 15) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erin : P.r 8 13) (erio : P.r 8 14) (erjl : P.r 9 11) (erkm : P.r 10 12) (erkp : P.r 10 15) (erln : P.r 11 13) (ermo : P.r 12 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14518034375560405008 1 3 5 7 9 11 13 8 14 12 10 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj erjl erln (P.rs erin) erio (P.rs ermo) (P.rs erkm) erkp (P.rs erbp))
theorem cyramoinjhfdblp (eram : P.r 0 12) (erap : P.r 0 15) (erbd : P.r 1 3) (erbl : P.r 1 11) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erin : P.r 8 13) (erio : P.r 8 14) (erjn : P.r 9 13) (erlp : P.r 11 15) (ermo : P.r 12 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14074505730916913313 0 12 14 8 13 9 7 5 3 1 11 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram ermo (P.rs erio) erin (P.rs erjn) (P.rs erhj) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbl erlp (P.rs erap))
theorem bad8_14_15 (ebio : P.b 8 14) (ebop : P.b 14 15) (erio : P.r 8 14) (erop : P.r 14 15) : False :=
  P.one 14 8 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erio) (P.bs ebio) erop ebop
theorem fork9_14 (l : P.r 9 14 → False) (r : P.b 9 14 → False) : False :=
  (P.casesAt 9 14 (by decide) (by decide) (by decide)).elim l r
theorem fork1_14 (l : P.r 1 14 → False) (r : P.b 1 14 → False) : False :=
  (P.casesAt 1 14 (by decide) (by decide) (by decide)).elim l r
theorem cybabcdefghijokl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjo : P.b 9 14) (ebkl : P.b 10 11) (ebko : P.b 10 14) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 792876155096351521 0 1 2 3 4 5 6 7 8 9 14 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgh ebhi ebij ebjo (P.bs ebko) ebkl (P.bs ebal))
theorem cybabnojihgfedcm (ebab : P.b 0 1) (ebam : P.b 0 12) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjo : P.b 9 14) (ebno : P.b 13 14) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 305400721121655841 0 1 13 14 9 8 7 6 5 4 3 2 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbn ebno (P.bs ebjo) (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcm (P.bs ebam))
theorem cyrbdfhjmkoencl (erbd : P.r 1 3) (erbl : P.r 1 11) (ercl : P.r 2 11) (ercn : P.r 2 13) (erdf : P.r 3 5) (eren : P.r 4 13) (ereo : P.r 4 14) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjm : P.r 9 12) (erkm : P.r 10 12) (erko : P.r 10 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 623404745926191888 1 3 5 7 9 12 10 14 4 13 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj erjm (P.rs erkm) erko (P.rs ereo) eren (P.rs ercn) ercl (P.rs erbl))
theorem cybamihgfedclkjo (ebam : P.b 0 12) (ebao : P.b 0 14) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebim : P.b 8 12) (ebjk : P.b 9 10) (ebjo : P.b 9 14) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 937500527617870081 0 12 8 7 6 5 4 3 2 11 10 9 14 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebam (P.bs ebim) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcl (P.bs ebkl) (P.bs ebjk) ebjo (P.bs ebao))
theorem cyrakncojhlfdbm (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbm : P.r 1 12) (ercn : P.r 2 13) (erco : P.r 2 14) (erdf : P.r 3 5) (erfl : P.r 5 11) (erhj : P.r 7 9) (erhl : P.r 7 11) (erjo : P.r 9 14) (erkn : P.r 10 13) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 377319819509277873 0 10 13 2 14 9 7 11 5 3 1 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak erkn (P.rs ercn) erco (P.rs erjo) (P.rs erhj) erhl (P.rs erfl) (P.rs erdf) (P.rs erbd) erbm (P.rs eram))
theorem cybabojihgfedclk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbo : P.b 1 14) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjo : P.b 9 14) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 216398480087296801 0 1 14 9 8 7 6 5 4 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbo (P.bs ebjo) (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcl (P.bs ebkl) (P.bs ebak))
theorem cybabcdefghijolk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjo : P.b 9 14) (ebkl : P.b 10 11) (eblo : P.b 11 14) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 792859662421934881 0 1 2 3 4 5 6 7 8 9 14 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgh ebhi ebij ebjo (P.bs eblo) (P.bs ebkl) (P.bs ebak))
theorem cybaklcdefghijom (ebak : P.b 0 10) (ebam : P.b 0 12) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjo : P.b 9 14) (ebkl : P.b 10 11) (ebmo : P.b 12 14) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 868406080155571201 0 10 11 2 3 4 5 6 7 8 9 14 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak ebkl (P.bs ebcl) ebcd ebde ebef ebfg ebgh ebhi ebij ebjo (P.bs ebmo) (P.bs ebam))
theorem bad14_9_15 (ebjo : P.b 9 14) (ebjp : P.b 9 15) (erjo : P.r 9 14) (erjp : P.r 9 15) : False :=
  P.one 9 14 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erjo ebjo erjp ebjp
theorem bad9_14_15 (ebjo : P.b 9 14) (ebop : P.b 14 15) (erjo : P.r 9 14) (erop : P.r 14 15) : False :=
  P.one 14 9 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erjo) (P.bs ebjo) erop ebop
theorem cybabokjihgfedcm (ebab : P.b 0 1) (ebam : P.b 0 12) (ebbo : P.b 1 14) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebko : P.b 10 14) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 219836726248127521 0 1 14 10 9 8 7 6 5 4 3 2 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbo (P.bs ebko) (P.bs ebjk) (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcm (P.bs ebam))
theorem cybabcdefghijkol (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebko : P.b 10 14) (eblo : P.b 11 14) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 864932649622651681 0 1 2 3 4 5 6 7 8 9 10 14 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgh ebhi ebij ebjk ebko (P.bs eblo) (P.bs ebal))
theorem cybabcdefghijkom (ebab : P.b 0 1) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebko : P.b 10 14) (ebmo : P.b 12 14) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 868363125901312801 0 1 2 3 4 5 6 7 8 9 10 14 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgh ebhi ebij ebjk ebko (P.bs ebmo) (P.bs ebam))
theorem cyramkojhfdblcn (eram : P.r 0 12) (eran : P.r 0 13) (erbd : P.r 1 3) (erbl : P.r 1 11) (ercl : P.r 2 11) (ercn : P.r 2 13) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjo : P.r 9 14) (erkm : P.r 10 12) (erko : P.r 10 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 343016087244278673 0 12 10 14 9 7 5 3 1 11 2 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erkm) erko (P.rs erjo) (P.rs erhj) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbl (P.rs ercl) ercn (P.rs eran))
theorem cyramkojhfdblen (eram : P.r 0 12) (eran : P.r 0 13) (erbd : P.r 1 3) (erbl : P.r 1 11) (erdf : P.r 3 5) (erel : P.r 4 11) (eren : P.r 4 13) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjo : P.r 9 14) (erkm : P.r 10 12) (erko : P.r 10 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 343016087244996753 0 12 10 14 9 7 5 3 1 11 4 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erkm) erko (P.rs erjo) (P.rs erhj) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbl (P.rs erel) eren (P.rs eran))
theorem cyramkojhfdblgn (eram : P.r 0 12) (eran : P.r 0 13) (erbd : P.r 1 3) (erbl : P.r 1 11) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergl : P.r 6 11) (ergn : P.r 6 13) (erhj : P.r 7 9) (erjo : P.r 9 14) (erkm : P.r 10 12) (erko : P.r 10 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 343016087428825233 0 12 10 14 9 7 5 3 1 11 6 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erkm) erko (P.rs erjo) (P.rs erhj) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbl (P.rs ergl) ergn (P.rs eran))
theorem cyramkojhfdblin (eram : P.r 0 12) (eran : P.r 0 13) (erbd : P.r 1 3) (erbl : P.r 1 11) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (eril : P.r 8 11) (erin : P.r 8 13) (erjo : P.r 9 14) (erkm : P.r 10 12) (erko : P.r 10 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 343016134488916113 0 12 10 14 9 7 5 3 1 11 8 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erkm) erko (P.rs erjo) (P.rs erhj) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbl (P.rs eril) erin (P.rs eran))
theorem cyrambdfjhlokcn (eram : P.r 0 12) (eran : P.r 0 13) (erbd : P.r 1 3) (erbm : P.r 1 12) (erck : P.r 2 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhl : P.r 7 11) (erko : P.r 10 14) (erlo : P.r 11 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 703276638629022513 0 12 1 3 5 9 7 11 14 10 2 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erbm) erbd erdf erfj (P.rs erhj) erhl erlo (P.rs erko) (P.rs erck) ercn (P.rs eran))
theorem cybabnokcdemihgl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebem : P.b 4 12) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebim : P.b 8 12) (ebko : P.b 10 14) (ebno : P.b 13 14) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 304508691905279521 0 1 13 14 10 2 3 4 12 8 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbn ebno (P.bs ebko) (P.bs ebck) ebcd ebde ebem (P.bs ebim) (P.bs ebhi) (P.bs ebgh) ebgl (P.bs ebal))
theorem cybabnjihgfedckl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjn : P.b 9 13) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 13752989530041121 0 1 13 9 8 7 6 5 4 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbn (P.bs ebjn) (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebck ebkl (P.bs ebal))
theorem cybabnlefghijkcm (ebab : P.b 0 1) (ebam : P.b 0 12) (ebbn : P.b 1 13) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebln : P.b 11 13) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 17253165072452641 0 1 13 11 4 5 6 7 8 9 10 2 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbn (P.bs ebln) (P.bs ebel) ebef ebfg ebgh ebhi ebij ebjk (P.bs ebck) ebcm (P.bs ebam))
theorem cyramkolhfdbjcn (eram : P.r 0 12) (eran : P.r 0 13) (erbd : P.r 1 3) (erbj : P.r 1 9) (ercj : P.r 2 9) (ercn : P.r 2 13) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhl : P.r 7 11) (erkm : P.r 10 12) (erko : P.r 10 14) (erlo : P.r 11 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 342928469911440273 0 12 10 14 11 7 5 3 1 9 2 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erkm) erko (P.rs erlo) (P.rs erhl) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbj (P.rs ercj) ercn (P.rs eran))
theorem cyramkolhjdbfin (eram : P.r 0 12) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdj : P.r 3 9) (erfi : P.r 5 8) (erhj : P.r 7 9) (erhl : P.r 7 11) (erin : P.r 8 13) (erkm : P.r 10 12) (erko : P.r 10 14) (erlo : P.r 11 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 342928311000793233 0 12 10 14 11 7 9 3 1 5 8 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erkm) erko (P.rs erlo) (P.rs erhl) erhj (P.rs erdj) (P.rs erbd) erbf erfi erin (P.rs eran))
theorem cyramkolfjdbhcn (eram : P.r 0 12) (eran : P.r 0 13) (erbd : P.r 1 3) (erbh : P.r 1 7) (erch : P.r 2 7) (ercn : P.r 2 13) (erdj : P.r 3 9) (erfj : P.r 5 9) (erfl : P.r 5 11) (erkm : P.r 10 12) (erko : P.r 10 14) (erlo : P.r 11 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 342928264825703313 0 12 10 14 11 5 9 3 1 7 2 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erkm) erko (P.rs erlo) (P.rs erfl) erfj (P.rs erdj) (P.rs erbd) erbh (P.rs erch) ercn (P.rs eran))
theorem cyramkolhjfbdgn (eram : P.r 0 12) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdg : P.r 3 6) (erfj : P.r 5 9) (ergn : P.r 6 13) (erhj : P.r 7 9) (erhl : P.r 7 11) (erkm : P.r 10 12) (erko : P.r 10 14) (erlo : P.r 11 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 342928263938613393 0 12 10 14 11 7 9 5 1 3 6 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erkm) erko (P.rs erlo) (P.rs erhl) erhj (P.rs erfj) (P.rs erbf) erbd erdg ergn (P.rs eran))
theorem cyramkolhjdbfcn (eram : P.r 0 12) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (ercf : P.r 2 5) (ercn : P.r 2 13) (erdj : P.r 3 9) (erhj : P.r 7 9) (erhl : P.r 7 11) (erkm : P.r 10 12) (erko : P.r 10 14) (erlo : P.r 11 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 342928263756155793 0 12 10 14 11 7 9 3 1 5 2 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erkm) erko (P.rs erlo) (P.rs erhl) erhj (P.rs erdj) (P.rs erbd) erbf (P.rs ercf) ercn (P.rs eran))
theorem cyramkolhjfdben (eram : P.r 0 12) (eran : P.r 0 13) (erbd : P.r 1 3) (erbe : P.r 1 4) (erdf : P.r 3 5) (eren : P.r 4 13) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhl : P.r 7 11) (erkm : P.r 10 12) (erko : P.r 10 14) (erlo : P.r 11 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 342928263754780833 0 12 10 14 11 7 9 5 3 1 4 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erkm) erko (P.rs erlo) (P.rs erhl) erhj (P.rs erfj) (P.rs erdf) (P.rs erbd) erbe eren (P.rs eran))
theorem cyrambdfhjokncp (eram : P.r 0 12) (erap : P.r 0 15) (erbd : P.r 1 3) (erbm : P.r 1 12) (ercn : P.r 2 13) (ercp : P.r 2 15) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjo : P.r 9 14) (erkn : P.r 10 13) (erko : P.r 10 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14457128132069575473 0 12 1 3 5 7 9 14 10 13 2 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erbm) erbd erdf erfh erhj erjo (P.rs erko) erkn (P.rs ercn) ercp (P.rs erap))
theorem cyrbdfhjmkolncp (erbd : P.r 1 3) (erbp : P.r 1 15) (ercn : P.r 2 13) (ercp : P.r 2 15) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjm : P.r 9 12) (erkm : P.r 10 12) (erko : P.r 10 14) (erln : P.r 11 13) (erlo : P.r 11 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14458410024649632528 1 3 5 7 9 12 10 14 11 13 2 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj erjm (P.rs erkm) erko (P.rs erlo) erln (P.rs ercn) ercp (P.rs erbp))
theorem cybabelkjihgfcdp (ebab : P.b 0 1) (ebap : P.b 0 15) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebdp : P.b 3 15) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 14988055870882171681 0 1 4 11 10 9 8 7 6 5 2 3 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbe ebel (P.bs ebkl) (P.bs ebjk) (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebcf) ebcd ebdp (P.bs ebap))
theorem cyrbdpcnlokmjhf (erbd : P.r 1 3) (erbf : P.r 1 5) (ercn : P.r 2 13) (ercp : P.r 2 15) (erdp : P.r 3 15) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjm : P.r 9 12) (erkm : P.r 10 12) (erko : P.r 10 14) (erln : P.r 11 13) (erlo : P.r 11 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 3988333984382723088 1 3 15 2 13 11 14 10 12 9 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdp (P.rs ercp) ercn (P.rs erln) erlo (P.rs erko) erkm (P.rs erjm) (P.rs erhj) (P.rs erfh) (P.rs erbf))
theorem fork3_15 (l : P.r 3 15 → False) (r : P.b 3 15 → False) : False :=
  (P.casesAt 3 15 (by decide) (by decide) (by decide)).elim l r
theorem cyramkolnjhfbdp (eram : P.r 0 12) (erap : P.r 0 15) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdp : P.r 3 15) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjn : P.r 9 13) (erkm : P.r 10 12) (erko : P.r 10 14) (erln : P.r 11 13) (erlo : P.r 11 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14150964721809928353 0 12 10 14 11 13 9 7 5 1 3 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erkm) erko (P.rs erlo) erln (P.rs erjn) (P.rs erhj) (P.rs erfh) (P.rs erbf) erbd erdp (P.rs erap))
theorem cyrambdfhjoknep (eram : P.r 0 12) (erap : P.r 0 15) (erbd : P.r 1 3) (erbm : P.r 1 12) (erdf : P.r 3 5) (eren : P.r 4 13) (erep : P.r 4 15) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjo : P.r 9 14) (erkn : P.r 10 13) (erko : P.r 10 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14457128132070293553 0 12 1 3 5 7 9 14 10 13 4 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erbm) erbd erdf erfh erhj erjo (P.rs erko) erkn (P.rs eren) erep (P.rs erap))
theorem cyrbdfhjmkolnep (erbd : P.r 1 3) (erbp : P.r 1 15) (erdf : P.r 3 5) (eren : P.r 4 13) (erep : P.r 4 15) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjm : P.r 9 12) (erkm : P.r 10 12) (erko : P.r 10 14) (erln : P.r 11 13) (erlo : P.r 11 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14458410024650350608 1 3 5 7 9 12 10 14 11 13 4 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj erjm (P.rs erkm) erko (P.rs erlo) erln (P.rs eren) erep (P.rs erbp))
theorem cyrbdpenlokmjhf (erbd : P.r 1 3) (erbf : P.r 1 5) (erdp : P.r 3 15) (eren : P.r 4 13) (erep : P.r 4 15) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjm : P.r 9 12) (erkm : P.r 10 12) (erko : P.r 10 14) (erln : P.r 11 13) (erlo : P.r 11 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 3988333984382984208 1 3 15 4 13 11 14 10 12 9 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdp (P.rs erep) eren (P.rs erln) erlo (P.rs erko) erkm (P.rs erjm) (P.rs erhj) (P.rs erfh) (P.rs erbf))
theorem cyramkolnjhdbfp (eram : P.r 0 12) (erap : P.r 0 15) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (erfp : P.r 5 15) (erhj : P.r 7 9) (erjn : P.r 9 13) (erkm : P.r 10 12) (erko : P.r 10 14) (erln : P.r 11 13) (erlo : P.r 11 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14150964721812017313 0 12 10 14 11 13 9 7 3 1 5 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erkm) erko (P.rs erlo) erln (P.rs erjn) (P.rs erhj) (P.rs erdh) (P.rs erbd) erbf erfp (P.rs erap))
theorem cyrambdfhjokngp (eram : P.r 0 12) (erap : P.r 0 15) (erbd : P.r 1 3) (erbm : P.r 1 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergn : P.r 6 13) (ergp : P.r 6 15) (erhj : P.r 7 9) (erjo : P.r 9 14) (erkn : P.r 10 13) (erko : P.r 10 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14457128132254122033 0 12 1 3 5 7 9 14 10 13 6 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erbm) erbd erdf erfh erhj erjo (P.rs erko) erkn (P.rs ergn) ergp (P.rs erap))
theorem cyrbdfhjmkolngp (erbd : P.r 1 3) (erbp : P.r 1 15) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergn : P.r 6 13) (ergp : P.r 6 15) (erhj : P.r 7 9) (erjm : P.r 9 12) (erkm : P.r 10 12) (erko : P.r 10 14) (erln : P.r 11 13) (erlo : P.r 11 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14458410024834179088 1 3 5 7 9 12 10 14 11 13 6 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj erjm (P.rs erkm) erko (P.rs erlo) erln (P.rs ergn) ergp (P.rs erbp))
theorem cyrbdpgnlokmjhf (erbd : P.r 1 3) (erbf : P.r 1 5) (erdp : P.r 3 15) (erfh : P.r 5 7) (ergn : P.r 6 13) (ergp : P.r 6 15) (erhj : P.r 7 9) (erjm : P.r 9 12) (erkm : P.r 10 12) (erko : P.r 10 14) (erln : P.r 11 13) (erlo : P.r 11 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 3988333984449830928 1 3 15 6 13 11 14 10 12 9 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdp (P.rs ergp) ergn (P.rs erln) erlo (P.rs erko) erkm (P.rs erjm) (P.rs erhj) (P.rs erfh) (P.rs erbf))
theorem cyramkolnjfdbhp (eram : P.r 0 12) (erap : P.r 0 15) (erbd : P.r 1 3) (erbh : P.r 1 7) (erdf : P.r 3 5) (erfj : P.r 5 9) (erhp : P.r 7 15) (erjn : P.r 9 13) (erkm : P.r 10 12) (erko : P.r 10 14) (erln : P.r 11 13) (erlo : P.r 11 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14150964722614177953 0 12 10 14 11 13 9 5 3 1 7 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erkm) erko (P.rs erlo) erln (P.rs erjn) (P.rs erfj) (P.rs erdf) (P.rs erbd) erbh erhp (P.rs erap))
theorem cyrambdfhjoknip (eram : P.r 0 12) (erap : P.r 0 15) (erbd : P.r 1 3) (erbm : P.r 1 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erin : P.r 8 13) (erip : P.r 8 15) (erjo : P.r 9 14) (erkn : P.r 10 13) (erko : P.r 10 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14457128179314212913 0 12 1 3 5 7 9 14 10 13 8 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erbm) erbd erdf erfh erhj erjo (P.rs erko) erkn (P.rs erin) erip (P.rs erap))
theorem cyrbdfhjmkolnip (erbd : P.r 1 3) (erbp : P.r 1 15) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erin : P.r 8 13) (erip : P.r 8 15) (erjm : P.r 9 12) (erkm : P.r 10 12) (erko : P.r 10 14) (erln : P.r 11 13) (erlo : P.r 11 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14458410071894269968 1 3 5 7 9 12 10 14 11 13 8 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj erjm (P.rs erkm) erko (P.rs erlo) erln (P.rs erin) erip (P.rs erbp))
theorem cyrbdpinlokmjhf (erbd : P.r 1 3) (erbf : P.r 1 5) (erdp : P.r 3 15) (erfh : P.r 5 7) (erhj : P.r 7 9) (erin : P.r 8 13) (erip : P.r 8 15) (erjm : P.r 9 12) (erkm : P.r 10 12) (erko : P.r 10 14) (erln : P.r 11 13) (erlo : P.r 11 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 3988334001562591248 1 3 15 8 13 11 14 10 12 9 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdp (P.rs erip) erin (P.rs erln) erlo (P.rs erko) erkm (P.rs erjm) (P.rs erhj) (P.rs erfh) (P.rs erbf))
theorem cyramlhfdpjbokn (eram : P.r 0 12) (eran : P.r 0 13) (erbj : P.r 1 9) (erbo : P.r 1 14) (erdf : P.r 3 5) (erdp : P.r 3 15) (erfh : P.r 5 7) (erhl : P.r 7 11) (erjp : P.r 9 15) (erkn : P.r 10 13) (erko : P.r 10 14) (erlm : P.r 11 12) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 8845698040129937553 0 12 11 7 5 3 15 9 1 14 10 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erlm) (P.rs erhl) (P.rs erfh) (P.rs erdf) erdp (P.rs erjp) (P.rs erbj) erbo (P.rs erko) erkn (P.rs eran))
theorem bad14_10_15 (ebko : P.b 10 14) (ebkp : P.b 10 15) (erko : P.r 10 14) (erkp : P.r 10 15) : False :=
  P.one 10 14 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erko ebko erkp ebkp
theorem cyramjhfdplbokn (eram : P.r 0 12) (eran : P.r 0 13) (erbl : P.r 1 11) (erbo : P.r 1 14) (erdf : P.r 3 5) (erdp : P.r 3 15) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjm : P.r 9 12) (erkn : P.r 10 13) (erko : P.r 10 14) (erlp : P.r 11 15) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 8845785657462775953 0 12 9 7 5 3 15 11 1 14 10 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erjm) (P.rs erhj) (P.rs erfh) (P.rs erdf) erdp (P.rs erlp) (P.rs erbl) erbo (P.rs erko) erkn (P.rs eran))
theorem bad10_14_15 (ebko : P.b 10 14) (ebop : P.b 14 15) (erko : P.r 10 14) (erop : P.r 14 15) : False :=
  P.one 14 10 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erko) (P.bs ebko) erop ebop
theorem fork2_10 (l : P.r 2 10 → False) (r : P.b 2 10 → False) : False :=
  (P.casesAt 2 10 (by decide) (by decide) (by decide)).elim l r
theorem cybabcdefghijklo (ebab : P.b 0 1) (ebao : P.b 0 14) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkl : P.b 10 11) (eblo : P.b 11 14) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 936972651474535201 0 1 2 3 4 5 6 7 8 9 10 11 14 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgh ebhi ebij ebjk ebkl eblo (P.bs ebao))
theorem cybabnolkjihgfem (ebab : P.b 0 1) (ebam : P.b 0 12) (ebbn : P.b 1 13) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkl : P.b 10 11) (eblo : P.b 11 14) (ebno : P.b 13 14) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 305495425723138081 0 1 13 14 11 10 9 8 7 6 5 4 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbn ebno (P.bs eblo) (P.bs ebkl) (P.bs ebjk) (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebem (P.bs ebam))
theorem cyranclbjhfdmko (eran : P.r 0 13) (erao : P.r 0 14) (erbj : P.r 1 9) (erbl : P.r 1 11) (ercl : P.r 2 11) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdm : P.r 3 12) (erfh : P.r 5 7) (erhj : P.r 7 9) (erkm : P.r 10 12) (erko : P.r 10 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 876595955053400913 0 13 2 11 1 9 7 5 3 12 10 14 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eran (P.rs ercn) ercl (P.rs erbl) erbj (P.rs erhj) (P.rs erfh) (P.rs erdf) erdm (P.rs erkm) erko (P.rs erao))
theorem cyranelbjhfdmko (eran : P.r 0 13) (erao : P.r 0 14) (erbj : P.r 1 9) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdm : P.r 3 12) (erel : P.r 4 11) (eren : P.r 4 13) (erfh : P.r 5 7) (erhj : P.r 7 9) (erkm : P.r 10 12) (erko : P.r 10 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 876595955053596753 0 13 4 11 1 9 7 5 3 12 10 14 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eran (P.rs eren) erel (P.rs erbl) erbj (P.rs erhj) (P.rs erfh) (P.rs erdf) erdm (P.rs erkm) erko (P.rs erao))
theorem cyranglbjhfdmko (eran : P.r 0 13) (erao : P.r 0 14) (erbj : P.r 1 9) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdm : P.r 3 12) (erfh : P.r 5 7) (ergl : P.r 6 11) (ergn : P.r 6 13) (erhj : P.r 7 9) (erkm : P.r 10 12) (erko : P.r 10 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 876595955103731793 0 13 6 11 1 9 7 5 3 12 10 14 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eran (P.rs ergn) ergl (P.rs erbl) erbj (P.rs erhj) (P.rs erfh) (P.rs erdf) erdm (P.rs erkm) erko (P.rs erao))
theorem cyrakncolbjhfdm (erak : P.r 0 10) (eram : P.r 0 12) (erbj : P.r 1 9) (erbl : P.r 1 11) (ercn : P.r 2 13) (erco : P.r 2 14) (erdf : P.r 3 5) (erdm : P.r 3 12) (erfh : P.r 5 7) (erhj : P.r 7 9) (erkn : P.r 10 13) (erlo : P.r 11 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 377284773114066033 0 10 13 2 14 11 1 9 7 5 3 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak erkn (P.rs ercn) erco (P.rs erlo) (P.rs erbl) erbj (P.rs erhj) (P.rs erfh) (P.rs erdf) erdm (P.rs eram))
theorem cybabolcdefghijk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbo : P.b 1 14) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eblo : P.b 11 14) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 216258319231706401 0 1 14 11 2 3 4 5 6 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbo (P.bs eblo) (P.bs ebcl) ebcd ebde ebef ebfg ebgh ebhi ebij ebjk (P.bs ebak))
theorem cybakjihgfedclom (ebak : P.b 0 10) (ebam : P.b 0 12) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eblo : P.b 11 14) (ebmo : P.b 12 14) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 868546241011161601 0 10 9 8 7 6 5 4 3 2 11 14 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebjk) (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcl eblo (P.bs ebmo) (P.bs ebam))
theorem cybabkloihgfedcm (ebab : P.b 0 1) (ebam : P.b 0 12) (ebbk : P.b 1 10) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebio : P.b 8 14) (ebkl : P.b 10 11) (eblo : P.b 11 14) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 364020839959149601 0 1 10 11 14 8 7 6 5 4 3 2 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbk ebkl eblo (P.bs ebio) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcm (P.bs ebam))
theorem bad14_11_15 (eblo : P.b 11 14) (eblp : P.b 11 15) (erlo : P.r 11 14) (erlp : P.r 11 15) : False :=
  P.one 11 14 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erlo eblo erlp eblp
theorem bad11_14_15 (eblo : P.b 11 14) (ebop : P.b 14 15) (erlo : P.r 11 14) (erop : P.r 14 15) : False :=
  P.one 14 11 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erlo) (P.bs eblo) erop ebop
theorem bad0_12_14 (ebam : P.b 0 12) (ebmo : P.b 12 14) (eram : P.r 0 12) (ermo : P.r 12 14) : False :=
  P.one 12 0 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs eram) (P.bs ebam) ermo ebmo
theorem bad1_13_14 (ebbn : P.b 1 13) (ebno : P.b 13 14) (erbn : P.r 1 13) (erno : P.r 13 14) : False :=
  P.one 13 1 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbn) (P.bs ebbn) erno ebno
theorem cyrankmlhjfdbpo (eran : P.r 0 13) (erao : P.r 0 14) (erbd : P.r 1 3) (erbp : P.r 1 15) (erdf : P.r 3 5) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhl : P.r 7 11) (erkm : P.r 10 12) (erkn : P.r 10 13) (erlm : P.r 11 12) (erop : P.r 14 15) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 13557052520412516513 0 13 10 12 11 7 9 5 3 1 15 14 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eran (P.rs erkn) erkm (P.rs erlm) (P.rs erhl) erhj (P.rs erfj) (P.rs erdf) (P.rs erbd) erbp (P.rs erop) (P.rs erao))
theorem cybabpcdefghijkl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbp : P.b 1 15) (ebcd : P.b 2 3) (ebcp : P.b 2 15) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 3459007207800460321 0 1 15 2 3 4 5 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbp (P.bs ebcp) ebcd ebde ebef ebfg ebgh ebhi ebij ebjk ebkl (P.bs ebal))
theorem cyramlhjfdbncpo (eram : P.r 0 12) (erao : P.r 0 14) (erbd : P.r 1 3) (erbn : P.r 1 13) (ercn : P.r 2 13) (ercp : P.r 2 15) (erdf : P.r 3 5) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhl : P.r 7 11) (erlm : P.r 11 12) (erop : P.r 14 15) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 13587976146965789313 0 12 11 7 9 5 3 1 13 2 15 14 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erlm) (P.rs erhl) erhj (P.rs erfj) (P.rs erdf) (P.rs erbd) erbn (P.rs ercn) ercp (P.rs erop) (P.rs erao))
theorem fork2_15 (l : P.r 2 15 → False) (r : P.b 2 15 → False) : False :=
  (P.casesAt 2 15 (by decide) (by decide) (by decide)).elim l r
theorem cybalkjihgfedcpo (ebal : P.b 0 11) (ebao : P.b 0 14) (ebcd : P.b 2 3) (ebcp : P.b 2 15) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkl : P.b 10 11) (ebop : P.b 14 15) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 14771845558772017921 0 11 10 9 8 7 6 5 4 3 2 15 14 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebal (P.bs ebkl) (P.bs ebjk) (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcp (P.bs ebop) (P.bs ebao))
theorem cybalkjihgmcdepo (ebal : P.b 0 11) (ebao : P.b 0 14) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebep : P.b 4 15) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkl : P.b 10 11) (ebop : P.b 14 15) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 14774097358577445121 0 11 10 9 8 7 6 12 2 3 4 15 14 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebal (P.bs ebkl) (P.bs ebjk) (P.bs ebij) (P.bs ebhi) (P.bs ebgh) ebgm (P.bs ebcm) ebcd ebde ebep (P.bs ebop) (P.bs ebao))
theorem cybalkjimcdefgpo (ebal : P.b 0 11) (ebao : P.b 0 14) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgp : P.b 6 15) (ebij : P.b 8 9) (ebim : P.b 8 12) (ebjk : P.b 9 10) (ebkl : P.b 10 11) (ebop : P.b 14 15) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 14773534407090865921 0 11 10 9 8 12 2 3 4 5 6 15 14 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebal (P.bs ebkl) (P.bs ebjk) (P.bs ebij) ebim (P.bs ebcm) ebcd ebde ebef ebfg ebgp (P.bs ebop) (P.bs ebao))
theorem cybabcdefghijkpo (ebab : P.b 0 1) (ebao : P.b 0 14) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkp : P.b 10 15) (ebop : P.b 14 15) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 14771819600524165921 0 1 2 3 4 5 6 7 8 9 10 15 14 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgh ebhi ebij ebjk ebkp (P.bs ebop) (P.bs ebao))
theorem cybalkjihgfedcbo (ebal : P.b 0 11) (ebao : P.b 0 14) (ebbc : P.b 1 2) (ebbo : P.b 1 14) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 936787503489854401 0 11 10 9 8 7 6 5 4 3 2 1 14 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebal (P.bs ebkl) (P.bs ebjk) (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) (P.bs ebbc) ebbo (P.bs ebao))
theorem cyramlhjfdbopcn (eram : P.r 0 12) (eran : P.r 0 13) (erbd : P.r 1 3) (erbo : P.r 1 14) (ercn : P.r 2 13) (ercp : P.r 2 15) (erdf : P.r 3 5) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhl : P.r 7 11) (erlm : P.r 11 12) (erop : P.r 14 15) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 12232392659127270273 0 12 11 7 9 5 3 1 14 15 2 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erlm) (P.rs erhl) erhj (P.rs erfj) (P.rs erdf) (P.rs erbd) erbo erop (P.rs ercp) ercn (P.rs eran))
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
    (h15 : P.r 14 15 → P.b 14 15 → False) : False := by
  obtain ⟨j,hi,ne,r,b⟩ := P.matched 14 (by decide)
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=15 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
theorem fork10_13 (l : P.r 10 13 → False) (r : P.b 10 13 → False) : False :=
  (P.casesAt 10 13 (by decide) (by decide) (by decide)).elim l r
theorem fork8_13 (l : P.r 8 13 → False) (r : P.b 8 13 → False) : False :=
  (P.casesAt 8 13 (by decide) (by decide) (by decide)).elim l r
theorem fork6_13 (l : P.r 6 13 → False) (r : P.b 6 13 → False) : False :=
  (P.casesAt 6 13 (by decide) (by decide) (by decide)).elim l r
theorem fork4_13 (l : P.r 4 13 → False) (r : P.b 4 13 → False) : False :=
  (P.casesAt 4 13 (by decide) (by decide) (by decide)).elim l r
theorem fork2_13 (l : P.r 2 13 → False) (r : P.b 2 13 → False) : False :=
  (P.casesAt 2 13 (by decide) (by decide) (by decide)).elim l r
theorem fork0_13 (l : P.r 0 13 → False) (r : P.b 0 13 → False) : False :=
  (P.casesAt 0 13 (by decide) (by decide) (by decide)).elim l r
theorem cybabcndefghijkl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebdn : P.b 3 13) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 18257092489401121 0 1 2 13 3 4 5 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcn (P.bs ebdn) ebde ebef ebfg ebgh ebhi ebij ebjk ebkl (P.bs ebal))
theorem cybabcnfemghijkl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcn : P.b 2 13) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfn : P.b 5 13) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 20227417324258081 0 1 2 13 5 4 12 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcn (P.bs ebfn) (P.bs ebef) ebem (P.bs ebgm) ebgh ebhi ebij ebjk ebkl (P.bs ebal))
theorem cybabcnhgfemijkl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcn : P.b 2 13) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhn : P.b 7 13) (ebij : P.b 8 9) (ebim : P.b 8 12) (ebjk : P.b 9 10) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 20790366172611361 0 1 2 13 7 6 5 4 12 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcn (P.bs ebhn) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebem (P.bs ebim) ebij ebjk ebkl (P.bs ebal))
theorem cybalkjncdefghim (ebal : P.b 0 11) (ebam : P.b 0 12) (ebcd : P.b 2 3) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebim : P.b 8 12) (ebjk : P.b 9 10) (ebjn : P.b 9 13) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 26215985289131521 0 11 10 9 13 2 3 4 5 6 7 8 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebal (P.bs ebkl) (P.bs ebjk) ebjn (P.bs ebcn) ebcd ebde ebef ebfg ebgh ebhi ebim (P.bs ebam))
theorem cybabcnlkjihgfem (ebab : P.b 0 1) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcn : P.b 2 13) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkl : P.b 10 11) (ebln : P.b 11 13) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 21768649198797601 0 1 2 13 11 10 9 8 7 6 5 4 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcn (P.bs ebln) (P.bs ebkl) (P.bs ebjk) (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebem (P.bs ebam))
theorem cybabcnmefghijkl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcn : P.b 2 13) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkl : P.b 10 11) (ebmn : P.b 12 13) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 19664467372933921 0 1 2 13 12 4 5 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcn (P.bs ebmn) (P.bs ebem) ebef ebfg ebgh ebhi ebij ebjk ebkl (P.bs ebal))
theorem cyrakocnlhjfdbm (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbm : P.r 1 12) (ercn : P.r 2 13) (erco : P.r 2 14) (erdf : P.r 3 5) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhl : P.r 7 11) (erko : P.r 10 14) (erln : P.r 11 13) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 242176783755027633 0 10 14 2 13 11 7 9 5 3 1 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak erko (P.rs erco) ercn (P.rs erln) (P.rs erhl) erhj (P.rs erfj) (P.rs erdf) (P.rs erbd) erbm (P.rs eram))
theorem cybabodcmefghijk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbo : P.b 1 14) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebdo : P.b 3 14) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 217876800347784481 0 1 14 3 2 12 4 5 6 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbo (P.bs ebdo) (P.bs ebcd) ebcm (P.bs ebem) ebef ebfg ebgh ebhi ebij ebjk (P.bs ebak))
theorem cybabofedcmghijk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbo : P.b 1 14) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfo : P.b 5 14) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 218439750296889121 0 1 14 5 4 3 2 12 6 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbo (P.bs ebfo) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcm (P.bs ebgm) ebgh ebhi ebij ebjk (P.bs ebak))
theorem cybabohgfedcmijk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbo : P.b 1 14) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebho : P.b 7 14) (ebij : P.b 8 9) (ebim : P.b 8 12) (ebjk : P.b 9 10) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 219002698574825761 0 1 14 7 6 5 4 3 2 12 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbo (P.bs ebho) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcm (P.bs ebim) ebij ebjk (P.bs ebak))
theorem cybakjihgfedcbol (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbo : P.b 1 14) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eblo : P.b 11 14) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 864922250686012081 0 10 9 8 7 6 5 4 3 2 1 14 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebjk) (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) (P.bs ebbc) ebbo (P.bs eblo) (P.bs ebal))
theorem cybabomcdefghijk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbo : P.b 1 14) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebmo : P.b 12 14) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 217313850394371361 0 1 14 12 2 3 4 5 6 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbo (P.bs ebmo) (P.bs ebcm) ebcd ebde ebef ebfg ebgh ebhi ebij ebjk (P.bs ebak))
theorem cybaboncdefghijk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbo : P.b 1 14) (ebcd : P.b 2 3) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebno : P.b 13 14) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 234202348997010721 0 1 14 13 2 3 4 5 6 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbo (P.bs ebno) (P.bs ebcn) ebcd ebde ebef ebfg ebgh ebhi ebij ebjk (P.bs ebak))
theorem bad14_1_15 (ebbo : P.b 1 14) (ebbp : P.b 1 15) (erbo : P.r 1 14) (erbp : P.r 1 15) : False :=
  P.one 1 14 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erbo ebbo erbp ebbp
theorem bad13_2_15 (ebcn : P.b 2 13) (ebcp : P.b 2 15) (ercn : P.r 2 13) (ercp : P.r 2 15) : False :=
  P.one 2 13 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ercn ebcn ercp ebcp
theorem cyrambdfhjlnoep (eram : P.r 0 12) (erap : P.r 0 15) (erbd : P.r 1 3) (erbm : P.r 1 12) (erdf : P.r 3 5) (ereo : P.r 4 14) (erep : P.r 4 15) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erln : P.r 11 13) (erno : P.r 13 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14596870562402484273 0 12 1 3 5 7 9 11 13 14 4 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erbm) erbd erdf erfh erhj erjl erln erno (P.rs ereo) erep (P.rs erap))
theorem cyrbdfhjlmncoep (erbd : P.r 1 3) (erbp : P.r 1 15) (ercn : P.r 2 13) (erco : P.r 2 14) (erdf : P.r 3 5) (ereo : P.r 4 14) (erep : P.r 4 15) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erlm : P.r 11 12) (ermn : P.r 12 13) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14593739015308650768 1 3 5 7 9 11 12 13 2 14 4 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj erjl erlm ermn (P.rs ercn) erco (P.rs ereo) erep (P.rs erbp))
theorem cyrambdfhjlnogp (eram : P.r 0 12) (erap : P.r 0 15) (erbd : P.r 1 3) (erbm : P.r 1 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergo : P.r 6 14) (ergp : P.r 6 15) (erhj : P.r 7 9) (erjl : P.r 9 11) (erln : P.r 11 13) (erno : P.r 13 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14596870562586312753 0 12 1 3 5 7 9 11 13 14 6 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erbm) erbd erdf erfh erhj erjl erln erno (P.rs ergo) ergp (P.rs erap))
theorem cyrbdfhjlmncogp (erbd : P.r 1 3) (erbp : P.r 1 15) (ercn : P.r 2 13) (erco : P.r 2 14) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergo : P.r 6 14) (ergp : P.r 6 15) (erhj : P.r 7 9) (erjl : P.r 9 11) (erlm : P.r 11 12) (ermn : P.r 12 13) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14593739015492479248 1 3 5 7 9 11 12 13 2 14 6 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj erjl erlm ermn (P.rs ercn) erco (P.rs ergo) ergp (P.rs erbp))
theorem cyrambdfhjlnoip (eram : P.r 0 12) (erap : P.r 0 15) (erbd : P.r 1 3) (erbm : P.r 1 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erio : P.r 8 14) (erip : P.r 8 15) (erjl : P.r 9 11) (erln : P.r 11 13) (erno : P.r 13 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14596870609646403633 0 12 1 3 5 7 9 11 13 14 8 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erbm) erbd erdf erfh erhj erjl erln erno (P.rs erio) erip (P.rs erap))
theorem cyrbdfhjlmncoip (erbd : P.r 1 3) (erbp : P.r 1 15) (ercn : P.r 2 13) (erco : P.r 2 14) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erio : P.r 8 14) (erip : P.r 8 15) (erjl : P.r 9 11) (erlm : P.r 11 12) (ermn : P.r 12 13) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14593739062552570128 1 3 5 7 9 11 12 13 2 14 8 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj erjl erlm ermn (P.rs ercn) erco (P.rs erio) erip (P.rs erbp))
theorem cyrambdfhjlnokp (eram : P.r 0 12) (erap : P.r 0 15) (erbd : P.r 1 3) (erbm : P.r 1 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erko : P.r 10 14) (erkp : P.r 10 15) (erln : P.r 11 13) (erno : P.r 13 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14596882657029668913 0 12 1 3 5 7 9 11 13 14 10 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erbm) erbd erdf erfh erhj erjl erln erno (P.rs erko) erkp (P.rs erap))
theorem bad2_13_15 (ebcn : P.b 2 13) (ebnp : P.b 13 15) (ercn : P.r 2 13) (ernp : P.r 13 15) : False :=
  P.one 13 2 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ercn) (P.bs ebcn) ernp ebnp
theorem bad1_14_15 (ebbo : P.b 1 14) (ebop : P.b 14 15) (erbo : P.r 1 14) (erop : P.r 14 15) : False :=
  P.one 14 1 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbo) (P.bs ebbo) erop ebop
theorem fork8_14 (l : P.r 8 14 → False) (r : P.b 8 14 → False) : False :=
  (P.casesAt 8 14 (by decide) (by decide) (by decide)).elim l r
theorem fork6_14 (l : P.r 6 14 → False) (r : P.b 6 14 → False) : False :=
  (P.casesAt 6 14 (by decide) (by decide) (by decide)).elim l r
theorem bad13_2_14 (ebcn : P.b 2 13) (ebco : P.b 2 14) (ercn : P.r 2 13) (erco : P.r 2 14) : False :=
  P.one 2 13 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ercn ebcn erco ebco
theorem cybabcdofemghijk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdo : P.b 3 14) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfo : P.b 5 14) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 362554938374964001 0 1 2 3 14 5 4 12 6 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdo (P.bs ebfo) (P.bs ebef) ebem (P.bs ebgm) ebgh ebhi ebij ebjk (P.bs ebak))
theorem cybabcdohgfemijk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdo : P.b 3 14) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebho : P.b 7 14) (ebij : P.b 8 9) (ebim : P.b 8 12) (ebjk : P.b 9 10) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 363117887223317281 0 1 2 3 14 7 6 5 4 12 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdo (P.bs ebho) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebem (P.bs ebim) ebij ebjk (P.bs ebak))
theorem cybabcmihgfedojk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdo : P.b 3 14) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebim : P.b 8 12) (ebjk : P.b 9 10) (ebjo : P.b 9 14) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 793774575820841761 0 1 2 12 8 7 6 5 4 3 14 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcm (P.bs ebim) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) ebdo (P.bs ebjo) ebjk (P.bs ebak))
theorem cybakjihgfemcdol (ebak : P.b 0 10) (ebal : P.b 0 11) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebdo : P.b 3 14) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eblo : P.b 11 14) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 867455525476416001 0 10 9 8 7 6 5 4 12 2 3 14 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebjk) (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebem (P.bs ebcm) ebcd ebdo (P.bs eblo) (P.bs ebal))
theorem cybabcnodefghijk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebdo : P.b 3 14) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebno : P.b 13 14) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 378317537072866081 0 1 2 13 14 3 4 5 6 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcn ebno (P.bs ebdo) ebde ebef ebfg ebgh ebhi ebij ebjk (P.bs ebak))
theorem cyramkonljhfdbp (eram : P.r 0 12) (erap : P.r 0 15) (erbd : P.r 1 3) (erbp : P.r 1 15) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkm : P.r 10 12) (erko : P.r 10 14) (erln : P.r 11 13) (erno : P.r 13 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14146478714368598193 0 12 10 14 13 11 9 7 5 3 1 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erkm) erko (P.rs erno) (P.rs erln) (P.rs erjl) (P.rs erhj) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbp (P.rs erap))
theorem cybabcnoefghijkl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcn : P.b 2 13) (ebef : P.b 4 5) (ebeo : P.b 4 14) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkl : P.b 10 11) (ebno : P.b 13 14) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 378545062679020321 0 1 2 13 14 4 5 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcn ebno (P.bs ebeo) ebef ebfg ebgh ebhi ebij ebjk ebkl (P.bs ebal))
theorem cyramlojhfdbncp (eram : P.r 0 12) (erap : P.r 0 15) (erbd : P.r 1 3) (erbn : P.r 1 13) (ercn : P.r 2 13) (ercp : P.r 2 15) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjo : P.r 9 14) (erlm : P.r 11 12) (erlo : P.r 11 14) : False :=
  P.nr (fast12 (n:=16) (E:=P.r) 14168940499434507153 0 12 11 14 9 7 5 3 1 13 2 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs erlm) erlo (P.rs erjo) (P.rs erhj) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbn (P.rs ercn) ercp (P.rs erap))
theorem cybalkjihgfemcdp (ebal : P.b 0 11) (ebap : P.b 0 15) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebdp : P.b 3 15) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 14990833090652916481 0 11 10 9 8 7 6 5 4 12 2 3 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebal (P.bs ebkl) (P.bs ebjk) (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebem (P.bs ebcm) ebcd ebdp (P.bs ebap))
theorem cybabcpdefghijkl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcp : P.b 2 15) (ebde : P.b 3 4) (ebdp : P.b 3 15) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 4611928712407307041 0 1 2 15 3 4 5 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcp (P.bs ebdp) ebde ebef ebfg ebgh ebhi ebij ebjk ebkl (P.bs ebal))
theorem cybalkjihgmcdefp (ebal : P.b 0 11) (ebap : P.b 0 15) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfp : P.b 5 15) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 14990270140703811841 0 11 10 9 8 7 6 12 2 3 4 5 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebal (P.bs ebkl) (P.bs ebjk) (P.bs ebij) (P.bs ebhi) (P.bs ebgh) ebgm (P.bs ebcm) ebcd ebde ebef ebfp (P.bs ebap))
theorem cybabcpfemghijkl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcp : P.b 2 15) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfp : P.b 5 15) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 4613899037242164001 0 1 2 15 5 4 12 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcp (P.bs ebfp) (P.bs ebef) ebem (P.bs ebgm) ebgh ebhi ebij ebjk ebkl (P.bs ebal))
theorem cybabpgfedcmijkl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbp : P.b 1 15) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgp : P.b 6 15) (ebij : P.b 8 9) (ebim : P.b 8 12) (ebjk : P.b 9 10) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 3461540480105740321 0 1 15 6 5 4 3 2 12 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbp (P.bs ebgp) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcm (P.bs ebim) ebij ebjk ebkl (P.bs ebal))
theorem cybabcdpgfemijkl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdp : P.b 3 15) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgp : P.b 6 15) (ebij : P.b 8 9) (ebim : P.b 8 12) (ebjk : P.b 9 10) (ebkl : P.b 10 11) : False :=
  P.nb (fast13 (n:=16) (E:=P.b) 5767383489355203361 0 1 2 3 15 6 5 4 12 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdp (P.bs ebgp) (P.bs ebfg) (P.bs ebef) ebem (P.bs ebim) ebij ebjk ebkl (P.bs ebal))
end WildCycles.Table.Twelve
