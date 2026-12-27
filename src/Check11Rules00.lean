import RingTags
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Ring.G11
variable (P : Panel 11)
theorem cyrbfdknhlgm (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdk : P.r 3 10) (ergl : P.r 6 11) (ergm : P.r 6 12) (erhl : P.r 7 11) (erhn : P.r 7 13) (erkn : P.r 10 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 25178818023010320 1 5 3 10 13 7 11 6 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf (P.rs erdf) erdk erkn (P.rs erhn) erhl (P.rs ergl) ergm (P.rs erbm))
theorem cyrbfdknglhm (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdk : P.r 3 10) (ergl : P.r 6 11) (ergn : P.r 6 13) (erhl : P.r 7 11) (erhm : P.r 7 12) (erkn : P.r 10 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 25178818526326800 1 5 3 10 13 6 11 7 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf (P.rs erdf) erdk erkn (P.rs ergn) ergl (P.rs erhl) erhm (P.rs erbm))
theorem cybabcdefgmhijk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 2265795357131553 0 1 2 3 4 5 6 12 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgm (P.bs ebhm) ebhi ebij ebjk (P.bs ebak))
theorem fork7_12 (l : P.r 7 12 → False) (r : P.b 7 12 → False) : False :=
  (P.casesAt 7 12 (by decide) (by decide) (by decide)).elim l r
theorem fork6_12 (l : P.r 6 12 → False) (r : P.b 6 12 → False) : False :=
  (P.casesAt 6 12 (by decide) (by decide) (by decide)).elim l r
theorem cyramglbfdkn (eram : P.r 0 12) (eran : P.r 0 13) (erbf : P.r 1 5) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdk : P.r 3 10) (ergl : P.r 6 11) (ergm : P.r 6 12) (erkn : P.r 10 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 41174511493607505 0 12 6 11 1 5 3 10 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs ergm) ergl (P.rs erbl) erbf (P.rs erdf) erdk erkn (P.rs eran))
theorem cybakjihgmbcdel (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebel : P.b 4 11) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 2183854874667393 0 10 9 8 7 6 12 1 2 3 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebjk) (P.bs ebij) (P.bs ebhi) (P.bs ebgh) ebgm (P.bs ebbm) ebbc ebcd ebde ebel (P.bs ebal))
theorem cybakjihgfedcbm (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 3380123532827313 0 10 9 8 7 6 5 4 3 2 1 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebjk) (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) (P.bs ebbc) ebbm (P.bs ebam))
theorem fork0_12 (l : P.r 0 12 → False) (r : P.b 0 12 → False) : False :=
  (P.casesAt 0 12 (by decide) (by decide) (by decide)).elim l r
theorem fork1_12 (l : P.r 1 12 → False) (r : P.b 1 12 → False) : False :=
  (P.casesAt 1 12 (by decide) (by decide) (by decide)).elim l r
theorem cyrbfdknilgm (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdk : P.r 3 10) (ergl : P.r 6 11) (ergm : P.r 6 12) (eril : P.r 8 11) (erin : P.r 8 13) (erkn : P.r 10 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 25178842182201360 1 5 3 10 13 8 11 6 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf (P.rs erdf) erdk erkn (P.rs erin) eril (P.rs ergl) ergm (P.rs erbm))
theorem cybabcdefghnijk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhn : P.b 7 13) (ebij : P.b 8 9) (ebin : P.b 8 13) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 40546391921345313 0 1 2 3 4 5 6 7 13 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgh ebhn (P.bs ebin) ebij ebjk (P.bs ebak))
theorem fork8_13 (l : P.r 8 13 → False) (r : P.b 8 13 → False) : False :=
  (P.casesAt 8 13 (by decide) (by decide) (by decide)).elim l r
theorem fork7_13 (l : P.r 7 13 → False) (r : P.b 7 13 → False) : False :=
  (P.casesAt 7 13 (by decide) (by decide) (by decide)).elim l r
theorem cyrbfdknilhm (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdk : P.r 3 10) (erhl : P.r 7 11) (erhm : P.r 7 12) (eril : P.r 8 11) (erin : P.r 8 13) (erkn : P.r 10 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 25178844195467280 1 5 3 10 13 8 11 7 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf (P.rs erdf) erdk erkn (P.rs erin) eril (P.rs erhl) erhm (P.rs erbm))
theorem cyrbfhdknjli (erbf : P.r 1 5) (erbi : P.r 1 8) (erdh : P.r 3 7) (erdk : P.r 3 10) (erfh : P.r 5 7) (eril : P.r 8 11) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkn : P.r 10 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 27168353309179920 1 5 7 3 10 13 9 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf erfh (P.rs erdh) erdk erkn (P.rs erjn) erjl (P.rs eril) (P.rs erbi))
theorem cyrbdfhknjlg (erbd : P.r 1 3) (erbg : P.r 1 6) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergl : P.r 6 11) (erhk : P.r 7 10) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkn : P.r 10 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 27168315074945040 1 3 5 7 10 13 9 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhk erkn (P.rs erjn) erjl (P.rs ergl) (P.rs erbg))
theorem cyrbdfhkljne (erbd : P.r 1 3) (erbe : P.r 1 4) (erdf : P.r 3 5) (eren : P.r 4 13) (erfh : P.r 5 7) (erhk : P.r 7 10) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 36140329807192080 1 3 5 7 10 11 9 13 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhk erkl (P.rs erjl) erjn (P.rs eren) (P.rs erbe))
theorem cyrbdfhljnck (erbd : P.r 1 3) (erbk : P.r 1 10) (erck : P.r 2 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhl : P.r 7 11) (erjl : P.r 9 11) (erjn : P.r 9 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 31623467320223760 1 3 5 7 11 9 13 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhl (P.rs erjl) erjn (P.rs ercn) erck (P.rs erbk))
theorem cyrbdhknjlif (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (erfi : P.r 5 8) (erhk : P.r 7 10) (eril : P.r 8 11) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkn : P.r 10 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 22645988977025040 1 3 7 10 13 9 11 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdh erhk erkn (P.rs erjn) erjl (P.rs eril) (P.rs erfi) (P.rs erbf))
theorem cyrbdgljnkhf (erbd : P.r 1 3) (erbf : P.r 1 5) (erdg : P.r 3 6) (erfh : P.r 5 7) (ergl : P.r 6 11) (erhk : P.r 7 10) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkn : P.r 10 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 27100008894439440 1 3 6 11 9 13 10 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdg ergl (P.rs erjl) erjn (P.rs erkn) (P.rs erhk) (P.rs erfh) (P.rs erbf))
theorem cyrbdfjlkneh (erbd : P.r 1 3) (erbh : P.r 1 7) (erdf : P.r 3 5) (ereh : P.r 4 7) (eren : P.r 4 13) (erfj : P.r 5 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 31620032689086480 1 3 5 9 11 10 13 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfj erjl (P.rs erkl) erkn (P.rs eren) ereh (P.rs erbh))
theorem cyrbdfhjnegl (erbd : P.r 1 3) (erbl : P.r 1 11) (erdf : P.r 3 5) (ereg : P.r 4 6) (eren : P.r 4 13) (erfh : P.r 5 7) (ergl : P.r 6 11) (erhj : P.r 7 9) (erjn : P.r 9 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 27180272247578640 1 3 5 7 9 13 4 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj erjn (P.rs eren) ereg ergl (P.rs erbl))
theorem cyrbdhjlkncf (erbd : P.r 1 3) (erbf : P.r 1 5) (ercf : P.r 2 5) (ercn : P.r 2 13) (erdh : P.r 3 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 31620031084242960 1 3 7 9 11 10 13 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdh erhj erjl (P.rs erkl) erkn (P.rs ercn) ercf (P.rs erbf))
theorem cyrbdfhjncgl (erbd : P.r 1 3) (erbl : P.r 1 11) (ercg : P.r 2 6) (ercn : P.r 2 13) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergl : P.r 6 11) (erhj : P.r 7 9) (erjn : P.r 9 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 27180272247121680 1 3 5 7 9 13 2 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj erjn (P.rs ercn) ercg ergl (P.rs erbl))
theorem cyrajbdfhkln (eraj : P.r 0 9) (eran : P.r 0 13) (erbd : P.r 1 3) (erbj : P.r 1 9) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhk : P.r 7 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 40680969770909745 0 9 1 3 5 7 10 11 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl eraj (P.rs erbj) erbd erdf erfh erhk erkl erln (P.rs eran))
theorem cyrafbdhjlkn (eraf : P.r 0 5) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 40664751702818865 0 5 1 3 7 9 11 10 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl eraf (P.rs erbf) erbd erdh erhj erjl (P.rs erkl) erkn (P.rs eran))
theorem cyradbfhjlkn (erad : P.r 0 3) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 40664751704907825 0 3 1 5 7 9 11 10 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl erad (P.rs erbd) erbf erfh erhj erjl (P.rs erkl) erkn (P.rs eran))
theorem cyrbfhjlnkdm (erbf : P.r 1 5) (erbm : P.r 1 12) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 29650805751578640 1 5 7 9 11 13 10 3 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf erfh erhj erjl erln (P.rs erkn) (P.rs erdk) erdm (P.rs erbm))
theorem cyrbdfhjlknm (erbd : P.r 1 3) (erbm : P.r 1 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (ermn : P.r 12 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 38675666181300240 1 3 5 7 9 11 10 13 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj erjl (P.rs erkl) erkn (P.rs ermn) (P.rs erbm))
theorem cybadmngbcfehij (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcf : P.b 2 5) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebmn : P.b 12 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 18859698095204193 0 3 12 13 6 1 2 5 4 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebad ebdm ebmn (P.bs ebgn) (P.bs ebbg) ebbc ebcf (P.bs ebef) ebeh ebhi ebij (P.bs ebaj))
theorem fork12_13 (l : P.r 12 13 → False) (r : P.b 12 13 → False) : False :=
  (P.casesAt 12 13 (by decide) (by decide) (by decide)).elim l r
theorem fork3_12 (l : P.r 3 12 → False) (r : P.b 3 12 → False) : False :=
  (P.casesAt 3 12 (by decide) (by decide) (by decide)).elim l r
theorem cyrbdmnkljhf (erbd : P.r 1 3) (erbf : P.r 1 5) (erdm : P.r 3 12) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (ermn : P.r 12 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 18970357307285520 1 3 12 13 10 11 9 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdm ermn (P.rs erkn) erkl (P.rs erjl) (P.rs erhj) (P.rs erfh) (P.rs erbf))
theorem cybabmngcdefijk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcg : P.b 2 6) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfi : P.b 5 8) (ebgn : P.b 6 13) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebmn : P.b 12 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 18872816536942113 0 1 12 13 6 2 3 4 5 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbm ebmn (P.bs ebgn) (P.bs ebcg) ebcd ebde ebef ebfi ebij ebjk (P.bs ebak))
theorem cybabmdckjihgef (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebeg : P.b 4 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 851539992986913 0 1 12 3 2 10 9 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbm (P.bs ebdm) (P.bs ebcd) ebck (P.bs ebjk) (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebeg) ebef (P.bs ebaf))
theorem fork0_3 (l : P.r 0 3 → False) (r : P.b 0 3 → False) : False :=
  (P.casesAt 0 3 (by decide) (by decide) (by decide)).elim l r
theorem fork0_5 (l : P.r 0 5 → False) (r : P.b 0 5 → False) : False :=
  (P.casesAt 0 5 (by decide) (by decide) (by decide)).elim l r
theorem fork0_9 (l : P.r 0 9 → False) (r : P.b 0 9 → False) : False :=
  (P.casesAt 0 9 (by decide) (by decide) (by decide)).elim l r
theorem fork2_6 (l : P.r 2 6 → False) (r : P.b 2 6 → False) : False :=
  (P.casesAt 2 6 (by decide) (by decide) (by decide)).elim l r
theorem fork2_5 (l : P.r 2 5 → False) (r : P.b 2 5 → False) : False :=
  (P.casesAt 2 5 (by decide) (by decide) (by decide)).elim l r
theorem fork4_6 (l : P.r 4 6 → False) (r : P.b 4 6 → False) : False :=
  (P.casesAt 4 6 (by decide) (by decide) (by decide)).elim l r
theorem fork4_7 (l : P.r 4 7 → False) (r : P.b 4 7 → False) : False :=
  (P.casesAt 4 7 (by decide) (by decide) (by decide)).elim l r
theorem cybabcdefinghjk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgn : P.b 6 13) (ebhj : P.b 7 9) (ebin : P.b 8 13) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 36042779979498273 0 1 2 3 4 5 8 13 6 7 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfi ebin (P.bs ebgn) ebgh ebhj ebjk (P.bs ebak))
theorem fork7_9 (l : P.r 7 9 → False) (r : P.b 7 9 → False) : False :=
  (P.casesAt 7 9 (by decide) (by decide) (by decide)).elim l r
theorem cybakjfebihgdcl (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbe : P.b 1 4) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 213543782034273 0 10 9 5 4 1 8 7 6 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebjk) (P.bs ebfj) (P.bs ebef) (P.bs ebbe) ebbi (P.bs ebhi) (P.bs ebgh) (P.bs ebdg) (P.bs ebcd) ebcl (P.bs ebal))
theorem fork5_9 (l : P.r 5 9 → False) (r : P.b 5 9 → False) : False :=
  (P.casesAt 5 9 (by decide) (by decide) (by decide)).elim l r
theorem fork3_6 (l : P.r 3 6 → False) (r : P.b 3 6 → False) : False :=
  (P.casesAt 3 6 (by decide) (by decide) (by decide)).elim l r
theorem fork5_8 (l : P.r 5 8 → False) (r : P.b 5 8 → False) : False :=
  (P.casesAt 5 8 (by decide) (by decide) (by decide)).elim l r
theorem fork2_10 (l : P.r 2 10 → False) (r : P.b 2 10 → False) : False :=
  (P.casesAt 2 10 (by decide) (by decide) (by decide)).elim l r
theorem fork1_4 (l : P.r 1 4 → False) (r : P.b 1 4 → False) : False :=
  (P.casesAt 1 4 (by decide) (by decide) (by decide)).elim l r
theorem fork1_6 (l : P.r 1 6 → False) (r : P.b 1 6 → False) : False :=
  (P.casesAt 1 6 (by decide) (by decide) (by decide)).elim l r
theorem cybakjbihgfedcl (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbi : P.b 1 8) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 213534626130753 0 10 9 1 8 7 6 5 4 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebjk) (P.bs ebbj) ebbi (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcl (P.bs ebal))
theorem fork1_9 (l : P.r 1 9 → False) (r : P.b 1 9 → False) : False :=
  (P.casesAt 1 9 (by decide) (by decide) (by decide)).elim l r
theorem cybabijkhgfedcl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhk : P.b 7 10) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 216893290556193 0 1 8 9 10 7 6 5 4 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbi ebij ebjk (P.bs ebhk) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcl (P.bs ebal))
theorem fork7_10 (l : P.r 7 10 → False) (r : P.b 7 10 → False) : False :=
  (P.casesAt 7 10 (by decide) (by decide) (by decide)).elim l r
theorem fork1_8 (l : P.r 1 8 → False) (r : P.b 1 8 → False) : False :=
  (P.casesAt 1 8 (by decide) (by decide) (by decide)).elim l r
theorem cybabcdefhgnijk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfh : P.b 5 7) (ebgh : P.b 6 7) (ebgn : P.b 6 13) (ebij : P.b 8 9) (ebin : P.b 8 13) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 40546391669687073 0 1 2 3 4 5 7 6 13 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfh (P.bs ebgh) ebgn (P.bs ebin) ebij ebjk (P.bs ebak))
theorem fork5_7 (l : P.r 5 7 → False) (r : P.b 5 7 → False) : False :=
  (P.casesAt 5 7 (by decide) (by decide) (by decide)).elim l r
theorem cybabcledhgnijk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdh : P.b 3 7) (ebel : P.b 4 11) (ebgh : P.b 6 7) (ebgn : P.b 6 13) (ebij : P.b 8 9) (ebin : P.b 8 13) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 40616760407581473 0 1 2 11 4 3 7 6 13 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcl (P.bs ebel) (P.bs ebde) ebdh (P.bs ebgh) ebgn (P.bs ebin) ebij ebjk (P.bs ebak))
theorem fork3_7 (l : P.r 3 7 → False) (r : P.b 3 7 → False) : False :=
  (P.casesAt 3 7 (by decide) (by decide) (by decide)).elim l r
theorem cybakjinghbcdel (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbh : P.b 1 7) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebel : P.b 4 11) (ebgh : P.b 6 7) (ebgn : P.b 6 13) (ebij : P.b 8 9) (ebin : P.b 8 13) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 22731528711416193 0 10 9 8 13 6 7 1 2 3 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebjk) (P.bs ebij) ebin (P.bs ebgn) ebgh (P.bs ebbh) ebbc ebcd ebde ebel (P.bs ebal))
theorem fork1_7 (l : P.r 1 7 → False) (r : P.b 1 7 → False) : False :=
  (P.casesAt 1 7 (by decide) (by decide) (by decide)).elim l r
theorem cybabcdefghinjk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebin : P.b 8 13) (ebjk : P.b 9 10) (ebjn : P.b 9 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 45049987253748513 0 1 2 3 4 5 6 7 8 13 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgh ebhi ebin (P.bs ebjn) ebjk (P.bs ebak))
theorem fork9_13 (l : P.r 9 13 → False) (r : P.b 9 13 → False) : False :=
  (P.casesAt 9 13 (by decide) (by decide) (by decide)).elim l r
theorem cybabcdelnghijk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebel : P.b 4 11) (ebgh : P.b 6 7) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebln : P.b 11 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 31644746061792033 0 1 2 3 4 11 13 6 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebel ebln (P.bs ebgn) ebgh ebhi ebij ebjk (P.bs ebak))
theorem fork11_13 (l : P.r 11 13 → False) (r : P.b 11 13 → False) : False :=
  (P.casesAt 11 13 (by decide) (by decide) (by decide)).elim l r
theorem cybabcdefgnhijk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebhn : P.b 7 13) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 36042792562410273 0 1 2 3 4 5 6 13 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgn (P.bs ebhn) ebhi ebij ebjk (P.bs ebak))
theorem fork6_13 (l : P.r 6 13 → False) (r : P.b 6 13 → False) : False :=
  (P.casesAt 6 13 (by decide) (by decide) (by decide)).elim l r
theorem cyrbfdgnilhk (erbf : P.r 1 5) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdg : P.r 3 6) (ergn : P.r 6 13) (erhk : P.r 7 10) (erhl : P.r 7 11) (eril : P.r 8 11) (erin : P.r 8 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 22651067030319120 1 5 3 6 13 8 11 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf (P.rs erdf) erdg ergn (P.rs erin) eril (P.rs erhl) erhk (P.rs erbk))
theorem cyrbgdknjlfi (erbg : P.r 1 6) (erbi : P.r 1 8) (erdg : P.r 3 6) (erdk : P.r 3 10) (erfi : P.r 5 8) (erfl : P.r 5 11) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkn : P.r 10 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 22645992499195920 1 6 3 10 13 9 11 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbg (P.rs erdg) erdk erkn (P.rs erjn) erjl (P.rs erfl) erfi (P.rs erbi))
theorem cyrbdfklgnci (erbd : P.r 1 3) (erbi : P.r 1 8) (erci : P.r 2 8) (ercn : P.r 2 13) (erdf : P.r 3 5) (erfk : P.r 5 10) (ergl : P.r 6 11) (ergn : P.r 6 13) (erkl : P.r 10 11) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 31617595126851600 1 3 5 10 11 6 13 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfk erkl (P.rs ergl) ergn (P.rs ercn) erci (P.rs erbi))
theorem cyraibdfkgln (erai : P.r 0 8) (eran : P.r 0 13) (erbd : P.r 1 3) (erbi : P.r 1 8) (erdf : P.r 3 5) (erfk : P.r 5 10) (ergk : P.r 6 10) (ergl : P.r 6 11) (erln : P.r 11 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 40679739917090865 0 8 1 3 5 10 6 11 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl erai (P.rs erbi) erbd erdf erfk (P.rs ergk) ergl erln (P.rs eran))
theorem cyrbdfigknlh (erbd : P.r 1 3) (erbh : P.r 1 7) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erhl : P.r 7 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 31672551632543760 1 3 5 8 6 10 13 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfi (P.rs ergi) ergk erkn (P.rs erln) (P.rs erhl) (P.rs erbh))
theorem cyrbdgiklncf (erbd : P.r 1 3) (erbf : P.r 1 5) (ercf : P.r 2 5) (ercn : P.r 2 13) (erdg : P.r 3 6) (ergi : P.r 6 8) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 31636265305647120 1 3 6 8 10 11 13 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdg ergi erik erkl erln (P.rs ercn) ercf (P.rs erbf))
theorem cyradbfigkln (erad : P.r 0 3) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 40680852295786545 0 3 1 5 8 6 10 11 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl erad (P.rs erbd) erbf erfi (P.rs ergi) ergk erkl erln (P.rs eran))
theorem cyrbdfiknljg (erbd : P.r 1 3) (erbg : P.r 1 6) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergj : P.r 6 9) (erik : P.r 8 10) (erjl : P.r 9 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 27150807714504720 1 3 5 8 10 13 11 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfi erik erkn (P.rs erln) (P.rs erjl) (P.rs ergj) (P.rs erbg))
theorem cyrbfmdgikln (erbf : P.r 1 5) (erbn : P.r 1 13) (erdg : P.r 3 6) (erdm : P.r 3 12) (erfm : P.r 5 12) (ergi : P.r 6 8) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 41525281502019600 1 5 12 3 6 8 10 11 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf erfm (P.rs erdm) erdg ergi erik erkl erln (P.rs erbn))
theorem cyrbdmnlkgif (erbd : P.r 1 3) (erbf : P.r 1 5) (erdm : P.r 3 12) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erkl : P.r 10 11) (erln : P.r 11 13) (ermn : P.r 12 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 18953415926226960 1 3 12 13 11 10 6 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdm ermn (P.rs erln) (P.rs erkl) (P.rs ergk) ergi (P.rs erfi) (P.rs erbf))
theorem cybabhgjicfmned (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbh : P.b 1 7) (ebcf : P.b 2 5) (ebci : P.b 2 8) (ebde : P.b 3 4) (eben : P.b 4 13) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebij : P.b 8 9) (ebmn : P.b 12 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 47569641312864033 0 1 7 6 9 8 2 5 12 13 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbh (P.bs ebgh) ebgj (P.bs ebij) (P.bs ebci) ebcf ebfm ebmn (P.bs eben) (P.bs ebde) (P.bs ebad))
theorem fork5_12 (l : P.r 5 12 → False) (r : P.b 5 12 → False) : False :=
  (P.casesAt 5 12 (by decide) (by decide) (by decide)).elim l r
theorem cyrbdgiklnmf (erbd : P.r 1 3) (erbf : P.r 1 5) (erdg : P.r 3 6) (erfm : P.r 5 12) (ergi : P.r 6 8) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) (ermn : P.r 12 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 33888065119330320 1 3 6 8 10 11 13 12 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdg ergi erik erkl erln (P.rs ermn) (P.rs erfm) (P.rs erbf))
theorem cybadmnefcbhgji (ebad : P.b 0 3) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebbh : P.b 1 7) (ebcf : P.b 2 5) (ebdm : P.b 3 12) (ebef : P.b 4 5) (eben : P.b 4 13) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebij : P.b 8 9) (ebmn : P.b 12 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 18859633483786113 0 3 12 13 4 5 2 1 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebad ebdm ebmn (P.bs eben) ebef (P.bs ebcf) (P.bs ebbc) ebbh (P.bs ebgh) ebgj (P.bs ebij) (P.bs ebai))
theorem cybabhgjnelcfmd (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbh : P.b 1 7) (ebcf : P.b 2 5) (ebcl : P.b 2 11) (ebdm : P.b 3 12) (ebel : P.b 4 11) (eben : P.b 4 13) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebjn : P.b 9 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 30258904477190433 0 1 7 6 9 13 4 11 2 5 12 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbh (P.bs ebgh) ebgj ebjn (P.bs eben) ebel (P.bs ebcl) ebcf ebfm (P.bs ebdm) (P.bs ebad))
theorem fork6_9 (l : P.r 6 9 → False) (r : P.b 6 9 → False) : False :=
  (P.casesAt 6 9 (by decide) (by decide) (by decide)).elim l r
theorem fork0_8 (l : P.r 0 8 → False) (r : P.b 0 8 → False) : False :=
  (P.casesAt 0 8 (by decide) (by decide) (by decide)).elim l r
theorem cybabcijnhkgfel (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebci : P.b 2 8) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgk : P.b 6 10) (ebhk : P.b 7 10) (ebhn : P.b 7 13) (ebij : P.b 8 9) (ebjn : P.b 9 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 27241862908281633 0 1 2 8 9 13 7 10 6 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebci ebij ebjn (P.bs ebhn) ebhk (P.bs ebgk) (P.bs ebfg) (P.bs ebef) ebel (P.bs ebal))
theorem fork6_10 (l : P.r 6 10 → False) (r : P.b 6 10 → False) : False :=
  (P.casesAt 6 10 (by decide) (by decide) (by decide)).elim l r
theorem fork2_8 (l : P.r 2 8 → False) (r : P.b 2 8 → False) : False :=
  (P.casesAt 2 8 (by decide) (by decide) (by decide)).elim l r
theorem cybabcdefgihnjk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgi : P.b 6 8) (ebhi : P.b 7 8) (ebhn : P.b 7 13) (ebjk : P.b 9 10) (ebjn : P.b 9 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 45049983227216673 0 1 2 3 4 5 6 8 7 13 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgi (P.bs ebhi) ebhn (P.bs ebjn) ebjk (P.bs ebak))
theorem fork6_8 (l : P.r 6 8 → False) (r : P.b 6 8 → False) : False :=
  (P.casesAt 6 8 (by decide) (by decide) (by decide)).elim l r
theorem cybabcdefghnjik (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhn : P.b 7 13) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjn : P.b 9 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 40546327496835873 0 1 2 3 4 5 6 7 13 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgh ebhn (P.bs ebjn) (P.bs ebij) ebik (P.bs ebak))
theorem fork8_10 (l : P.r 8 10 → False) (r : P.b 8 10 → False) : False :=
  (P.casesAt 8 10 (by decide) (by decide) (by decide)).elim l r
theorem cybabcdenjihgfk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebfk : P.b 5 10) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjn : P.b 9 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 27035309895402273 0 1 2 3 4 13 9 8 7 6 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde eben (P.bs ebjn) (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) ebfk (P.bs ebak))
theorem fork5_10 (l : P.r 5 10 → False) (r : P.b 5 10 → False) : False :=
  (P.casesAt 5 10 (by decide) (by decide) (by decide)).elim l r
theorem cybabcdenhgfijk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhn : P.b 7 13) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 27035592790721313 0 1 2 3 4 13 7 6 5 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde eben (P.bs ebhn) (P.bs ebgh) (P.bs ebfg) ebfi ebij ebjk (P.bs ebak))
theorem cybabcdgfenhijk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdg : P.b 3 6) (ebef : P.b 4 5) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (ebhn : P.b 7 13) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 36042792528986913 0 1 2 3 6 5 4 13 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdg (P.bs ebfg) (P.bs ebef) eben (P.bs ebhn) ebhi ebij ebjk (P.bs ebak))
theorem cybakjihnefgbcl (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcl : P.b 2 11) (ebef : P.b 4 5) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (ebhn : P.b 7 13) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 27235127860333473 0 10 9 8 7 13 4 5 6 1 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebjk) (P.bs ebij) (P.bs ebhi) ebhn (P.bs eben) ebef ebfg (P.bs ebbg) ebbc ebcl (P.bs ebal))
theorem cyrajlhfdkbn (eraj : P.r 0 9) (eran : P.r 0 13) (erbk : P.r 1 10) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdk : P.r 3 10) (erfh : P.r 5 7) (erhl : P.r 7 11) (erjl : P.r 9 11) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 40593008303825025 0 9 11 7 5 3 10 1 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl eraj erjl (P.rs erhl) (P.rs erfh) (P.rs erdf) erdk (P.rs erbk) erbn (P.rs eran))
theorem cyrbkdfhljcn (erbk : P.r 1 10) (erbn : P.r 1 13) (ercj : P.r 2 9) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdk : P.r 3 10) (erfh : P.r 5 7) (erhl : P.r 7 11) (erjl : P.r 9 11) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 40640631168579600 1 10 3 5 7 11 9 2 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbk (P.rs erdk) erdf erfh erhl (P.rs erjl) (P.rs ercj) ercn (P.rs erbn))
theorem cyrailhfdkbn (erai : P.r 0 8) (eran : P.r 0 13) (erbk : P.r 1 10) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdk : P.r 3 10) (erfh : P.r 5 7) (erhl : P.r 7 11) (eril : P.r 8 11) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 40592879454806145 0 8 11 7 5 3 10 1 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl erai eril (P.rs erhl) (P.rs erfh) (P.rs erdf) erdk (P.rs erbk) erbn (P.rs eran))
theorem cyrbkdfhlicn (erbk : P.r 1 10) (erbn : P.r 1 13) (erci : P.r 2 8) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdk : P.r 3 10) (erfh : P.r 5 7) (erhl : P.r 7 11) (eril : P.r 8 11) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 40640180197013520 1 10 3 5 7 11 8 2 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbk (P.rs erdk) erdf erfh erhl (P.rs eril) (P.rs erci) ercn (P.rs erbn))
theorem cyradkbfhlin (erad : P.r 0 3) (eran : P.r 0 13) (erbf : P.r 1 5) (erbk : P.r 1 10) (erdk : P.r 3 10) (erfh : P.r 5 7) (erhl : P.r 7 11) (eril : P.r 8 11) (erin : P.r 8 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 40658876459130945 0 3 10 1 5 7 11 8 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl erad erdk (P.rs erbk) erbf erfh erhl (P.rs eril) erin (P.rs eran))
theorem cyrbfhnilgdk (erbf : P.r 1 5) (erbk : P.r 1 10) (erdg : P.r 3 6) (erdk : P.r 3 10) (erfh : P.r 5 7) (ergl : P.r 6 11) (erhn : P.r 7 13) (eril : P.r 8 11) (erin : P.r 8 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 18129869630111760 1 5 7 13 8 11 6 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf erfh erhn (P.rs erin) eril (P.rs ergl) (P.rs erdg) erdk (P.rs erbk))
theorem cyrbfhniljdk (erbf : P.r 1 5) (erbk : P.r 1 10) (erdj : P.r 3 9) (erdk : P.r 3 10) (erfh : P.r 5 7) (erhn : P.r 7 13) (eril : P.r 8 11) (erin : P.r 8 13) (erjl : P.r 9 11) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 18130350549008400 1 5 7 13 8 11 9 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf erfh erhn (P.rs erin) eril (P.rs erjl) (P.rs erdj) erdk (P.rs erbk))
theorem cyrbfhljnidk (erbf : P.r 1 5) (erbk : P.r 1 10) (erdi : P.r 3 8) (erdk : P.r 3 10) (erfh : P.r 5 7) (erhl : P.r 7 11) (erin : P.r 8 13) (erjl : P.r 9 11) (erjn : P.r 9 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 27102236582641680 1 5 7 11 9 13 8 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf erfh erhl (P.rs erjl) erjn (P.rs erin) (P.rs erdi) erdk (P.rs erbk))
theorem cyrafbkdhlin (eraf : P.r 0 5) (eran : P.r 0 13) (erbf : P.r 1 5) (erbk : P.r 1 10) (erdh : P.r 3 7) (erdk : P.r 3 10) (erhl : P.r 7 11) (eril : P.r 8 11) (erin : P.r 8 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 40659975967625265 0 5 1 10 3 7 11 8 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl eraf (P.rs erbf) erbk (P.rs erdk) erdh erhl (P.rs eril) erin (P.rs eran))
theorem cyrbfjlinhdk (erbf : P.r 1 5) (erbk : P.r 1 10) (erdh : P.r 3 7) (erdk : P.r 3 10) (erfj : P.r 5 9) (erhn : P.r 7 13) (eril : P.r 8 11) (erin : P.r 8 13) (erjl : P.r 9 11) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 27102091627495440 1 5 9 11 8 13 7 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf erfj erjl (P.rs eril) erin (P.rs erhn) (P.rs erdh) erdk (P.rs erbk))
theorem cyrbfcnilhdk (erbf : P.r 1 5) (erbk : P.r 1 10) (ercf : P.r 2 5) (ercn : P.r 2 13) (erdh : P.r 3 7) (erdk : P.r 3 10) (erhl : P.r 7 11) (eril : P.r 8 11) (erin : P.r 8 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 18129870586413840 1 5 2 13 8 11 7 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf (P.rs ercf) ercn (P.rs erin) eril (P.rs erhl) (P.rs erdh) erdk (P.rs erbk))
theorem cyrbdfhlinck (erbd : P.r 1 3) (erbk : P.r 1 10) (erck : P.r 2 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhl : P.r 7 11) (eril : P.r 8 11) (erin : P.r 8 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 31623080773167120 1 3 5 7 11 8 13 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhl (P.rs eril) erin (P.rs ercn) erck (P.rs erbk))
theorem cyrbdfhnkilg (erbd : P.r 1 3) (erbg : P.r 1 6) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergl : P.r 6 11) (erhn : P.r 7 13) (erik : P.r 8 10) (eril : P.r 8 11) (erkn : P.r 10 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 22665363987636240 1 3 5 7 13 10 8 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhn (P.rs erkn) (P.rs erik) eril (P.rs ergl) (P.rs erbg))
theorem cyrbdfiknljh (erbd : P.r 1 3) (erbh : P.r 1 7) (erdf : P.r 3 5) (erfi : P.r 5 8) (erhj : P.r 7 9) (erik : P.r 8 10) (erjl : P.r 9 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 27150809979428880 1 3 5 8 10 13 11 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfi erik erkn (P.rs erln) (P.rs erjl) (P.rs erhj) (P.rs erbh))
theorem cyrbdmfnlikh (erbd : P.r 1 3) (erbh : P.r 1 7) (erdm : P.r 3 12) (erfm : P.r 5 12) (erfn : P.r 5 13) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 23476804761165840 1 3 12 5 13 11 8 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdm (P.rs erfm) erfn (P.rs erln) (P.rs eril) erik (P.rs erhk) (P.rs erbh))
theorem cyrbdmnlikhf (erbd : P.r 1 3) (erbf : P.r 1 5) (erdm : P.r 3 12) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) (ermn : P.r 12 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 18954508877963280 1 3 12 13 11 8 10 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdm ermn (P.rs erln) (P.rs eril) erik (P.rs erhk) (P.rs erfh) (P.rs erbf))
theorem cybabghijcfmned (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbg : P.b 1 6) (ebcf : P.b 2 5) (ebcj : P.b 2 9) (ebde : P.b 3 4) (eben : P.b 4 13) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebmn : P.b 12 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 47569705989031713 0 1 6 7 8 9 2 5 12 13 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbg ebgh ebhi ebij (P.bs ebcj) ebcf ebfm ebmn (P.bs eben) (P.bs ebde) (P.bs ebad))
theorem cyrbdhkilnmf (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (erfm : P.r 5 12) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) (ermn : P.r 12 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 33886970657644560 1 3 7 10 8 11 13 12 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdh erhk (P.rs erik) eril erln (P.rs ermn) (P.rs erfm) (P.rs erbf))
theorem cybabghijcdmnef (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebdm : P.b 3 12) (ebef : P.b 4 5) (eben : P.b 4 13) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebmn : P.b 12 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 47569705993209633 0 1 6 7 8 9 2 3 12 13 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbg ebgh ebhi ebij (P.bs ebcj) ebcd ebdm ebmn (P.bs eben) ebef (P.bs ebaf))
theorem cybabghjnelcfmd (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbg : P.b 1 6) (ebcf : P.b 2 5) (ebcl : P.b 2 11) (ebdm : P.b 3 12) (ebel : P.b 4 11) (eben : P.b 4 13) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebhj : P.b 7 9) (ebjn : P.b 9 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 30258904728848673 0 1 6 7 9 13 4 11 2 5 12 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbg ebgh ebhj ebjn (P.bs eben) ebel (P.bs ebcl) ebcf ebfm (P.bs ebdm) (P.bs ebad))
theorem cybadefgnjkcbhi (ebad : P.b 0 3) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebbh : P.b 1 7) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebjk : P.b 9 10) (ebjn : P.b 9 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 27030929474267553 0 3 4 5 6 13 9 10 2 1 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebad ebde ebef ebfg ebgn (P.bs ebjn) ebjk (P.bs ebck) (P.bs ebbc) ebbh ebhi (P.bs ebai))
theorem cybabgdenjfcihk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbg : P.b 1 6) (ebcf : P.b 2 5) (ebci : P.b 2 8) (ebde : P.b 3 4) (ebdg : P.b 3 6) (eben : P.b 4 13) (ebfj : P.b 5 9) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (ebjn : P.b 9 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 27035318901623073 0 1 6 3 4 13 9 5 2 8 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbg (P.bs ebdg) ebde eben (P.bs ebjn) (P.bs ebfj) (P.bs ebcf) ebci (P.bs ebhi) ebhk (P.bs ebak))
theorem cybafjnelcdghik (ebaf : P.b 0 5) (ebak : P.b 0 10) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebdg : P.b 3 6) (ebel : P.b 4 11) (eben : P.b 4 13) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebik : P.b 8 10) (ebjn : P.b 9 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 18133402006161153 0 5 9 13 4 11 2 3 6 7 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaf ebfj ebjn (P.bs eben) ebel (P.bs ebcl) ebcd ebdg ebgh ebhi ebik (P.bs ebak))
theorem cybafihgdclenjk (ebaf : P.b 0 5) (ebak : P.b 0 10) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebdg : P.b 3 6) (ebel : P.b 4 11) (eben : P.b 4 13) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebjk : P.b 9 10) (ebjn : P.b 9 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 45190697861080833 0 5 8 7 6 3 2 11 4 13 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaf ebfi (P.bs ebhi) (P.bs ebgh) (P.bs ebdg) (P.bs ebcd) ebcl (P.bs ebel) eben (P.bs ebjn) ebjk (P.bs ebak))
theorem cybaihdclefgnjk (ebai : P.b 0 8) (ebak : P.b 0 10) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebdh : P.b 3 7) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebjk : P.b 9 10) (ebjn : P.b 9 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 45155508998849793 0 8 7 3 2 11 4 5 6 13 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebai (P.bs ebhi) (P.bs ebdh) (P.bs ebcd) ebcl (P.bs ebel) ebef ebfg ebgn (P.bs ebjn) ebjk (P.bs ebak))
theorem cybabclefghidjk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcl : P.b 2 11) (ebdi : P.b 3 8) (ebdj : P.b 3 9) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 84359724245793 0 1 2 11 4 5 6 7 8 3 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcl (P.bs ebel) ebef ebfg ebgh ebhi (P.bs ebdi) ebdj ebjk (P.bs ebak))
theorem fork3_8 (l : P.r 3 8 → False) (r : P.b 3 8 → False) : False :=
  (P.casesAt 3 8 (by decide) (by decide) (by decide)).elim l r
theorem fork3_9 (l : P.r 3 9 → False) (r : P.b 3 9 → False) : False :=
  (P.casesAt 3 9 (by decide) (by decide) (by decide)).elim l r
theorem cyradkbfhljn (erad : P.r 0 3) (eran : P.r 0 13) (erbf : P.r 1 5) (erbk : P.r 1 10) (erdk : P.r 3 10) (erfh : P.r 5 7) (erhl : P.r 7 11) (erjl : P.r 9 11) (erjn : P.r 9 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 40659391855206465 0 3 10 1 5 7 11 9 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl erad erdk (P.rs erbk) erbf erfh erhl (P.rs erjl) erjn (P.rs eran))
theorem cyrbfhnjlidk (erbf : P.r 1 5) (erbk : P.r 1 10) (erdi : P.r 3 8) (erdk : P.r 3 10) (erfh : P.r 5 7) (erhn : P.r 7 13) (eril : P.r 8 11) (erjl : P.r 9 11) (erjn : P.r 9 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 18130221699989520 1 5 7 13 9 11 8 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf erfh erhn (P.rs erjn) erjl (P.rs eril) (P.rs erdi) erdk (P.rs erbk))
theorem cyrbfhlgdjnk (erbf : P.r 1 5) (erbk : P.r 1 10) (erdg : P.r 3 6) (erdj : P.r 3 9) (erfh : P.r 5 7) (ergl : P.r 6 11) (erhl : P.r 7 11) (erjn : P.r 9 13) (erkn : P.r 10 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 36109543295442960 1 5 7 11 6 3 9 13 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf erfh erhl (P.rs ergl) (P.rs erdg) erdj erjn (P.rs erkn) (P.rs erbk))
theorem cyrafbkdhljn (eraf : P.r 0 5) (eran : P.r 0 13) (erbf : P.r 1 5) (erbk : P.r 1 10) (erdh : P.r 3 7) (erdk : P.r 3 10) (erhl : P.r 7 11) (erjl : P.r 9 11) (erjn : P.r 9 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 40660491363700785 0 5 1 10 3 7 11 9 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl eraf (P.rs erbf) erbk (P.rs erdk) erdh erhl (P.rs erjl) erjn (P.rs eran))
theorem cyrbfiljnhdk (erbf : P.r 1 5) (erbk : P.r 1 10) (erdh : P.r 3 7) (erdk : P.r 3 10) (erfi : P.r 5 8) (erhn : P.r 7 13) (eril : P.r 8 11) (erjl : P.r 9 11) (erjn : P.r 9 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 27102220476514320 1 5 8 11 9 13 7 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf erfi eril (P.rs erjl) erjn (P.rs erhn) (P.rs erdh) erdk (P.rs erbk))
theorem cyrbfcnjlhdk (erbf : P.r 1 5) (erbk : P.r 1 10) (ercf : P.r 2 5) (ercn : P.r 2 13) (erdh : P.r 3 7) (erdk : P.r 3 10) (erhl : P.r 7 11) (erjl : P.r 9 11) (erjn : P.r 9 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 18130192708961040 1 5 2 13 9 11 7 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf (P.rs ercf) ercn (P.rs erjn) erjl (P.rs erhl) (P.rs erdh) erdk (P.rs erbk))
theorem cyrbdfhjnklg (erbd : P.r 1 3) (erbg : P.r 1 6) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergl : P.r 6 11) (erhj : P.r 7 9) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 27170376659247120 1 3 5 7 9 13 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj erjn (P.rs erkn) erkl (P.rs ergl) (P.rs erbg))
theorem cyrbdmfknljh (erbd : P.r 1 3) (erbh : P.r 1 7) (erdm : P.r 3 12) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 27995217730740240 1 3 12 5 10 13 11 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdm (P.rs erfm) erfk erkn (P.rs erln) (P.rs erjl) (P.rs erhj) (P.rs erbh))
theorem cyrbdhjlknmf (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (erfm : P.r 5 12) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (ermn : P.r 12 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 33871830897926160 1 3 7 9 11 10 13 12 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdh erhj erjl (P.rs erkl) erkn (P.rs ermn) (P.rs erfm) (P.rs erbf))
theorem cybabghinelcfmd (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbg : P.b 1 6) (ebcf : P.b 2 5) (ebcl : P.b 2 11) (ebdm : P.b 3 12) (ebel : P.b 4 11) (eben : P.b 4 13) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebin : P.b 8 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 30258582606301473 0 1 6 7 8 13 4 11 2 5 12 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbg ebgh ebhi ebin (P.bs eben) ebel (P.bs ebcl) ebcf ebfm (P.bs ebdm) (P.bs ebad))
theorem cybabhgdcfenijk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbh : P.b 1 7) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebdg : P.b 3 6) (ebef : P.b 4 5) (eben : P.b 4 13) (ebgh : P.b 6 7) (ebij : P.b 8 9) (ebin : P.b 8 13) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 40546390530086433 0 1 7 6 3 2 5 4 13 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbh (P.bs ebgh) (P.bs ebdg) (P.bs ebcd) ebcf (P.bs ebef) eben (P.bs ebin) ebij ebjk (P.bs ebak))
theorem cybafinelcdghjk (ebaf : P.b 0 5) (ebak : P.b 0 10) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebdg : P.b 3 6) (ebel : P.b 4 11) (eben : P.b 4 13) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhj : P.b 7 9) (ebin : P.b 8 13) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 18133917402236673 0 5 8 13 4 11 2 3 6 7 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaf ebfi ebin (P.bs eben) ebel (P.bs ebcl) ebcd ebdg ebgh ebhj ebjk (P.bs ebak))
theorem cybadghinelcfkj (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebcf : P.b 2 5) (ebcl : P.b 2 11) (ebdg : P.b 3 6) (ebel : P.b 4 11) (eben : P.b 4 13) (ebfk : P.b 5 10) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebin : P.b 8 13) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 27175277124069633 0 3 6 7 8 13 4 11 2 5 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebad ebdg ebgh ebhi ebin (P.bs eben) ebel (P.bs ebcl) ebcf ebfk (P.bs ebjk) (P.bs ebaj))
theorem cybabclefghdijk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcl : P.b 2 11) (ebdh : P.b 3 7) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 84364019208993 0 1 2 11 4 5 6 7 3 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcl (P.bs ebel) ebef ebfg ebgh (P.bs ebdh) ebdi ebij ebjk (P.bs ebak))
theorem fork2_9 (l : P.r 2 9 → False) (r : P.b 2 9 → False) : False :=
  (P.casesAt 2 9 (by decide) (by decide) (by decide)).elim l r
theorem cybabcdengfhijk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebfh : P.b 5 7) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 27035593309766433 0 1 2 3 4 13 6 5 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde eben (P.bs ebgn) (P.bs ebfg) ebfh ebhi ebij ebjk (P.bs ebak))
theorem cybabclnefghijk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcl : P.b 2 11) (ebef : P.b 4 5) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebln : P.b 11 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 22602362442351393 0 1 2 11 13 4 5 6 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcl ebln (P.bs eben) ebef ebfg ebgh ebhi ebij ebjk (P.bs ebak))
theorem fork4_13 (l : P.r 4 13 → False) (r : P.b 4 13 → False) : False :=
  (P.casesAt 4 13 (by decide) (by decide) (by decide)).elim l r
theorem cyrbfidknglh (erbf : P.r 1 5) (erbh : P.r 1 7) (erdi : P.r 3 8) (erdk : P.r 3 10) (erfi : P.r 5 8) (ergl : P.r 6 11) (ergn : P.r 6 13) (erhl : P.r 7 11) (erkn : P.r 10 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 27167848231092240 1 5 8 3 10 13 6 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf erfi (P.rs erdi) erdk erkn (P.rs ergn) ergl (P.rs erhl) (P.rs erbh))
theorem cyrbifdhlgnk (erbi : P.r 1 8) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdh : P.r 3 7) (erfi : P.r 5 8) (ergl : P.r 6 11) (ergn : P.r 6 13) (erhl : P.r 7 11) (erkn : P.r 10 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 36144255792594960 1 8 5 3 7 11 6 13 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbi (P.rs erfi) (P.rs erdf) erdh erhl (P.rs ergl) ergn (P.rs erkn) (P.rs erbk))
theorem cyrbgnjlfidk (erbg : P.r 1 6) (erbk : P.r 1 10) (erdi : P.r 3 8) (erdk : P.r 3 10) (erfi : P.r 5 8) (erfl : P.r 5 11) (ergn : P.r 6 13) (erjl : P.r 9 11) (erjn : P.r 9 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 13608960399540240 1 6 13 9 11 5 8 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbg ergn (P.rs erjn) erjl (P.rs erfl) erfi (P.rs erdi) erdk (P.rs erbk))
theorem cyrbdfigklne (erbd : P.r 1 3) (erbe : P.r 1 4) (erdf : P.r 3 5) (eren : P.r 4 13) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 36158556658540560 1 3 5 8 6 10 11 13 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfi (P.rs ergi) ergk erkl erln (P.rs eren) (P.rs erbe))
theorem cyrbdfignejl (erbd : P.r 1 3) (erbl : P.r 1 11) (erdf : P.r 3 5) (erej : P.r 4 9) (eren : P.r 4 13) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergn : P.r 6 13) (erjl : P.r 9 11) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 27180494461804560 1 3 5 8 6 13 4 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfi (P.rs ergi) ergn (P.rs eren) erej erjl (P.rs erbl))
theorem cyrafbdgikln (eraf : P.r 0 5) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdg : P.r 3 6) (ergi : P.r 6 8) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 40680856571887665 0 5 1 3 6 8 10 11 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl eraf (P.rs erbf) erbd erdg ergi erik erkl erln (P.rs eran))
theorem cyrbfigklndm (erbf : P.r 1 5) (erbm : P.r 1 12) (erdm : P.r 3 12) (erdn : P.r 3 13) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 34169535810535440 1 5 8 6 10 11 13 3 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf erfi (P.rs ergi) ergk erkl erln (P.rs erdn) erdm (P.rs erbm))
theorem cyrbdfigklnm (erbd : P.r 1 3) (erbm : P.r 1 12) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erkl : P.r 10 11) (erln : P.r 11 13) (ermn : P.r 12 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 38691831448346640 1 3 5 8 6 10 11 13 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfi (P.rs ergi) ergk erkl erln (P.rs ermn) (P.rs erbm))
theorem cybabcnmdejihgf (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebmn : P.b 12 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 19422364685525793 0 1 2 13 12 3 4 9 8 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcn (P.bs ebmn) (P.bs ebdm) ebde ebej (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebaf))
theorem cybadcnmbejihgf (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebbe : P.b 1 4) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcn : P.b 2 13) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebmn : P.b 12 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 19422364685509473 0 3 2 13 12 1 4 9 8 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebad (P.bs ebcd) ebcn (P.bs ebmn) (P.bs ebbm) ebbe ebej (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebaf))
theorem cybabmdclejihgf (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebdm : P.b 3 12) (ebej : P.b 4 9) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 950569338881313 0 1 12 3 2 11 4 9 8 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbm (P.bs ebdm) (P.bs ebcd) ebcl (P.bs ebel) ebej (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebaf))
theorem fork4_9 (l : P.r 4 9 → False) (r : P.b 4 9 → False) : False :=
  (P.casesAt 4 9 (by decide) (by decide) (by decide)).elim l r
theorem cybabhigfedcnjk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbh : P.b 1 7) (ebcd : P.b 2 3) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgi : P.b 6 8) (ebhi : P.b 7 8) (ebjk : P.b 9 10) (ebjn : P.b 9 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 45049964403329313 0 1 7 8 6 5 4 3 2 13 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbh ebhi (P.bs ebgi) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcn (P.bs ebjn) ebjk (P.bs ebak))
theorem cybabcnjihdgfel (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcn : P.b 2 13) (ebdg : P.b 3 6) (ebdh : P.b 3 7) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjn : P.b 9 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 18225876150485793 0 1 2 13 9 8 7 3 6 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcn (P.bs ebjn) (P.bs ebij) (P.bs ebhi) (P.bs ebdh) ebdg (P.bs ebfg) (P.bs ebef) ebel (P.bs ebal))
theorem cybabhijncdefgk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbh : P.b 1 7) (ebcd : P.b 2 3) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjn : P.b 9 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 27035153681975073 0 1 7 8 9 13 2 3 4 5 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbh ebhi ebij ebjn (P.bs ebcn) ebcd ebde ebef ebfg ebgk (P.bs ebak))
theorem cybabcnjkihgfel (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcn : P.b 2 13) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebik : P.b 8 10) (ebjk : P.b 9 10) (ebjn : P.b 9 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 18232477783622433 0 1 2 13 9 10 8 7 6 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcn (P.bs ebjn) ebjk (P.bs ebik) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebel (P.bs ebal))
theorem cybakjihbgfedcl (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbg : P.b 1 6) (ebbh : P.b 1 7) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 213530062728033 0 10 9 8 7 1 6 5 4 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebjk) (P.bs ebij) (P.bs ebhi) (P.bs ebbh) ebbg (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcl (P.bs ebal))
theorem cybakjifghncdel (ebak : P.b 0 10) (ebal : P.b 0 11) (ebcd : P.b 2 3) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhn : P.b 7 13) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 36242327598770433 0 10 9 8 5 6 7 13 2 3 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebjk) (P.bs ebij) (P.bs ebfi) ebfg ebgh ebhn (P.bs ebcn) ebcd ebde ebel (P.bs ebal))
theorem cybabcnhgfedijk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhn : P.b 7 13) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 18028392963674913 0 1 2 13 7 6 5 4 3 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcn (P.bs ebhn) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) ebdi ebij ebjk (P.bs ebak))
theorem cybakjibcnhgfel (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcn : P.b 2 13) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhn : P.b 7 13) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 31738728295368273 0 10 9 8 1 2 13 7 6 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebjk) (P.bs ebij) (P.bs ebbi) ebbc ebcn (P.bs ebhn) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebel (P.bs ebal))
theorem cyrajlkfhdbn (eraj : P.r 0 9) (eran : P.r 0 13) (erbd : P.r 1 3) (erbn : P.r 1 13) (erdh : P.r 3 7) (erfh : P.r 5 7) (erfk : P.r 5 10) (erjl : P.r 9 11) (erkl : P.r 10 11) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 40589710305816705 0 9 11 10 5 7 3 1 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl eraj erjl (P.rs erkl) (P.rs erfk) erfh (P.rs erdh) (P.rs erbd) erbn (P.rs eran))
theorem cyrbdhfkljen (erbd : P.r 1 3) (erbn : P.r 1 13) (erdh : P.r 3 7) (erej : P.r 4 9) (eren : P.r 4 13) (erfh : P.r 5 7) (erfk : P.r 5 10) (erjl : P.r 9 11) (erkl : P.r 10 11) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 40643929167110160 1 3 7 5 10 11 9 4 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdh (P.rs erfh) erfk erkl (P.rs erjl) (P.rs erej) eren (P.rs erbn))
theorem cyrafbhdklin (eraf : P.r 0 5) (eran : P.r 0 13) (erbf : P.r 1 5) (erbh : P.r 1 7) (erdh : P.r 3 7) (erdk : P.r 3 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 40662174454009905 0 5 1 7 3 10 11 8 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl eraf (P.rs erbf) erbh (P.rs erdh) erdk erkl (P.rs eril) erin (P.rs eran))
theorem cyradbhfklin (erad : P.r 0 3) (eran : P.r 0 13) (erbd : P.r 1 3) (erbh : P.r 1 7) (erfh : P.r 5 7) (erfk : P.r 5 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 40662174457143345 0 3 1 7 5 10 11 8 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl erad (P.rs erbd) erbh (P.rs erfh) erfk erkl (P.rs eril) erin (P.rs eran))
theorem cyrahbdfklin (erah : P.r 0 7) (eran : P.r 0 13) (erbd : P.r 1 3) (erbh : P.r 1 7) (erdf : P.r 3 5) (erfk : P.r 5 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 40662173920280625 0 7 1 3 5 10 11 8 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl erah (P.rs erbh) erbd erdf erfk erkl (P.rs eril) erin (P.rs eran))
theorem cyrbdfklineh (erbd : P.r 1 3) (erbh : P.r 1 7) (erdf : P.r 3 5) (ereh : P.r 4 7) (eren : P.r 4 13) (erfk : P.r 5 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 31617584557727760 1 3 5 10 11 8 13 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfk erkl (P.rs eril) erin (P.rs eren) ereh (P.rs erbh))
theorem cyrbdhfkline (erbd : P.r 1 3) (erbe : P.r 1 4) (erdh : P.r 3 7) (eren : P.r 4 13) (erfh : P.r 5 7) (erfk : P.r 5 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 36139878568239120 1 3 7 5 10 11 8 13 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdh (P.rs erfh) erfk erkl (P.rs eril) erin (P.rs eren) (P.rs erbe))
theorem cyrbdfhlinek (erbd : P.r 1 3) (erbk : P.r 1 10) (erdf : P.r 3 5) (erek : P.r 4 10) (eren : P.r 4 13) (erfh : P.r 5 7) (erhl : P.r 7 11) (eril : P.r 8 11) (erin : P.r 8 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 31623080773689360 1 3 5 7 11 8 13 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhl (P.rs eril) erin (P.rs eren) erek (P.rs erbk))
theorem cyrbdglinkfh (erbd : P.r 1 3) (erbh : P.r 1 7) (erdg : P.r 3 6) (erfh : P.r 5 7) (erfk : P.r 5 10) (ergl : P.r 6 11) (eril : P.r 8 11) (erin : P.r 8 13) (erkn : P.r 10 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 27099687039279120 1 3 6 11 8 13 10 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdg ergl (P.rs eril) erin (P.rs erkn) (P.rs erfk) erfh (P.rs erbh))
theorem cyrbdhfknilj (erbd : P.r 1 3) (erbj : P.r 1 9) (erdh : P.r 3 7) (erfh : P.r 5 7) (erfk : P.r 5 10) (eril : P.r 8 11) (erin : P.r 8 13) (erjl : P.r 9 11) (erkn : P.r 10 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 27168482160287760 1 3 7 5 10 13 8 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdh (P.rs erfh) erfk erkn (P.rs erin) eril (P.rs erjl) (P.rs erbj))
theorem cyrbinjldfhk (erbi : P.r 1 8) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdl : P.r 3 11) (erfh : P.r 5 7) (erhk : P.r 7 10) (erin : P.r 8 13) (erjl : P.r 9 11) (erjn : P.r 9 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 13608941039673360 1 8 13 9 11 3 5 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbi erin (P.rs erjn) erjl (P.rs erdl) erdf erfh erhk (P.rs erbk))
theorem cyrbfhkilndm (erbf : P.r 1 5) (erbm : P.r 1 12) (erdm : P.r 3 12) (erdn : P.r 3 13) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 34168445627039760 1 5 7 10 8 11 13 3 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf erfh erhk (P.rs erik) eril erln (P.rs erdn) erdm (P.rs erbm))
theorem cyrbdfhkilnm (erbd : P.r 1 3) (erbm : P.r 1 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) (ermn : P.r 12 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 38690741516509200 1 3 5 7 10 8 11 13 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhk (P.rs erik) eril erln (P.rs ermn) (P.rs erbm))
theorem cybabjncdgfehik (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebcn : P.b 2 13) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (ebik : P.b 8 10) (ebjn : P.b 9 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 18027848862885153 0 1 9 13 2 3 6 5 4 7 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbj ebjn (P.bs ebcn) ebcd ebdg (P.bs ebfg) (P.bs ebef) ebeh ebhi ebik (P.bs ebak))
theorem cybadcngfekjbih (ebad : P.b 0 3) (ebah : P.b 0 7) (ebbi : P.b 1 8) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebcn : P.b 2 13) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 18023863634305953 0 3 2 13 6 5 4 10 9 1 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebad (P.bs ebcd) ebcn (P.bs ebgn) (P.bs ebfg) (P.bs ebef) ebek (P.bs ebjk) (P.bs ebbj) ebbi (P.bs ebhi) (P.bs ebah))
theorem cybakhijbcdgfel (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (ebij : P.b 8 9) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 213667000584033 0 10 7 8 9 1 2 3 6 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebhk) ebhi ebij (P.bs ebbj) ebbc ebcd ebdg (P.bs ebfg) (P.bs ebef) ebel (P.bs ebal))
theorem fork4_10 (l : P.r 4 10 → False) (r : P.b 4 10 → False) : False :=
  (P.casesAt 4 10 (by decide) (by decide) (by decide)).elim l r
theorem fork0_7 (l : P.r 0 7 → False) (r : P.b 0 7 → False) : False :=
  (P.casesAt 0 7 (by decide) (by decide) (by decide)).elim l r
theorem cyrafbhdkljn (eraf : P.r 0 5) (eran : P.r 0 13) (erbf : P.r 1 5) (erbh : P.r 1 7) (erdh : P.r 3 7) (erdk : P.r 3 10) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 40662689850085425 0 5 1 7 3 10 11 9 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl eraf (P.rs erbf) erbh (P.rs erdh) erdk erkl (P.rs erjl) erjn (P.rs eran))
theorem cyradbhfkljn (erad : P.r 0 3) (eran : P.r 0 13) (erbd : P.r 1 3) (erbh : P.r 1 7) (erfh : P.r 5 7) (erfk : P.r 5 10) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 40662689853218865 0 3 1 7 5 10 11 9 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl erad (P.rs erbd) erbh (P.rs erfh) erfk erkl (P.rs erjl) erjn (P.rs eran))
theorem cybabcdefgnihjk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebhj : P.b 7 9) (ebin : P.b 8 13) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 36042788535878433 0 1 2 3 4 5 6 13 8 7 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgn (P.bs ebin) (P.bs ebhi) ebhj ebjk (P.bs ebak))
theorem cybabcdefgnihkj (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (ebin : P.b 8 13) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 36041757743727393 0 1 2 3 4 5 6 13 8 7 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgn (P.bs ebin) (P.bs ebhi) ebhk (P.bs ebjk) (P.bs ebaj))
theorem cybakjihfgncdel (ebak : P.b 0 10) (ebal : P.b 0 11) (ebcd : P.b 2 3) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfh : P.b 5 7) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 36242327079725313 0 10 9 8 7 5 6 13 2 3 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebjk) (P.bs ebij) (P.bs ebhi) (P.bs ebfh) ebfg ebgn (P.bs ebcn) ebcd ebde ebel (P.bs ebal))
theorem cybabcngfedhijk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebdh : P.b 3 7) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 18028394019521313 0 1 2 13 6 5 4 3 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcn (P.bs ebgn) (P.bs ebfg) (P.bs ebef) (P.bs ebde) ebdh ebhi ebij ebjk (P.bs ebak))
theorem cybakjihbcngfel (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbh : P.b 1 7) (ebcn : P.b 2 13) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 36242327117432673 0 10 9 8 7 1 2 13 6 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebjk) (P.bs ebij) (P.bs ebhi) (P.bs ebbh) ebbc ebcn (P.bs ebgn) (P.bs ebfg) (P.bs ebef) ebel (P.bs ebal))
theorem cybabcnghijkfel (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcn : P.b 2 13) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfk : P.b 5 10) (ebgh : P.b 6 7) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 18235981872956193 0 1 2 13 6 7 8 9 10 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcn (P.bs ebgn) ebgh ebhi ebij ebjk (P.bs ebfk) (P.bs ebef) ebel (P.bs ebal))
theorem cyramglkdfbn (eram : P.r 0 12) (eran : P.r 0 13) (erbf : P.r 1 5) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdk : P.r 3 10) (ergl : P.r 6 11) (ergm : P.r 6 12) (erkl : P.r 10 11) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 41171212959768705 0 12 6 11 10 3 5 1 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs ergm) ergl (P.rs erkl) (P.rs erdk) erdf (P.rs erbf) erbn (P.rs eran))
theorem cyrbgljnfidk (erbg : P.r 1 6) (erbk : P.r 1 10) (erdi : P.r 3 8) (erdk : P.r 3 10) (erfi : P.r 5 8) (erfn : P.r 5 13) (ergl : P.r 6 11) (erjl : P.r 9 11) (erjn : P.r 9 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 22580975282192400 1 6 11 9 13 5 8 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbg ergl (P.rs erjl) erjn (P.rs erfn) erfi (P.rs erdi) erdk (P.rs erbk))
theorem cyrajlgifdbn (eraj : P.r 0 9) (eran : P.r 0 13) (erbd : P.r 1 3) (erbn : P.r 1 13) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergl : P.r 6 11) (erjl : P.r 9 11) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 40585332191686785 0 9 11 6 8 5 3 1 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl eraj erjl (P.rs ergl) ergi (P.rs erfi) (P.rs erdf) (P.rs erbd) erbn (P.rs eran))
theorem cyrbmdfigkln (erbm : P.r 1 12) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdm : P.r 3 12) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 41243802249211920 1 12 3 5 8 6 10 11 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbm (P.rs erdm) erdf erfi (P.rs ergi) ergk erkl erln (P.rs erbn))
theorem cybabmncdefghij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebmn : P.b 12 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 18859698162197793 0 1 12 13 2 3 4 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbm ebmn (P.bs ebcn) ebcd ebde ebef ebfg ebgh ebhi ebij (P.bs ebaj))
theorem cybabcnmdefghij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebmn : P.b 12 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 19422648115618593 0 1 2 13 12 3 4 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcn (P.bs ebmn) (P.bs ebdm) ebde ebef ebfg ebgh ebhi ebij (P.bs ebaj))
theorem cybabmdclefghij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 950852768974113 0 1 12 3 2 11 4 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbm (P.bs ebdm) (P.bs ebcd) ebcl (P.bs ebel) ebef ebfg ebgh ebhi ebij (P.bs ebaj))
theorem cybabcdhijnefgk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdh : P.b 3 7) (ebef : P.b 4 5) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjn : P.b 9 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 36042499502457633 0 1 2 3 7 8 9 13 4 5 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdh ebhi ebij ebjn (P.bs eben) ebef ebfg ebgk (P.bs ebak))
theorem cyrbdjlinkfh (erbd : P.r 1 3) (erbh : P.r 1 7) (erdj : P.r 3 9) (erfh : P.r 5 7) (erfk : P.r 5 10) (eril : P.r 8 11) (erin : P.r 8 13) (erjl : P.r 9 11) (erkn : P.r 10 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 27099893147377680 1 3 9 11 8 13 10 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdj erjl (P.rs eril) erin (P.rs erkn) (P.rs erfk) erfh (P.rs erbh))
theorem cyrbhfkdiljn (erbh : P.r 1 7) (erbn : P.r 1 13) (erdi : P.r 3 8) (erdk : P.r 3 10) (erfh : P.r 5 7) (erfk : P.r 5 10) (eril : P.r 8 11) (erjl : P.r 9 11) (erjn : P.r 9 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 40660516060811280 1 7 5 10 3 8 11 9 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbh (P.rs erfh) erfk (P.rs erdk) erdi eril (P.rs erjl) erjn (P.rs erbn))
theorem cyrbdfhknilj (erbd : P.r 1 3) (erbj : P.r 1 9) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhk : P.r 7 10) (eril : P.r 8 11) (erin : P.r 8 13) (erjl : P.r 9 11) (erkn : P.r 10 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 27168482427674640 1 3 5 7 10 13 8 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhk erkn (P.rs erin) eril (P.rs erjl) (P.rs erbj))
theorem cyrbmdfhkiln (erbm : P.r 1 12) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdm : P.r 3 12) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 41242712569032720 1 12 3 5 7 10 8 11 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbm (P.rs erdm) erdf erfh erhk (P.rs erik) eril erln (P.rs erbn))
theorem cybafenjbcdghik (ebaf : P.b 0 5) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebdg : P.b 3 6) (ebef : P.b 4 5) (eben : P.b 4 13) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebik : P.b 8 10) (ebjn : P.b 9 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 18027986328717153 0 5 4 13 9 1 2 3 6 7 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaf (P.bs ebef) eben (P.bs ebjn) (P.bs ebbj) ebbc ebcd ebdg ebgh ebhi ebik (P.bs ebak))
theorem cybafgnelcdjihk (ebaf : P.b 0 5) (ebak : P.b 0 10) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebdj : P.b 3 9) (ebel : P.b 4 11) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (ebij : P.b 8 9) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 18133810195826433 0 5 6 13 4 11 2 3 9 8 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaf ebfg ebgn (P.bs eben) ebel (P.bs ebcl) ebcd ebdj (P.bs ebij) (P.bs ebhi) ebhk (P.bs ebak))
theorem cyrbknljhfdm (erbk : P.r 1 10) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdm : P.r 3 12) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 16116986655309840 1 10 13 11 9 7 5 3 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbk erkn (P.rs erln) (P.rs erjl) (P.rs erhj) (P.rs erfh) (P.rs erdf) erdm (P.rs erbm))
theorem cybabcnlefghijk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcn : P.b 2 13) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebln : P.b 11 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 18116355001025313 0 1 2 13 11 4 5 6 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcn (P.bs ebln) (P.bs ebel) ebef ebfg ebgh ebhi ebij ebjk (P.bs ebak))
theorem fork2_13 (l : P.r 2 13 → False) (r : P.b 2 13 → False) : False :=
  (P.casesAt 2 13 (by decide) (by decide) (by decide)).elim l r
theorem cyrbfdkncmgl (erbf : P.r 1 5) (erbl : P.r 1 11) (ercm : P.r 2 12) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdk : P.r 3 10) (ergl : P.r 6 11) (ergm : P.r 6 12) (erkn : P.r 10 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 24651050831066640 1 5 3 10 13 2 12 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf (P.rs erdf) erdk erkn (P.rs ercn) ercm (P.rs ergm) ergl (P.rs erbl))
theorem cybabmcdefghijk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 858420491473953 0 1 12 2 3 4 5 6 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbm (P.bs ebcm) ebcd ebde ebef ebfg ebgh ebhi ebij ebjk (P.bs ebak))
theorem fork2_12 (l : P.r 2 12 → False) (r : P.b 2 12 → False) : False :=
  (P.casesAt 2 12 (by decide) (by decide) (by decide)).elim l r
theorem cyrbfdilgnck (erbf : P.r 1 5) (erbk : P.r 1 10) (erck : P.r 2 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdi : P.r 3 8) (ergl : P.r 6 11) (ergn : P.r 6 13) (eril : P.r 8 11) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 31623071209109520 1 5 3 8 11 6 13 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf (P.rs erdf) erdi eril (P.rs ergl) ergn (P.rs ercn) erck (P.rs erbk))
theorem cyrbfdklgnci (erbf : P.r 1 5) (erbi : P.r 1 8) (erci : P.r 2 8) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdk : P.r 3 10) (ergl : P.r 6 11) (ergn : P.r 6 13) (erkl : P.r 10 11) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 31617595125807120 1 5 3 10 11 6 13 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf (P.rs erdf) erdk erkl (P.rs ergl) ergn (P.rs ercn) erci (P.rs erbi))
theorem cyrbfcnglkdi (erbf : P.r 1 5) (erbi : P.r 1 8) (ercf : P.r 2 5) (ercn : P.r 2 13) (erdi : P.r 3 8) (erdk : P.r 3 10) (ergl : P.r 6 11) (ergn : P.r 6 13) (erkl : P.r 10 11) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 18127686947865360 1 5 2 13 6 11 10 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf (P.rs ercf) ercn (P.rs ergn) ergl (P.rs erkl) (P.rs erdk) erdi (P.rs erbi))
theorem cyrbfhlgnkdi (erbf : P.r 1 5) (erbi : P.r 1 8) (erdi : P.r 3 8) (erdk : P.r 3 10) (erfh : P.r 5 7) (ergl : P.r 6 11) (ergn : P.r 6 13) (erhl : P.r 7 11) (erkn : P.r 10 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 27099702635823120 1 5 7 11 6 13 10 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf erfh erhl (P.rs ergl) ergn (P.rs erkn) (P.rs erdk) erdi (P.rs erbi))
theorem cyrbdifknglh (erbd : P.r 1 3) (erbh : P.r 1 7) (erdi : P.r 3 8) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergl : P.r 6 11) (ergn : P.r 6 13) (erhl : P.r 7 11) (erkn : P.r 10 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 27167848233181200 1 3 8 5 10 13 6 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdi (P.rs erfi) erfk erkn (P.rs ergn) ergl (P.rs erhl) (P.rs erbh))
theorem cyrbdhlgnkfi (erbd : P.r 1 3) (erbi : P.r 1 8) (erdh : P.r 3 7) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergl : P.r 6 11) (ergn : P.r 6 13) (erhl : P.r 7 11) (erkn : P.r 10 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 27099702642090000 1 3 7 11 6 13 10 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdh erhl (P.rs ergl) ergn (P.rs erkn) (P.rs erfk) erfi (P.rs erbi))
theorem cyrbdfilgnek (erbd : P.r 1 3) (erbk : P.r 1 10) (erdf : P.r 3 5) (erek : P.r 4 10) (eren : P.r 4 13) (erfi : P.r 5 8) (ergl : P.r 6 11) (ergn : P.r 6 13) (eril : P.r 8 11) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 31623071210676240 1 3 5 8 11 6 13 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfi eril (P.rs ergl) ergn (P.rs eren) erek (P.rs erbk))
theorem cyrbdifkgnjl (erbd : P.r 1 3) (erbl : P.r 1 11) (erdi : P.r 3 8) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergk : P.r 6 10) (ergn : P.r 6 13) (erjl : P.r 9 11) (erjn : P.r 9 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 31689587369713680 1 3 8 5 10 6 13 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdi (P.rs erfi) erfk (P.rs ergk) ergn (P.rs erjn) erjl (P.rs erbl))
theorem cyrbdfiglnkm (erbd : P.r 1 3) (erbm : P.r 1 12) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergl : P.r 6 11) (erkm : P.r 10 12) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 34172838658187280 1 3 5 8 6 11 13 10 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfi (P.rs ergi) ergl erln (P.rs erkn) erkm (P.rs erbm))
theorem cybabcdhfgjekmn (ebab : P.b 0 1) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdh : P.b 3 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfh : P.b 5 7) (ebgj : P.b 6 9) (ebkm : P.b 10 12) (ebmn : P.b 12 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 57150966610871073 0 1 2 3 7 5 6 9 4 10 12 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdh (P.bs ebfh) ebfg ebgj (P.bs ebej) ebek ebkm ebmn (P.bs eban))
theorem fork10_12 (l : P.r 10 12 → False) (r : P.b 10 12 → False) : False :=
  (P.casesAt 10 12 (by decide) (by decide) (by decide)).elim l r
theorem cyrbdfiglnmk (erbd : P.r 1 3) (erbk : P.r 1 10) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergl : P.r 6 11) (erkm : P.r 10 12) (erln : P.r 11 13) (ermn : P.r 12 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 33892463193104400 1 3 5 8 6 11 13 12 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfi (P.rs ergi) ergl erln (P.rs ermn) (P.rs erkm) (P.rs erbk))
theorem cybakcdhfgjebmn (ebak : P.b 0 10) (eban : P.b 0 13) (ebbe : P.b 1 4) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebdh : P.b 3 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfh : P.b 5 7) (ebgj : P.b 6 9) (ebmn : P.b 12 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 57142170517848993 0 10 2 3 7 5 6 9 4 1 12 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebck) ebcd ebdh (P.bs ebfh) ebfg ebgj (P.bs ebej) (P.bs ebbe) ebbm ebmn (P.bs eban))
theorem cybabmkejgfhdcl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebdh : P.b 3 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfh : P.b 5 7) (ebgj : P.b 6 9) (ebkm : P.b 10 12) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 1060344068156193 0 1 12 10 4 9 6 5 7 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbm (P.bs ebkm) (P.bs ebek) ebej (P.bs ebgj) (P.bs ebfg) ebfh (P.bs ebdh) (P.bs ebcd) ebcl (P.bs ebal))
theorem cybabhdefgickjn (ebab : P.b 0 1) (eban : P.b 0 13) (ebbh : P.b 1 7) (ebci : P.b 2 8) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdh : P.b 3 7) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgi : P.b 6 8) (ebjk : P.b 9 10) (ebjn : P.b 9 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 54054981848090913 0 1 7 3 4 5 6 8 2 10 9 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbh (P.bs ebdh) ebde ebef ebfg ebgi (P.bs ebci) ebck (P.bs ebjk) ebjn (P.bs eban))
theorem cybabgfcijnhdek (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbg : P.b 1 6) (ebcf : P.b 2 5) (ebci : P.b 2 8) (ebde : P.b 3 4) (ebdh : P.b 3 7) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebhn : P.b 7 13) (ebij : P.b 8 9) (ebjn : P.b 9 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 36042500435846433 0 1 6 5 2 8 9 13 7 3 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbg (P.bs ebfg) (P.bs ebcf) ebci ebij ebjn (P.bs ebhn) (P.bs ebdh) ebde ebek (P.bs ebak))
theorem cybabhgfedcikjn (ebab : P.b 0 1) (eban : P.b 0 13) (ebbh : P.b 1 7) (ebcd : P.b 2 3) (ebci : P.b 2 8) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebik : P.b 8 10) (ebjk : P.b 9 10) (ebjn : P.b 9 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 54054986091755553 0 1 7 6 5 4 3 2 8 10 9 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbh (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebci ebik (P.bs ebjk) ebjn (P.bs eban))
theorem cybabhijkgfcdel (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbh : P.b 1 7) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebde : P.b 3 4) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 218065011452193 0 1 7 8 9 10 6 5 2 3 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbh ebhi ebij ebjk (P.bs ebgk) (P.bs ebfg) (P.bs ebcf) ebcd ebde ebel (P.bs ebal))
theorem cybaledcijkfghn (ebal : P.b 0 11) (eban : P.b 0 13) (ebcd : P.b 2 3) (ebci : P.b 2 8) (ebde : P.b 3 4) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfk : P.b 5 10) (ebgh : P.b 6 7) (ebhn : P.b 7 13) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 54087685929911553 0 11 4 3 2 8 9 10 5 6 7 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebal (P.bs ebel) (P.bs ebde) (P.bs ebcd) ebci ebij ebjk (P.bs ebfk) ebfg ebgh ebhn (P.bs eban))
theorem cybaledckjifghn (ebal : P.b 0 11) (eban : P.b 0 13) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhn : P.b 7 13) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 54085495496590593 0 11 4 3 2 10 9 8 5 6 7 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebal (P.bs ebel) (P.bs ebde) (P.bs ebcd) ebck (P.bs ebjk) (P.bs ebij) (P.bs ebfi) ebfg ebgh ebhn (P.bs eban))
theorem cybakjidclefghn (ebak : P.b 0 10) (eban : P.b 0 13) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhn : P.b 7 13) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 54168766322857473 0 10 9 8 3 2 11 4 5 6 7 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebjk) (P.bs ebij) (P.bs ebdi) (P.bs ebcd) ebcl (P.bs ebel) ebef ebfg ebgh ebhn (P.bs eban))
theorem cybakjibcdefghn (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhn : P.b 7 13) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 54045621020554833 0 10 9 8 1 2 3 4 5 6 7 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebjk) (P.bs ebij) (P.bs ebbi) ebbc ebcd ebde ebef ebfg ebgh ebhn (P.bs eban))
theorem cyrbfkdhljcn (erbf : P.r 1 5) (erbn : P.r 1 13) (ercj : P.r 2 9) (ercn : P.r 2 13) (erdh : P.r 3 7) (erdk : P.r 3 10) (erfk : P.r 5 10) (erhl : P.r 7 11) (erjl : P.r 9 11) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 40641730678114320 1 5 10 3 7 11 9 2 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf erfk (P.rs erdk) erdh erhl (P.rs erjl) (P.rs ercj) ercn (P.rs erbn))
theorem cyrbfkdhlicn (erbf : P.r 1 5) (erbn : P.r 1 13) (erci : P.r 2 8) (ercn : P.r 2 13) (erdh : P.r 3 7) (erdk : P.r 3 10) (erfk : P.r 5 10) (erhl : P.r 7 11) (eril : P.r 8 11) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 40641279706548240 1 5 10 3 7 11 8 2 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf erfk (P.rs erdk) erdh erhl (P.rs eril) (P.rs erci) ercn (P.rs erbn))
theorem cyrbenilhdkf (erbe : P.r 1 4) (erbf : P.r 1 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (eren : P.r 4 13) (erfk : P.r 5 10) (erhl : P.r 7 11) (eril : P.r 8 11) (erin : P.r 8 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 13607574705434640 1 4 13 8 11 7 3 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbe eren (P.rs erin) eril (P.rs erhl) (P.rs erdh) erdk (P.rs erfk) (P.rs erbf))
theorem cyrbfdhlinek (erbf : P.r 1 5) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdh : P.r 3 7) (erek : P.r 4 10) (eren : P.r 4 13) (erhl : P.r 7 11) (eril : P.r 8 11) (erin : P.r 8 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 31623080772644880 1 5 3 7 11 8 13 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf (P.rs erdf) erdh erhl (P.rs eril) erin (P.rs eren) erek (P.rs erbk))
theorem cyrbfdhlinck (erbf : P.r 1 5) (erbk : P.r 1 10) (erck : P.r 2 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erhl : P.r 7 11) (eril : P.r 8 11) (erin : P.r 8 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 31623080772122640 1 5 3 7 11 8 13 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf (P.rs erdf) erdh erhl (P.rs eril) erin (P.rs ercn) erck (P.rs erbk))
theorem cyrbfdhnilgk (erbf : P.r 1 5) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdh : P.r 3 7) (ergk : P.r 6 10) (ergl : P.r 6 11) (erhn : P.r 7 13) (eril : P.r 8 11) (erin : P.r 8 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 22651066023686160 1 5 3 7 13 8 11 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf (P.rs erdf) erdh erhn (P.rs erin) eril (P.rs ergl) ergk (P.rs erbk))
theorem cyrbfkdhnilg (erbf : P.r 1 5) (erbg : P.r 1 6) (erdh : P.r 3 7) (erdk : P.r 3 10) (erfk : P.r 5 10) (ergl : P.r 6 11) (erhn : P.r 7 13) (eril : P.r 8 11) (erin : P.r 8 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 27165665347518480 1 5 10 3 7 13 8 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf erfk (P.rs erdk) erdh erhn (P.rs erin) eril (P.rs ergl) (P.rs erbg))
theorem cyrbhnilgdfk (erbh : P.r 1 7) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdg : P.r 3 6) (erfk : P.r 5 10) (ergl : P.r 6 11) (erhn : P.r 7 13) (eril : P.r 8 11) (erin : P.r 8 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 13608673242804240 1 7 13 8 11 6 3 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbh erhn (P.rs erin) eril (P.rs ergl) (P.rs erdg) erdf erfk (P.rs erbk))
theorem cyrbfkdhnilj (erbf : P.r 1 5) (erbj : P.r 1 9) (erdh : P.r 3 7) (erdk : P.r 3 10) (erfk : P.r 5 10) (erhn : P.r 7 13) (eril : P.r 8 11) (erin : P.r 8 13) (erjl : P.r 9 11) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 27166283671814160 1 5 10 3 7 13 8 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf erfk (P.rs erdk) erdh erhn (P.rs erin) eril (P.rs erjl) (P.rs erbj))
theorem cyrbhdkfljni (erbh : P.r 1 7) (erbi : P.r 1 8) (erdh : P.r 3 7) (erdk : P.r 3 10) (erfk : P.r 5 10) (erfl : P.r 5 11) (erin : P.r 8 13) (erjl : P.r 9 11) (erjn : P.r 9 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 36139268414910480 1 7 3 10 5 11 9 13 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbh (P.rs erdh) erdk (P.rs erfk) erfl (P.rs erjl) erjn (P.rs erin) (P.rs erbi))
theorem cyrbdjlinhkf (erbd : P.r 1 3) (erbf : P.r 1 5) (erdj : P.r 3 9) (erfk : P.r 5 10) (erhk : P.r 7 10) (erhn : P.r 7 13) (eril : P.r 8 11) (erin : P.r 8 13) (erjl : P.r 9 11) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 27100992123183120 1 3 9 11 8 13 7 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdj erjl (P.rs eril) erin (P.rs erhn) erhk (P.rs erfk) (P.rs erbf))
theorem cyrbdhkinljf (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (erfj : P.r 5 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erin : P.r 8 13) (erjl : P.r 9 11) (erln : P.r 11 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 27149713158447120 1 3 7 10 8 13 11 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdh erhk (P.rs erik) erin (P.rs erln) (P.rs erjl) (P.rs erfj) (P.rs erbf))
theorem cyrbdfiklneh (erbd : P.r 1 3) (erbh : P.r 1 7) (erdf : P.r 3 5) (ereh : P.r 4 7) (eren : P.r 4 13) (erfi : P.r 5 8) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 31636267665465360 1 3 5 8 10 11 13 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfi erik erkl erln (P.rs eren) ereh (P.rs erbh))
theorem cyrbdfhlnikm (erbd : P.r 1 3) (erbm : P.r 1 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhl : P.r 7 11) (erik : P.r 8 10) (erin : P.r 8 13) (erkm : P.r 10 12) (erln : P.r 11 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 29651660719530000 1 3 5 7 11 13 8 10 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhl erln (P.rs erin) erik erkm (P.rs erbm))
theorem cybabcdgfjhekmn (ebab : P.b 0 1) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdg : P.b 3 6) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfj : P.b 5 9) (ebhj : P.b 7 9) (ebkm : P.b 10 12) (ebmn : P.b 12 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 57150898663146273 0 1 2 3 6 5 9 7 4 10 12 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdg (P.bs ebfg) ebfj (P.bs ebhj) (P.bs ebeh) ebek ebkm ebmn (P.bs eban))
theorem cyrbdfhlinmk (erbd : P.r 1 3) (erbk : P.r 1 10) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhl : P.r 7 11) (eril : P.r 8 11) (erin : P.r 8 13) (erkm : P.r 10 12) (ermn : P.r 12 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 33874880586850320 1 3 5 7 11 8 13 12 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhl (P.rs eril) erin (P.rs ermn) (P.rs erkm) (P.rs erbk))
theorem cybakcdgfjhebmn (ebak : P.b 0 10) (eban : P.b 0 13) (ebbe : P.b 1 4) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebdg : P.b 3 6) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebfj : P.b 5 9) (ebhj : P.b 7 9) (ebmn : P.b 12 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 57142102570124193 0 10 2 3 6 5 9 7 4 1 12 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebck) ebcd ebdg (P.bs ebfg) ebfj (P.bs ebhj) (P.bs ebeh) (P.bs ebbe) ebbm ebmn (P.bs eban))
theorem cybabmkehjfgdcl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebdg : P.b 3 6) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfj : P.b 5 9) (ebhj : P.b 7 9) (ebkm : P.b 10 12) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 1060412015880993 0 1 12 10 4 7 9 5 6 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbm (P.bs ebkm) (P.bs ebek) ebeh ebhj (P.bs ebfj) ebfg (P.bs ebdg) (P.bs ebcd) ebcl (P.bs ebal))
theorem cybabcihfedjngk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebci : P.b 2 8) (ebde : P.b 3 4) (ebdj : P.b 3 9) (ebef : P.b 4 5) (ebfh : P.b 5 7) (ebgk : P.b 6 10) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebjn : P.b 9 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 45049827601908513 0 1 2 8 7 5 4 3 9 13 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebci (P.bs ebhi) (P.bs ebfh) (P.bs ebef) (P.bs ebde) ebdj ebjn (P.bs ebgn) ebgk (P.bs ebak))
theorem cybabghifelcdjk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebdj : P.b 3 9) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 154710147836193 0 1 6 7 8 5 4 11 2 3 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbg ebgh ebhi (P.bs ebfi) (P.bs ebef) ebel (P.bs ebcl) ebcd ebdj ebjk (P.bs ebak))
theorem cybabjngfedcihk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebci : P.b 2 8) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (ebjn : P.b 9 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 18027844800579873 0 1 9 13 6 5 4 3 2 8 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbj ebjn (P.bs ebgn) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebci (P.bs ebhi) ebhk (P.bs ebak))
theorem cybakihgnjbedcl (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbe : P.b 1 4) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebgh : P.b 6 7) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebik : P.b 8 10) (ebjn : P.b 9 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 27235398099512193 0 10 8 7 6 13 9 1 4 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebik) (P.bs ebhi) (P.bs ebgh) ebgn (P.bs ebjn) (P.bs ebbj) ebbe (P.bs ebde) (P.bs ebcd) ebcl (P.bs ebal))
theorem cyrbenjlhdkf (erbe : P.r 1 4) (erbf : P.r 1 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (eren : P.r 4 13) (erfk : P.r 5 10) (erhl : P.r 7 11) (erjl : P.r 9 11) (erjn : P.r 9 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 13607832403472400 1 4 13 9 11 7 3 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbe eren (P.rs erjn) erjl (P.rs erhl) (P.rs erdh) erdk (P.rs erfk) (P.rs erbf))
theorem cyrbfdhljnek (erbf : P.r 1 5) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdh : P.r 3 7) (erek : P.r 4 10) (eren : P.r 4 13) (erhl : P.r 7 11) (erjl : P.r 9 11) (erjn : P.r 9 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 31623467319701520 1 5 3 7 11 9 13 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf (P.rs erdf) erdh erhl (P.rs erjl) erjn (P.rs eren) erek (P.rs erbk))
theorem cyrbdfkhnjlg (erbd : P.r 1 3) (erbg : P.r 1 6) (erdf : P.r 3 5) (erfk : P.r 5 10) (ergl : P.r 6 11) (erhk : P.r 7 10) (erhn : P.r 7 13) (erjl : P.r 9 11) (erjn : P.r 9 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 27167215831752720 1 3 5 10 7 13 9 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfk (P.rs erhk) erhn (P.rs erjn) erjl (P.rs ergl) (P.rs erbg))
theorem cyrbdiljnhkf (erbd : P.r 1 3) (erbf : P.r 1 5) (erdi : P.r 3 8) (erfk : P.r 5 10) (erhk : P.r 7 10) (erhn : P.r 7 13) (eril : P.r 8 11) (erjl : P.r 9 11) (erjn : P.r 9 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 27101120972202000 1 3 8 11 9 13 7 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdi eril (P.rs erjl) erjn (P.rs erhn) erhk (P.rs erfk) (P.rs erbf))
theorem cyrbdgljnhkf (erbd : P.r 1 3) (erbf : P.r 1 5) (erdg : P.r 3 6) (erfk : P.r 5 10) (ergl : P.r 6 11) (erhk : P.r 7 10) (erhn : P.r 7 13) (erjl : P.r 9 11) (erjn : P.r 9 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 27101108137631760 1 3 6 11 9 13 7 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdg ergl (P.rs erjl) erjn (P.rs erhn) erhk (P.rs erfk) (P.rs erbf))
theorem cyrbdhjnklif (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (erfi : P.r 5 8) (erhj : P.r 7 9) (eril : P.r 8 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 22648050561327120 1 3 7 9 13 10 11 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdh erhj erjn (P.rs erkn) erkl (P.rs eril) (P.rs erfi) (P.rs erbf))
theorem cyrbdfjlknch (erbd : P.r 1 3) (erbh : P.r 1 7) (erch : P.r 2 7) (ercn : P.r 2 13) (erdf : P.r 3 5) (erfj : P.r 5 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 31620032688564240 1 3 5 9 11 10 13 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfj erjl (P.rs erkl) erkn (P.rs ercn) erch (P.rs erbh))
theorem cyrbfhjlndkm (erbf : P.r 1 5) (erbm : P.r 1 12) (erdk : P.r 3 10) (erdn : P.r 3 13) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkm : P.r 10 12) (erln : P.r 11 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 29651905263202320 1 5 7 9 11 13 3 10 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf erfh erhj erjl erln (P.rs erdn) erdk erkm (P.rs erbm))
theorem cybabcdgfihekmn (ebab : P.b 0 1) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdg : P.b 3 6) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebhi : P.b 7 8) (ebkm : P.b 10 12) (ebmn : P.b 12 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 57150447691580193 0 1 2 3 6 5 8 7 4 10 12 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdg (P.bs ebfg) ebfi (P.bs ebhi) (P.bs ebeh) ebek ebkm ebmn (P.bs eban))
theorem cyrbdfhjlnmk (erbd : P.r 1 3) (erbk : P.r 1 10) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkm : P.r 10 12) (erln : P.r 11 13) (ermn : P.r 12 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 33892790600474640 1 3 5 7 9 11 13 12 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj erjl erln (P.rs ermn) (P.rs erkm) (P.rs erbk))
theorem cybakedgfihcbmn (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebhi : P.b 7 8) (ebmn : P.b 12 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 57141651598166433 0 10 4 3 6 5 8 7 2 1 12 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebek) (P.bs ebde) ebdg (P.bs ebfg) ebfi (P.bs ebhi) (P.bs ebch) (P.bs ebbc) ebbm ebmn (P.bs eban))
theorem cybabmkehifgdcl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebdg : P.b 3 6) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebhi : P.b 7 8) (ebkm : P.b 10 12) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 1059961044314913 0 1 12 10 4 7 8 5 6 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbm (P.bs ebkm) (P.bs ebek) ebeh ebhi (P.bs ebfi) ebfg (P.bs ebdg) (P.bs ebcd) ebcl (P.bs ebal))
theorem fork2_7 (l : P.r 2 7 → False) (r : P.b 2 7 → False) : False :=
  (P.casesAt 2 7 (by decide) (by decide) (by decide)).elim l r
theorem cybabehfgnidcjk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebdi : P.b 3 8) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebfh : P.b 5 7) (ebgn : P.b 6 13) (ebin : P.b 8 13) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 31539182984993313 0 1 4 7 5 6 13 8 3 2 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbe ebeh (P.bs ebfh) ebfg ebgn (P.bs ebin) (P.bs ebdi) (P.bs ebcd) ebcj ebjk (P.bs ebak))
theorem cybabcledinghjk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebel : P.b 4 11) (ebgh : P.b 6 7) (ebgn : P.b 6 13) (ebhj : P.b 7 9) (ebin : P.b 8 13) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 36113148717392673 0 1 2 11 4 3 8 13 6 7 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcl (P.bs ebel) (P.bs ebde) ebdi ebin (P.bs ebgn) ebgh ebhj ebjk (P.bs ebak))
theorem cybabghidclefjk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 154710152144673 0 1 6 7 8 3 2 11 4 5 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbg ebgh ebhi (P.bs ebdi) (P.bs ebcd) ebcl (P.bs ebel) ebef ebfj ebjk (P.bs ebak))
theorem cybabcdefghkjin (ebab : P.b 0 1) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhk : P.b 7 10) (ebij : P.b 8 9) (ebin : P.b 8 13) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 54053827844064033 0 1 2 3 4 5 6 7 10 9 8 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgh ebhk (P.bs ebjk) (P.bs ebij) ebin (P.bs eban))
theorem cybakjihdclefgn (ebak : P.b 0 10) (eban : P.b 0 13) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebdh : P.b 3 7) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 54186356916184833 0 10 9 8 7 3 2 11 4 5 6 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebjk) (P.bs ebij) (P.bs ebhi) (P.bs ebdh) (P.bs ebcd) ebcl (P.bs ebel) ebef ebfg ebgn (P.bs eban))
theorem cybakjihbcdefgn (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebbh : P.b 1 7) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 54045619427837793 0 10 9 8 7 1 2 3 4 5 6 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebjk) (P.bs ebij) (P.bs ebhi) (P.bs ebbh) ebbc ebcd ebde ebef ebfg ebgn (P.bs eban))
theorem cybabcdefkjihgn (ebab : P.b 0 1) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfk : P.b 5 10) (ebgh : P.b 6 7) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 54051483395900193 0 1 2 3 4 5 10 9 8 7 6 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfk (P.bs ebjk) (P.bs ebij) (P.bs ebhi) (P.bs ebgh) ebgn (P.bs eban))
theorem cyrbfdklgmcn (erbf : P.r 1 5) (erbn : P.r 1 13) (ercm : P.r 2 12) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdk : P.r 3 10) (ergl : P.r 6 11) (ergm : P.r 6 12) (erkl : P.r 10 11) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 42595080562817040 1 5 3 10 11 6 12 2 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf (P.rs erdf) erdk erkl (P.rs ergl) ergm (P.rs ercm) ercn (P.rs erbn))
theorem cyrbdfinglhk (erbd : P.r 1 3) (erbk : P.r 1 10) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergl : P.r 6 11) (ergn : P.r 6 13) (erhk : P.r 7 10) (erhl : P.r 7 11) (erin : P.r 8 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 22651058474983440 1 3 5 8 13 6 11 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfi erin (P.rs ergn) ergl (P.rs erhl) erhk (P.rs erbk))
theorem cyrbdfiglnck (erbd : P.r 1 3) (erbk : P.r 1 10) (erck : P.r 2 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergl : P.r 6 11) (erln : P.r 11 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 31640663379421200 1 3 5 8 6 11 13 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfi (P.rs ergi) ergl erln (P.rs ercn) erck (P.rs erbk))
theorem cyrbdfigljcn (erbd : P.r 1 3) (erbn : P.r 1 13) (ercj : P.r 2 9) (ercn : P.r 2 13) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergl : P.r 6 11) (erjl : P.r 9 11) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 40638448065849360 1 3 5 8 6 11 9 2 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfi (P.rs ergi) ergl (P.rs erjl) (P.rs ercj) ercn (P.rs erbn))
theorem cybabcjihgfedmn (ebab : P.b 0 1) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebmn : P.b 12 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 57139718362080033 0 1 2 9 8 7 6 5 4 3 12 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcj (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) ebdm ebmn (P.bs eban))
theorem cybakcjgfedhbmn (ebak : P.b 0 10) (eban : P.b 0 13) (ebbh : P.b 1 7) (ebbm : P.b 1 12) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdh : P.b 3 7) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgj : P.b 6 9) (ebmn : P.b 12 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 57141896680014753 0 10 2 9 6 5 4 3 7 1 12 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebck) ebcj (P.bs ebgj) (P.bs ebfg) (P.bs ebef) (P.bs ebde) ebdh (P.bs ebbh) ebbm ebmn (P.bs eban))
theorem cybabmdefghijck (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbm : P.b 1 12) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 858347190700833 0 1 12 3 4 5 6 7 8 9 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbm (P.bs ebdm) ebde ebef ebfg ebgh ebhi ebij (P.bs ebcj) ebck (P.bs ebak))
theorem cybabcdefgihkjn (ebab : P.b 0 1) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgi : P.b 6 8) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (ebjk : P.b 9 10) (ebjn : P.b 9 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 54054983458702113 0 1 2 3 4 5 6 8 7 10 9 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgi (P.bs ebhi) ebhk (P.bs ebjk) ebjn (P.bs eban))
theorem cybabcdefghikjn (ebab : P.b 0 1) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebik : P.b 8 10) (ebjk : P.b 9 10) (ebjn : P.b 9 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 54054987485233953 0 1 2 3 4 5 6 7 8 10 9 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgh ebhi ebik (P.bs ebjk) ebjn (P.bs eban))
theorem cyrbdhfkljcn (erbd : P.r 1 3) (erbn : P.r 1 13) (ercj : P.r 2 9) (ercn : P.r 2 13) (erdh : P.r 3 7) (erfh : P.r 5 7) (erfk : P.r 5 10) (erjl : P.r 9 11) (erkl : P.r 10 11) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 40643929166587920 1 3 7 5 10 11 9 2 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdh (P.rs erfh) erfk erkl (P.rs erjl) (P.rs ercj) ercn (P.rs erbn))
theorem cyrbdhfklicn (erbd : P.r 1 3) (erbn : P.r 1 13) (erci : P.r 2 8) (ercn : P.r 2 13) (erdh : P.r 3 7) (erfh : P.r 5 7) (erfk : P.r 5 10) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 40643478195021840 1 3 7 5 10 11 8 2 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdh (P.rs erfh) erfk erkl (P.rs eril) (P.rs erci) ercn (P.rs erbn))
theorem cyrbfcnilkdh (erbf : P.r 1 5) (erbh : P.r 1 7) (ercf : P.r 2 5) (ercn : P.r 2 13) (erdh : P.r 3 7) (erdk : P.r 3 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 18127672100029200 1 5 2 13 8 11 10 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf (P.rs ercf) ercn (P.rs erin) eril (P.rs erkl) (P.rs erdk) erdh (P.rs erbh))
theorem cyrbdfklinch (erbd : P.r 1 3) (erbh : P.r 1 7) (erch : P.r 2 7) (ercn : P.r 2 13) (erdf : P.r 3 5) (erfk : P.r 5 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 31617584557205520 1 3 5 10 11 8 13 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfk erkl (P.rs eril) erin (P.rs ercn) erch (P.rs erbh))
theorem cyrbdhfknilg (erbd : P.r 1 3) (erbg : P.r 1 6) (erdh : P.r 3 7) (erfh : P.r 5 7) (erfk : P.r 5 10) (ergl : P.r 6 11) (eril : P.r 8 11) (erin : P.r 8 13) (erkn : P.r 10 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 27167863835992080 1 3 7 5 10 13 8 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdh (P.rs erfh) erfk erkn (P.rs erin) eril (P.rs ergl) (P.rs erbg))
theorem cyrbdfhkiljn (erbd : P.r 1 3) (erbn : P.r 1 13) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erjl : P.r 9 11) (erjn : P.r 9 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 40661616109297680 1 3 5 7 10 8 11 9 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhk (P.rs erik) eril (P.rs erjl) erjn (P.rs erbn))
theorem cybakchjfedgbmn (ebak : P.b 0 10) (eban : P.b 0 13) (ebbg : P.b 1 6) (ebbm : P.b 1 12) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebfj : P.b 5 9) (ebhj : P.b 7 9) (ebmn : P.b 12 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 57141964124423073 0 10 2 7 9 5 4 3 6 1 12 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebck) ebch ebhj (P.bs ebfj) (P.bs ebef) (P.bs ebde) ebdg (P.bs ebbg) ebbm ebmn (P.bs eban))
theorem cybabgdefihckjn (ebab : P.b 0 1) (eban : P.b 0 13) (ebbg : P.b 1 6) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebfi : P.b 5 8) (ebhi : P.b 7 8) (ebjk : P.b 9 10) (ebjn : P.b 9 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 54054978828192033 0 1 6 3 4 5 8 7 2 10 9 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbg (P.bs ebdg) ebde ebef ebfi (P.bs ebhi) (P.bs ebch) ebck (P.bs ebjk) ebjn (P.bs eban))
theorem cybabjkihcfgdel (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbj : P.b 1 9) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (ebik : P.b 8 10) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 215733683070753 0 1 9 10 8 7 2 5 6 3 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbj ebjk (P.bs ebik) (P.bs ebhi) (P.bs ebch) ebcf ebfg (P.bs ebdg) ebde ebel (P.bs ebal))
theorem cybabjkhicfgdel (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbj : P.b 1 9) (ebcf : P.b 2 5) (ebci : P.b 2 8) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 215737709602593 0 1 9 10 7 8 2 5 6 3 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbj ebjk (P.bs ebhk) ebhi (P.bs ebci) ebcf ebfg (P.bs ebdg) ebde ebel (P.bs ebal))
theorem cyrbdfkljnch (erbd : P.r 1 3) (erbh : P.r 1 7) (erch : P.r 2 7) (ercn : P.r 2 13) (erdf : P.r 3 5) (erfk : P.r 5 10) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 31617971104262160 1 3 5 10 11 9 13 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfk erkl (P.rs erjl) erjn (P.rs ercn) erch (P.rs erbh))
theorem cyrbdfhnjlgk (erbd : P.r 1 3) (erbk : P.r 1 10) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergk : P.r 6 10) (ergl : P.r 6 11) (erhn : P.r 7 13) (erjl : P.r 9 11) (erjn : P.r 9 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 22651452571787280 1 3 5 7 13 9 11 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhn (P.rs erjn) erjl (P.rs ergl) ergk (P.rs erbk))
theorem cyrbdglknjhf (erbd : P.r 1 3) (erbf : P.r 1 5) (erdg : P.r 3 6) (erfh : P.r 5 7) (ergl : P.r 6 11) (erhj : P.r 7 9) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 27097947310137360 1 3 6 11 10 13 9 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdg ergl (P.rs erkl) erkn (P.rs erjn) (P.rs erhj) (P.rs erfh) (P.rs erbf))
theorem cybakgdefihcbmn (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebfi : P.b 5 8) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebmn : P.b 12 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 57141651564743073 0 10 6 3 4 5 8 7 2 1 12 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebgk) (P.bs ebdg) ebde ebef ebfi (P.bs ebhi) (P.bs ebch) (P.bs ebbc) ebbm ebmn (P.bs eban))
theorem cybaledchjkgfin (ebal : P.b 0 11) (eban : P.b 0 13) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgk : P.b 6 10) (ebhj : P.b 7 9) (ebin : P.b 8 13) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 54087706046842113 0 11 4 3 2 7 9 10 6 5 8 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebal (P.bs ebel) (P.bs ebde) (P.bs ebcd) ebch ebhj ebjk (P.bs ebgk) (P.bs ebfg) ebfi ebin (P.bs eban))
theorem cybabcjkhingfel (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcj : P.b 2 9) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (ebin : P.b 8 13) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 36245707525128993 0 1 2 9 10 7 8 13 6 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcj ebjk (P.bs ebhk) ebhi ebin (P.bs ebgn) (P.bs ebfg) (P.bs ebef) ebel (P.bs ebal))
theorem cyrbfdklgmen (erbf : P.r 1 5) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdk : P.r 3 10) (erem : P.r 4 12) (eren : P.r 4 13) (ergl : P.r 6 11) (ergm : P.r 6 12) (erkl : P.r 10 11) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 42595080563339280 1 5 3 10 11 6 12 4 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf (P.rs erdf) erdk erkl (P.rs ergl) ergm (P.rs erem) eren (P.rs erbn))
theorem cybakjihgfembcl (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcl : P.b 2 11) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 2746804835191713 0 10 9 8 7 6 5 4 12 1 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebjk) (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebem (P.bs ebbm) ebbc ebcl (P.bs ebal))
theorem fork4_12 (l : P.r 4 12 → False) (r : P.b 4 12 → False) : False :=
  (P.casesAt 4 12 (by decide) (by decide) (by decide)).elim l r
theorem cyrbdfiglnek (erbd : P.r 1 3) (erbk : P.r 1 10) (erdf : P.r 3 5) (erek : P.r 4 10) (eren : P.r 4 13) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergl : P.r 6 11) (erln : P.r 11 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 31640663379943440 1 3 5 8 6 11 13 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfi (P.rs ergi) ergl erln (P.rs eren) erek (P.rs erbk))
theorem cyrbendfigkl (erbe : P.r 1 4) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdn : P.r 3 13) (eren : P.r 4 13) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erkl : P.r 10 11) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 13677950542168080 1 4 13 3 5 8 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbe eren (P.rs erdn) erdf erfi (P.rs ergi) ergk erkl (P.rs erbl))
theorem cyrbdgiknljf (erbd : P.r 1 3) (erbf : P.r 1 5) (erdg : P.r 3 6) (erfj : P.r 5 9) (ergi : P.r 6 8) (erik : P.r 8 10) (erjl : P.r 9 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 27150807620132880 1 3 6 8 10 13 11 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdg ergi erik erkn (P.rs erln) (P.rs erjl) (P.rs erfj) (P.rs erbf))
theorem cyrbdfigljen (erbd : P.r 1 3) (erbn : P.r 1 13) (erdf : P.r 3 5) (erej : P.r 4 9) (eren : P.r 4 13) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergl : P.r 6 11) (erjl : P.r 9 11) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 40638448066371600 1 3 5 8 6 11 9 4 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfi (P.rs ergi) ergl (P.rs erjl) (P.rs erej) eren (P.rs erbn))
theorem cybabclejgfhdmn (ebab : P.b 0 1) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcl : P.b 2 11) (ebdh : P.b 3 7) (ebdm : P.b 3 12) (ebej : P.b 4 9) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfh : P.b 5 7) (ebgj : P.b 6 9) (ebmn : P.b 12 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 57210203875418913 0 1 2 11 4 9 6 5 7 3 12 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcl (P.bs ebel) ebej (P.bs ebgj) (P.bs ebfg) ebfh (P.bs ebdh) ebdm ebmn (P.bs eban))
theorem cybakejgfhdcbmn (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebdh : P.b 3 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfh : P.b 5 7) (ebgj : P.b 6 9) (ebmn : P.b 12 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 57141896142883233 0 10 4 9 6 5 7 3 2 1 12 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebek) ebej (P.bs ebgj) (P.bs ebfg) ebfh (P.bs ebdh) (P.bs ebcd) (P.bs ebbc) ebbm ebmn (P.bs eban))
theorem cybakhgjfebmdcl (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbe : P.b 1 4) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhk : P.b 7 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 2746924522777473 0 10 7 6 9 5 4 1 12 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebhk) (P.bs ebgh) ebgj (P.bs ebfj) (P.bs ebef) (P.bs ebbe) ebbm (P.bs ebdm) (P.bs ebcd) ebcl (P.bs ebal))
theorem cybakjihbcdgfel (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbh : P.b 1 7) (ebcd : P.b 2 3) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 213530098501473 0 10 9 8 7 1 2 3 6 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebjk) (P.bs ebij) (P.bs ebhi) (P.bs ebbh) ebbc ebcd ebdg (P.bs ebfg) (P.bs ebef) ebel (P.bs ebal))
theorem cybakjidcnhgfel (ebak : P.b 0 10) (ebal : P.b 0 11) (ebcd : P.b 2 3) (ebcn : P.b 2 13) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhn : P.b 7 13) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 31738728295388673 0 10 9 8 3 2 13 7 6 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebjk) (P.bs ebij) (P.bs ebdi) (P.bs ebcd) ebcn (P.bs ebhn) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebel (P.bs ebal))
theorem cyrbdhfklien (erbd : P.r 1 3) (erbn : P.r 1 13) (erdh : P.r 3 7) (erei : P.r 4 8) (eren : P.r 4 13) (erfh : P.r 5 7) (erfk : P.r 5 10) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 40643478195544080 1 3 7 5 10 11 8 4 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdh (P.rs erfh) erfk erkl (P.rs eril) (P.rs erei) eren (P.rs erbn))
theorem cyrbdfhnilgk (erbd : P.r 1 3) (erbk : P.r 1 10) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergk : P.r 6 10) (ergl : P.r 6 11) (erhn : P.r 7 13) (eril : P.r 8 11) (erin : P.r 8 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 22651066024730640 1 3 5 7 13 8 11 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhn (P.rs erin) eril (P.rs ergl) ergk (P.rs erbk))
theorem cyrbiljndfhk (erbi : P.r 1 8) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdn : P.r 3 13) (erfh : P.r 5 7) (erhk : P.r 7 10) (eril : P.r 8 11) (erjl : P.r 9 11) (erjn : P.r 9 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 22580955922325520 1 8 11 9 13 3 5 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbi eril (P.rs erjl) erjn (P.rs erdn) erdf erfh erhk (P.rs erbk))
theorem cyrbdfkinljh (erbd : P.r 1 3) (erbh : P.r 1 7) (erdf : P.r 3 5) (erfk : P.r 5 10) (erhj : P.r 7 9) (erik : P.r 8 10) (erin : P.r 8 13) (erjl : P.r 9 11) (erln : P.r 11 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 27149714762768400 1 3 5 10 8 13 11 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfk (P.rs erik) erin (P.rs erln) (P.rs erjl) (P.rs erhj) (P.rs erbh))
theorem cybabclehjfgdmn (ebab : P.b 0 1) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcl : P.b 2 11) (ebdg : P.b 3 6) (ebdm : P.b 3 12) (ebeh : P.b 4 7) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfj : P.b 5 9) (ebhj : P.b 7 9) (ebmn : P.b 12 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 57210271823143713 0 1 2 11 4 7 9 5 6 3 12 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcl (P.bs ebel) ebeh ebhj (P.bs ebfj) ebfg (P.bs ebdg) ebdm ebmn (P.bs eban))
theorem cybakehjfgdcbmn (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebdg : P.b 3 6) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfj : P.b 5 9) (ebhj : P.b 7 9) (ebmn : P.b 12 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 57141964090608033 0 10 4 7 9 5 6 3 2 1 12 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebek) ebeh ebhj (P.bs ebfj) ebfg (P.bs ebdg) (P.bs ebcd) (P.bs ebbc) ebbm ebmn (P.bs eban))
theorem cybakghjfebmdcl (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbe : P.b 1 4) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhj : P.b 7 9) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 2746924774435713 0 10 6 7 9 5 4 1 12 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebgk) ebgh ebhj (P.bs ebfj) (P.bs ebef) (P.bs ebbe) ebbm (P.bs ebdm) (P.bs ebcd) ebcl (P.bs ebal))
theorem cybakjbihefgdcl (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbi : P.b 1 8) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 213534659554113 0 10 9 1 8 7 4 5 6 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebjk) (P.bs ebbj) ebbi (P.bs ebhi) (P.bs ebeh) ebef ebfg (P.bs ebdg) (P.bs ebcd) ebcl (P.bs ebal))
theorem cybabjkhiefgdcl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebei : P.b 4 8) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 215737709341473 0 1 9 10 7 8 4 5 6 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbj ebjk (P.bs ebhk) ebhi (P.bs ebei) ebef ebfg (P.bs ebdg) (P.bs ebcd) ebcl (P.bs ebal))
theorem cyrbdhfkljne (erbd : P.r 1 3) (erbe : P.r 1 4) (erdh : P.r 3 7) (eren : P.r 4 13) (erfh : P.r 5 7) (erfk : P.r 5 10) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 36140329539805200 1 3 7 5 10 11 9 13 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdh (P.rs erfh) erfk erkl (P.rs erjl) erjn (P.rs eren) (P.rs erbe))
theorem cyrbdfhljnek (erbd : P.r 1 3) (erbk : P.r 1 10) (erdf : P.r 3 5) (erek : P.r 4 10) (eren : P.r 4 13) (erfh : P.r 5 7) (erhl : P.r 7 11) (erjl : P.r 9 11) (erjn : P.r 9 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 31623467320746000 1 3 5 7 11 9 13 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhl (P.rs erjl) erjn (P.rs eren) erek (P.rs erbk))
theorem cyrbdfkljneh (erbd : P.r 1 3) (erbh : P.r 1 7) (erdf : P.r 3 5) (ereh : P.r 4 7) (eren : P.r 4 13) (erfk : P.r 5 10) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 31617971104784400 1 3 5 10 11 9 13 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfk erkl (P.rs erjl) erjn (P.rs eren) ereh (P.rs erbh))
theorem cyrbdfhknjli (erbd : P.r 1 3) (erbi : P.r 1 8) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhk : P.r 7 10) (eril : P.r 8 11) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkn : P.r 10 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 27168353578655760 1 3 5 7 10 13 9 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhk erkn (P.rs erjn) erjl (P.rs eril) (P.rs erbi))
theorem cybabclehifgdmn (ebab : P.b 0 1) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcl : P.b 2 11) (ebdg : P.b 3 6) (ebdm : P.b 3 12) (ebeh : P.b 4 7) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebhi : P.b 7 8) (ebmn : P.b 12 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 57209820851577633 0 1 2 11 4 7 8 5 6 3 12 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcl (P.bs ebel) ebeh ebhi (P.bs ebfi) ebfg (P.bs ebdg) ebdm ebmn (P.bs eban))
theorem cybakehifgdcbmn (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebdg : P.b 3 6) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebhi : P.b 7 8) (ebmn : P.b 12 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 57141641968060833 0 10 4 7 8 5 6 3 2 1 12 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebek) ebeh ebhi (P.bs ebfi) ebfg (P.bs ebdg) (P.bs ebcd) (P.bs ebbc) ebbm ebmn (P.bs eban))
theorem cybakghifebmdcl (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbe : P.b 1 4) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 2746602651888513 0 10 6 7 8 5 4 1 12 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebgk) ebgh ebhi (P.bs ebfi) (P.bs ebef) (P.bs ebbe) ebbm (P.bs ebdm) (P.bs ebcd) ebcl (P.bs ebal))
theorem cybakjhefgnibcl (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcl : P.b 2 11) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgn : P.b 6 13) (ebhj : P.b 7 9) (ebin : P.b 8 13) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 36242348285692833 0 10 9 7 4 5 6 13 8 1 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebjk) (P.bs ebhj) (P.bs ebeh) ebef ebfg ebgn (P.bs ebin) (P.bs ebbi) ebbc ebcl (P.bs ebal))
theorem fork4_8 (l : P.r 4 8 → False) (r : P.b 4 8 → False) : False :=
  (P.casesAt 4 8 (by decide) (by decide) (by decide)).elim l r
theorem cybakjihdcngfel (ebak : P.b 0 10) (ebal : P.b 0 11) (ebcd : P.b 2 3) (ebcn : P.b 2 13) (ebdh : P.b 3 7) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 36242327117457153 0 10 9 8 7 3 2 13 6 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebjk) (P.bs ebij) (P.bs ebhi) (P.bs ebdh) (P.bs ebcd) ebcn (P.bs ebgn) (P.bs ebfg) (P.bs ebef) ebel (P.bs ebal))
theorem cyrbfdkljmgn (erbf : P.r 1 5) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdk : P.r 3 10) (ergm : P.r 6 12) (ergn : P.r 6 13) (erjl : P.r 9 11) (erjm : P.r 9 12) (erkl : P.r 10 11) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 42595492913229840 1 5 3 10 11 9 12 6 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf (P.rs erdf) erdk erkl (P.rs erjl) erjm (P.rs ergm) ergn (P.rs erbn))
theorem cybabmjihgfedcl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjm : P.b 9 12) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 1055829252483873 0 1 12 9 8 7 6 5 4 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbm (P.bs ebjm) (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcl (P.bs ebal))
theorem fork9_12 (l : P.r 9 12 → False) (r : P.b 9 12 → False) : False :=
  (P.casesAt 9 12 (by decide) (by decide) (by decide)).elim l r
theorem cyrblkgifdnm (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdn : P.r 3 13) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erkl : P.r 10 11) (ermn : P.r 12 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 38600576264597520 1 11 10 6 8 5 3 13 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbl (P.rs erkl) (P.rs ergk) ergi (P.rs erfi) (P.rs erdf) erdn (P.rs ermn) (P.rs erbm))
theorem cybabcdmnefjghk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdm : P.b 3 12) (ebef : P.b 4 5) (eben : P.b 4 13) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhk : P.b 7 10) (ebmn : P.b 12 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 28442788392026913 0 1 2 3 12 13 4 5 9 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdm ebmn (P.bs eben) ebef ebfj (P.bs ebgj) ebgh ebhk (P.bs ebak))
theorem cyrbfigkldmn (erbf : P.r 1 5) (erbn : P.r 1 13) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erkl : P.r 10 11) (ermn : P.r 12 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 42895260088561680 1 5 8 6 10 11 3 12 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf erfi (P.rs ergi) ergk erkl (P.rs erdl) erdm ermn (P.rs erbn))
theorem cybabmncdefjghk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhk : P.b 7 10) (ebmn : P.b 12 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 18872639183873313 0 1 12 13 2 3 4 5 9 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbm ebmn (P.bs ebcn) ebcd ebde ebef ebfj (P.bs ebgj) ebgh ebhk (P.bs ebak))
theorem cybabmdclefjghk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhk : P.b 7 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 963793790649633 0 1 12 3 2 11 4 5 9 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbm (P.bs ebdm) (P.bs ebcd) ebcl (P.bs ebel) ebef ebfj (P.bs ebgj) ebgh ebhk (P.bs ebak))
theorem cyrblikhfdnm (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdn : P.r 3 13) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (ermn : P.r 12 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 38601668461359120 1 11 8 10 7 5 3 13 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbl (P.rs eril) erik (P.rs erhk) (P.rs erfh) (P.rs erdf) erdn (P.rs ermn) (P.rs erbm))
theorem cybabcdmnefjhgk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdm : P.b 3 12) (ebef : P.b 4 5) (eben : P.b 4 13) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhj : P.b 7 9) (ebmn : P.b 12 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 28442788140368673 0 1 2 3 12 13 4 5 9 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdm ebmn (P.bs eben) ebef ebfj (P.bs ebhj) (P.bs ebgh) ebgk (P.bs ebak))
theorem cyrbfhkildmn (erbf : P.r 1 5) (erbn : P.r 1 13) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (ermn : P.r 12 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 42894169905066000 1 5 7 10 8 11 3 12 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf erfh erhk (P.rs erik) eril (P.rs erdl) erdm ermn (P.rs erbn))
theorem cybabmncdefjhgk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhj : P.b 7 9) (ebmn : P.b 12 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 18872638932215073 0 1 12 13 2 3 4 5 9 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbm ebmn (P.bs ebcn) ebcd ebde ebef ebfj (P.bs ebhj) (P.bs ebgh) ebgk (P.bs ebak))
theorem cybabmdclefjhgk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhj : P.b 7 9) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 963793538991393 0 1 12 3 2 11 4 5 9 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbm (P.bs ebdm) (P.bs ebcd) ebcl (P.bs ebel) ebef ebfj (P.bs ebhj) (P.bs ebgh) ebgk (P.bs ebak))
theorem cybabghifedcnjk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebjk : P.b 9 10) (ebjn : P.b 9 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 45049968933177633 0 1 6 7 8 5 4 3 2 13 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbg ebgh ebhi (P.bs ebfi) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcn (P.bs ebjn) ebjk (P.bs ebak))
theorem cybabjncdefghik (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebik : P.b 8 10) (ebjn : P.b 9 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 18027848896308513 0 1 9 13 2 3 4 5 6 7 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbj ebjn (P.bs ebcn) ebcd ebde ebef ebfg ebgh ebhi ebik (P.bs ebak))
theorem cybakhijbgfedcl (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbg : P.b 1 6) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (ebij : P.b 8 9) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 213666964810593 0 10 7 8 9 1 6 5 4 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebhk) ebhi ebij (P.bs ebbj) ebbg (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcl (P.bs ebal))
theorem cyrbdfhnjlik (erbd : P.r 1 3) (erbk : P.r 1 10) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhn : P.r 7 13) (erik : P.r 8 10) (eril : P.r 8 11) (erjl : P.r 9 11) (erjn : P.r 9 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 22651486797307920 1 3 5 7 13 9 11 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhn (P.rs erjn) erjl (P.rs eril) erik (P.rs erbk))
theorem cyrbkljhfdnm (erbk : P.r 1 10) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdn : P.r 3 13) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (ermn : P.r 12 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 38617323617153040 1 10 11 9 7 5 3 13 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbk erkl (P.rs erjl) (P.rs erhj) (P.rs erfh) (P.rs erdf) erdn (P.rs ermn) (P.rs erbm))
theorem cybabcdmnefghik (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdm : P.b 3 12) (ebef : P.b 4 5) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebik : P.b 8 10) (ebmn : P.b 12 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 28442216876163873 0 1 2 3 12 13 4 5 6 7 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdm ebmn (P.bs eben) ebef ebfg ebgh ebhi ebik (P.bs ebak))
theorem cyrbfhjlkdmn (erbf : P.r 1 5) (erbn : P.r 1 13) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (ermn : P.r 12 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 42879030145347600 1 5 7 9 11 10 3 12 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf erfh erhj erjl (P.rs erkl) (P.rs erdk) erdm ermn (P.rs erbn))
theorem cybabmncdefihgk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebmn : P.b 12 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 18872059111630113 0 1 12 13 2 3 4 5 8 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbm ebmn (P.bs ebcn) ebcd ebde ebef ebfi (P.bs ebhi) (P.bs ebgh) ebgk (P.bs ebak))
theorem cybabmdclefihgk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 963213718406433 0 1 12 3 2 11 4 5 8 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbm (P.bs ebdm) (P.bs ebcd) ebcl (P.bs ebel) ebef ebfi (P.bs ebhi) (P.bs ebgh) ebgk (P.bs ebak))
theorem cybabcdenifghjk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhj : P.b 7 9) (ebin : P.b 8 13) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 27035580726854433 0 1 2 3 4 13 8 5 6 7 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde eben (P.bs ebin) (P.bs ebfi) ebfg ebgh ebhj ebjk (P.bs ebak))
theorem cybakjihgfedcln (ebak : P.b 0 10) (eban : P.b 0 13) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebln : P.b 11 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 54239133387233793 0 10 9 8 7 6 5 4 3 2 11 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebjk) (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcl ebln (P.bs eban))
theorem fork0_13 (l : P.r 0 13 → False) (r : P.b 0 13 → False) : False :=
  (P.casesAt 0 13 (by decide) (by decide) (by decide)).elim l r
theorem cyrbkdfnhlgm (erbk : P.r 1 10) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdk : P.r 3 10) (erfn : P.r 5 13) (ergl : P.r 6 11) (ergm : P.r 6 12) (erhl : P.r 7 11) (erhn : P.r 7 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 25176619001851920 1 10 3 5 13 7 11 6 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbk (P.rs erdk) erdf erfn (P.rs erhn) erhl (P.rs ergl) ergm (P.rs erbm))
theorem cyrbkdfnglhm (erbk : P.r 1 10) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdk : P.r 3 10) (erfn : P.r 5 13) (ergl : P.r 6 11) (ergn : P.r 6 13) (erhl : P.r 7 11) (erhm : P.r 7 12) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 25176619505168400 1 10 3 5 13 6 11 7 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbk (P.rs erdk) erdf erfn (P.rs ergn) ergl (P.rs erhl) erhm (P.rs erbm))
theorem cyramglbkdfn (eram : P.r 0 12) (eran : P.r 0 13) (erbk : P.r 1 10) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdk : P.r 3 10) (erfn : P.r 5 13) (ergl : P.r 6 11) (ergm : P.r 6 12) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 41172312472449105 0 12 6 11 1 10 3 5 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl eram (P.rs ergm) ergl (P.rs erbl) erbk (P.rs erdk) erdf erfn (P.rs eran))
theorem cyrbjglinfdk (erbj : P.r 1 9) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdk : P.r 3 10) (erfn : P.r 5 13) (ergj : P.r 6 9) (ergl : P.r 6 11) (eril : P.r 8 11) (erin : P.r 8 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 27102021084545040 1 9 6 11 8 13 5 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbj (P.rs ergj) ergl (P.rs eril) erin (P.rs erfn) (P.rs erdf) erdk (P.rs erbk))
theorem cybabcdefgjihnk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebhn : P.b 7 13) (ebij : P.b 8 9) (ebkn : P.b 10 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 49553381259559713 0 1 2 3 4 5 6 9 8 7 13 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgj (P.bs ebij) (P.bs ebhi) ebhn (P.bs ebkn) (P.bs ebak))
theorem cybabjknhgfedcl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhn : P.b 7 13) (ebjk : P.b 9 10) (ebkn : P.b 10 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 22733710311402273 0 1 9 10 13 7 6 5 4 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbj ebjk ebkn (P.bs ebhn) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcl (P.bs ebal))
theorem cyrahljbkdfn (erah : P.r 0 7) (eran : P.r 0 13) (erbj : P.r 1 9) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdk : P.r 3 10) (erfn : P.r 5 13) (erhl : P.r 7 11) (erjl : P.r 9 11) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 40592045697429585 0 7 11 9 1 10 3 5 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl erah erhl (P.rs erjl) (P.rs erbj) erbk (P.rs erdk) erdf erfn (P.rs eran))
theorem cybabcdefgnkjih (ebab : P.b 0 1) (ebah : P.b 0 7) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkn : P.b 10 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 36039430408323873 0 1 2 3 4 5 6 13 10 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgn (P.bs ebkn) (P.bs ebjk) (P.bs ebij) (P.bs ebhi) (P.bs ebah))
theorem cybaknghijbcdel (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebel : P.b 4 11) (ebgh : P.b 6 7) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebkn : P.b 10 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 13724612354091393 0 10 13 6 7 8 9 1 2 3 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak ebkn (P.bs ebgn) ebgh ebhi ebij (P.bs ebbj) ebbc ebcd ebde ebel (P.bs ebal))
theorem cybabcdefghijkn (ebab : P.b 0 1) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkn : P.b 10 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 54056018277384993 0 1 2 3 4 5 6 7 8 9 10 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgh ebhi ebij ebjk ebkn (P.bs eban))
theorem fork10_13 (l : P.r 10 13 → False) (r : P.b 10 13 → False) : False :=
  (P.casesAt 10 13 (by decide) (by decide) (by decide)).elim l r
theorem cyrbfdkligcn (erbf : P.r 1 5) (erbn : P.r 1 13) (ercg : P.r 2 6) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdk : P.r 3 10) (ergi : P.r 6 8) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 40624781512423440 1 5 3 10 11 8 6 2 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf (P.rs erdf) erdk erkl (P.rs eril) (P.rs ergi) (P.rs ercg) ercn (P.rs erbn))
theorem cybakjihnfgcdel (ebak : P.b 0 10) (ebal : P.b 0 11) (ebcd : P.b 2 3) (ebcg : P.b 2 6) (ebde : P.b 3 4) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfn : P.b 5 13) (ebhi : P.b 7 8) (ebhn : P.b 7 13) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 27235127842810113 0 10 9 8 7 13 5 6 2 3 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebjk) (P.bs ebij) (P.bs ebhi) ebhn (P.bs ebfn) ebfg (P.bs ebcg) ebcd ebde ebel (P.bs ebal))
theorem cybabcdefnhgijk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfn : P.b 5 13) (ebgh : P.b 6 7) (ebgi : P.b 6 8) (ebhn : P.b 7 13) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 31539192700158753 0 1 2 3 4 5 13 7 6 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfn (P.bs ebhn) (P.bs ebgh) ebgi ebij ebjk (P.bs ebak))
theorem cyrbjlfdgnck (erbj : P.r 1 9) (erbk : P.r 1 10) (erck : P.r 2 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdg : P.r 3 6) (erfl : P.r 5 11) (ergn : P.r 6 13) (erjl : P.r 9 11) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 31588007098210320 1 9 11 5 3 6 13 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbj erjl (P.rs erfl) (P.rs erdf) erdg ergn (P.rs ercn) erck (P.rs erbk))
theorem cybaledckjihgfn (ebal : P.b 0 11) (eban : P.b 0 13) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfn : P.b 5 13) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 54085494961816833 0 11 4 3 2 10 9 8 7 6 5 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebal (P.bs ebel) (P.bs ebde) (P.bs ebcd) ebck (P.bs ebjk) (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) ebfn (P.bs eban))
theorem cybaledcbjihgfn (ebal : P.b 0 11) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfn : P.b 5 13) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 54078897892050273 0 11 4 3 2 1 9 8 7 6 5 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebal (P.bs ebel) (P.bs ebde) (P.bs ebcd) (P.bs ebbc) ebbj (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) ebfn (P.bs eban))
theorem cybakjihgdclefn (ebak : P.b 0 10) (eban : P.b 0 13) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfn : P.b 5 13) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 54203949019461633 0 10 9 8 7 6 3 2 11 4 5 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebjk) (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebdg) (P.bs ebcd) ebcl (P.bs ebel) ebef ebfn (P.bs eban))
theorem cyrbfjnglhdi (erbf : P.r 1 5) (erbi : P.r 1 8) (erdh : P.r 3 7) (erdi : P.r 3 8) (erfj : P.r 5 9) (ergl : P.r 6 11) (ergn : P.r 6 13) (erhl : P.r 7 11) (erjn : P.r 9 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 18120198403948560 1 5 9 13 6 11 7 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf erfj erjn (P.rs ergn) ergl (P.rs erhl) (P.rs erdh) erdi (P.rs erbi))
theorem cyrbhdflgcjn (erbh : P.r 1 7) (erbn : P.r 1 13) (ercg : P.r 2 6) (ercj : P.r 2 9) (erdf : P.r 3 5) (erdh : P.r 3 7) (erfl : P.r 5 11) (ergl : P.r 6 11) (erjn : P.r 9 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 40620907974113040 1 7 3 5 11 6 2 9 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbh (P.rs erdh) erdf erfl (P.rs ergl) (P.rs ercg) ercj erjn (P.rs erbn))
theorem cybaknfjihgcdel (ebak : P.b 0 10) (ebal : P.b 0 11) (ebcd : P.b 2 3) (ebcg : P.b 2 6) (ebde : P.b 3 4) (ebel : P.b 4 11) (ebfj : P.b 5 9) (ebfn : P.b 5 13) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebkn : P.b 10 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 13724475523311873 0 10 13 5 9 8 7 6 2 3 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak ebkn (P.bs ebfn) ebfj (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebcg) ebcd ebde ebel (P.bs ebal))
theorem cybaknfghijcdel (ebak : P.b 0 10) (ebal : P.b 0 11) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfn : P.b 5 13) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebkn : P.b 10 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 13724685657942273 0 10 13 5 6 7 8 9 2 3 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak ebkn (P.bs ebfn) ebfg ebgh ebhi ebij (P.bs ebcj) ebcd ebde ebel (P.bs ebal))
theorem cybabcdhijknfel (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdh : P.b 3 7) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfn : P.b 5 13) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkn : P.b 10 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 40752807131431713 0 1 2 3 7 8 9 10 13 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdh ebhi ebij ebjk ebkn (P.bs ebfn) (P.bs ebef) ebel (P.bs ebal))
theorem cybabhijknfedcl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbh : P.b 1 7) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfn : P.b 5 13) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkn : P.b 10 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 31743262285474593 0 1 7 8 9 10 13 5 4 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbh ebhi ebij ebjk ebkn (P.bs ebfn) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcl (P.bs ebal))
theorem cybabcledihgfnk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfn : P.b 5 13) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebkn : P.b 10 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 49623191158874913 0 1 2 11 4 3 8 7 6 5 13 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcl (P.bs ebel) (P.bs ebde) ebdi (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) ebfn (P.bs ebkn) (P.bs ebak))
theorem cybaknfghibcdel (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfn : P.b 5 13) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebkn : P.b 10 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 13724135902128513 0 10 13 5 6 7 8 1 2 3 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak ebkn (P.bs ebfn) ebfg ebgh ebhi (P.bs ebbi) ebbc ebcd ebde ebel (P.bs ebal))
theorem cybabcdefghijnk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjn : P.b 9 13) (ebkn : P.b 10 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 49553518161642273 0 1 2 3 4 5 6 7 8 9 13 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgh ebhi ebij ebjn (P.bs ebkn) (P.bs ebak))
theorem cybabcdefnghijk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfn : P.b 5 13) (ebgh : P.b 6 7) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 31539192951816993 0 1 2 3 4 5 13 6 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfn (P.bs ebgn) ebgh ebhi ebij ebjk (P.bs ebak))
theorem cybakjihgfncdel (ebak : P.b 0 10) (ebal : P.b 0 11) (ebcd : P.b 2 3) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfn : P.b 5 13) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 36242327063996673 0 10 9 8 7 6 5 13 2 3 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebjk) (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) ebfn (P.bs ebcn) ebcd ebde ebel (P.bs ebal))
theorem fork5_13 (l : P.r 5 13 → False) (r : P.b 5 13 → False) : False :=
  (P.casesAt 5 13 (by decide) (by decide) (by decide)).elim l r
theorem cyrbdfknilgj (erbd : P.r 1 3) (erbj : P.r 1 9) (erdf : P.r 3 5) (erfk : P.r 5 10) (ergj : P.r 6 9) (ergl : P.r 6 11) (eril : P.r 8 11) (erin : P.r 8 13) (erkn : P.r 10 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 22646185868140560 1 3 5 10 13 8 11 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfk erkn (P.rs erin) eril (P.rs ergl) ergj (P.rs erbj))
theorem cybabcdnhijgfel (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdn : P.b 3 13) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebhn : P.b 7 13) (ebij : P.b 8 9) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 22729685962801953 0 1 2 3 13 7 8 9 6 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdn (P.bs ebhn) ebhi ebij (P.bs ebgj) (P.bs ebfg) (P.bs ebef) ebel (P.bs ebal))
theorem cybakjbcdnhgfel (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebdn : P.b 3 13) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhn : P.b 7 13) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 31738711115523393 0 10 9 1 2 3 13 7 6 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebjk) (P.bs ebbj) ebbc ebcd ebdn (P.bs ebhn) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebel (P.bs ebal))
theorem cybabcdnhijkfel (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdn : P.b 3 13) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfk : P.b 5 10) (ebhi : P.b 7 8) (ebhn : P.b 7 13) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 22739581416456993 0 1 2 3 13 7 8 9 10 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdn (P.bs ebhn) ebhi ebij ebjk (P.bs ebfk) (P.bs ebef) ebel (P.bs ebal))
theorem cyrajlibkdfn (eraj : P.r 0 9) (eran : P.r 0 13) (erbi : P.r 1 8) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdk : P.r 3 10) (erfn : P.r 5 13) (eril : P.r 8 11) (erjl : P.r 9 11) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 40591924901474385 0 9 11 8 1 10 3 5 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl eraj erjl (P.rs eril) (P.rs erbi) erbk (P.rs erdk) erdf erfn (P.rs eran))
theorem cybajihgfelcdnk (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebdn : P.b 3 13) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebkn : P.b 10 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 49693679017240833 0 9 8 7 6 5 4 11 2 3 13 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebel (P.bs ebcl) ebcd ebdn (P.bs ebkn) (P.bs ebak))
theorem cybakndefghibcl (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdn : P.b 3 13) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebkn : P.b 10 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 13724145064168353 0 10 13 3 4 5 6 7 8 1 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak ebkn (P.bs ebdn) ebde ebef ebfg ebgh ebhi (P.bs ebbi) ebbc ebcl (P.bs ebal))
theorem cyrbfdklgnjh (erbf : P.r 1 5) (erbh : P.r 1 7) (erdf : P.r 3 5) (erdk : P.r 3 10) (ergl : P.r 6 11) (ergn : P.r 6 13) (erhj : P.r 7 9) (erjn : P.r 9 13) (erkl : P.r 10 11) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 31618108642832400 1 5 3 10 11 6 13 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf (P.rs erdf) erdk erkl (P.rs ergl) ergn (P.rs erjn) (P.rs erhj) (P.rs erbh))
theorem cybabclednfghjk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdn : P.b 3 13) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfn : P.b 5 13) (ebgh : P.b 6 7) (ebhj : P.b 7 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 31609519033639713 0 1 2 11 4 3 13 5 6 7 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcl (P.bs ebel) (P.bs ebde) ebdn (P.bs ebfn) ebfg ebgh ebhj ebjk (P.bs ebak))
theorem cybakjihbcdnfel (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbh : P.b 1 7) (ebcd : P.b 2 3) (ebdn : P.b 3 13) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfn : P.b 5 13) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 40745926593840993 0 10 9 8 7 1 2 3 13 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebjk) (P.bs ebij) (P.bs ebhi) (P.bs ebbh) ebbc ebcd ebdn (P.bs ebfn) (P.bs ebef) ebel (P.bs ebal))
theorem cybabcdnjihgfel (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdn : P.b 3 13) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjn : P.b 9 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 22729549060719393 0 1 2 3 13 9 8 7 6 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdn (P.bs ebjn) (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebel (P.bs ebal))
theorem cybabclednghijk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdn : P.b 3 13) (ebel : P.b 4 11) (ebgh : P.b 6 7) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 31609561689711393 0 1 2 11 4 3 13 6 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcl (P.bs ebel) (P.bs ebde) ebdn (P.bs ebgn) ebgh ebhi ebij ebjk (P.bs ebak))
theorem cybakjihgfelcdn (ebak : P.b 0 10) (eban : P.b 0 13) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebdn : P.b 3 13) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 54203949015153153 0 10 9 8 7 6 5 4 11 2 3 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebjk) (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebel (P.bs ebcl) ebcd ebdn (P.bs eban))
theorem fork3_13 (l : P.r 3 13 → False) (r : P.b 3 13 → False) : False :=
  (P.casesAt 3 13 (by decide) (by decide) (by decide)).elim l r
theorem cybabnhijgfedcl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebhn : P.b 7 13) (ebij : P.b 8 9) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 13722340106545953 0 1 13 7 8 9 6 5 4 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbn (P.bs ebhn) ebhi ebij (P.bs ebgj) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcl (P.bs ebal))
theorem cybakjbnhgfedcl (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbj : P.b 1 9) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhn : P.b 7 13) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 22731511288146753 0 10 9 1 13 7 6 5 4 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebjk) (P.bs ebbj) ebbn (P.bs ebhn) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcl (P.bs ebal))
theorem cybabnhijkfedcl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfk : P.b 5 10) (ebhi : P.b 7 8) (ebhn : P.b 7 13) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 13730036570499873 0 1 13 7 8 9 10 5 4 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbn (P.bs ebhn) ebhi ebij ebjk (P.bs ebfk) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcl (P.bs ebal))
theorem cybajihgfedcbnk (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebkn : P.b 10 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 49552941528877473 0 9 8 7 6 5 4 3 2 1 13 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) (P.bs ebbc) ebbn (P.bs ebkn) (P.bs ebak))
theorem cybaknbihgfedcl (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbi : P.b 1 8) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebkn : P.b 10 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 13724127349812033 0 10 13 1 8 7 6 5 4 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak ebkn (P.bs ebbn) ebbi (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcl (P.bs ebal))
theorem cybakjhgfnbcdel (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfn : P.b 5 13) (ebgh : P.b 6 7) (ebhj : P.b 7 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 31738709970495873 0 10 9 7 6 5 13 1 2 3 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebjk) (P.bs ebhj) (P.bs ebgh) (P.bs ebfg) ebfn (P.bs ebbn) ebbc ebcd ebde ebel (P.bs ebal))
theorem cybakjihbnfedcl (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbh : P.b 1 7) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfn : P.b 5 13) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 31738727336880993 0 10 9 8 7 1 13 5 4 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebjk) (P.bs ebij) (P.bs ebhi) (P.bs ebbh) ebbn (P.bs ebfn) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcl (P.bs ebal))
theorem cybabnjihgfedcl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjn : P.b 9 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 13722203204463393 0 1 13 9 8 7 6 5 4 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbn (P.bs ebjn) (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcl (P.bs ebal))
theorem cybakjihgnbcdel (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebel : P.b 4 11) (ebgh : P.b 6 7) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 31738727429286273 0 10 9 8 7 6 13 1 2 3 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebjk) (P.bs ebij) (P.bs ebhi) (P.bs ebgh) ebgn (P.bs ebbn) ebbc ebcd ebde ebel (P.bs ebal))
theorem cybakjihgfedcbn (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 54045619340745393 0 10 9 8 7 6 5 4 3 2 1 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebjk) (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) (P.bs ebbc) ebbn (P.bs eban))
theorem fork1_13 (l : P.r 1 13 → False) (r : P.b 1 13 → False) : False :=
  (P.casesAt 1 13 (by decide) (by decide) (by decide)).elim l r
theorem cyrahlikfdbn (erah : P.r 0 7) (eran : P.r 0 13) (erbd : P.r 1 3) (erbn : P.r 1 13) (erdf : P.r 3 5) (erfk : P.r 5 10) (erhl : P.r 7 11) (erik : P.r 8 10) (eril : P.r 8 11) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 40590688485666945 0 7 11 8 10 5 3 1 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl erah erhl (P.rs eril) erik (P.rs erfk) (P.rs erdf) (P.rs erbd) erbn (P.rs eran))
theorem cyradbfkilgn (erad : P.r 0 3) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfk : P.r 5 10) (ergl : P.r 6 11) (ergn : P.r 6 13) (erik : P.r 8 10) (eril : P.r 8 11) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 40661065415008305 0 3 1 5 10 8 11 6 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl erad (P.rs erbd) erbf erfk (P.rs erik) eril (P.rs ergl) ergn (P.rs eran))
theorem cyraibdfklgn (erai : P.r 0 8) (eran : P.r 0 13) (erbd : P.r 1 3) (erbi : P.r 1 8) (erdf : P.r 3 5) (erfk : P.r 5 10) (ergl : P.r 6 11) (ergn : P.r 6 13) (erkl : P.r 10 11) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 40662147747823665 0 8 1 3 5 10 11 6 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl erai (P.rs erbi) erbd erdf erfk erkl (P.rs ergl) ergn (P.rs eran))
theorem cyrafbdiklgn (eraf : P.r 0 5) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdi : P.r 3 8) (ergl : P.r 6 11) (ergn : P.r 6 13) (erik : P.r 8 10) (erkl : P.r 10 11) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 40662160629579825 0 5 1 3 8 10 11 6 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl eraf (P.rs erbf) erbd erdi erik erkl (P.rs ergl) ergn (P.rs eran))
theorem cyrbdhlgnikf (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (erfk : P.r 5 10) (ergl : P.r 6 11) (ergn : P.r 6 13) (erhl : P.r 7 11) (erik : P.r 8 10) (erin : P.r 8 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 27100793564831760 1 3 7 11 6 13 8 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdh erhl (P.rs ergl) ergn (P.rs erin) erik (P.rs erfk) (P.rs erbf))
theorem cyrbfikdgnhl (erbf : P.r 1 5) (erbl : P.r 1 11) (erdg : P.r 3 6) (erdk : P.r 3 10) (erfi : P.r 5 8) (ergn : P.r 6 13) (erhl : P.r 7 11) (erhn : P.r 7 13) (erik : P.r 8 10) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 31687940247670800 1 5 8 10 3 6 13 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf erfi erik (P.rs erdk) erdg ergn (P.rs erhn) erhl (P.rs erbl))
theorem cyrbdfignlhk (erbd : P.r 1 3) (erbk : P.r 1 10) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergn : P.r 6 13) (erhk : P.r 7 10) (erhl : P.r 7 11) (erln : P.r 11 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 27154658085576720 1 3 5 8 6 13 11 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfi (P.rs ergi) ergn (P.rs erln) (P.rs erhl) erhk (P.rs erbk))
theorem cyrbhldfigkn (erbh : P.r 1 7) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdl : P.r 3 11) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erhl : P.r 7 11) (erkn : P.r 10 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 40593995726864400 1 7 11 3 5 8 6 10 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbh erhl (P.rs erdl) erdf erfi (P.rs ergi) ergk erkn (P.rs erbn))
theorem cyrbfhldgikn (erbf : P.r 1 5) (erbn : P.r 1 13) (erdg : P.r 3 6) (erdl : P.r 3 11) (erfh : P.r 5 7) (ergi : P.r 6 8) (erhl : P.r 7 11) (erik : P.r 8 10) (erkn : P.r 10 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 40611592456392720 1 5 7 11 3 6 8 10 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf erfh erhl (P.rs erdl) erdg ergi erik erkn (P.rs erbn))
theorem cyrbdfkglnci (erbd : P.r 1 3) (erbi : P.r 1 8) (erci : P.r 2 8) (ercn : P.r 2 13) (erdf : P.r 3 5) (erfk : P.r 5 10) (ergk : P.r 6 10) (ergl : P.r 6 11) (erln : P.r 11 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 31635187296118800 1 3 5 10 6 11 13 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfk (P.rs ergk) ergl erln (P.rs ercn) erci (P.rs erbi))
theorem cyrbdfiklncg (erbd : P.r 1 3) (erbg : P.r 1 6) (ercg : P.r 2 6) (ercn : P.r 2 13) (erdf : P.r 3 5) (erfi : P.r 5 8) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 31636265400018960 1 3 5 8 10 11 13 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfi erik erkl erln (P.rs ercn) ercg (P.rs erbg))
theorem cyrbdfkglnei (erbd : P.r 1 3) (erbi : P.r 1 8) (erdf : P.r 3 5) (erei : P.r 4 8) (eren : P.r 4 13) (erfk : P.r 5 10) (ergk : P.r 6 10) (ergl : P.r 6 11) (erln : P.r 11 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 31635187296641040 1 3 5 10 6 11 13 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfk (P.rs ergk) ergl erln (P.rs eren) erei (P.rs erbi))
theorem cyrbdfiklneg (erbd : P.r 1 3) (erbg : P.r 1 6) (erdf : P.r 3 5) (ereg : P.r 4 6) (eren : P.r 4 13) (erfi : P.r 5 8) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 31636265400541200 1 3 5 8 10 11 13 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfi erik erkl erln (P.rs eren) ereg (P.rs erbg))
theorem cyrbdfiklnjg (erbd : P.r 1 3) (erbg : P.r 1 6) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergj : P.r 6 9) (erik : P.r 8 10) (erjn : P.r 9 13) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 31636815155830800 1 3 5 8 10 11 13 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfi erik erkl erln (P.rs erjn) (P.rs ergj) (P.rs erbg))
theorem cybabcfeijghnmd (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbc : P.b 1 2) (ebcf : P.b 2 5) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebei : P.b 4 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhn : P.b 7 13) (ebij : P.b 8 9) (ebmn : P.b 12 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 48132730378371873 0 1 2 5 4 8 9 6 7 13 12 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcf (P.bs ebef) ebei ebij (P.bs ebgj) ebgh ebhn (P.bs ebmn) (P.bs ebdm) (P.bs ebad))
theorem cybabmnhgjiefcd (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebef : P.b 4 5) (ebei : P.b 4 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhn : P.b 7 13) (ebij : P.b 8 9) (ebmn : P.b 12 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 18859340289657633 0 1 12 13 7 6 9 8 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbm ebmn (P.bs ebhn) (P.bs ebgh) ebgj (P.bs ebij) (P.bs ebei) ebef (P.bs ebcf) ebcd (P.bs ebad))
theorem cybabmdcijkhgef (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebci : P.b 2 8) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebeg : P.b 4 6) (ebgh : P.b 6 7) (ebhk : P.b 7 10) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 853730426307873 0 1 12 3 2 8 9 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbm (P.bs ebdm) (P.bs ebcd) ebci ebij ebjk (P.bs ebhk) (P.bs ebgh) (P.bs ebeg) ebef (P.bs ebaf))
theorem cyrbdflngkmi (erbd : P.r 1 3) (erbi : P.r 1 8) (erdf : P.r 3 5) (erfl : P.r 5 11) (ergk : P.r 6 10) (ergn : P.r 6 13) (erim : P.r 8 12) (erkm : P.r 10 12) (erln : P.r 11 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 24847902034632720 1 3 5 11 13 6 10 12 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfl erln (P.rs ergn) ergk erkm (P.rs erim) (P.rs erbi))
theorem cyrbdfkglnmi (erbd : P.r 1 3) (erbi : P.r 1 8) (erdf : P.r 3 5) (erfk : P.r 5 10) (ergk : P.r 6 10) (ergl : P.r 6 11) (erim : P.r 8 12) (erln : P.r 11 13) (ermn : P.r 12 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 33886987109802000 1 3 5 10 6 11 13 12 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfk (P.rs ergk) ergl erln (P.rs ermn) (P.rs erim) (P.rs erbi))
theorem cybabcljiedhnmk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdh : P.b 3 7) (ebei : P.b 4 8) (ebhn : P.b 7 13) (ebij : P.b 8 9) (ebjl : P.b 9 11) (ebkm : P.b 10 12) (ebmn : P.b 12 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 48216155684832033 0 1 2 11 9 8 4 3 7 13 12 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcl (P.bs ebjl) (P.bs ebij) (P.bs ebei) (P.bs ebde) ebdh ebhn (P.bs ebmn) (P.bs ebkm) (P.bs ebak))
theorem cybabcljkedhnmi (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdh : P.b 3 7) (ebek : P.b 4 10) (ebhn : P.b 7 13) (ebim : P.b 8 12) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (ebmn : P.b 12 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 48209584384869153 0 1 2 11 9 10 4 3 7 13 12 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcl (P.bs ebjl) ebjk (P.bs ebek) (P.bs ebde) ebdh ebhn (P.bs ebmn) (P.bs ebim) (P.bs ebai))
theorem cybabedhnjlckmi (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbe : P.b 1 4) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdh : P.b 3 7) (ebhn : P.b 7 13) (ebim : P.b 8 12) (ebjl : P.b 9 11) (ebjn : P.b 9 13) (ebkm : P.b 10 12) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 30270089031010593 0 1 4 3 7 13 9 11 2 10 12 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbe (P.bs ebde) ebdh ebhn (P.bs ebjn) ebjl (P.bs ebcl) ebck ebkm (P.bs ebim) (P.bs ebai))
theorem fork8_12 (l : P.r 8 12 → False) (r : P.b 8 12 → False) : False :=
  (P.casesAt 8 12 (by decide) (by decide) (by decide)).elim l r
theorem cybabhneljgcfmd (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbh : P.b 1 7) (ebcf : P.b 2 5) (ebcg : P.b 2 6) (ebdm : P.b 3 12) (ebel : P.b 4 11) (eben : P.b 4 13) (ebfm : P.b 5 12) (ebgj : P.b 6 9) (ebhn : P.b 7 13) (ebjl : P.b 9 11) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 21216658356291873 0 1 7 13 4 11 9 6 2 5 12 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbh ebhn (P.bs eben) ebel (P.bs ebjl) (P.bs ebgj) (P.bs ebcg) ebcf ebfm (P.bs ebdm) (P.bs ebad))
theorem cybabhijkcfmned (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbh : P.b 1 7) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebde : P.b 3 4) (eben : P.b 4 13) (ebfm : P.b 5 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebmn : P.b 12 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 47576229725587233 0 1 7 8 9 10 2 5 12 13 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbh ebhi ebij ebjk (P.bs ebck) ebcf ebfm ebmn (P.bs eben) (P.bs ebde) (P.bs ebad))
theorem cybadmnefcbhijk (ebad : P.b 0 3) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbh : P.b 1 7) (ebcf : P.b 2 5) (ebdm : P.b 3 12) (ebef : P.b 4 5) (eben : P.b 4 13) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebmn : P.b 12 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 18872818865612673 0 3 12 13 4 5 2 1 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebad ebdm ebmn (P.bs eben) ebef (P.bs ebcf) (P.bs ebbc) ebbh ebhi ebij ebjk (P.bs ebak))
theorem cybabhijnelcfmd (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbh : P.b 1 7) (ebcf : P.b 2 5) (ebcl : P.b 2 11) (ebdm : P.b 3 12) (ebel : P.b 4 11) (eben : P.b 4 13) (ebfm : P.b 5 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjn : P.b 9 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 30258921589950753 0 1 7 8 9 13 4 11 2 5 12 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbh ebhi ebij ebjn (P.bs eben) ebel (P.bs ebcl) ebcf ebfm (P.bs ebdm) (P.bs ebad))
theorem cybabmncdefhijk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfh : P.b 5 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebmn : P.b 12 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 18872818867856673 0 1 12 13 2 3 4 5 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbm ebmn (P.bs ebcn) ebcd ebde ebef ebfh ebhi ebij ebjk (P.bs ebak))
theorem cybabcnmdefhijk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebfh : P.b 5 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebmn : P.b 12 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 19435768821277473 0 1 2 13 12 3 4 5 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcn (P.bs ebmn) (P.bs ebdm) ebde ebef ebfh ebhi ebij ebjk (P.bs ebak))
theorem cybabmdclefhkji (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfh : P.b 5 7) (ebhk : P.b 7 10) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 961783041312033 0 1 12 3 2 11 4 5 7 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbm (P.bs ebdm) (P.bs ebcd) ebcl (P.bs ebel) ebef ebfh ebhk (P.bs ebjk) (P.bs ebij) (P.bs ebai))
theorem cybabgfelcdhijk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebdh : P.b 3 7) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 119548590524193 0 1 6 5 4 11 2 3 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbg (P.bs ebfg) (P.bs ebef) ebel (P.bs ebcl) ebcd ebdh ebhi ebij ebjk (P.bs ebak))
theorem cybabcljihdefgk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdh : P.b 3 7) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjl : P.b 9 11) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 83934325605153 0 1 2 11 9 8 7 3 4 5 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcl (P.bs ebjl) (P.bs ebij) (P.bs ebhi) (P.bs ebdh) ebde ebef ebfg ebgk (P.bs ebak))
theorem cybabcdhigfeljk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdh : P.b 3 7) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgi : P.b 6 8) (ebhi : P.b 7 8) (ebjk : P.b 9 10) (ebjl : P.b 9 11) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 189899152638753 0 1 2 3 7 8 6 5 4 11 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdh ebhi (P.bs ebgi) (P.bs ebfg) (P.bs ebef) ebel (P.bs ebjl) ebjk (P.bs ebak))
theorem cybabcdefghnlji (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhn : P.b 7 13) (ebij : P.b 8 9) (ebjl : P.b 9 11) (ebln : P.b 11 13) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 40709128232190753 0 1 2 3 4 5 6 7 13 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgh ebhn (P.bs ebln) (P.bs ebjl) (P.bs ebij) (P.bs ebai))
theorem cybabclefgdhijk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcl : P.b 2 11) (ebdg : P.b 3 6) (ebdh : P.b 3 7) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 84364287640353 0 1 2 11 4 5 6 3 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcl (P.bs ebel) ebef ebfg (P.bs ebdg) ebdh ebhi ebij ebjk (P.bs ebak))
theorem cybabcledhgfijk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdh : P.b 3 7) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  P.nb (fast12 (n:=14) (E:=P.b) 84363770684193 0 1 2 11 4 3 7 6 5 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcl (P.bs ebel) (P.bs ebde) ebdh (P.bs ebgh) (P.bs ebfg) ebfi ebij ebjk (P.bs ebak))
theorem cyradbfkilhn (erad : P.r 0 3) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfk : P.r 5 10) (erhl : P.r 7 11) (erhn : P.r 7 13) (erik : P.r 8 10) (eril : P.r 8 11) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 40661067428274225 0 3 1 5 10 8 11 7 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl erad (P.rs erbd) erbf erfk (P.rs erik) eril (P.rs erhl) erhn (P.rs eran))
theorem cyraibdfklhn (erai : P.r 0 8) (eran : P.r 0 13) (erbd : P.r 1 3) (erbi : P.r 1 8) (erdf : P.r 3 5) (erfk : P.r 5 10) (erhl : P.r 7 11) (erhn : P.r 7 13) (erkl : P.r 10 11) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 40662149761089585 0 8 1 3 5 10 11 7 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl erai (P.rs erbi) erbd erdf erfk erkl (P.rs erhl) erhn (P.rs eran))
theorem cyrafbdiklhn (eraf : P.r 0 5) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdi : P.r 3 8) (erhl : P.r 7 11) (erhn : P.r 7 13) (erik : P.r 8 10) (erkl : P.r 10 11) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 40662162642845745 0 5 1 3 8 10 11 7 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl eraf (P.rs erbf) erbd erdi erik erkl (P.rs erhl) erhn (P.rs eran))
theorem cyrbdglhnikf (erbd : P.r 1 3) (erbf : P.r 1 5) (erdg : P.r 3 6) (erfk : P.r 5 10) (ergl : P.r 6 11) (erhl : P.r 7 11) (erhn : P.r 7 13) (erik : P.r 8 10) (erin : P.r 8 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 27100794068148240 1 3 6 11 7 13 8 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdg ergl (P.rs erhl) erhn (P.rs erin) erik (P.rs erfk) (P.rs erbf))
theorem cyrbdfknhlgi (erbd : P.r 1 3) (erbi : P.r 1 8) (erdf : P.r 3 5) (erfk : P.r 5 10) (ergi : P.r 6 8) (ergl : P.r 6 11) (erhl : P.r 7 11) (erhn : P.r 7 13) (erkn : P.r 10 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 22645581888364560 1 3 5 10 13 7 11 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfk erkn (P.rs erhn) erhl (P.rs ergl) ergi (P.rs erbi))
theorem cyrbdfinhlgk (erbd : P.r 1 3) (erbk : P.r 1 10) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (erhl : P.r 7 11) (erhn : P.r 7 13) (erin : P.r 8 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 22651057971666960 1 3 5 8 13 7 11 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfi erin (P.rs erhn) erhl (P.rs ergl) ergk (P.rs erbk))
theorem cyrbdfiknhlg (erbd : P.r 1 3) (erbg : P.r 1 6) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergl : P.r 6 11) (erhl : P.r 7 11) (erhn : P.r 7 13) (erik : P.r 8 10) (erkn : P.r 10 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 27167852023783440 1 3 5 8 10 13 7 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfi erik erkn (P.rs erhn) erhl (P.rs ergl) (P.rs erbg))
theorem cyrbdfhklnci (erbd : P.r 1 3) (erbi : P.r 1 8) (erci : P.r 2 8) (ercn : P.r 2 13) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhk : P.r 7 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  P.nr (fast9 (n:=14) (E:=P.r) 31636287797602320 1 3 5 7 10 11 13 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhk erkl erln (P.rs ercn) erci (P.rs erbi))
end WildCycles.Ring.G11
