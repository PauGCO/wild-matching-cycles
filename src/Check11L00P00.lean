import Check11Rules
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Ring.G11
variable (P : Panel 11)
theorem piece4 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdk : P.r 3 10) (ergl : P.r 6 11) (ergn : P.r 6 13) (erhl : P.r 7 11) (erhn : P.r 7 13) (erkn : P.r 10 13) : False :=
  fork6_12 P
    (fun ergm => cyrbfdknhlgm P erbf erbm erdf erdk ergl ergm erhl erhn erkn)
    (fun ebgm => fork7_12 P
    (fun erhm => cyrbfdknglhm P erbf erbm erdf erdk ergl ergn erhl erhm erkn)
    (fun ebhm => cybabcdefgmhijk P ebab ebak ebbc ebcd ebde ebef ebfg ebgm ebhi ebhm ebij ebjk))
theorem piece9 (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbf : P.r 1 5) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdk : P.r 3 10) (ergl : P.r 6 11) (erkn : P.r 10 13) : False :=
  fork0_12 P
    (fun eram => fork6_12 P
    (fun ergm => cyramglbfdkn P eram eran erbf erbl erdf erdk ergl ergm erkn)
    (fun ebgm => cybakjihgmbcdel P ebak ebal ebbc ebbm ebcd ebde ebel ebgh ebgm ebhi ebij ebjk))
    (fun ebam => cybakjihgfedcbm P ebak ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi ebij ebjk)
theorem piece92 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbh : P.b 1 7) (ebcf : P.b 2 5) (ebci : P.b 2 8) (ebde : P.b 3 4) (eben : P.b 4 13) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbn : P.r 1 13) (erdg : P.r 3 6) (erdm : P.r 3 12) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork5_12 P
    (fun erfm => cyrbfmdgikln P erbf erbn erdg erdm erfm ergi erik erkl erln)
    (fun ebfm => fork12_13 P
    (fun ermn => cyrbdmnlkgif P erbd erbf erdm erfi ergi ergk erkl erln ermn)
    (fun ebmn => cybabhgjicfmned P ebab ebad ebbh ebcf ebci ebde eben ebfm ebgh ebgj ebij ebmn))
theorem piece97 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebbh : P.b 1 7) (ebcf : P.b 2 5) (ebcl : P.b 2 11) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebel : P.b 4 11) (eben : P.b 4 13) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebij : P.b 8 9) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdg : P.r 3 6) (ergi : P.r 6 8) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork5_12 P
    (fun erfm => fork12_13 P
    (fun ermn => cyrbdgiklnmf P erbd erbf erdg erfm ergi erik erkl erln ermn)
    (fun ebmn => cybadmnefcbhgji P ebad ebai ebbc ebbh ebcf ebdm ebef eben ebgh ebgj ebij ebmn))
    (fun ebfm => cybabhgjnelcfmd P ebab ebad ebbh ebcf ebcl ebdm ebel eben ebfm ebgh ebgj ebjn)
theorem piece142 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbg : P.b 1 6) (ebcf : P.b 2 5) (ebcj : P.b 2 9) (ebde : P.b 3 4) (eben : P.b 4 13) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfn : P.r 5 13) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork5_12 P
    (fun erfm => cyrbdmfnlikh P erbd erbh erdm erfm erfn erhk erik eril erln)
    (fun ebfm => fork12_13 P
    (fun ermn => cyrbdmnlikhf P erbd erbf erdm erfh erhk erik eril erln ermn)
    (fun ebmn => cybabghijcfmned P ebab ebad ebbg ebcf ebcj ebde eben ebfm ebgh ebhi ebij ebmn))
theorem piece147 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebcj : P.b 2 9) (ebcl : P.b 2 11) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebel : P.b 4 11) (eben : P.b 4 13) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhj : P.b 7 9) (ebij : P.b 8 9) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork5_12 P
    (fun erfm => fork12_13 P
    (fun ermn => cyrbdhkilnmf P erbd erbf erdh erfm erhk erik eril erln ermn)
    (fun ebmn => cybabghijcdmnef P ebab ebaf ebbg ebcd ebcj ebdm ebef eben ebgh ebhi ebij ebmn))
    (fun ebfm => cybabghjnelcfmd P ebab ebad ebbg ebcf ebcl ebdm ebel eben ebfm ebgh ebhj ebjn)
theorem piece180 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbg : P.b 1 6) (ebcf : P.b 2 5) (ebcj : P.b 2 9) (ebde : P.b 3 4) (eben : P.b 4 13) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfk : P.r 5 10) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork5_12 P
    (fun erfm => cyrbdmfknljh P erbd erbh erdm erfk erfm erhj erjl erkn erln)
    (fun ebfm => fork12_13 P
    (fun ermn => cyrbdmnkljhf P erbd erbf erdm erfh erhj erjl erkl erkn ermn)
    (fun ebmn => cybabghijcfmned P ebab ebad ebbg ebcf ebcj ebde eben ebfm ebgh ebhi ebij ebmn))
theorem piece184 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebcj : P.b 2 9) (ebcl : P.b 2 11) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebel : P.b 4 11) (eben : P.b 4 13) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebin : P.b 8 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork5_12 P
    (fun erfm => fork12_13 P
    (fun ermn => cyrbdhjlknmf P erbd erbf erdh erfm erhj erjl erkl erkn ermn)
    (fun ebmn => cybabghijcdmnef P ebab ebaf ebbg ebcd ebcj ebdm ebef eben ebgh ebhi ebij ebmn))
    (fun ebfm => cybabghinelcfmd P ebab ebad ebbg ebcf ebcl ebdm ebel eben ebfm ebgh ebhi ebin)
theorem piece291 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdk : P.r 3 10) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfhjlnkdm P erbf erbm erdk erdm erfh erhj erjl erkn erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdfhjlknm P erbd erbm erdf erfh erhj erjl erkl erkn ermn)
    (fun ebmn => cybabcnmdejihgf P ebab ebaf ebbc ebcn ebde ebdm ebej ebfg ebgh ebhi ebij ebmn))
theorem piece324 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebcd : P.b 2 3) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdm : P.r 3 12) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork1_12 P
    (fun erbm => cyrbmdfigkln P erbm erbn erdf erdm erfi ergi ergk erkl erln)
    (fun ebbm => fork12_13 P
    (fun ermn => cyrbdmnlkgif P erbd erbf erdm erfi ergi ergk erkl erln ermn)
    (fun ebmn => cybabmncdefghij P ebab ebaj ebbm ebcd ebcn ebde ebef ebfg ebgh ebhi ebij ebmn))
theorem piece328 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (erbd : P.r 1 3) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork1_12 P
    (fun erbm => fork12_13 P
    (fun ermn => cyrbdfigklnm P erbd erbm erdf erfi ergi ergk erkl erln ermn)
    (fun ebmn => cybabcnmdefghij P ebab ebaj ebbc ebcn ebde ebdm ebef ebfg ebgh ebhi ebij ebmn))
    (fun ebbm => cybabmdclefghij P ebab ebaj ebbm ebcd ebcl ebdm ebef ebel ebfg ebgh ebhi ebij)
theorem piece347 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebcd : P.b 2 3) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdm : P.r 3 12) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork1_12 P
    (fun erbm => cyrbmdfhkiln P erbm erbn erdf erdm erfh erhk erik eril erln)
    (fun ebbm => fork12_13 P
    (fun ermn => cyrbdmnlikhf P erbd erbf erdm erfh erhk erik eril erln ermn)
    (fun ebmn => cybabmncdefghij P ebab ebaj ebbm ebcd ebcn ebde ebef ebfg ebgh ebhi ebij ebmn))
theorem piece363 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebcd : P.b 2 3) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdm : P.r 3 12) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork1_12 P
    (fun erbm => cyrbknljhfdm P erbk erbm erdf erdm erfh erhj erjl erkn erln)
    (fun ebbm => fork12_13 P
    (fun ermn => cyrbdmnkljhf P erbd erbf erdm erfh erhj erjl erkl erkn ermn)
    (fun ebmn => cybabmncdefghij P ebab ebaj ebbm ebcd ebcn ebde ebef ebfg ebgh ebhi ebij ebmn))
theorem piece446 (ebab : P.b 0 1) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdg : P.b 3 6) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfj : P.b 5 9) (ebhj : P.b 7 9) (erbd : P.r 1 3) (erbm : P.r 1 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erln : P.r 11 13) : False :=
  fork10_12 P
    (fun erkm => cyrbdfhlnikm P erbd erbm erdf erfh erhl erik erin erkm erln)
    (fun ebkm => fork12_13 P
    (fun ermn => cyrbdfhkilnm P erbd erbm erdf erfh erhk erik eril erln ermn)
    (fun ebmn => cybabcdgfjhekmn P ebab eban ebbc ebcd ebdg ebeh ebek ebfg ebfj ebhj ebkm ebmn))
theorem piece451 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (eban : P.b 0 13) (ebbe : P.b 1 4) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebdg : P.b 3 6) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfj : P.b 5 9) (ebhj : P.b 7 9) (erbd : P.r 1 3) (erbk : P.r 1 10) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhl : P.r 7 11) (eril : P.r 8 11) (erin : P.r 8 13) : False :=
  fork10_12 P
    (fun erkm => fork12_13 P
    (fun ermn => cyrbdfhlinmk P erbd erbk erdf erfh erhl eril erin erkm ermn)
    (fun ebmn => cybakcdgfjhebmn P ebak eban ebbe ebbm ebcd ebck ebdg ebeh ebfg ebfj ebhj ebmn))
    (fun ebkm => cybabmkehjfgdcl P ebab ebal ebbm ebcd ebcl ebdg ebeh ebek ebfg ebfj ebhj ebkm)
theorem piece763 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebef : P.b 4 5) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebik : P.b 8 10) (erbf : P.r 1 5) (erbk : P.r 1 10) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdk : P.r 3 10) (erdn : P.r 3 13) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfhjlnkdm P erbf erbm erdk erdm erfh erhj erjl erkn erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbkljhfdnm P erbk erbm erdf erdn erfh erhj erjl erkl ermn)
    (fun ebmn => cybabcdmnefghik P ebab ebak ebbc ebcd ebdm ebef eben ebfg ebgh ebhi ebik ebmn))
theorem piece947 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbh : P.b 1 7) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebde : P.b 3 4) (eben : P.b 4 13) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbn : P.r 1 13) (erdg : P.r 3 6) (erdm : P.r 3 12) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork5_12 P
    (fun erfm => cyrbfmdgikln P erbf erbn erdg erdm erfm ergi erik erkl erln)
    (fun ebfm => fork12_13 P
    (fun ermn => cyrbdmnlkgif P erbd erbf erdm erfi ergi ergk erkl erln ermn)
    (fun ebmn => cybabhijkcfmned P ebab ebad ebbh ebcf ebck ebde eben ebfm ebhi ebij ebjk ebmn))
theorem piece951 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbh : P.b 1 7) (ebcf : P.b 2 5) (ebcl : P.b 2 11) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebel : P.b 4 11) (eben : P.b 4 13) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdg : P.r 3 6) (ergi : P.r 6 8) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork5_12 P
    (fun erfm => fork12_13 P
    (fun ermn => cyrbdgiklnmf P erbd erbf erdg erfm ergi erik erkl erln ermn)
    (fun ebmn => cybadmnefcbhijk P ebad ebak ebbc ebbh ebcf ebdm ebef eben ebhi ebij ebjk ebmn))
    (fun ebfm => cybabhijnelcfmd P ebab ebad ebbh ebcf ebcl ebdm ebel eben ebfm ebhi ebij ebjn)
theorem piece1028 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbg : P.b 1 6) (ebcf : P.b 2 5) (ebci : P.b 2 8) (ebde : P.b 3 4) (eben : P.b 4 13) (ebgh : P.b 6 7) (ebhj : P.b 7 9) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfn : P.r 5 13) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork5_12 P
    (fun erfm => cyrbdmfnlikh P erbd erbh erdm erfm erfn erhk erik eril erln)
    (fun ebfm => fork12_13 P
    (fun ermn => cyrbdmnlikhf P erbd erbf erdm erfh erhk erik eril erln ermn)
    (fun ebmn => cybabghjicfmned P ebab ebad ebbg ebcf ebci ebde eben ebfm ebgh ebhj ebij ebmn))
theorem piece1037 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbg : P.b 1 6) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebde : P.b 3 4) (eben : P.b 4 13) (ebgi : P.b 6 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfn : P.r 5 13) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork5_12 P
    (fun erfm => cyrbdmfnlikh P erbd erbh erdm erfm erfn erhk erik eril erln)
    (fun ebfm => fork12_13 P
    (fun ermn => cyrbdmnlikhf P erbd erbf erdm erfh erhk erik eril erln ermn)
    (fun ebmn => cybabgijkcfmned P ebab ebad ebbg ebcf ebck ebde eben ebfm ebgi ebij ebjk ebmn))
theorem piece1041 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebel : P.b 4 11) (eben : P.b 4 13) (ebgi : P.b 6 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork5_12 P
    (fun erfm => fork12_13 P
    (fun ermn => cyrbdhkilnmf P erbd erbf erdh erfm erhk erik eril erln ermn)
    (fun ebmn => cybabgijkcdmnef P ebab ebaf ebbg ebcd ebck ebdm ebef eben ebgi ebij ebjk ebmn))
    (fun ebfm => cybabgijnelcfmd P ebab ebad ebbg ebcf ebcl ebdm ebel eben ebfm ebgi ebij ebjn)
theorem piece1051 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebcd : P.b 2 3) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgi : P.b 6 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdm : P.r 3 12) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork1_12 P
    (fun erbm => cyrbmdfhkiln P erbm erbn erdf erdm erfh erhk erik eril erln)
    (fun ebbm => fork12_13 P
    (fun ermn => cyrbdmnlikhf P erbd erbf erdm erfh erhk erik eril erln ermn)
    (fun ebmn => cybabmncdefgijk P ebab ebak ebbm ebcd ebcn ebde ebef ebfg ebgi ebij ebjk ebmn))
theorem piece1103 (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdh : P.b 3 7) (ebek : P.b 4 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbk : P.r 1 10) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdk : P.r 3 10) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergl : P.r 6 11) (erkm : P.r 10 12) (erln : P.r 11 13) : False :=
  fork1_12 P
    (fun erbm => cyrbmkdfigln P erbm erbn erdf erdk erfi ergi ergl erkm erln)
    (fun ebbm => fork12_13 P
    (fun ermn => cyrbdfiglnmk P erbd erbk erdf erfi ergi ergl erkm erln ermn)
    (fun ebmn => cybakedhijlcbmn P ebak eban ebbc ebbm ebcl ebde ebdh ebek ebhi ebij ebjl ebmn))
theorem piece1166 (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebgi : P.b 6 8) (ebij : P.b 8 9) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbi : P.r 1 8) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdk : P.r 3 10) (erfh : P.r 5 7) (erhl : P.r 7 11) (eril : P.r 8 11) (erin : P.r 8 13) (erkm : P.r 10 12) (erln : P.r 11 13) : False :=
  fork1_12 P
    (fun erbm => cyrbinlhfdkm P erbi erbm erdf erdk erfh erhl erin erkm erln)
    (fun ebbm => fork12_13 P
    (fun ermn => cyrbdfhlinmk P erbd erbk erdf erfh erhl eril erin erkm ermn)
    (fun ebmn => cybakedgijlcbmn P ebak eban ebbc ebbm ebcl ebde ebdg ebek ebgi ebij ebjl ebmn))
theorem piece1224 (ebab : P.b 0 1) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcl : P.b 2 11) (ebdh : P.b 3 7) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgj : P.b 6 9) (ebhj : P.b 7 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdn : P.r 3 13) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfigklndm P erbf erbm erdm erdn erfi ergi ergk erkl erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdfigklnm P erbd erbm erdf erfi ergi ergk erkl erln ermn)
    (fun ebmn => cybabclefgjhdmn P ebab eban ebbc ebcl ebdh ebdm ebef ebel ebfg ebgj ebhj ebmn))
theorem piece1260 (ebab : P.b 0 1) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcl : P.b 2 11) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebhj : P.b 7 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdn : P.r 3 13) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfhkilndm P erbf erbm erdm erdn erfh erhk erik eril erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdfhkilnm P erbd erbm erdf erfh erhk erik eril erln ermn)
    (fun ebmn => cybabclefjhgdmn P ebab eban ebbc ebcl ebdg ebdm ebef ebel ebfj ebgh ebhj ebmn))
theorem piece1301 (ebab : P.b 0 1) (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgj : P.b 6 9) (ebhj : P.b 7 9) (ebhk : P.b 7 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnlkgif P erbd erbf erdm erfi ergi ergk erkl erln ermn)
    (fun ebmn => cybakhjgfedcbmn P ebak eban ebbc ebbm ebcd ebde ebef ebfg ebgj ebhj ebhk ebmn))
    (fun ebdm => cybabmdclefgjhk P ebab ebak ebbm ebcd ebcl ebdm ebef ebel ebfg ebgj ebhj ebhk)
theorem piece1326 (ebab : P.b 0 1) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcl : P.b 2 11) (ebdj : P.b 3 9) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhj : P.b 7 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdn : P.r 3 13) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfhkilndm P erbf erbm erdm erdn erfh erhk erik eril erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdfhkilnm P erbd erbm erdf erfh erhk erik eril erln ermn)
    (fun ebmn => cybabclefghjdmn P ebab eban ebbc ebcl ebdj ebdm ebef ebel ebfg ebgh ebhj ebmn))
theorem piece1329 (ebab : P.b 0 1) (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhj : P.b 7 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnlikhf P erbd erbf erdm erfh erhk erik eril erln ermn)
    (fun ebmn => cybakghjfedcbmn P ebak eban ebbc ebbm ebcd ebde ebef ebfj ebgh ebgk ebhj ebmn))
    (fun ebdm => cybabmdclefjhgk P ebab ebak ebbm ebcd ebcl ebdm ebef ebel ebfj ebgh ebgk ebhj)
theorem piece1432 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbc : P.b 1 2) (ebcf : P.b 2 5) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebgh : P.b 6 7) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdk : P.r 3 10) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfhjlnkdm P erbf erbm erdk erdm erfh erhj erjl erkn erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdfhjlknm P erbd erbm erdf erfh erhj erjl erkl erkn ermn)
    (fun ebmn => cybabcfejihgnmd P ebab ebad ebbc ebcf ebdm ebef ebej ebgh ebgn ebhi ebij ebmn))
theorem piece1436 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebef : P.b 4 5) (ebeg : P.b 4 6) (ebej : P.b 4 9) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnkljhf P erbd erbf erdm erfh erhj erjl erkl erkn ermn)
    (fun ebmn => cybabmnghijefcd P ebab ebad ebbm ebcd ebcf ebef ebej ebgh ebgn ebhi ebij ebmn))
    (fun ebdm => cybabmdchikjgef P ebab ebaf ebbm ebcd ebch ebdm ebef ebeg ebgj ebhi ebik ebjk)
theorem piece1443 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebeh : P.b 4 7) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhm : P.r 7 12) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork9_12 P
    (fun erjm => cyrbjmhdfkln P erbj erbn erdf erdh erfk erhm erjm erkl erln)
    (fun ebjm => fork12_13 P
    (fun ermn => cyrbdfjlknmh P erbd erbh erdf erfj erhm erjl erkl erkn ermn)
    (fun ebmn => cybabclihedgnmj P ebab ebaj ebbc ebcl ebde ebdg ebeh ebgn ebhi ebil ebjm ebmn))
theorem piece1448 (ebab : P.b 0 1) (ebah : P.b 0 7) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcj : P.b 2 9) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebej : P.b 4 9) (ebgn : P.b 6 13) (ebhm : P.b 7 12) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebin : P.b 8 13) (erbd : P.r 1 3) (erbj : P.r 1 9) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhk : P.r 7 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork9_12 P
    (fun erjm => fork12_13 P
    (fun ermn => cyrbdfhklnmj P erbd erbj erdf erfh erhk erjm erkl erln ermn)
    (fun ebmn => cybabclijedgnmh P ebab ebah ebbc ebcl ebde ebdg ebej ebgn ebhm ebij ebil ebmn))
    (fun ebjm => cybabedgnilcjmh P ebab ebah ebbe ebcj ebcl ebde ebdg ebgn ebhm ebil ebin ebjm)
theorem piece1456 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebel : P.b 4 11) (eben : P.b 4 13) (ebgh : P.b 6 7) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork5_12 P
    (fun erfm => fork12_13 P
    (fun ermn => cyrbdhjlknmf P erbd erbf erdh erfm erhj erjl erkl erkn ermn)
    (fun ebmn => cybabghijcdmnef P ebab ebaf ebbg ebcd ebcj ebdm ebef eben ebgh ebhi ebij ebmn))
    (fun ebfm => cybabgnelihcfmd P ebab ebad ebbg ebcf ebch ebdm ebel eben ebfm ebgn ebhi ebil)
theorem piece1465 (ebab : P.b 0 1) (ebah : P.b 0 7) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (erbd : P.r 1 3) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork1_12 P
    (fun erbm => fork12_13 P
    (fun ermn => cyrbdfhjlknm P erbd erbm erdf erfh erhj erjl erkl erkn ermn)
    (fun ebmn => cybabcnmdefgjih P ebab ebah ebbc ebcn ebde ebdm ebef ebfg ebgj ebhi ebij ebmn))
    (fun ebbm => cybabmdclefgjih P ebab ebah ebbm ebcd ebcl ebdm ebef ebel ebfg ebgj ebhi ebij)
theorem piece1477 (ebab : P.b 0 1) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdg : P.b 3 6) (ebeh : P.b 4 7) (ebel : P.b 4 11) (ebgj : P.b 6 9) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbm : P.r 1 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork7_12 P
    (fun erhm => cyrbdfjlnkhm P erbd erbm erdf erfj erhk erhm erjl erkn erln)
    (fun ebhm => fork12_13 P
    (fun ermn => cyrbdfhjlknm P erbd erbm erdf erfh erhj erjl erkl erkn ermn)
    (fun ebmn => cybabcdgjilehmn P ebab eban ebbc ebcd ebdg ebeh ebel ebgj ebhm ebij ebil ebmn))
theorem piece1481 (ebab : P.b 0 1) (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbh : P.r 1 7) (erdf : P.r 3 5) (erfj : P.r 5 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork7_12 P
    (fun erhm => fork12_13 P
    (fun ermn => cyrbdfjlknmh P erbd erbh erdf erfj erhm erjl erkl erkn ermn)
    (fun ebmn => cybakedghijcbmn P ebak eban ebbc ebbm ebcj ebde ebdg ebek ebgh ebhi ebij ebmn))
    (fun ebhm => cybabmhelijgdck P ebab ebak ebbm ebcd ebck ebdg ebeh ebel ebgj ebhm ebij ebil)
theorem piece1487 (ebab : P.b 0 1) (eban : P.b 0 13) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdk : P.r 3 10) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfhjlnkdm P erbf erbm erdk erdm erfh erhj erjl erkn erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdfhjlknm P erbd erbm erdf erfh erhj erjl erkl erkn ermn)
    (fun ebmn => cybabgfelihcdmn P ebab eban ebbg ebcd ebch ebdm ebef ebel ebfg ebhi ebil ebmn))
theorem piece1490 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnkljhf P erbd erbf erdm erfh erhj erjl erkl erkn ermn)
    (fun ebmn => cybabmnedcjihgk P ebab ebak ebbm ebcd ebcj ebde eben ebgh ebgk ebhi ebij ebmn))
    (fun ebdm => cybabmdefgjihck P ebab ebak ebbm ebch ebck ebde ebdm ebef ebfg ebgj ebhi ebij)
theorem piece1499 (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebej : P.b 4 9) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdk : P.r 3 10) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfhjlnkdm P erbf erbm erdk erdm erfh erhj erjl erkn erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdfhjlknm P erbd erbm erdf erfh erhj erjl erkl erkn ermn)
    (fun ebmn => cybakghijebcdmn P ebak eban ebbc ebbe ebcd ebdm ebej ebgh ebgk ebhi ebij ebmn))
theorem piece1503 (ebab : P.b 0 1) (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebdg : P.b 3 6) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnkljhf P erbd erbf erdm erfh erhj erjl erkl erkn ermn)
    (fun ebmn => cybakejihgdcbmn P ebak eban ebbc ebbm ebcd ebdg ebej ebek ebgh ebhi ebij ebmn))
    (fun ebdm => cybabmdclehijgk P ebab ebak ebbm ebcd ebcl ebdm ebeh ebel ebgj ebgk ebhi ebij)
theorem piece1513 (ebab : P.b 0 1) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcl : P.b 2 11) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdk : P.r 3 10) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfhjlnkdm P erbf erbm erdk erdm erfh erhj erjl erkn erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdfhjlknm P erbd erbm erdf erfh erhj erjl erkl erkn ermn)
    (fun ebmn => cybabclefghidmn P ebab eban ebbc ebcl ebdi ebdm ebef ebel ebfg ebgh ebhi ebmn))
theorem piece1516 (ebab : P.b 0 1) (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnkljhf P erbd erbf erdm erfh erhj erjl erkl erkn ermn)
    (fun ebmn => cybakghifedcbmn P ebak eban ebbc ebbm ebcd ebde ebef ebfi ebgh ebgk ebhi ebmn))
    (fun ebdm => cybabmdclefihgk P ebab ebak ebbm ebcd ebcl ebdm ebef ebel ebfi ebgh ebgk ebhi)
theorem piece1522 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebel : P.b 4 11) (eben : P.b 4 13) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebil : P.b 8 11) (erbf : P.r 1 5) (erbk : P.r 1 10) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdk : P.r 3 10) (erdn : P.r 3 13) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfhjlnkdm P erbf erbm erdk erdm erfh erhj erjl erkn erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbkljhfdnm P erbk erbm erdf erdn erfh erhj erjl erkl ermn)
    (fun ebmn => cybabcdmnelihgk P ebab ebak ebbc ebcd ebdm ebel eben ebgh ebgk ebhi ebil ebmn))
theorem piece1526 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebel : P.b 4 11) (eben : P.b 4 13) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebil : P.b 8 11) (ebin : P.b 8 13) (erbf : P.r 1 5) (erbn : P.r 1 13) (erdk : P.r 3 10) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbfhjlkdmn P erbf erbn erdk erdm erfh erhj erjl erkl ermn)
    (fun ebmn => cybabmncdelihgk P ebab ebak ebbm ebcd ebcn ebde ebel ebgh ebgk ebhi ebil ebmn))
    (fun ebdm => cybabmdclenihgk P ebab ebak ebbm ebcd ebcl ebdm ebel eben ebgh ebgk ebhi ebin)
theorem piece1555 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) (erbf : P.r 1 5) (erbj : P.r 1 9) (erdf : P.r 3 5) (erdh : P.r 3 7) (ergl : P.r 6 11) (erhk : P.r 7 10) (erkl : P.r 10 11) : False :=
  fork9_13 P
    (fun erjn => fork6_13 P
    (fun ergn => cyrbfdhklgnj P erbf erbj erdf erdh ergl ergn erhk erjn erkl)
    (fun ebgn => cybabngfedclijk P ebab ebak ebbn ebcd ebcl ebde ebef ebfg ebgn ebij ebil ebjk))
    (fun ebjn => cybabnjihgfedcl P ebab ebal ebbn ebcd ebcl ebde ebef ebfg ebgh ebhi ebij ebjn)
theorem piece1580 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbc : P.b 1 2) (ebcf : P.b 2 5) (ebef : P.b 4 5) (ebei : P.b 4 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdn : P.r 3 13) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfigklndm P erbf erbm erdm erdn erfi ergi ergk erkl erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdfigklnm P erbd erbm erdf erfi ergi ergk erkl erln ermn)
    (fun ebmn => cybabcfeihgjnmd P ebab ebad ebbc ebcf ebdm ebef ebei ebgh ebgj ebhi ebjn ebmn))
theorem piece1583 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebef : P.b 4 5) (ebeg : P.b 4 6) (ebei : P.b 4 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnlkgif P erbd erbf erdm erfi ergi ergk erkl erln ermn)
    (fun ebmn => cybabmnjghiefcd P ebab ebad ebbm ebcd ebcf ebef ebei ebgh ebgj ebhi ebjn ebmn))
    (fun ebdm => cybabmdckjihgef P ebab ebaf ebbm ebcd ebck ebdm ebef ebeg ebgh ebhi ebij ebjk)
theorem piece1591 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbj : P.b 1 9) (ebcf : P.b 2 5) (ebci : P.b 2 8) (ebde : P.b 3 4) (eben : P.b 4 13) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbn : P.r 1 13) (erdg : P.r 3 6) (erdm : P.r 3 12) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork5_12 P
    (fun erfm => cyrbfmdgikln P erbf erbn erdg erdm erfm ergi erik erkl erln)
    (fun ebfm => fork12_13 P
    (fun ermn => cyrbdmnlkgif P erbd erbf erdm erfi ergi ergk erkl erln ermn)
    (fun ebmn => cybabjghicfmned P ebab ebad ebbj ebcf ebci ebde eben ebfm ebgh ebgj ebhi ebmn))
theorem piece1595 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebbj : P.b 1 9) (ebcf : P.b 2 5) (ebcl : P.b 2 11) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebel : P.b 4 11) (eben : P.b 4 13) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebhn : P.b 7 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdg : P.r 3 6) (ergi : P.r 6 8) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork5_12 P
    (fun erfm => fork12_13 P
    (fun ermn => cyrbdgiklnmf P erbd erbf erdg erfm ergi erik erkl erln ermn)
    (fun ebmn => cybadmnefcbjghi P ebad ebai ebbc ebbj ebcf ebdm ebef eben ebgh ebgj ebhi ebmn))
    (fun ebfm => cybabjghnelcfmd P ebab ebad ebbj ebcf ebcl ebdm ebel eben ebfm ebgh ebgj ebhn)
theorem piece1611 (ebab : P.b 0 1) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdj : P.b 3 9) (ebeg : P.b 4 6) (ebel : P.b 4 11) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdn : P.r 3 13) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork6_12 P
    (fun ergm => cyrbfiklndgm P erbf erbm erdg erdn erfi ergm erik erkl erln)
    (fun ebgm => fork12_13 P
    (fun ermn => cyrbdfigklnm P erbd erbm erdf erfi ergi ergk erkl erln ermn)
    (fun ebmn => cybabcdjihlegmn P ebab eban ebbc ebcd ebdj ebeg ebel ebgm ebhi ebhl ebij ebmn))
theorem piece1616 (ebab : P.b 0 1) (ebak : P.b 0 10) (eban : P.b 0 13) (ebbe : P.b 1 4) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebdj : P.b 3 9) (ebeg : P.b 4 6) (ebei : P.b 4 8) (ebel : P.b 4 11) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbg : P.r 1 6) (erdf : P.r 3 5) (erfi : P.r 5 8) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork6_12 P
    (fun ergm => fork12_13 P
    (fun ermn => cyrbdfiklnmg P erbd erbg erdf erfi ergm erik erkl erln ermn)
    (fun ebmn => cybakcdjghiebmn P ebak eban ebbe ebbm ebcd ebck ebdj ebei ebgh ebgj ebhi ebmn))
    (fun ebgm => cybabmgelhijdck P ebab ebak ebbm ebcd ebck ebdj ebeg ebel ebgm ebhi ebhl ebij)
theorem piece1623 (ebab : P.b 0 1) (eban : P.b 0 13) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebcg : P.b 2 6) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebhl : P.b 7 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdn : P.r 3 13) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfigklndm P erbf erbm erdm erdn erfi ergi ergk erkl erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdfigklnm P erbd erbm erdf erfi ergi ergk erkl erln ermn)
    (fun ebmn => cybabjfelhgcdmn P ebab eban ebbj ebcd ebcg ebdm ebef ebel ebfj ebgh ebhl ebmn))
theorem piece1626 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbm : P.b 1 12) (ebci : P.b 2 8) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdj : P.b 3 9) (ebef : P.b 4 5) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnlkgif P erbd erbf erdm erfi ergi ergk erkl erln ermn)
    (fun ebmn => cybabmnedjghick P ebab ebak ebbm ebci ebck ebde ebdj eben ebgh ebgj ebhi ebmn))
    (fun ebdm => cybabmdefghijck P ebab ebak ebbm ebcj ebck ebde ebdm ebef ebfg ebgh ebhi ebij)
theorem piece1635 (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebei : P.b 4 8) (ebek : P.b 4 10) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdn : P.r 3 13) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfigklndm P erbf erbm erdm erdn erfi ergi ergk erkl erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdfigklnm P erbd erbm erdf erfi ergi ergk erkl erln ermn)
    (fun ebmn => cybakeihgjbcdmn P ebak eban ebbc ebbj ebcd ebdm ebei ebek ebgh ebgj ebhi ebmn))
theorem piece1639 (ebab : P.b 0 1) (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebdj : P.b 3 9) (ebei : P.b 4 8) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnlkgif P erbd erbf erdm erfi ergi ergk erkl erln ermn)
    (fun ebmn => cybakeihgjdcbmn P ebak eban ebbc ebbm ebcd ebdj ebei ebek ebgh ebgj ebhi ebmn))
    (fun ebdm => cybabmdclhgfjek P ebab ebak ebbm ebcd ebcl ebdm ebej ebek ebfg ebfj ebgh ebhl)
theorem piece1652 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebel : P.b 4 11) (eben : P.b 4 13) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhl : P.b 7 11) (ebjk : P.b 9 10) (erbf : P.r 1 5) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdn : P.r 3 13) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfigklndm P erbf erbm erdm erdn erfi ergi ergk erkl erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrblkgifdnm P erbl erbm erdf erdn erfi ergi ergk erkl ermn)
    (fun ebmn => cybabcdmnelhgjk P ebab ebak ebbc ebcd ebdm ebel eben ebgh ebgj ebhl ebjk ebmn))
theorem piece1656 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebel : P.b 4 11) (eben : P.b 4 13) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhl : P.b 7 11) (ebhn : P.b 7 13) (ebjk : P.b 9 10) (erbf : P.r 1 5) (erbn : P.r 1 13) (erdl : P.r 3 11) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erkl : P.r 10 11) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbfigkldmn P erbf erbn erdl erdm erfi ergi ergk erkl ermn)
    (fun ebmn => cybabmncdelhgjk P ebab ebak ebbm ebcd ebcn ebde ebel ebgh ebgj ebhl ebjk ebmn))
    (fun ebdm => cybabmdclenhgjk P ebab ebak ebbm ebcd ebcl ebdm ebel eben ebgh ebgj ebhn ebjk)
theorem piece1683 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (erbf : P.r 1 5) (erbg : P.r 1 6) (erdi : P.r 3 8) (erdk : P.r 3 10) (ergk : P.r 6 10) (eril : P.r 8 11) (erjl : P.r 9 11) : False :=
  fork5_13 P
    (fun erfn => fork9_13 P
    (fun erjn => cyrbfnjlidkg P erbf erbg erdi erdk erfn ergk eril erjl erjn)
    (fun ebjn => cybabnjihgfedcl P ebab ebal ebbn ebcd ebcl ebde ebef ebfg ebgh ebhi ebij ebjn))
    (fun ebfn => cybabnfedclhijk P ebab ebak ebbn ebcd ebcl ebde ebef ebfn ebhi ebhl ebij ebjk)
theorem piece1698 (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdn : P.r 3 13) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfiglkndm P erbf erbm erdm erdn erfi ergi ergl erkl erkn)
    (fun ebdm => fork0_12 P
    (fun eram => cyrambdfigkn P eram eran erbd erbm erdf erfi ergi ergk erkn)
    (fun ebam => cybakjihgfebcdm P ebak ebam ebbc ebbe ebcd ebdm ebef ebfg ebgh ebhi ebij ebjk))
theorem piece1701 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeg : P.b 4 6) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erkn : P.r 10 13) : False :=
  fork3_12 P
    (fun erdm => fork0_12 P
    (fun eram => cyramdbfigkn P eram eran erbd erbf erdm erfi ergi ergk erkn)
    (fun ebam => cybakjihgfedcbm P ebak ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi ebij ebjk))
    (fun ebdm => cybabmdckjihgef P ebab ebaf ebbm ebcd ebck ebdm ebef ebeg ebgh ebhi ebij ebjk)
theorem piece1706 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebbh : P.b 1 7) (ebcf : P.b 2 5) (ebcg : P.b 2 6) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebel : P.b 4 11) (eben : P.b 4 13) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdg : P.r 3 6) (ergi : P.r 6 8) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork5_12 P
    (fun erfm => fork12_13 P
    (fun ermn => cyrbdgiklnmf P erbd erbf erdg erfm ergi erik erkl erln ermn)
    (fun ebmn => cybadmnefcbhgji P ebad ebai ebbc ebbh ebcf ebdm ebef eben ebgh ebgj ebij ebmn))
    (fun ebfm => cybabcghijlefmd P ebab ebad ebbc ebcg ebdm ebef ebel ebfm ebgh ebhi ebij ebjl)
theorem piece1717 (ebad : P.b 0 3) (ebak : P.b 0 10) (ebcf : P.b 2 5) (ebcg : P.b 2 6) (ebef : P.b 4 5) (eben : P.b 4 13) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbi : P.r 1 8) (erdf : P.r 3 5) (erdn : P.r 3 13) (erfk : P.r 5 10) (ergk : P.r 6 10) (ergl : P.r 6 11) (erim : P.r 8 12) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfkglndmi P erbf erbi erdm erdn erfk ergk ergl erim erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdfkglnmi P erbd erbi erdf erfk ergk ergl erim erln ermn)
    (fun ebmn => cybadmnefcghijk P ebad ebak ebcf ebcg ebdm ebef eben ebgh ebhi ebij ebjk ebmn))
theorem piece1721 (ebad : P.b 0 3) (ebag : P.b 0 6) (ebak : P.b 0 10) (ebcf : P.b 2 5) (ebci : P.b 2 8) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (eben : P.b 4 13) (ebgh : P.b 6 7) (ebhl : P.b 7 11) (ebhn : P.b 7 13) (ebim : P.b 8 12) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnlkgif P erbd erbf erdm erfi ergi ergk erkl erln ermn)
    (fun ebmn => cybadenmickjlhg P ebad ebag ebci ebck ebde eben ebgh ebhl ebim ebjk ebjl ebmn))
    (fun ebdm => cybadmicfelhnjk P ebad ebak ebcf ebci ebdm ebef ebel ebhl ebhn ebim ebjk ebjn)
theorem piece1735 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebek : P.b 4 10) (ebfh : P.b 5 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdn : P.r 3 13) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfigklndm P erbf erbm erdm erdn erfi ergi ergk erkl erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdfigklnm P erbd erbm erdf erfi ergi ergk erkl erln ermn)
    (fun ebmn => cybabcnmdekjihf P ebab ebaf ebbc ebcn ebde ebdm ebek ebfh ebhi ebij ebjk ebmn))
theorem piece1739 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebbe : P.b 1 4) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfh : P.b 5 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnlkgif P erbd erbf erdm erfi ergi ergk erkl erln ermn)
    (fun ebmn => cybadcnmbekjihf P ebad ebaf ebbe ebbm ebcd ebcn ebek ebfh ebhi ebij ebjk ebmn))
    (fun ebdm => cybabmdclekjihf P ebab ebaf ebbm ebcd ebcl ebdm ebek ebel ebfh ebhi ebij ebjk)
theorem piece1744 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebei : P.b 4 8) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdn : P.r 3 13) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfigklndm P erbf erbm erdm erdn erfi ergi ergk erkl erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdfigklnm P erbd erbm erdf erfi ergi ergk erkl erln ermn)
    (fun ebmn => cybabcnmdeihgjf P ebab ebaf ebbc ebcn ebde ebdm ebei ebfj ebgh ebgj ebhi ebmn))
theorem piece1748 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebbe : P.b 1 4) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebei : P.b 4 8) (ebel : P.b 4 11) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnlkgif P erbd erbf erdm erfi ergi ergk erkl erln ermn)
    (fun ebmn => cybadcnmbeihgjf P ebad ebaf ebbe ebbm ebcd ebcn ebei ebfj ebgh ebgj ebhi ebmn))
    (fun ebdm => cybabmdcleihgjf P ebab ebaf ebbm ebcd ebcl ebdm ebei ebel ebfj ebgh ebgj ebhi)
theorem piece1755 (ebad : P.b 0 3) (ebag : P.b 0 6) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcn : P.b 2 13) (ebek : P.b 4 10) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbi : P.r 1 8) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdi : P.r 3 8) (erfk : P.r 5 10) (ergk : P.r 6 10) (ergl : P.r 6 11) (erim : P.r 8 12) (erln : P.r 11 13) : False :=
  fork1_12 P
    (fun erbm => cyrbmidfkgln P erbm erbn erdf erdi erfk ergk ergl erim erln)
    (fun ebbm => fork12_13 P
    (fun ermn => cyrbdfkglnmi P erbd erbi erdf erfk ergk ergl erim erln ermn)
    (fun ebmn => cybadcnmbekjihg P ebad ebag ebbe ebbm ebcd ebcn ebek ebgh ebhi ebij ebjk ebmn))
theorem piece1759 (ebab : P.b 0 1) (ebag : P.b 0 6) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebei : P.b 4 8) (ebek : P.b 4 10) (ebgh : P.b 6 7) (ebhl : P.b 7 11) (ebhn : P.b 7 13) (ebim : P.b 8 12) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork1_12 P
    (fun erbm => fork12_13 P
    (fun ermn => cyrbdfigklnm P erbd erbm erdf erfi ergi ergk erkl erln ermn)
    (fun ebmn => cybabcnmiekjlhg P ebab ebag ebbc ebcn ebei ebek ebgh ebhl ebim ebjk ebjl ebmn))
    (fun ebbm => cybabmiedclhnjk P ebab ebak ebbm ebcd ebcl ebde ebei ebhl ebhn ebim ebjk ebjn)
theorem piece1768 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebcd : P.b 2 3) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdm : P.r 3 12) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork1_12 P
    (fun erbm => cyrbmdfigkln P erbm erbn erdf erdm erfi ergi ergk erkl erln)
    (fun ebbm => fork12_13 P
    (fun ermn => cyrbdmnlkgif P erbd erbf erdm erfi ergi ergk erkl erln ermn)
    (fun ebmn => cybabmncdefjghi P ebab ebai ebbm ebcd ebcn ebde ebef ebfj ebgh ebgj ebhi ebmn))
theorem piece1772 (ebab : P.b 0 1) (ebag : P.b 0 6) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (erbd : P.r 1 3) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork1_12 P
    (fun erbm => fork12_13 P
    (fun ermn => cyrbdfigklnm P erbd erbm erdf erfi ergi ergk erkl erln ermn)
    (fun ebmn => cybabcnmdefjihg P ebab ebag ebbc ebcn ebde ebdm ebef ebfj ebgh ebhi ebij ebmn))
    (fun ebbm => cybabmdclefjghi P ebab ebai ebbm ebcd ebcl ebdm ebef ebel ebfj ebgh ebgj ebhi)
theorem piece1779 (ebag : P.b 0 6) (ebak : P.b 0 10) (ebcd : P.b 2 3) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebel : P.b 4 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdm : P.r 3 12) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (erin : P.r 8 13) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork8_12 P
    (fun erim => cyrbdminlgkf P erbd erbf erdm erfk ergk ergl erim erin erln)
    (fun ebim => fork12_13 P
    (fun ermn => cyrbdmnlkgif P erbd erbf erdm erfi ergi ergk erkl erln ermn)
    (fun ebmn => cybaghimncdeljk P ebag ebak ebcd ebcn ebde ebel ebgh ebhi ebim ebjk ebjl ebmn))
theorem piece1783 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdm : P.b 3 12) (ebel : P.b 4 11) (eben : P.b 4 13) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbi : P.r 1 8) (erdf : P.r 3 5) (erfk : P.r 5 10) (ergk : P.r 6 10) (ergl : P.r 6 11) (erln : P.r 11 13) : False :=
  fork8_12 P
    (fun erim => fork12_13 P
    (fun ermn => cyrbdfkglnmi P erbd erbi erdf erfk ergk ergl erim erln ermn)
    (fun ebmn => cybabcdmnelhijk P ebab ebak ebbc ebcd ebdm ebel eben ebhi ebhl ebij ebjk ebmn))
    (fun ebim => cybabcdmihlenjk P ebab ebak ebbc ebcd ebdm ebel eben ebhi ebhl ebim ebjk ebjn)
theorem piece1795 (ebab : P.b 0 1) (ebal : P.b 0 11) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebdh : P.b 3 7) (ebef : P.b 4 5) (ebei : P.b 4 8) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfh : P.b 5 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjl : P.b 9 11) (ebkm : P.b 10 12) (erbd : P.r 1 3) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork1_12 P
    (fun erbm => fork12_13 P
    (fun ermn => cyrbdfigklnm P erbd erbm erdf erfi ergi ergk erkl erln ermn)
    (fun ebmn => cybabcdhijlekmn P ebab eban ebbc ebcd ebdh ebek ebel ebhi ebij ebjl ebkm ebmn))
    (fun ebbm => cybabmkcdhfeijl P ebab ebal ebbm ebcd ebck ebdh ebef ebei ebfh ebij ebjl ebkm)
theorem piece1801 (ebab : P.b 0 1) (ebak : P.b 0 10) (eban : P.b 0 13) (ebbe : P.b 1 4) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdj : P.b 3 9) (ebef : P.b 4 5) (ebei : P.b 4 8) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbg : P.r 1 6) (erdf : P.r 3 5) (erfi : P.r 5 8) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork6_12 P
    (fun ergm => fork12_13 P
    (fun ermn => cyrbdfiklnmg P erbd erbg erdf erfi ergm erik erkl erln ermn)
    (fun ebmn => cybakcdjghiebmn P ebak eban ebbe ebbm ebcd ebck ebdj ebei ebgh ebgj ebhi ebmn))
    (fun ebgm => cybabmghijfedck P ebab ebak ebbm ebcd ebck ebde ebef ebfj ebgh ebgm ebhi ebij)
theorem piece1809 (ebab : P.b 0 1) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcg : P.b 2 6) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbi : P.r 1 8) (erdf : P.r 3 5) (erfk : P.r 5 10) (erfl : P.r 5 11) (ergk : P.r 6 10) (ergl : P.r 6 11) (ergn : P.r 6 13) (erim : P.r 8 12) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork10_12 P
    (fun erkm => cyrbdflgnkmi P erbd erbi erdf erfl ergl ergn erim erkm erkn)
    (fun ebkm => fork12_13 P
    (fun ermn => cyrbdfkglnmi P erbd erbi erdf erfk ergk ergl erim erln ermn)
    (fun ebmn => cybabcghijlekmn P ebab eban ebbc ebcg ebek ebel ebgh ebhi ebij ebjl ebkm ebmn))
theorem piece1813 (ebab : P.b 0 1) (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcg : P.b 2 6) (ebci : P.b 2 8) (ebei : P.b 4 8) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebgh : P.b 6 7) (ebhl : P.b 7 11) (ebhn : P.b 7 13) (ebim : P.b 8 12) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbk : P.r 1 10) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergl : P.r 6 11) (erln : P.r 11 13) : False :=
  fork10_12 P
    (fun erkm => fork12_13 P
    (fun ermn => cyrbdfiglnmk P erbd erbk erdf erfi ergi ergl erkm erln ermn)
    (fun ebmn => cybabcghljkeimn P ebab eban ebbc ebcg ebei ebek ebgh ebhl ebim ebjk ebjl ebmn))
    (fun ebkm => cybabeljnhgcimk P ebab ebak ebbe ebcg ebci ebel ebgh ebhn ebim ebjl ebjn ebkm)
theorem piece1823 (ebab : P.b 0 1) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcg : P.b 2 6) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdn : P.r 3 13) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfigklndm P erbf erbm erdm erdn erfi ergi ergk erkl erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdfigklnm P erbd erbm erdf erfi ergi ergk erkl erln ermn)
    (fun ebmn => cybabcghijfedmn P ebab eban ebbc ebcg ebde ebdm ebef ebfj ebgh ebhi ebij ebmn))
theorem piece1827 (ebab : P.b 0 1) (ebak : P.b 0 10) (eban : P.b 0 13) (ebbj : P.b 1 9) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcg : P.b 2 6) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnlkgif P erbd erbf erdm erfi ergi ergk erkl erln ermn)
    (fun ebmn => cybakcdelhgjbmn P ebak eban ebbj ebbm ebcd ebck ebde ebel ebgh ebgj ebhl ebmn))
    (fun ebdm => cybabmdefjihgck P ebab ebak ebbm ebcg ebck ebde ebdm ebef ebfj ebgh ebhi ebij)
theorem piece1834 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcg : P.b 2 6) (ebel : P.b 4 11) (eben : P.b 4 13) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbi : P.r 1 8) (erdf : P.r 3 5) (erfk : P.r 5 10) (erfl : P.r 5 11) (ergk : P.r 6 10) (ergl : P.r 6 11) (ergn : P.r 6 13) (erim : P.r 8 12) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork10_12 P
    (fun erkm => cyrbdflgnkmi P erbd erbi erdf erfl ergl ergn erim erkm erkn)
    (fun ebkm => fork12_13 P
    (fun ermn => cyrbdfkglnmi P erbd erbi erdf erfk ergk ergl erim erln ermn)
    (fun ebmn => cybabcghijlenmk P ebab ebak ebbc ebcg ebel eben ebgh ebhi ebij ebjl ebkm ebmn))
theorem piece1838 (ebak : P.b 0 10) (ebal : P.b 0 11) (eban : P.b 0 13) (ebcd : P.b 2 3) (ebcg : P.b 2 6) (ebde : P.b 3 4) (ebel : P.b 4 11) (eben : P.b 4 13) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebim : P.b 8 12) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbk : P.r 1 10) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergl : P.r 6 11) (erln : P.r 11 13) : False :=
  fork10_12 P
    (fun erkm => fork12_13 P
    (fun ermn => cyrbdfiglnmk P erbd erbk erdf erfi ergi ergl erkm erln ermn)
    (fun ebmn => cybakjledcghimn P ebak eban ebcd ebcg ebde ebel ebgh ebhi ebim ebjk ebjl ebmn))
    (fun ebkm => cybakmihgcdenjl P ebak ebal ebcd ebcg ebde eben ebgh ebhi ebim ebjl ebjn ebkm)
theorem piece1847 (ebab : P.b 0 1) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhl : P.b 7 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdn : P.r 3 13) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfigklndm P erbf erbm erdm erdn erfi ergi ergk erkl erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdfigklnm P erbd erbm erdf erfi ergi ergk erkl erln ermn)
    (fun ebmn => cybabclhgjfedmn P ebab eban ebbc ebcl ebde ebdm ebef ebfj ebgh ebgj ebhl ebmn))
theorem piece1851 (ebab : P.b 0 1) (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebdj : P.b 3 9) (ebef : P.b 4 5) (ebeg : P.b 4 6) (ebek : P.b 4 10) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnlkgif P erbd erbf erdm erfi ergi ergk erkl erln ermn)
    (fun ebmn => cybakeghijdcbmn P ebak eban ebbc ebbm ebcd ebdj ebeg ebek ebgh ebhi ebij ebmn))
    (fun ebdm => cybabmdclhgjfek P ebab ebak ebbm ebcd ebcl ebdm ebef ebek ebfj ebgh ebgj ebhl)
theorem piece1859 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcn : P.b 2 13) (ebeg : P.b 4 6) (ebei : P.b 4 8) (ebgh : P.b 6 7) (ebhl : P.b 7 11) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbm : P.r 1 12) (erdf : P.r 3 5) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (erin : P.r 8 13) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork8_12 P
    (fun erim => cyrbdfkglnim P erbd erbm erdf erfk ergk ergl erim erin erln)
    (fun ebim => fork12_13 P
    (fun ermn => cyrbdfigklnm P erbd erbm erdf erfi ergi ergk erkl erln ermn)
    (fun ebmn => cybabcnmieghljk P ebab ebak ebbc ebcn ebeg ebei ebgh ebhl ebim ebjk ebjl ebmn))
theorem piece1863 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebeg : P.b 4 6) (ebek : P.b 4 10) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjl : P.b 9 11) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbi : P.r 1 8) (erdf : P.r 3 5) (erfk : P.r 5 10) (ergk : P.r 6 10) (ergl : P.r 6 11) (erln : P.r 11 13) : False :=
  fork8_12 P
    (fun erim => fork12_13 P
    (fun ermn => cyrbdfkglnmi P erbd erbi erdf erfk ergk ergl erim erln ermn)
    (fun ebmn => cybabmncljihgek P ebab ebak ebbm ebcl ebcn ebeg ebek ebgh ebhi ebij ebjl ebmn))
    (fun ebim => cybabmihljncdek P ebab ebak ebbm ebcd ebcn ebde ebek ebhi ebhl ebim ebjl ebjn)
theorem piece1872 (ebab : P.b 0 1) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcl : P.b 2 11) (ebdh : P.b 3 7) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdn : P.r 3 13) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfigklndm P erbf erbm erdm erdn erfi ergi ergk erkl erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdfigklnm P erbd erbm erdf erfi ergi ergk erkl erln ermn)
    (fun ebmn => cybabclefjghdmn P ebab eban ebbc ebcl ebdh ebdm ebef ebel ebfj ebgh ebgj ebmn))
theorem piece1875 (ebab : P.b 0 1) (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhk : P.b 7 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnlkgif P erbd erbf erdm erfi ergi ergk erkl erln ermn)
    (fun ebmn => cybakhgjfedcbmn P ebak eban ebbc ebbm ebcd ebde ebef ebfj ebgh ebgj ebhk ebmn))
    (fun ebdm => cybabmdclefjghk P ebab ebak ebbm ebcd ebcl ebdm ebef ebel ebfj ebgh ebgj ebhk)
theorem piece1881 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebef : P.b 4 5) (eben : P.b 4 13) (ebfh : P.b 5 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdn : P.r 3 13) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfigklndm P erbf erbm erdm erdn erfi ergi ergk erkl erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdfigklnm P erbd erbm erdf erfi ergi ergk erkl erln ermn)
    (fun ebmn => cybabcdmnefhijk P ebab ebak ebbc ebcd ebdm ebef eben ebfh ebhi ebij ebjk ebmn))
theorem piece1883 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebel : P.b 4 11) (eben : P.b 4 13) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (ebij : P.b 8 9) (ebjl : P.b 9 11) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnlkgif P erbd erbf erdm erfi ergi ergk erkl erln ermn)
    (fun ebmn => cybabmncdeljihk P ebab ebak ebbm ebcd ebcn ebde ebel ebhi ebhk ebij ebjl ebmn))
    (fun ebdm => cybabmdclenjihk P ebab ebak ebbm ebcd ebcl ebdm ebel eben ebhi ebhk ebij ebjn)
theorem piece1890 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebel : P.b 4 11) (eben : P.b 4 13) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (erbf : P.r 1 5) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdn : P.r 3 13) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfigklndm P erbf erbm erdm erdn erfi ergi ergk erkl erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrblkgifdnm P erbl erbm erdf erdn erfi ergi ergk erkl ermn)
    (fun ebmn => cybabcdmnelhijk P ebab ebak ebbc ebcd ebdm ebel eben ebhi ebhl ebij ebjk ebmn))
theorem piece1894 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebel : P.b 4 11) (eben : P.b 4 13) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebhn : P.b 7 13) (ebij : P.b 8 9) (ebjk : P.b 9 10) (erbf : P.r 1 5) (erbn : P.r 1 13) (erdl : P.r 3 11) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erkl : P.r 10 11) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbfigkldmn P erbf erbn erdl erdm erfi ergi ergk erkl ermn)
    (fun ebmn => cybabmncdelhijk P ebab ebak ebbm ebcd ebcn ebde ebel ebhi ebhl ebij ebjk ebmn))
    (fun ebdm => cybabmdclenhijk P ebab ebak ebbm ebcd ebcl ebdm ebel eben ebhi ebhn ebij ebjk)
theorem piece1903 (ebad : P.b 0 3) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcf : P.b 2 5) (ebei : P.b 4 8) (ebfg : P.b 5 6) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdn : P.r 3 13) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfigklndm P erbf erbm erdm erdn erfi ergi ergk erkl erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdfigklnm P erbd erbm erdf erfi ergi ergk erkl erln ermn)
    (fun ebmn => cybadmngfcbeihk P ebad ebak ebbc ebbe ebcf ebdm ebei ebfg ebgn ebhi ebhk ebmn))
theorem piece1906 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebak : P.b 0 10) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeg : P.b 4 6) (ebei : P.b 4 8) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (ebij : P.b 8 9) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnlkgif P erbd erbf erdm erfi ergi ergk erkl erln ermn)
    (fun ebmn => cybabmngfcdeihk P ebab ebak ebbm ebcd ebcf ebde ebei ebfg ebgn ebhi ebhk ebmn))
    (fun ebdm => cybabmdckjihgef P ebab ebaf ebbm ebcd ebck ebdm ebef ebeg ebgh ebhi ebij ebjk)
theorem piece1933 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebci : P.b 2 8) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebkn : P.b 10 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdn : P.r 3 13) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfigklndm P erbf erbm erdm erdn erfi ergi ergk erkl erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdfigklnm P erbd erbm erdf erfi ergi ergk erkl erln ermn)
    (fun ebmn => cybabefghicdmnk P ebab ebak ebbe ebcd ebci ebdm ebef ebfg ebgh ebhi ebkn ebmn))
theorem piece1936 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebci : P.b 2 8) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeg : P.b 4 6) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkn : P.b 10 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnlkgif P erbd erbf erdm erfi ergi ergk erkl erln ermn)
    (fun ebmn => cybadefghicbmnk P ebad ebak ebbc ebbm ebci ebde ebef ebfg ebgh ebhi ebkn ebmn))
    (fun ebdm => cybabmdckjihgef P ebab ebaf ebbm ebcd ebck ebdm ebef ebeg ebgh ebhi ebij ebjk)
theorem piece1960 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhk : P.b 7 10) (ebin : P.b 8 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdn : P.r 3 13) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfigklndm P erbf erbm erdm erdn erfi ergi ergk erkl erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdfigklnm P erbd erbm erdf erfi ergi ergk erkl erln ermn)
    (fun ebmn => cybabefghkcdmni P ebab ebai ebbe ebcd ebck ebdm ebef ebfg ebgh ebhk ebin ebmn))
theorem piece1963 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeg : P.b 4 6) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (ebij : P.b 8 9) (ebin : P.b 8 13) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnlkgif P erbd erbf erdm erfi ergi ergk erkl erln ermn)
    (fun ebmn => cybadefghkcbmni P ebad ebai ebbc ebbm ebck ebde ebef ebfg ebgh ebhk ebin ebmn))
    (fun ebdm => cybabmdckjihgef P ebab ebaf ebbm ebcd ebck ebdm ebef ebeg ebgh ebhi ebij ebjk)
theorem piece1993 (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbg : P.r 1 6) (erbm : P.r 1 12) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erin : P.r 8 13) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbgklnifdm P erbg erbm erdf erdm erfi ergk erin erkl erln)
    (fun ebdm => fork0_12 P
    (fun eram => cyrambdfigkn P eram eran erbd erbm erdf erfi ergi ergk erkn)
    (fun ebam => cybakjihgfebcdm P ebak ebam ebbc ebbe ebcd ebdm ebef ebfg ebgh ebhi ebij ebjk))
theorem piece1997 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcf : P.b 2 5) (ebcg : P.b 2 6) (ebck : P.b 2 10) (ebdj : P.b 3 9) (ebdn : P.b 3 13) (ebeg : P.b 4 6) (ebei : P.b 4 8) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnlkgif P erbd erbf erdm erfi ergi ergk erkl erln ermn)
    (fun ebmn => cybadnmbckhiegf P ebad ebaf ebbc ebbm ebck ebdn ebeg ebei ebfg ebhi ebhk ebmn))
    (fun ebdm => cybabmdjkhiegcf P ebab ebaf ebbm ebcf ebcg ebdj ebdm ebeg ebei ebhi ebhk ebjk)
theorem piece2029 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebeg : P.b 4 6) (ebei : P.b 4 8) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdn : P.r 3 13) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfigklndm P erbf erbm erdm erdn erfi ergi ergk erkl erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdfigklnm P erbd erbm erdf erfi ergi ergk erkl erln ermn)
    (fun ebmn => cybabnmdckhiegf P ebab ebaf ebbn ebcd ebck ebdm ebeg ebei ebfg ebhi ebhk ebmn))
theorem piece2031 (ebad : P.b 0 3) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeg : P.b 4 6) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erkn : P.r 10 13) : False :=
  fork3_12 P
    (fun erdm => fork0_12 P
    (fun eram => cyramdbfigkn P eram eran erbd erbf erdm erfi ergi ergk erkn)
    (fun ebam => cybakjihgfedcbm P ebak ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi ebij ebjk))
    (fun ebdm => cybadmbcfeghijk P ebad ebak ebbc ebbm ebcf ebdm ebef ebeg ebgh ebhi ebij ebjk)
theorem piece2085 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbc : P.b 1 2) (ebcf : P.b 2 5) (ebef : P.b 4 5) (ebei : P.b 4 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdn : P.r 3 13) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfhkilndm P erbf erbm erdm erdn erfh erhk erik eril erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdfhkilnm P erbd erbm erdf erfh erhk erik eril erln ermn)
    (fun ebmn => cybabcfeihgjnmd P ebab ebad ebbc ebcf ebdm ebef ebei ebgh ebgj ebhi ebjn ebmn))
theorem piece2088 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebei : P.b 4 8) (ebgh : P.b 6 7) (ebgi : P.b 6 8) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnlikhf P erbd erbf erdm erfh erhk erik eril erln ermn)
    (fun ebmn => cybabmnjghiefcd P ebab ebad ebbm ebcd ebcf ebef ebei ebgh ebgj ebhi ebjn ebmn))
    (fun ebdm => cybabmdckjighef P ebab ebaf ebbm ebcd ebck ebdm ebef ebeh ebgh ebgi ebij ebjk)
theorem piece2095 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebbe : P.b 1 4) (ebch : P.b 2 7) (ebci : P.b 2 8) (ebde : P.b 3 4) (ebdj : P.b 3 9) (ebfg : P.b 5 6) (ebgn : P.b 6 13) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erfm : P.r 5 12) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork7_12 P
    (fun erhm => cyrbhmfdikln P erbh erbn erdf erdi erfm erhm erik erkl erln)
    (fun ebhm => fork12_13 P
    (fun ermn => cyrbdhkilnmf P erbd erbf erdh erfm erhk erik eril erln ermn)
    (fun ebmn => cybabedjichmngf P ebab ebaf ebbe ebch ebci ebde ebdj ebfg ebgn ebhm ebij ebmn))
theorem piece2100 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebch : P.b 2 7) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdj : P.b 3 9) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebgn : P.b 6 13) (ebij : P.b 8 9) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbh : P.r 1 7) (erdf : P.r 3 5) (erfi : P.r 5 8) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork7_12 P
    (fun erhm => fork12_13 P
    (fun ermn => cyrbdfiklnmh P erbd erbh erdf erfi erhm erik erkl erln ermn)
    (fun ebmn => cybafmnghcbedji P ebaf ebai ebbc ebbe ebch ebde ebdj ebfm ebgh ebgn ebij ebmn))
    (fun ebhm => cybabedjnglchmf P ebab ebaf ebbe ebch ebcl ebde ebdj ebfm ebgl ebgn ebhm ebjn)
theorem piece2111 (ebad : P.b 0 3) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbj : P.b 1 9) (ebcf : P.b 2 5) (ebef : P.b 4 5) (eben : P.b 4 13) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhj : P.b 7 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erdh : P.r 3 7) (erdn : P.r 3 13) (erfm : P.r 5 12) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfmdnlikh P erbf erbh erdm erdn erfm erhk erik eril erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdhkilnmf P erbd erbf erdh erfm erhk erik eril erln ermn)
    (fun ebmn => cybadmnefcbjhgl P ebad ebal ebbc ebbj ebcf ebdm ebef eben ebgh ebgl ebhj ebmn))
theorem piece2115 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbj : P.b 1 9) (ebcf : P.b 2 5) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebel : P.b 4 11) (eben : P.b 4 13) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebgn : P.b 6 13) (ebhj : P.b 7 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnlikhf P erbd erbf erdm erfh erhk erik eril erln ermn)
    (fun ebmn => cybabjhglcfmned P ebab ebad ebbj ebcf ebcl ebde eben ebfm ebgh ebgl ebhj ebmn))
    (fun ebdm => cybadmfcbjhgnel P ebad ebal ebbc ebbj ebcf ebdm ebel eben ebfm ebgh ebgn ebhj)
theorem piece2125 (ebab : P.b 0 1) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (erbd : P.r 1 3) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork1_12 P
    (fun erbm => fork12_13 P
    (fun ermn => cyrbdfhkilnm P erbd erbm erdf erfh erhk erik eril erln ermn)
    (fun ebmn => cybabcnmdefgjih P ebab ebah ebbc ebcn ebde ebdm ebef ebfg ebgj ebhi ebij ebmn))
    (fun ebbm => cybabmdclefghij P ebab ebaj ebbm ebcd ebcl ebdm ebef ebel ebfg ebgh ebhi ebij)
theorem piece2130 (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebdj : P.b 3 9) (ebef : P.b 4 5) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhj : P.b 7 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfn : P.r 5 13) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork5_12 P
    (fun erfm => cyrbdmfnlikh P erbd erbh erdm erfm erfn erhk erik eril erln)
    (fun ebfm => fork12_13 P
    (fun ermn => cyrbdmnlikhf P erbd erbf erdm erfh erhk erik eril erln ermn)
    (fun ebmn => cybabcnmfedjhgl P ebab ebal ebbc ebcn ebde ebdj ebef ebfm ebgh ebgl ebhj ebmn))
theorem piece2133 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbj : P.b 1 9) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork5_12 P
    (fun erfm => fork12_13 P
    (fun ermn => cyrbdhkilnmf P erbd erbf erdh erfm erhk erik eril erln ermn)
    (fun ebmn => cybabcnmdefghij P ebab ebaj ebbc ebcn ebde ebdm ebef ebfg ebgh ebhi ebij ebmn))
    (fun ebfm => cybadmfelcbjngh P ebad ebah ebbc ebbj ebcl ebdm ebef ebel ebfm ebgh ebgn ebjn)
theorem piece2163 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbc : P.b 1 2) (ebcf : P.b 2 5) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebgi : P.b 6 8) (ebgj : P.b 6 9) (ebin : P.b 8 13) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdk : P.r 3 10) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfhjlnkdm P erbf erbm erdk erdm erfh erhj erjl erkn erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdfhjlknm P erbd erbm erdf erfh erhj erjl erkl erkn ermn)
    (fun ebmn => cybabcfekjginmd P ebab ebad ebbc ebcf ebdm ebef ebek ebgi ebgj ebin ebjk ebmn))
theorem piece2166 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebgh : P.b 6 7) (ebgi : P.b 6 8) (ebgj : P.b 6 9) (ebij : P.b 8 9) (ebin : P.b 8 13) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnkljhf P erbd erbf erdm erfh erhj erjl erkl erkn ermn)
    (fun ebmn => cybabmnigjkefcd P ebab ebad ebbm ebcd ebcf ebef ebek ebgi ebgj ebin ebjk ebmn))
    (fun ebdm => cybabmdckjighef P ebab ebaf ebbm ebcd ebck ebdm ebef ebeh ebgh ebgi ebij ebjk)
theorem piece2173 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebbe : P.b 1 4) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebfg : P.b 5 6) (ebgn : P.b 6 13) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork7_12 P
    (fun erhm => cyrbdjlnkhmf P erbd erbf erdj erfm erhk erhm erjl erkn erln)
    (fun ebhm => fork12_13 P
    (fun ermn => cyrbdhjlknmf P erbd erbf erdh erfm erhj erjl erkl erkn ermn)
    (fun ebmn => cybabedijchmngf P ebab ebaf ebbe ebch ebcj ebde ebdi ebfg ebgn ebhm ebij ebmn))
theorem piece2177 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebbe : P.b 1 4) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebgn : P.b 6 13) (ebij : P.b 8 9) (ebin : P.b 8 13) (erbd : P.r 1 3) (erbh : P.r 1 7) (erdf : P.r 3 5) (erfj : P.r 5 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork7_12 P
    (fun erhm => fork12_13 P
    (fun ermn => cyrbdfjlknmh P erbd erbh erdf erfj erhm erjl erkl erkn ermn)
    (fun ebmn => cybabedijcfmngh P ebab ebah ebbe ebcf ebcj ebde ebdi ebfm ebgh ebgn ebij ebmn))
    (fun ebhm => cybabedinglchmf P ebab ebaf ebbe ebch ebcl ebde ebdi ebfm ebgl ebgn ebhm ebin)
theorem piece2188 (ebad : P.b 0 3) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcf : P.b 2 5) (ebef : P.b 4 5) (eben : P.b 4 13) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erdh : P.r 3 7) (erdk : P.r 3 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfmdknljh P erbf erbh erdk erdm erfm erhj erjl erkn erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdhjlknmf P erbd erbf erdh erfm erhj erjl erkl erkn ermn)
    (fun ebmn => cybadmnefcbihgl P ebad ebal ebbc ebbi ebcf ebdm ebef eben ebgh ebgl ebhi ebmn))
theorem piece2192 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcf : P.b 2 5) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebel : P.b 4 11) (eben : P.b 4 13) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnkljhf P erbd erbf erdm erfh erhj erjl erkl erkn ermn)
    (fun ebmn => cybabihglcfmned P ebab ebad ebbi ebcf ebcl ebde eben ebfm ebgh ebgl ebhi ebmn))
    (fun ebdm => cybadmfcbihgnel P ebad ebal ebbc ebbi ebcf ebdm ebel eben ebfm ebgh ebgn ebhi)
theorem piece2200 (ebab : P.b 0 1) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (erbd : P.r 1 3) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork1_12 P
    (fun erbm => fork12_13 P
    (fun ermn => cyrbdfhjlknm P erbd erbm erdf erfh erhj erjl erkl erkn ermn)
    (fun ebmn => cybabcnmdefgjih P ebab ebah ebbc ebcn ebde ebdm ebef ebfg ebgj ebhi ebij ebmn))
    (fun ebbm => cybabmdclefghij P ebab ebaj ebbm ebcd ebcl ebdm ebef ebel ebfg ebgh ebhi ebij)
theorem piece2205 (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfk : P.r 5 10) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork5_12 P
    (fun erfm => cyrbdmfknljh P erbd erbh erdm erfk erfm erhj erjl erkn erln)
    (fun ebfm => fork12_13 P
    (fun ermn => cyrbdmnkljhf P erbd erbf erdm erfh erhj erjl erkl erkn ermn)
    (fun ebmn => cybabcnmfedihgl P ebab ebal ebbc ebcn ebde ebdi ebef ebfm ebgh ebgl ebhi ebmn))
theorem piece2208 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebin : P.b 8 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork5_12 P
    (fun erfm => fork12_13 P
    (fun ermn => cyrbdhjlknmf P erbd erbf erdh erfm erhj erjl erkl erkn ermn)
    (fun ebmn => cybabcnmdefghij P ebab ebaj ebbc ebcn ebde ebdm ebef ebfg ebgh ebhi ebij ebmn))
    (fun ebfm => cybadmfelcbingh P ebad ebah ebbc ebbi ebcl ebdm ebef ebel ebfm ebgh ebgn ebin)
theorem piece2239 (ebab : P.b 0 1) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdj : P.b 3 9) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhj : P.b 7 9) (erbd : P.r 1 3) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erfh : P.r 5 7) (erfn : P.r 5 13) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork5_12 P
    (fun erfm => cyrbdhkilnfm P erbd erbm erdh erfm erfn erhk erik eril erln)
    (fun ebfm => fork12_13 P
    (fun ermn => cyrbdfhkilnm P erbd erbm erdf erfh erhk erik eril erln ermn)
    (fun ebmn => cybabcdjhglefmn P ebab eban ebbc ebcd ebdj ebef ebel ebfm ebgh ebgl ebhj ebmn))
theorem piece2243 (ebab : P.b 0 1) (ebak : P.b 0 10) (eban : P.b 0 13) (ebbe : P.b 1 4) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebdj : P.b 3 9) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhj : P.b 7 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork5_12 P
    (fun erfm => fork12_13 P
    (fun ermn => cyrbdhkilnmf P erbd erbf erdh erfm erhk erik eril erln ermn)
    (fun ebmn => cybakcdjfghebmn P ebak eban ebbe ebbm ebcd ebck ebdj ebeh ebfg ebfj ebgh ebmn))
    (fun ebfm => cybabmfelghjdck P ebab ebak ebbm ebcd ebck ebdj ebef ebel ebfm ebgh ebgl ebhj)
theorem piece2250 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdj : P.b 3 9) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erfm : P.r 5 12) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork1_12 P
    (fun erbm => cyrbmfdhkiln P erbm erbn erdf erdh erfm erhk erik eril erln)
    (fun ebbm => fork12_13 P
    (fun ermn => cyrbdhkilnmf P erbd erbf erdh erfm erhk erik eril erln ermn)
    (fun ebmn => cybabmnedjfghck P ebab ebak ebbm ebch ebck ebde ebdj eben ebfg ebfj ebgh ebmn))
theorem piece2254 (ebab : P.b 0 1) (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdj : P.b 3 9) (ebef : P.b 4 5) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhj : P.b 7 9) (erbd : P.r 1 3) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork1_12 P
    (fun erbm => fork12_13 P
    (fun ermn => cyrbdfhkilnm P erbd erbm erdf erfh erhk erik eril erln ermn)
    (fun ebmn => cybabclghjdefmn P ebab eban ebbc ebcl ebde ebdj ebef ebfm ebgh ebgl ebhj ebmn))
    (fun ebbm => cybabmfedjhglck P ebab ebak ebbm ebck ebcl ebde ebdj ebef ebfm ebgh ebgl ebhj)
theorem piece2273 (ebab : P.b 0 1) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (erbd : P.r 1 3) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erfh : P.r 5 7) (erfk : P.r 5 10) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork5_12 P
    (fun erfm => cyrbdhjlnkfm P erbd erbm erdh erfk erfm erhj erjl erkn erln)
    (fun ebfm => fork12_13 P
    (fun ermn => cyrbdfhjlknm P erbd erbm erdf erfh erhj erjl erkl erkn ermn)
    (fun ebmn => cybabcdihglefmn P ebab eban ebbc ebcd ebdi ebef ebel ebfm ebgh ebgl ebhi ebmn))
theorem piece2277 (ebab : P.b 0 1) (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork5_12 P
    (fun erfm => fork12_13 P
    (fun ermn => cyrbdhjlknmf P erbd erbf erdh erfm erhj erjl erkl erkn ermn)
    (fun ebmn => cybakedifghcbmn P ebak eban ebbc ebbm ebch ebde ebdi ebek ebfg ebfi ebgh ebmn))
    (fun ebfm => cybabmfelghidck P ebab ebak ebbm ebcd ebck ebdi ebef ebel ebfm ebgh ebgl ebhi)
theorem piece2283 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebde : P.b 3 4) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdh : P.r 3 7) (erfm : P.r 5 12) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork1_12 P
    (fun erbm => cyrbknljhdfm P erbk erbm erdf erdh erfm erhj erjl erkn erln)
    (fun ebbm => fork12_13 P
    (fun ermn => cyrbdhjlknmf P erbd erbf erdh erfm erhj erjl erkl erkn ermn)
    (fun ebmn => cybabmnedchgfik P ebab ebak ebbm ebcd ebch ebde eben ebfg ebfi ebgh ebik ebmn))
theorem piece2287 (ebab : P.b 0 1) (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (erbd : P.r 1 3) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork1_12 P
    (fun erbm => fork12_13 P
    (fun ermn => cyrbdfhjlknm P erbd erbm erdf erfh erhj erjl erkl erkn ermn)
    (fun ebmn => cybabclghidefmn P ebab eban ebbc ebcl ebde ebdi ebef ebfm ebgh ebgl ebhi ebmn))
    (fun ebbm => cybabmfedihglck P ebab ebak ebbm ebck ebcl ebde ebdi ebef ebfm ebgh ebgl ebhi)
theorem piece2307 (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdn : P.r 3 13) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfhkilndm P erbf erbm erdm erdn erfh erhk erik eril erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdfhkilnm P erbd erbm erdf erfh erhk erik eril erln ermn)
    (fun ebmn => cybakehgfjbcdmn P ebak eban ebbc ebbj ebcd ebdm ebeh ebek ebfg ebfj ebgh ebmn))
theorem piece2311 (ebab : P.b 0 1) (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebdj : P.b 3 9) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhj : P.b 7 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnlikhf P erbd erbf erdm erfh erhk erik eril erln ermn)
    (fun ebmn => cybakehgfjdcbmn P ebak eban ebbc ebbm ebcd ebdj ebeh ebek ebfg ebfj ebgh ebmn))
    (fun ebdm => cybabmdclgfjhek P ebab ebak ebbm ebcd ebcl ebdm ebeh ebek ebfg ebfj ebgl ebhj)
theorem piece2328 (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdk : P.r 3 10) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfhjlnkdm P erbf erbm erdk erdm erfh erhj erjl erkn erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdfhjlknm P erbd erbm erdf erfh erhj erjl erkl erkn ermn)
    (fun ebmn => cybakifghebcdmn P ebak eban ebbc ebbe ebcd ebdm ebeh ebfg ebfi ebgh ebik ebmn))
theorem piece2332 (ebab : P.b 0 1) (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnkljhf P erbd erbf erdm erfh erhj erjl erkl erkn ermn)
    (fun ebmn => cybakehgfidcbmn P ebak eban ebbc ebbm ebcd ebdi ebeh ebek ebfg ebfi ebgh ebmn))
    (fun ebdm => cybabmdclefghik P ebab ebak ebbm ebcd ebcl ebdm ebef ebel ebfg ebgh ebhi ebik)
theorem piece2382 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebef : P.b 4 5) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhj : P.b 7 9) (ebjk : P.b 9 10) (erbf : P.r 1 5) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdn : P.r 3 13) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfhkilndm P erbf erbm erdm erdn erfh erhk erik eril erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrblikhfdnm P erbl erbm erdf erdn erfh erhk erik eril ermn)
    (fun ebmn => cybabcdmnefghjk P ebab ebak ebbc ebcd ebdm ebef eben ebfg ebgh ebhj ebjk ebmn))
theorem piece2386 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhj : P.b 7 9) (ebjk : P.b 9 10) (erbf : P.r 1 5) (erbn : P.r 1 13) (erdl : P.r 3 11) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbfhkildmn P erbf erbn erdl erdm erfh erhk erik eril ermn)
    (fun ebmn => cybabmncdefghjk P ebab ebak ebbm ebcd ebcn ebde ebef ebfg ebgh ebhj ebjk ebmn))
    (fun ebdm => cybabmdclefghjk P ebab ebak ebbm ebcd ebcl ebdm ebef ebel ebfg ebgh ebhj ebjk)
theorem piece2399 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebik : P.b 8 10) (erbf : P.r 1 5) (erbn : P.r 1 13) (erdk : P.r 3 10) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbfhjlkdmn P erbf erbn erdk erdm erfh erhj erjl erkl ermn)
    (fun ebmn => cybabmncdefghik P ebab ebak ebbm ebcd ebcn ebde ebef ebfg ebgh ebhi ebik ebmn))
    (fun ebdm => cybabmdclefghik P ebab ebak ebbm ebcd ebcl ebdm ebef ebel ebfg ebgh ebhi ebik)
theorem piece2416 (ebab : P.b 0 1) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgl : P.b 6 11) (ebjk : P.b 9 10) (ebkn : P.b 10 13) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erdh : P.r 3 7) (erdk : P.r 3 10) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhl : P.r 7 11) (erhn : P.r 7 13) (eril : P.r 8 11) (erjn : P.r 9 13) (erkl : P.r 10 11) : False :=
  fork8_13 P
    (fun erin => cyrbhdkfjnil P erbh erbl erdh erdk erfj erfk eril erin erjn)
    (fun ebin => fork0_9 P
    (fun eraj => cyrajfbdklhn P eraj eran erbd erbf erdk erfj erhl erhn erkl)
    (fun ebaj => cybabcdelgfinkj P ebab ebaj ebbc ebcd ebde ebel ebfg ebfi ebgl ebin ebjk ebkn))
theorem piece2427 (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebhn : P.b 7 13) (eran : P.r 0 13) (erbd : P.r 1 3) (erbi : P.r 1 8) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdl : P.r 3 11) (erfh : P.r 5 7) (erfk : P.r 5 10) (erhl : P.r 7 11) (erin : P.r 8 13) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork9_13 P
    (fun erjn => cyrbinjldhfk P erbi erbk erdh erdl erfh erfk erin erjl erjn)
    (fun ebjn => fork0_8 P
    (fun erai => cyraibdfhlkn P erai eran erbd erbi erdf erfh erhl erkl erkn)
    (fun ebai => cybaihnjbcdefgl P ebai ebal ebbc ebbj ebcd ebde ebef ebfg ebgl ebhi ebhn ebjn))
theorem piece2439 (ebab : P.b 0 1) (ebal : P.b 0 11) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebjk : P.b 9 10) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbk : P.r 1 10) (erdh : P.r 3 7) (erdk : P.r 3 10) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfk : P.r 5 10) (eril : P.r 8 11) (erin : P.r 8 13) (erjl : P.r 9 11) (erjn : P.r 9 13) : False :=
  fork1_9 P
    (fun erbj => cyrbhfkdnilj P erbh erbj erdk erdn erfh erfk eril erin erjl)
    (fun ebbj => fork8_10 P
    (fun erik => cyrbfhdnjlik P erbf erbk erdh erdn erfh erik eril erjl erjn)
    (fun ebik => cybabjkihgfedcl P ebab ebal ebbj ebcd ebcl ebde ebef ebfg ebgh ebhi ebik ebjk))
theorem piece2448 (ebab : P.b 0 1) (ebal : P.b 0 11) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebjk : P.b 9 10) (erbh : P.r 1 7) (erbk : P.r 1 10) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erdl : P.r 3 11) (erfh : P.r 5 7) (erfk : P.r 5 10) (eril : P.r 8 11) (erin : P.r 8 13) (erjl : P.r 9 11) (erjn : P.r 9 13) : False :=
  fork1_9 P
    (fun erbj => cyrbjnildhfk P erbj erbk erdh erdl erfh erfk eril erin erjn)
    (fun ebbj => fork8_10 P
    (fun erik => cyrbhfdkiljn P erbh erbn erdf erdk erfh erik eril erjl erjn)
    (fun ebik => cybabjkihgfedcl P ebab ebal ebbj ebcd ebcl ebde ebef ebfg ebgh ebhi ebik ebjk))
theorem piece2455 (ebab : P.b 0 1) (ebal : P.b 0 11) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdl : P.r 3 11) (erfh : P.r 5 7) (erfk : P.r 5 10) (erhl : P.r 7 11) (eril : P.r 8 11) (erin : P.r 8 13) (erjl : P.r 9 11) (erjn : P.r 9 13) : False :=
  fork1_9 P
    (fun erbj => cyrbjnildhfk P erbj erbk erdh erdl erfh erfk eril erin erjn)
    (fun ebbj => fork8_10 P
    (fun erik => cyrbdfhljnik P erbd erbk erdf erfh erhl erik erin erjl erjn)
    (fun ebik => cybabjkihgfedcl P ebab ebal ebbj ebcd ebcl ebde ebef ebfg ebgh ebhi ebik ebjk))
theorem piece2474 (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdn : P.r 3 13) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) : False :=
  fork3_12 P
    (fun erdm => cyrbfhklindm P erbf erbm erdm erdn erfh erhk eril erin erkl)
    (fun ebdm => fork0_12 P
    (fun eram => cyrambdfhkin P eram eran erbd erbm erdf erfh erhk erik erin)
    (fun ebam => cybakjihgfebcdm P ebak ebam ebbc ebbe ebcd ebdm ebef ebfg ebgh ebhi ebij ebjk))
theorem piece2477 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgi : P.b 6 8) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (erin : P.r 8 13) : False :=
  fork3_12 P
    (fun erdm => fork0_12 P
    (fun eram => cyramdbfhkin P eram eran erbd erbf erdm erfh erhk erik erin)
    (fun ebam => cybakjihgfedcbm P ebak ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi ebij ebjk))
    (fun ebdm => cybabmdckjighef P ebab ebaf ebbm ebcd ebck ebdm ebef ebeh ebgh ebgi ebij ebjk)
theorem piece2482 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebdj : P.b 3 9) (ebei : P.b 4 8) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebgn : P.b 6 13) (ebij : P.b 8 9) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbh : P.r 1 7) (erdf : P.r 3 5) (erfi : P.r 5 8) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork7_12 P
    (fun erhm => fork12_13 P
    (fun ermn => cyrbdfiklnmh P erbd erbh erdf erfi erhm erik erkl erln ermn)
    (fun ebmn => cybafmnghcbedji P ebaf ebai ebbc ebbe ebch ebde ebdj ebfm ebgh ebgn ebij ebmn))
    (fun ebhm => cybabcdeijlghmf P ebab ebaf ebbc ebcd ebde ebei ebfm ebgh ebgl ebhm ebij ebjl)
theorem piece2487 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebbe : P.b 1 4) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebei : P.b 4 8) (ebfg : P.b 5 6) (ebgn : P.b 6 13) (ebij : P.b 8 9) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erfm : P.r 5 12) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork7_12 P
    (fun erhm => cyrbhmfdikln P erbh erbn erdf erdi erfm erhm erik erkl erln)
    (fun ebhm => fork12_13 P
    (fun ermn => cyrbdhkilnmf P erbd erbf erdh erfm erhk erik eril erln ermn)
    (fun ebmn => cybabeijkchmngf P ebab ebaf ebbe ebch ebck ebei ebfg ebgn ebhm ebij ebjk ebmn))
theorem piece2491 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebch : P.b 2 7) (ebcl : P.b 2 11) (ebei : P.b 4 8) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebgn : P.b 6 13) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbh : P.r 1 7) (erdf : P.r 3 5) (erfi : P.r 5 8) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork7_12 P
    (fun erhm => fork12_13 P
    (fun ermn => cyrbdfiklnmh P erbd erbh erdf erfi erhm erik erkl erln ermn)
    (fun ebmn => cybafmnghcbeijk P ebaf ebak ebbc ebbe ebch ebei ebfm ebgh ebgn ebij ebjk ebmn))
    (fun ebhm => cybabeijnglchmf P ebab ebaf ebbe ebch ebcl ebei ebfm ebgl ebgn ebhm ebij ebjn)
theorem piece2501 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebci : P.b 2 8) (ebcl : P.b 2 11) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebel : P.b 4 11) (eben : P.b 4 13) (ebgh : P.b 6 7) (ebhj : P.b 7 9) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork5_12 P
    (fun erfm => fork12_13 P
    (fun ermn => cyrbdhkilnmf P erbd erbf erdh erfm erhk erik eril erln ermn)
    (fun ebmn => cybabghjicdmnef P ebab ebaf ebbg ebcd ebci ebdm ebef eben ebgh ebhj ebij ebmn))
    (fun ebfm => cybabghjiclefmd P ebab ebad ebbg ebci ebcl ebdm ebef ebel ebfm ebgh ebhj ebij)
theorem piece2512 (ebad : P.b 0 3) (ebai : P.b 0 8) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebef : P.b 4 5) (eben : P.b 4 13) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebij : P.b 8 9) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erdh : P.r 3 7) (erdn : P.r 3 13) (erfm : P.r 5 12) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfmdnlikh P erbf erbh erdm erdn erfm erhk erik eril erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdhkilnmf P erbd erbf erdh erfm erhk erik eril erln ermn)
    (fun ebmn => cybadmnefchglji P ebad ebai ebcf ebch ebdm ebef eben ebgh ebgl ebij ebjl ebmn))
theorem piece2516 (ebad : P.b 0 3) (ebah : P.b 0 7) (ebai : P.b 0 8) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebci : P.b 2 8) (ebde : P.b 3 4) (ebel : P.b 4 11) (eben : P.b 4 13) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebij : P.b 8 9) (ebjl : P.b 9 11) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnlikhf P erbd erbf erdm erfh erhk erik eril erln ermn)
    (fun ebmn => cybadenmfcijlgh P ebad ebah ebcf ebci ebde eben ebfm ebgh ebgl ebij ebjl ebmn))
    (fun ebdm => cybadmfchglenji P ebad ebai ebcf ebch ebdm ebel eben ebfm ebgh ebgl ebij ebjn)
theorem piece2528 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgi : P.b 6 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdn : P.r 3 13) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfhkilndm P erbf erbm erdm erdn erfh erhk erik eril erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdfhkilnm P erbd erbm erdf erfh erhk erik eril erln ermn)
    (fun ebmn => cybabcnmdekjigf P ebab ebaf ebbc ebcn ebde ebdm ebek ebfg ebgi ebij ebjk ebmn))
theorem piece2532 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebbe : P.b 1 4) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgi : P.b 6 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnlikhf P erbd erbf erdm erfh erhk erik eril erln ermn)
    (fun ebmn => cybadcnmbekjigf P ebad ebaf ebbe ebbm ebcd ebcn ebek ebfg ebgi ebij ebjk ebmn))
    (fun ebdm => cybabmdclekjigf P ebab ebaf ebbm ebcd ebcl ebdm ebek ebel ebfg ebgi ebij ebjk)
theorem piece2537 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebei : P.b 4 8) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhj : P.b 7 9) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdn : P.r 3 13) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfhkilndm P erbf erbm erdm erdn erfh erhk erik eril erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdfhkilnm P erbd erbm erdf erfh erhk erik eril erln ermn)
    (fun ebmn => cybabcnmdeijhgf P ebab ebaf ebbc ebcn ebde ebdm ebei ebfg ebgh ebhj ebij ebmn))
theorem piece2541 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebbe : P.b 1 4) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebei : P.b 4 8) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhj : P.b 7 9) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnlikhf P erbd erbf erdm erfh erhk erik eril erln ermn)
    (fun ebmn => cybadcnmbeijhgf P ebad ebaf ebbe ebbm ebcd ebcn ebei ebfg ebgh ebhj ebij ebmn))
    (fun ebdm => cybabmdcleijhgf P ebab ebaf ebbm ebcd ebcl ebdm ebei ebel ebfg ebgh ebhj ebij)
theorem piece2546 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebei : P.b 4 8) (ebfg : P.b 5 6) (ebgl : P.b 6 11) (ebij : P.b 8 9) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdn : P.r 3 13) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfhkilndm P erbf erbm erdm erdn erfh erhk erik eril erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdfhkilnm P erbd erbm erdf erfh erhk erik eril erln ermn)
    (fun ebmn => cybabcnmdeijlgf P ebab ebaf ebbc ebcn ebde ebdm ebei ebfg ebgl ebij ebjl ebmn))
theorem piece2550 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebbe : P.b 1 4) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebei : P.b 4 8) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgl : P.b 6 11) (ebgn : P.b 6 13) (ebij : P.b 8 9) (ebjl : P.b 9 11) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnlikhf P erbd erbf erdm erfh erhk erik eril erln ermn)
    (fun ebmn => cybadcnmbeijlgf P ebad ebaf ebbe ebbm ebcd ebcn ebei ebfg ebgl ebij ebjl ebmn))
    (fun ebdm => cybabmdcleijngf P ebab ebaf ebbm ebcd ebcl ebdm ebei ebel ebfg ebgn ebij ebjn)
theorem piece2560 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgi : P.b 6 8) (ebgk : P.b 6 10) (ebij : P.b 8 9) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork1_12 P
    (fun erbm => fork12_13 P
    (fun ermn => cyrbdfhkilnm P erbd erbm erdf erfh erhk erik eril erln ermn)
    (fun ebmn => cybabcnmdefgkji P ebab ebai ebbc ebcn ebde ebdm ebef ebfg ebgk ebij ebjk ebmn))
    (fun ebbm => cybabmdclefgijk P ebab ebak ebbm ebcd ebcl ebdm ebef ebel ebfg ebgi ebij ebjk)
theorem piece2566 (ebab : P.b 0 1) (ebah : P.b 0 7) (ebbc : P.b 1 2) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebdj : P.b 3 9) (ebef : P.b 4 5) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfn : P.r 5 13) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork5_12 P
    (fun erfm => cyrbdmfnlikh P erbd erbh erdm erfm erfn erhk erik eril erln)
    (fun ebfm => fork12_13 P
    (fun ermn => cyrbdmnlikhf P erbd erbf erdm erfh erhk erik eril erln ermn)
    (fun ebmn => cybabcnmfedjlgh P ebab ebah ebbc ebcn ebde ebdj ebef ebfm ebgh ebgl ebjl ebmn))
theorem piece2570 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebbj : P.b 1 9) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgn : P.b 6 13) (ebhj : P.b 7 9) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork5_12 P
    (fun erfm => fork12_13 P
    (fun ermn => cyrbdhkilnmf P erbd erbf erdh erfm erhk erik eril erln ermn)
    (fun ebmn => cybabcnmdefghji P ebab ebai ebbc ebcn ebde ebdm ebef ebfg ebgh ebhj ebij ebmn))
    (fun ebfm => cybabjhgnclefmd P ebab ebad ebbj ebcl ebcn ebdm ebef ebel ebfm ebgh ebgn ebhj)
theorem piece2577 (ebah : P.b 0 7) (ebai : P.b 0 8) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebgh : P.b 6 7) (ebgn : P.b 6 13) (ebij : P.b 8 9) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfn : P.r 5 13) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork5_12 P
    (fun erfm => cyrbdmfnlikh P erbd erbh erdm erfm erfn erhk erik eril erln)
    (fun ebfm => fork12_13 P
    (fun ermn => cyrbdmnlikhf P erbd erbf erdm erfh erhk erik eril erln ermn)
    (fun ebmn => cybahgnmfedclji P ebah ebai ebcd ebcl ebde ebef ebfm ebgh ebgn ebij ebjl ebmn))
theorem piece2581 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebel : P.b 4 11) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebgl : P.b 6 11) (ebgn : P.b 6 13) (ebij : P.b 8 9) (ebjl : P.b 9 11) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork5_12 P
    (fun erfm => fork12_13 P
    (fun ermn => cyrbdhkilnmf P erbd erbf erdh erfm erhk erik eril erln ermn)
    (fun ebmn => cybabcdmnefglji P ebab ebai ebbc ebcd ebdm ebef eben ebfg ebgl ebij ebjl ebmn))
    (fun ebfm => cybabcdmfelgnji P ebab ebai ebbc ebcd ebdm ebef ebel ebfm ebgl ebgn ebij ebjn)
theorem piece2594 (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebgi : P.b 6 8) (ebij : P.b 8 9) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbk : P.r 1 10) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdk : P.r 3 10) (erfh : P.r 5 7) (erhl : P.r 7 11) (eril : P.r 8 11) (erin : P.r 8 13) (erkm : P.r 10 12) : False :=
  fork1_12 P
    (fun erbm => cyrbmkdfhlin P erbm erbn erdf erdk erfh erhl eril erin erkm)
    (fun ebbm => fork12_13 P
    (fun ermn => cyrbdfhlinmk P erbd erbk erdf erfh erhl eril erin erkm ermn)
    (fun ebmn => cybakedgijlcbmn P ebak eban ebbc ebbm ebcl ebde ebdg ebek ebgi ebij ebjl ebmn))
theorem piece2596 (ebab : P.b 0 1) (ebal : P.b 0 11) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgi : P.b 6 8) (ebij : P.b 8 9) (ebjl : P.b 9 11) (ebkm : P.b 10 12) (erbd : P.r 1 3) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork1_12 P
    (fun erbm => fork12_13 P
    (fun ermn => cyrbdfhkilnm P erbd erbm erdf erfh erhk erik eril erln ermn)
    (fun ebmn => cybabcdgijlekmn P ebab eban ebbc ebcd ebdg ebek ebel ebgi ebij ebjl ebkm ebmn))
    (fun ebbm => cybabmkcdefgijl P ebab ebal ebbm ebcd ebck ebde ebef ebfg ebgi ebij ebjl ebkm)
theorem piece2605 (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebci : P.b 2 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgl : P.b 6 11) (ebij : P.b 8 9) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbk : P.r 1 10) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdk : P.r 3 10) (erfh : P.r 5 7) (erhl : P.r 7 11) (eril : P.r 8 11) (erin : P.r 8 13) (erkm : P.r 10 12) : False :=
  fork1_12 P
    (fun erbm => cyrbmkdfhlin P erbm erbn erdf erdk erfh erhl eril erin erkm)
    (fun ebbm => fork12_13 P
    (fun ermn => cyrbdfhlinmk P erbd erbk erdf erfh erhl eril erin erkm ermn)
    (fun ebmn => cybakefgljicbmn P ebak eban ebbc ebbm ebci ebef ebek ebfg ebgl ebij ebjl ebmn))
theorem piece2609 (ebab : P.b 0 1) (ebal : P.b 0 11) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebei : P.b 4 8) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgl : P.b 6 11) (ebgn : P.b 6 13) (ebij : P.b 8 9) (ebjl : P.b 9 11) (ebjn : P.b 9 13) (ebkm : P.b 10 12) (erbd : P.r 1 3) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork1_12 P
    (fun erbm => fork12_13 P
    (fun ermn => cyrbdfhkilnm P erbd erbm erdf erfh erhk erik eril erln ermn)
    (fun ebmn => cybabcfgljiekmn P ebab eban ebbc ebcf ebei ebek ebfg ebgl ebij ebjl ebkm ebmn))
    (fun ebbm => cybabmkcfgnjiel P ebab ebal ebbm ebcf ebck ebei ebel ebfg ebgn ebij ebjn ebkm)
theorem piece2619 (ebab : P.b 0 1) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgi : P.b 6 8) (ebhj : P.b 7 9) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdn : P.r 3 13) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfhkilndm P erbf erbm erdm erdn erfh erhk erik eril erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdfhkilnm P erbd erbm erdf erfh erhk erik eril erln ermn)
    (fun ebmn => cybabchjigfedmn P ebab eban ebbc ebch ebde ebdm ebef ebfg ebgi ebhj ebij ebmn))
theorem piece2621 (ebab : P.b 0 1) (ebak : P.b 0 10) (eban : P.b 0 13) (ebbg : P.b 1 6) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebgi : P.b 6 8) (ebhj : P.b 7 9) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnlikhf P erbd erbf erdm erfh erhk erik eril erln ermn)
    (fun ebmn => cybakcdefjhgbmn P ebak eban ebbg ebbm ebcd ebck ebde ebef ebfj ebgh ebhj ebmn))
    (fun ebdm => cybabmdefgijhck P ebab ebak ebbm ebch ebck ebde ebdm ebef ebfg ebgi ebhj ebij)
theorem piece2627 (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebci : P.b 2 8) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebel : P.b 4 11) (ebgk : P.b 6 10) (ebij : P.b 8 9) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbk : P.r 1 10) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdk : P.r 3 10) (erfh : P.r 5 7) (erhl : P.r 7 11) (eril : P.r 8 11) (erin : P.r 8 13) (erkm : P.r 10 12) : False :=
  fork1_12 P
    (fun erbm => cyrbmkdfhlin P erbm erbn erdf erdk erfh erhl eril erin erkm)
    (fun ebbm => fork12_13 P
    (fun ermn => cyrbdfhlinmk P erbd erbk erdf erfh erhl eril erin erkm ermn)
    (fun ebmn => cybakgdeljicbmn P ebak eban ebbc ebbm ebci ebde ebdg ebel ebgk ebij ebjl ebmn))
theorem piece2629 (ebab : P.b 0 1) (ebal : P.b 0 11) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebel : P.b 4 11) (eben : P.b 4 13) (ebgi : P.b 6 8) (ebgk : P.b 6 10) (ebij : P.b 8 9) (ebjl : P.b 9 11) (ebjn : P.b 9 13) (ebkm : P.b 10 12) (erbd : P.r 1 3) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork1_12 P
    (fun erbm => fork12_13 P
    (fun ermn => cyrbdfhkilnm P erbd erbm erdf erfh erhk erik eril erln ermn)
    (fun ebmn => cybabcdeljigkmn P ebab eban ebbc ebcd ebde ebel ebgi ebgk ebij ebjl ebkm ebmn))
    (fun ebbm => cybabmkcdgijnel P ebab ebal ebbm ebcd ebck ebdg ebel eben ebgi ebij ebjn ebkm)
theorem piece2638 (ebak : P.b 0 10) (eban : P.b 0 13) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhj : P.b 7 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erfm : P.r 5 12) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork1_12 P
    (fun erbm => cyrbmfdhkiln P erbm erbn erdf erdh erfm erhk erik eril erln)
    (fun ebbm => fork12_13 P
    (fun ermn => cyrbdhkilnmf P erbd erbf erdh erfm erhk erik eril erln ermn)
    (fun ebmn => cybakcdefghjbmn P ebak eban ebbj ebbm ebcd ebck ebde ebef ebfg ebgh ebhj ebmn))
theorem piece2641 (ebab : P.b 0 1) (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdj : P.b 3 9) (ebef : P.b 4 5) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhj : P.b 7 9) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork1_12 P
    (fun erbm => fork12_13 P
    (fun ermn => cyrbdfhkilnm P erbd erbm erdf erfh erhk erik eril erln ermn)
    (fun ebmn => cybabchgljdefmn P ebab eban ebbc ebch ebde ebdj ebef ebfm ebgh ebgl ebjl ebmn))
    (fun ebbm => cybabmfedjhglck P ebab ebak ebbm ebck ebcl ebde ebdj ebef ebfm ebgh ebgl ebhj)
theorem piece2649 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebci : P.b 2 8) (ebef : P.b 4 5) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebgl : P.b 6 11) (ebij : P.b 8 9) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (erfm : P.r 5 12) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork10_12 P
    (fun erkm => cyrbdhlinkmf P erbd erbf erdh erfm erhl eril erin erkm erkn)
    (fun ebkm => fork12_13 P
    (fun ermn => cyrbdhkilnmf P erbd erbf erdh erfm erhk erik eril erln ermn)
    (fun ebmn => cybabcijlgfenmk P ebab ebak ebbc ebci ebef eben ebfg ebgl ebij ebjl ebkm ebmn))
theorem piece2653 (ebak : P.b 0 10) (ebal : P.b 0 11) (eban : P.b 0 13) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebci : P.b 2 8) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebgn : P.b 6 13) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbk : P.r 1 10) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhl : P.r 7 11) (eril : P.r 8 11) (erin : P.r 8 13) : False :=
  fork10_12 P
    (fun erkm => fork12_13 P
    (fun ermn => cyrbdfhlinmk P erbd erbk erdf erfh erhl eril erin erkm ermn)
    (fun ebmn => cybakjlghcdefmn P ebak eban ebcd ebch ebde ebef ebfm ebgh ebgl ebjk ebjl ebmn))
    (fun ebkm => cybakmfedcijngl P ebak ebal ebcd ebci ebde ebef ebfm ebgl ebgn ebij ebjn ebkm)
theorem piece2663 (ebab : P.b 0 1) (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhj : P.b 7 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnlikhf P erbd erbf erdm erfh erhk erik eril erln ermn)
    (fun ebmn => cybakefjhgdcbmn P ebak eban ebbc ebbm ebcd ebdg ebef ebek ebfj ebgh ebhj ebmn))
    (fun ebdm => cybabmdclghjfek P ebab ebak ebbm ebcd ebcl ebdm ebef ebek ebfj ebgh ebgl ebhj)
theorem piece2670 (ebab : P.b 0 1) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebei : P.b 4 8) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebij : P.b 8 9) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbm : P.r 1 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork10_12 P
    (fun erkm => cyrbdfhlinkm P erbd erbm erdf erfh erhl eril erin erkm erkn)
    (fun ebkm => fork12_13 P
    (fun ermn => cyrbdfhkilnm P erbd erbm erdf erfh erhk erik eril erln ermn)
    (fun ebmn => cybabcdeijlgkmn P ebab eban ebbc ebcd ebde ebei ebgk ebgl ebij ebjl ebkm ebmn))
theorem piece2674 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebei : P.b 4 8) (ebek : P.b 4 10) (ebgi : P.b 6 8) (ebgl : P.b 6 11) (ebij : P.b 8 9) (ebjl : P.b 9 11) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbk : P.r 1 10) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhl : P.r 7 11) (eril : P.r 8 11) (erin : P.r 8 13) : False :=
  fork10_12 P
    (fun erkm => fork12_13 P
    (fun ermn => cyrbdfhlinmk P erbd erbk erdf erfh erhl eril erin erkm ermn)
    (fun ebmn => cybakeijlgdcbmn P ebak eban ebbc ebbm ebcd ebdg ebei ebek ebgl ebij ebjl ebmn))
    (fun ebkm => cybabmkedgijncl P ebab ebal ebbm ebcl ebcn ebde ebdg ebek ebgi ebij ebjn ebkm)
theorem piece2682 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebei : P.b 4 8) (ebgl : P.b 6 11) (ebgn : P.b 6 13) (ebij : P.b 8 9) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbm : P.r 1 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork10_12 P
    (fun erkm => cyrbdfhlinkm P erbd erbm erdf erfh erhl eril erin erkm erkn)
    (fun ebkm => fork12_13 P
    (fun ermn => cyrbdfhkilnm P erbd erbm erdf erfh erhk erik eril erln ermn)
    (fun ebmn => cybabcdeijlgnmk P ebab ebak ebbc ebcd ebde ebei ebgl ebgn ebij ebjl ebkm ebmn))
theorem piece2686 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebei : P.b 4 8) (ebfg : P.b 5 6) (ebgl : P.b 6 11) (ebgn : P.b 6 13) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbk : P.r 1 10) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhl : P.r 7 11) (eril : P.r 8 11) (erin : P.r 8 13) : False :=
  fork10_12 P
    (fun erkm => fork12_13 P
    (fun ermn => cyrbdfhlinmk P erbd erbk erdf erfh erhl eril erin erkm ermn)
    (fun ebmn => cybabmncdefgljk P ebab ebak ebbm ebcd ebcn ebde ebef ebfg ebgl ebjk ebjl ebmn))
    (fun ebkm => cybabmkjiefgncl P ebab ebal ebbm ebcl ebcn ebef ebei ebfg ebgn ebij ebjk ebkm)
theorem piece2692 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebef : P.b 4 5) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhj : P.b 7 9) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdn : P.r 3 13) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfhkilndm P erbf erbm erdm erdn erfh erhk erik eril erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdfhkilnm P erbd erbm erdf erfh erhk erik eril erln ermn)
    (fun ebmn => cybabcdmnefghjk P ebab ebak ebbc ebcd ebdm ebef eben ebfg ebgh ebhj ebjk ebmn))
theorem piece2694 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhj : P.b 7 9) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnlikhf P erbd erbf erdm erfh erhk erik eril erln ermn)
    (fun ebmn => cybabmncdefghjk P ebab ebak ebbm ebcd ebcn ebde ebef ebfg ebgh ebhj ebjk ebmn))
    (fun ebdm => cybabmdclefghjk P ebab ebak ebbm ebcd ebcl ebdm ebef ebel ebfg ebgh ebhj ebjk)
theorem piece2699 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebef : P.b 4 5) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebgl : P.b 6 11) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbf : P.r 1 5) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdn : P.r 3 13) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfhkilndm P erbf erbm erdm erdn erfh erhk erik eril erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrblikhfdnm P erbl erbm erdf erdn erfh erhk erik eril ermn)
    (fun ebmn => cybabcdmnefgljk P ebab ebak ebbc ebcd ebdm ebef eben ebfg ebgl ebjk ebjl ebmn))
theorem piece2702 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebef : P.b 4 5) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebgl : P.b 6 11) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (ebjn : P.b 9 13) (erbf : P.r 1 5) (erbn : P.r 1 13) (erdl : P.r 3 11) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbfhkildmn P erbf erbn erdl erdm erfh erhk erik eril ermn)
    (fun ebmn => cybabmncdefgljk P ebab ebak ebbm ebcd ebcn ebde ebef ebfg ebgl ebjk ebjl ebmn))
    (fun ebdm => cybabmdclgfenjk P ebab ebak ebbm ebcd ebcl ebdm ebef eben ebfg ebgl ebjk ebjn)
theorem piece2716 (ebad : P.b 0 3) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebch : P.b 2 7) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebin : P.b 8 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdn : P.r 3 13) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfhkilndm P erbf erbm erdm erdn erfh erhk erik eril erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdfhkilnm P erbd erbm erdf erfh erhk erik eril erln ermn)
    (fun ebmn => cybadmnihcbefgk P ebad ebak ebbc ebbe ebch ebdm ebef ebfg ebgk ebhi ebin ebmn))
theorem piece2719 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebak : P.b 0 10) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgi : P.b 6 8) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebin : P.b 8 13) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnlikhf P erbd erbf erdm erfh erhk erik eril erln ermn)
    (fun ebmn => cybabmnihcdefgk P ebab ebak ebbm ebcd ebch ebde ebef ebfg ebgk ebhi ebin ebmn))
    (fun ebdm => cybabmdckjighef P ebab ebaf ebbm ebcd ebck ebdm ebef ebeh ebgh ebgi ebij ebjk)
theorem piece2743 (ebad : P.b 0 3) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebci : P.b 2 8) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhn : P.b 7 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdn : P.r 3 13) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfhkilndm P erbf erbm erdm erdn erfh erhk erik eril erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdfhkilnm P erbd erbm erdf erfh erhk erik eril erln ermn)
    (fun ebmn => cybadmnhicbefgk P ebad ebak ebbc ebbe ebci ebdm ebef ebfg ebgk ebhi ebhn ebmn))
theorem piece2747 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebak : P.b 0 10) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebci : P.b 2 8) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgi : P.b 6 8) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhj : P.b 7 9) (ebhn : P.b 7 13) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnlikhf P erbd erbf erdm erfh erhk erik eril erln ermn)
    (fun ebmn => cybabmnhicdefgk P ebab ebak ebbm ebcd ebci ebde ebef ebfg ebgk ebhi ebhn ebmn))
    (fun ebdm => cybabmdcigkjhef P ebab ebaf ebbm ebcd ebci ebdm ebef ebeh ebgi ebgk ebhj ebjk)
theorem piece2771 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebci : P.b 2 8) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebkn : P.b 10 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdn : P.r 3 13) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfhkilndm P erbf erbm erdm erdn erfh erhk erik eril erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdfhkilnm P erbd erbm erdf erfh erhk erik eril erln ermn)
    (fun ebmn => cybabefghicdmnk P ebab ebak ebbe ebcd ebci ebdm ebef ebfg ebgh ebhi ebkn ebmn))
theorem piece2773 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebci : P.b 2 8) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgi : P.b 6 8) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkn : P.b 10 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnlikhf P erbd erbf erdm erfh erhk erik eril erln ermn)
    (fun ebmn => cybadefghicbmnk P ebad ebak ebbc ebbm ebci ebde ebef ebfg ebgh ebhi ebkn ebmn))
    (fun ebdm => cybabmdckjighef P ebab ebaf ebbm ebcd ebck ebdm ebef ebeh ebgh ebgi ebij ebjk)
theorem piece2795 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebeh : P.b 4 7) (ebfn : P.b 5 13) (ebgi : P.b 6 8) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdn : P.r 3 13) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfhkilndm P erbf erbm erdm erdn erfh erhk erik eril erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdfhkilnm P erbd erbm erdf erfh erhk erik eril erln ermn)
    (fun ebmn => cybabehigkcdmnf P ebab ebaf ebbe ebcd ebck ebdm ebeh ebfn ebgi ebgk ebhi ebmn))
theorem piece2798 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfn : P.b 5 13) (ebgh : P.b 6 7) (ebgi : P.b 6 8) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnlikhf P erbd erbf erdm erfh erhk erik eril erln ermn)
    (fun ebmn => cybadehigkcbmnf P ebad ebaf ebbc ebbm ebck ebde ebeh ebfn ebgi ebgk ebhi ebmn))
    (fun ebdm => cybabmdckjighef P ebab ebaf ebbm ebcd ebck ebdm ebef ebeh ebgh ebgi ebij ebjk)
theorem piece2822 (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbh : P.r 1 7) (erbm : P.r 1 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (erfn : P.r 5 13) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbhkilnfdm P erbh erbm erdf erdm erfn erhk erik eril erln)
    (fun ebdm => fork0_12 P
    (fun eram => cyrambdfhkin P eram eran erbd erbm erdf erfh erhk erik erin)
    (fun ebam => cybakjihgfebcdm P ebak ebam ebbc ebbe ebcd ebdm ebef ebfg ebgh ebhi ebij ebjk))
theorem piece2826 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebdj : P.b 3 9) (ebdn : P.b 3 13) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebei : P.b 4 8) (ebgi : P.b 6 8) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnlikhf P erbd erbf erdm erfh erhk erik eril erln ermn)
    (fun ebmn => cybadnmbckgihef P ebad ebaf ebbc ebbm ebck ebdn ebef ebeh ebgi ebgk ebhi ebmn))
    (fun ebdm => cybabmdjkgiehcf P ebab ebaf ebbm ebcf ebch ebdj ebdm ebeh ebei ebgi ebgk ebjk)
theorem piece2853 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebgi : P.b 6 8) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdn : P.r 3 13) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfhkilndm P erbf erbm erdm erdn erfh erhk erik eril erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdfhkilnm P erbd erbm erdf erfh erhk erik eril erln ermn)
    (fun ebmn => cybabnmdckgihef P ebab ebaf ebbn ebcd ebck ebdm ebef ebeh ebgi ebgk ebhi ebmn))
theorem piece2855 (ebad : P.b 0 3) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgi : P.b 6 8) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (erin : P.r 8 13) : False :=
  fork3_12 P
    (fun erdm => fork0_12 P
    (fun eram => cyramdbfhkin P eram eran erbd erbf erdm erfh erhk erik erin)
    (fun ebam => cybakjihgfedcbm P ebak ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi ebij ebjk))
    (fun ebdm => cybadmbcfehgijk P ebad ebak ebbc ebbm ebcf ebdm ebef ebeh ebgh ebgi ebij ebjk)
theorem piece2896 (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdn : P.r 3 13) (erfh : P.r 5 7) (erhj : P.r 7 9) (erhl : P.r 7 11) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfhjlkndm P erbf erbm erdm erdn erfh erhj erjl erkl erkn)
    (fun ebdm => fork0_12 P
    (fun eram => cyrambdfhljn P eram eran erbd erbm erdf erfh erhl erjl erjn)
    (fun ebam => cybakjihgfebcdm P ebak ebam ebbc ebbe ebcd ebdm ebef ebfg ebgh ebhi ebij ebjk))
theorem piece2900 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfh : P.r 5 7) (erhl : P.r 7 11) (erjl : P.r 9 11) (erjn : P.r 9 13) : False :=
  fork3_12 P
    (fun erdm => fork0_12 P
    (fun eram => cyramdbfhljn P eram eran erbd erbf erdm erfh erhl erjl erjn)
    (fun ebam => cybakjihgfedcbm P ebak ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi ebij ebjk))
    (fun ebdm => cybabmdckijghef P ebab ebaf ebbm ebcd ebck ebdm ebef ebeh ebgh ebgj ebij ebik)
theorem piece2905 (ebab : P.b 0 1) (ebah : P.b 0 7) (ebbe : P.b 1 4) (ebcf : P.b 2 5) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (ebin : P.b 8 13) (erbd : P.r 1 3) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhm : P.r 7 12) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork9_12 P
    (fun erjm => cyrbjmhdfkln P erbj erbn erdf erdh erfk erhm erjm erkl erln)
    (fun ebjm => fork12_13 P
    (fun ermn => cyrbdfjlknmh P erbd erbh erdf erfj erhm erjl erkl erkn ermn)
    (fun ebmn => cybabedgfcjmnih P ebab ebah ebbe ebcf ebcj ebde ebdg ebfg ebhi ebin ebjm ebmn))
theorem piece2909 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgl : P.b 6 11) (ebhm : P.b 7 12) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebin : P.b 8 13) (erbd : P.r 1 3) (erbj : P.r 1 9) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhk : P.r 7 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork9_12 P
    (fun erjm => fork12_13 P
    (fun ermn => cyrbdfhklnmj P erbd erbj erdf erfh erhk erjm erkl erln ermn)
    (fun ebmn => cybafgdebcjinmh P ebaf ebah ebbc ebbe ebcj ebde ebdg ebfg ebhm ebij ebin ebmn))
    (fun ebjm => cybabcdefglijmh P ebab ebah ebbc ebcd ebde ebef ebfg ebgl ebhm ebij ebil ebjm)
theorem piece2918 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebbe : P.b 1 4) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebfg : P.b 5 6) (ebgn : P.b 6 13) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhn : P.r 7 13) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork7_12 P
    (fun erhm => cyrbdjlknhmf P erbd erbf erdj erfm erhm erhn erjl erkl erkn)
    (fun ebhm => fork12_13 P
    (fun ermn => cyrbdhjlknmf P erbd erbf erdh erfm erhj erjl erkl erkn ermn)
    (fun ebmn => cybabedijchmngf P ebab ebaf ebbe ebch ebcj ebde ebdi ebfg ebgn ebhm ebij ebmn))
theorem piece2920 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebbe : P.b 1 4) (ebcf : P.b 2 5) (ebcj : P.b 2 9) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebgn : P.b 6 13) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbh : P.r 1 7) (erdf : P.r 3 5) (erfj : P.r 5 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork7_12 P
    (fun erhm => fork12_13 P
    (fun ermn => cyrbdfjlknmh P erbd erbh erdf erfj erhm erjl erkl erkn ermn)
    (fun ebmn => cybabedijcfmngh P ebab ebah ebbe ebcf ebcj ebde ebdi ebfm ebgh ebgn ebij ebmn))
    (fun ebhm => cybabedijclghmf P ebab ebaf ebbe ebcj ebcl ebde ebdi ebfm ebgh ebgl ebhm ebij)
theorem piece2926 (ebaf : P.b 0 5) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebch : P.b 2 7) (ebej : P.b 4 9) (ebgh : P.b 6 7) (ebgn : P.b 6 13) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbh : P.r 1 7) (erdf : P.r 3 5) (erdj : P.r 3 9) (erfj : P.r 5 9) (erfn : P.r 5 13) (erhm : P.r 7 12) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork5_12 P
    (fun erfm => cyrbdjlknfmh P erbd erbh erdj erfm erfn erhm erjl erkl erkn)
    (fun ebfm => fork12_13 P
    (fun ermn => cyrbdfjlknmh P erbd erbh erdf erfj erhm erjl erkl erkn ermn)
    (fun ebmn => cybafmnghcbejil P ebaf ebal ebbc ebbe ebch ebej ebfm ebgh ebgn ebij ebil ebmn))
theorem piece2930 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebch : P.b 2 7) (ebcl : P.b 2 11) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgl : P.b 6 11) (ebgn : P.b 6 13) (ebhm : P.b 7 12) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebin : P.b 8 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork5_12 P
    (fun erfm => fork12_13 P
    (fun ermn => cyrbdhjlknmf P erbd erbf erdh erfm erhj erjl erkl erkn ermn)
    (fun ebmn => cybabejilchmngf P ebab ebaf ebbe ebch ebcl ebej ebfg ebgn ebhm ebij ebil ebmn))
    (fun ebfm => cybafmhcbejingl P ebaf ebal ebbc ebbe ebch ebej ebfm ebgl ebgn ebhm ebij ebin)
theorem piece2938 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbg : P.b 1 6) (ebcf : P.b 2 5) (ebcj : P.b 2 9) (ebde : P.b 3 4) (eben : P.b 4 13) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfn : P.r 5 13) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork5_12 P
    (fun erfm => cyrbdmfnkljh P erbd erbh erdm erfm erfn erhj erjl erkl erkn)
    (fun ebfm => fork12_13 P
    (fun ermn => cyrbdmnkljhf P erbd erbf erdm erfh erhj erjl erkl erkn ermn)
    (fun ebmn => cybabghijcfmned P ebab ebad ebbg ebcf ebcj ebde eben ebfm ebgh ebhi ebij ebmn))
theorem piece2940 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebcl : P.b 2 11) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebel : P.b 4 11) (eben : P.b 4 13) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork5_12 P
    (fun erfm => fork12_13 P
    (fun ermn => cyrbdhjlknmf P erbd erbf erdh erfm erhj erjl erkl erkn ermn)
    (fun ebmn => cybabghijcdmnef P ebab ebaf ebbg ebcd ebcj ebdm ebef eben ebgh ebhi ebij ebmn))
    (fun ebfm => cybabghijclefmd P ebab ebad ebbg ebcj ebcl ebdm ebef ebel ebfm ebgh ebhi ebij)
theorem piece2945 (ebad : P.b 0 3) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcf : P.b 2 5) (ebef : P.b 4 5) (eben : P.b 4 13) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erdh : P.r 3 7) (erdn : P.r 3 13) (erfm : P.r 5 12) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfmdnkljh P erbf erbh erdm erdn erfm erhj erjl erkl erkn)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdhjlknmf P erbd erbf erdh erfm erhj erjl erkl erkn ermn)
    (fun ebmn => cybadmnefcbihgl P ebad ebal ebbc ebbi ebcf ebdm ebef eben ebgh ebgl ebhi ebmn))
theorem piece2950 (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebde : P.b 3 4) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebgl : P.b 6 11) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhn : P.r 7 13) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork7_12 P
    (fun erhm => cyrbdjlknhmf P erbd erbf erdj erfm erhm erhn erjl erkl erkn)
    (fun ebhm => fork12_13 P
    (fun ermn => cyrbdhjlknmf P erbd erbf erdh erfm erhj erjl erkl erkn ermn)
    (fun ebmn => cybadenmhcjilgf P ebad ebaf ebch ebcj ebde eben ebfg ebgl ebhm ebij ebil ebmn))
theorem piece2954 (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebel : P.b 4 11) (eben : P.b 4 13) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebgn : P.b 6 13) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebin : P.b 8 13) (erbd : P.r 1 3) (erbh : P.r 1 7) (erdf : P.r 3 5) (erfj : P.r 5 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork7_12 P
    (fun erhm => fork12_13 P
    (fun ermn => cyrbdfjlknmh P erbd erbh erdf erfj erhm erjl erkl erkn ermn)
    (fun ebmn => cybadenmfcjilgh P ebad ebah ebcf ebcj ebde eben ebfm ebgh ebgl ebij ebil ebmn))
    (fun ebhm => cybadelgnijchmf P ebad ebaf ebch ebcj ebde ebel ebfm ebgl ebgn ebhm ebij ebin)
theorem piece2964 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebcd : P.b 2 3) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdm : P.r 3 12) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork1_12 P
    (fun erbm => cyrbmdfhjlkn P erbm erbn erdf erdm erfh erhj erjl erkl erkn)
    (fun ebbm => fork12_13 P
    (fun ermn => cyrbdmnkljhf P erbd erbf erdm erfh erhj erjl erkl erkn ermn)
    (fun ebmn => cybabmncdefghij P ebab ebaj ebbm ebcd ebcn ebde ebef ebfg ebgh ebhi ebij ebmn))
theorem piece2969 (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebcd : P.b 2 3) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebel : P.b 4 11) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfn : P.r 5 13) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork5_12 P
    (fun erfm => cyrbdmfnkljh P erbd erbh erdm erfm erfn erhj erjl erkl erkn)
    (fun ebfm => fork12_13 P
    (fun ermn => cyrbdmnkljhf P erbd erbf erdm erfh erhj erjl erkl erkn ermn)
    (fun ebmn => cybafmncdelghij P ebaf ebaj ebcd ebcn ebde ebel ebfm ebgh ebgl ebhi ebij ebmn))
theorem piece2973 (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork5_12 P
    (fun erfm => fork12_13 P
    (fun ermn => cyrbdhjlknmf P erbd erbf erdh erfm erhj erjl erkl erkn ermn)
    (fun ebmn => cybadmnclefghij P ebad ebaj ebcl ebcn ebdm ebef ebel ebfg ebgh ebhi ebij ebmn))
    (fun ebfm => cybadmfelcnghij P ebad ebaj ebcl ebcn ebdm ebef ebel ebfm ebgh ebgn ebhi ebij)
theorem piece2985 (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erfm : P.r 5 12) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork1_12 P
    (fun erbm => cyrbmfdhjlkn P erbm erbn erdf erdh erfm erhj erjl erkl erkn)
    (fun ebbm => fork12_13 P
    (fun ermn => cyrbdhjlknmf P erbd erbf erdh erfm erhj erjl erkl erkn ermn)
    (fun ebmn => cybakidefghcbmn P ebak eban ebbc ebbm ebch ebde ebdi ebef ebfg ebgh ebik ebmn))
theorem piece2988 (ebab : P.b 0 1) (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebil : P.b 8 11) (erbd : P.r 1 3) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork1_12 P
    (fun erbm => fork12_13 P
    (fun ermn => cyrbdfhjlknm P erbd erbm erdf erfh erhj erjl erkl erkn ermn)
    (fun ebmn => cybabchglidefmn P ebab eban ebbc ebch ebde ebdi ebef ebfm ebgh ebgl ebil ebmn))
    (fun ebbm => cybabmfedihglck P ebab ebak ebbm ebck ebcl ebde ebdi ebef ebfm ebgh ebgl ebhi)
theorem piece2994 (ebal : P.b 0 11) (eban : P.b 0 13) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhn : P.r 7 13) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork7_12 P
    (fun erhm => cyrbdjlknhmf P erbd erbf erdj erfm erhm erhn erjl erkl erkn)
    (fun ebhm => fork12_13 P
    (fun ermn => cyrbdhjlknmf P erbd erbf erdh erfm erhj erjl erkl erkn ermn)
    (fun ebmn => cybalijcdefghmn P ebal eban ebcd ebcj ebde ebef ebfg ebgh ebhm ebij ebil ebmn))
theorem piece2998 (ebal : P.b 0 11) (eban : P.b 0 13) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebin : P.b 8 13) (erbd : P.r 1 3) (erbh : P.r 1 7) (erdf : P.r 3 5) (erfj : P.r 5 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork7_12 P
    (fun erhm => fork12_13 P
    (fun ermn => cyrbdfjlknmh P erbd erbh erdf erfj erhm erjl erkl erkn ermn)
    (fun ebmn => cybalghijcdefmn P ebal eban ebcd ebcj ebde ebef ebfm ebgh ebgl ebhi ebij ebmn))
    (fun ebhm => cybalghmfedcjin P ebal eban ebcd ebcj ebde ebef ebfm ebgh ebgl ebhm ebij ebin)
theorem piece3007 (ebab : P.b 0 1) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdn : P.r 3 13) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfhjlkndm P erbf erbm erdm erdn erfh erhj erjl erkl erkn)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdfhjlknm P erbd erbm erdf erfh erhj erjl erkl erkn ermn)
    (fun ebmn => cybabclgfihedmn P ebab eban ebbc ebcl ebde ebdm ebeh ebfg ebfi ebgl ebhi ebmn))
theorem piece3011 (ebab : P.b 0 1) (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnkljhf P erbd erbf erdm erfh erhj erjl erkl erkn ermn)
    (fun ebmn => cybakefghidcbmn P ebak eban ebbc ebbm ebcd ebdi ebef ebek ebfg ebgh ebhi ebmn))
    (fun ebdm => cybabmdclghifek P ebab ebak ebbm ebcd ebcl ebdm ebef ebek ebfi ebgh ebgl ebhi)
theorem piece3018 (ebab : P.b 0 1) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcl : P.b 2 11) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbm : P.r 1 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhn : P.r 7 13) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork7_12 P
    (fun erhm => cyrbdfjlknhm P erbd erbm erdf erfj erhm erhn erjl erkl erkn)
    (fun ebhm => fork12_13 P
    (fun ermn => cyrbdfhjlknm P erbd erbm erdf erfh erhj erjl erkl erkn ermn)
    (fun ebmn => cybabclijefghmn P ebab eban ebbc ebcl ebef ebej ebfg ebgh ebhm ebij ebil ebmn))
theorem piece3022 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbm : P.b 1 12) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebin : P.b 8 13) (erbd : P.r 1 3) (erbh : P.r 1 7) (erdf : P.r 3 5) (erfj : P.r 5 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork7_12 P
    (fun erhm => fork12_13 P
    (fun ermn => cyrbdfjlknmh P erbd erbh erdf erfj erhm erjl erkl erkn ermn)
    (fun ebmn => cybabmnclghijek P ebab ebak ebbm ebcl ebcn ebej ebek ebgh ebgl ebhi ebij ebmn))
    (fun ebhm => cybabmhglcnijek P ebab ebak ebbm ebcl ebcn ebej ebek ebgh ebgl ebhm ebij ebin)
theorem piece3030 (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebef : P.b 4 5) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebil : P.b 8 11) (erbf : P.r 1 5) (erbk : P.r 1 10) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdn : P.r 3 13) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfhjlkndm P erbf erbm erdm erdn erfh erhj erjl erkl erkn)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbkljhfdnm P erbk erbm erdf erdn erfh erhj erjl erkl ermn)
    (fun ebmn => cybabcdmnefghil P ebab ebal ebbc ebcd ebdm ebef eben ebfg ebgh ebhi ebil ebmn))
theorem piece3034 (ebab : P.b 0 1) (ebal : P.b 0 11) (eban : P.b 0 13) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebef : P.b 4 5) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebil : P.b 8 11) (erbf : P.r 1 5) (erbn : P.r 1 13) (erdk : P.r 3 10) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbfhjlkdmn P erbf erbn erdk erdm erfh erhj erjl erkl ermn)
    (fun ebmn => cybabmncdefghil P ebab ebal ebbm ebcd ebcn ebde ebef ebfg ebgh ebhi ebil ebmn))
    (fun ebdm => cybabmdclihgfen P ebab eban ebbm ebcd ebcl ebdm ebef eben ebfg ebgh ebhi ebil)
theorem piece3046 (ebad : P.b 0 3) (ebah : P.b 0 7) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcj : P.b 2 9) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebjk : P.b 9 10) (ebkn : P.b 10 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdk : P.r 3 10) (erfh : P.r 5 7) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfhjnlkdm P erbf erbm erdk erdm erfh erhj erjn erkl erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdfhkljnm P erbd erbm erdf erfh erhk erjl erjn erkl ermn)
    (fun ebmn => cybadmnkjcbefgh P ebad ebah ebbc ebbe ebcj ebdm ebef ebfg ebgh ebjk ebkn ebmn))
theorem piece3050 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjk : P.b 9 10) (ebkn : P.b 10 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfh : P.r 5 7) (erhk : P.r 7 10) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnjlkhf P erbd erbf erdm erfh erhk erjl erjn erkl ermn)
    (fun ebmn => cybabmnkjcdefgh P ebab ebah ebbm ebcd ebcj ebde ebef ebfg ebgh ebjk ebkn ebmn))
    (fun ebdm => cybabmdckijghef P ebab ebaf ebbm ebcd ebck ebdm ebef ebeh ebgh ebgj ebij ebik)
theorem piece3076 (ebad : P.b 0 3) (ebah : P.b 0 7) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebck : P.b 2 10) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebjk : P.b 9 10) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdn : P.r 3 13) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfhjlkndm P erbf erbm erdm erdn erfh erhj erjl erkl erkn)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdfhjlknm P erbd erbm erdf erfh erhj erjl erkl erkn ermn)
    (fun ebmn => cybadmnjkcbefgh P ebad ebah ebbc ebbe ebck ebdm ebef ebfg ebgh ebjk ebjn ebmn))
theorem piece3079 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjk : P.b 9 10) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnkljhf P erbd erbf erdm erfh erhj erjl erkl erkn ermn)
    (fun ebmn => cybabmnjkcdefgh P ebab ebah ebbm ebcd ebck ebde ebef ebfg ebgh ebjk ebjn ebmn))
    (fun ebdm => cybabmdckijghef P ebab ebaf ebbm ebcd ebck ebdm ebef ebeh ebgh ebgj ebij ebik)
theorem piece3101 (ebab : P.b 0 1) (ebah : P.b 0 7) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgj : P.b 6 9) (ebhn : P.b 7 13) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdn : P.r 3 13) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfhjlkndm P erbf erbm erdm erdn erfh erhj erjl erkl erkn)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdfhjlknm P erbd erbm erdf erfh erhj erjl erkl erkn ermn)
    (fun ebmn => cybabefgjkcdmnh P ebab ebah ebbe ebcd ebck ebdm ebef ebfg ebgj ebhn ebjk ebmn))
theorem piece3104 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhn : P.b 7 13) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnkljhf P erbd erbf erdm erfh erhj erjl erkl erkn ermn)
    (fun ebmn => cybadefgjkcbmnh P ebad ebah ebbc ebbm ebck ebde ebef ebfg ebgj ebhn ebjk ebmn))
    (fun ebdm => cybabmdckijghef P ebab ebaf ebbm ebcd ebck ebdm ebef ebeh ebgh ebgj ebij ebik)
theorem piece3131 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebeh : P.b 4 7) (ebfn : P.b 5 13) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdn : P.r 3 13) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfhjlkndm P erbf erbm erdm erdn erfh erhj erjl erkl erkn)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdfhjlknm P erbd erbm erdf erfh erhj erjl erkl erkn ermn)
    (fun ebmn => cybabehgjkcdmnf P ebab ebaf ebbe ebcd ebck ebdm ebeh ebfn ebgh ebgj ebjk ebmn))
theorem piece3134 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfn : P.b 5 13) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnkljhf P erbd erbf erdm erfh erhj erjl erkl erkn ermn)
    (fun ebmn => cybadehgjkcbmnf P ebad ebaf ebbc ebbm ebck ebde ebeh ebfn ebgh ebgj ebjk ebmn))
    (fun ebdm => cybabmdckijghef P ebab ebaf ebbm ebcd ebck ebdm ebef ebeh ebgh ebgj ebij ebik)
theorem piece3158 (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbh : P.r 1 7) (erbm : P.r 1 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (erfn : P.r 5 13) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbhjlknfdm P erbh erbm erdf erdm erfn erhj erjl erkl erkn)
    (fun ebdm => fork0_12 P
    (fun eram => cyrambdfhjln P eram eran erbd erbm erdf erfh erhj erjl erln)
    (fun ebam => cybakjihgfebcdm P ebak ebam ebbc ebbe ebcd ebdm ebef ebfg ebgh ebhi ebij ebjk))
theorem piece3162 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebdi : P.b 3 8) (ebdn : P.b 3 13) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebik : P.b 8 10) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnkljhf P erbd erbf erdm erfh erhj erjl erkl erkn ermn)
    (fun ebmn => cybadnmbckjghef P ebad ebaf ebbc ebbm ebck ebdn ebef ebeh ebgh ebgj ebjk ebmn))
    (fun ebdm => cybabmdikgjehcf P ebab ebaf ebbm ebcf ebch ebdi ebdm ebeh ebej ebgj ebgk ebik)
theorem piece3191 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdn : P.r 3 13) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfhjlkndm P erbf erbm erdm erdn erfh erhj erjl erkl erkn)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdfhjlknm P erbd erbm erdf erfh erhj erjl erkl erkn ermn)
    (fun ebmn => cybabnmdckjghef P ebab ebaf ebbn ebcd ebck ebdm ebef ebeh ebgh ebgj ebjk ebmn))
theorem piece3195 (ebad : P.b 0 3) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => fork0_12 P
    (fun eram => cyramdbfhjln P eram eran erbd erbf erdm erfh erhj erjl erln)
    (fun ebam => cybakjihgfedcbm P ebak ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi ebij ebjk))
    (fun ebdm => cybadmbcfehgjik P ebad ebak ebbc ebbm ebcf ebdm ebef ebeh ebgh ebgj ebij ebik)
theorem piece3353 (ebag : P.b 0 6) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebbh : P.b 1 7) (ebce : P.b 2 4) (ebdh : P.b 3 7) (ebdj : P.b 3 9) (ebef : P.b 4 5) (ebfn : P.b 5 13) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbe : P.r 1 4) (erdg : P.r 3 6) (erdi : P.r 3 8) (erem : P.r 4 12) (ergi : P.r 6 8) (ergn : P.r 6 13) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork6_12 P
    (fun ergm => cyrbdiklngme P erbd erbe erdi erem ergm ergn erik erkl erln)
    (fun ebgm => fork12_13 P
    (fun ermn => cyrbdgiklnme P erbd erbe erdg erem ergi erik erkl erln ermn)
    (fun ebmn => cybagmnfecbhdji P ebag ebai ebbc ebbh ebce ebdh ebdj ebef ebfn ebgm ebij ebmn))
theorem piece3363 (ebag : P.b 0 6) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbh : P.b 1 7) (ebce : P.b 2 4) (ebef : P.b 4 5) (ebfn : P.b 5 13) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbe : P.r 1 4) (erdg : P.r 3 6) (erdi : P.r 3 8) (erem : P.r 4 12) (ergi : P.r 6 8) (ergn : P.r 6 13) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork6_12 P
    (fun ergm => cyrbdiklngme P erbd erbe erdi erem ergm ergn erik erkl erln)
    (fun ebgm => fork12_13 P
    (fun ermn => cyrbdgiklnme P erbd erbe erdg erem ergi erik erkl erln ermn)
    (fun ebmn => cybagmnfecbhijk P ebag ebak ebbc ebbh ebce ebef ebfn ebgm ebhi ebij ebjk ebmn))
theorem piece3367 (ebab : P.b 0 1) (ebag : P.b 0 6) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbh : P.b 1 7) (ebce : P.b 2 4) (ebck : P.b 2 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebfn : P.b 5 13) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbg : P.r 1 6) (erdi : P.r 3 8) (erei : P.r 4 8) (erek : P.r 4 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork6_12 P
    (fun ergm => fork12_13 P
    (fun ermn => cyrbdieklnmg P erbd erbg erdi erei erek ergm erkl erln ermn)
    (fun ebmn => cybabhijkcemnfg P ebab ebag ebbh ebce ebck ebem ebfg ebfn ebhi ebij ebjk ebmn))
    (fun ebgm => cybagmecbhijnfl P ebag ebal ebbc ebbh ebce ebem ebfl ebfn ebgm ebhi ebij ebjn)
theorem piece3404 (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcl : P.b 2 11) (ebdf : P.b 3 5) (ebdh : P.b 3 7) (ebfk : P.b 5 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbk : P.r 1 10) (erbn : P.r 1 13) (erdg : P.r 3 6) (erdk : P.r 3 10) (ereg : P.r 4 6) (erei : P.r 4 8) (eril : P.r 8 11) (erkm : P.r 10 12) (erln : P.r 11 13) : False :=
  fork1_12 P
    (fun erbm => cyrbmkdgeiln P erbm erbn erdg erdk ereg erei eril erkm erln)
    (fun ebbm => fork12_13 P
    (fun ermn => cyrbdgeilnmk P erbd erbk erdg ereg erei eril erkm erln ermn)
    (fun ebmn => cybakfdhijlcbmn P ebak eban ebbc ebbm ebcl ebdf ebdh ebfk ebhi ebij ebjl ebmn))
theorem piece3455 (ebab : P.b 0 1) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcl : P.b 2 11) (ebdj : P.b 3 9) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbm : P.r 1 12) (erdg : P.r 3 6) (ereg : P.r 4 6) (erei : P.r 4 8) (ergn : P.r 6 13) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbeiklngdm P erbe erbm erdg erdm erei ergn erik erkl erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdgeiklnm P erbd erbm erdg ereg erei erik erkl erln ermn)
    (fun ebmn => cybabclfehgjdmn P ebab eban ebbc ebcl ebdj ebdm ebef ebeh ebfl ebgh ebgj ebmn))
theorem piece3458 (ebab : P.b 0 1) (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhj : P.b 7 9) (ebhk : P.b 7 10) (erbd : P.r 1 3) (erbe : P.r 1 4) (ereg : P.r 4 6) (ergi : P.r 6 8) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnlkige P erbd erbe erdm ereg ergi erik erkl erln ermn)
    (fun ebmn => cybakhjgfedcbmn P ebak eban ebbc ebbm ebcd ebde ebef ebfg ebgj ebhj ebhk ebmn))
    (fun ebdm => cybabmdclfejghk P ebab ebak ebbm ebcd ebcl ebdm ebef ebej ebfl ebgh ebgj ebhk)
theorem piece3511 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbn : P.r 1 13) (erdg : P.r 3 6) (ereh : P.r 4 7) (ergj : P.r 6 9) (erhk : P.r 7 10) (erjl : P.r 9 11) (erkl : P.r 10 11) : False :=
  fork3_13 P
    (fun erdn => cyrbehkljgdn P erbe erbn erdg erdn ereh ergj erhk erjl erkl)
    (fun ebdn => fork4_13 P
    (fun eren => cyrbdgjlkhen P erbd erbn erdg ereh eren ergj erhk erjl erkl)
    (fun eben => cybabcdnefghijk P ebab ebak ebbc ebcd ebdn ebef eben ebfg ebgh ebhi ebij ebjk))
theorem piece3514 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbg : P.r 1 6) (ereh : P.r 4 7) (ergj : P.r 6 9) (erhk : P.r 7 10) (erjl : P.r 9 11) (erkl : P.r 10 11) : False :=
  fork3_13 P
    (fun erdn => fork4_13 P
    (fun eren => cyrbdnehkljg P erbd erbg erdn ereh eren ergj erhk erjl erkl)
    (fun eben => cybakjihgfenbcl P ebak ebal ebbc ebbn ebcl ebef eben ebfg ebgh ebhi ebij ebjk))
    (fun ebdn => cybabndclfghijk P ebab ebak ebbn ebcd ebcl ebdn ebfg ebfl ebgh ebhi ebij ebjk)
theorem piece3531 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbc : P.b 1 2) (ebce : P.b 2 4) (ebef : P.b 4 5) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbm : P.r 1 12) (erdg : P.r 3 6) (ereg : P.r 4 6) (erei : P.r 4 8) (ergn : P.r 6 13) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbeiklngdm P erbe erbm erdg erdm erei ergn erik erkl erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdgeiklnm P erbd erbm erdg ereg erei erik erkl erln ermn)
    (fun ebmn => cybabcefihgjnmd P ebab ebad ebbc ebce ebdm ebef ebfi ebgh ebgj ebhi ebjn ebmn))
theorem piece3535 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebae : P.b 0 4) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebce : P.b 2 4) (ebck : P.b 2 10) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbe : P.r 1 4) (ereg : P.r 4 6) (ergi : P.r 6 8) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnlkige P erbd erbe erdm ereg ergi erik erkl erln ermn)
    (fun ebmn => cybabmnjghifecd P ebab ebad ebbm ebcd ebce ebef ebfi ebgh ebgj ebhi ebjn ebmn))
    (fun ebdm => cybabmdckjihgfe P ebab ebae ebbm ebcd ebck ebdm ebef ebfg ebgh ebhi ebij ebjk)
theorem piece3541 (ebab : P.b 0 1) (ebag : P.b 0 6) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbh : P.b 1 7) (ebce : P.b 2 4) (ebci : P.b 2 8) (ebdh : P.b 3 7) (ebdj : P.b 3 9) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebfn : P.b 5 13) (ebij : P.b 8 9) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbg : P.r 1 6) (erdi : P.r 3 8) (erei : P.r 4 8) (erek : P.r 4 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork6_12 P
    (fun ergm => fork12_13 P
    (fun ermn => cyrbdieklnmg P erbd erbg erdi erei erek ergm erkl erln ermn)
    (fun ebmn => cybabhdjicemnfg P ebab ebag ebbh ebce ebci ebdh ebdj ebem ebfg ebfn ebij ebmn))
    (fun ebgm => cybagmecbhdjnfl P ebag ebal ebbc ebbh ebce ebdh ebdj ebem ebfl ebfn ebgm ebjn)
theorem piece3548 (ebab : P.b 0 1) (ebag : P.b 0 6) (ebbj : P.b 1 9) (ebce : P.b 2 4) (ebcl : P.b 2 11) (ebfg : P.b 5 6) (ebfn : P.b 5 13) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbn : P.r 1 13) (erdg : P.r 3 6) (erdi : P.r 3 8) (erei : P.r 4 8) (erek : P.r 4 10) (ergm : P.r 6 12) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork4_12 P
    (fun erem => cyrbemgdikln P erbe erbn erdg erdi erem ergm erik erkl erln)
    (fun ebem => fork12_13 P
    (fun ermn => cyrbdieklnmg P erbd erbg erdi erei erek ergm erkl erln ermn)
    (fun ebmn => cybabjihlcemnfg P ebab ebag ebbj ebce ebcl ebem ebfg ebfn ebhi ebhl ebij ebmn))
theorem piece3552 (ebab : P.b 0 1) (ebae : P.b 0 4) (ebag : P.b 0 6) (ebbj : P.b 1 9) (ebce : P.b 2 4) (ebcg : P.b 2 6) (ebcl : P.b 2 11) (ebef : P.b 4 5) (ebfl : P.b 5 11) (ebfn : P.b 5 13) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebhn : P.b 7 13) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbe : P.r 1 4) (erdg : P.r 3 6) (ergi : P.r 6 8) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork4_12 P
    (fun erem => fork12_13 P
    (fun ermn => cyrbdgiklnme P erbd erbe erdg erem ergi erik erkl erln ermn)
    (fun ebmn => cybabjihlcgmnfe P ebab ebae ebbj ebcg ebcl ebef ebfn ebgm ebhi ebhl ebij ebmn))
    (fun ebem => cybabjihnflcemg P ebab ebag ebbj ebce ebcl ebem ebfl ebfn ebgm ebhi ebhn ebij)
theorem piece3562 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebcd : P.b 2 3) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbg : P.r 1 6) (erbn : P.r 1 13) (erdg : P.r 3 6) (erdi : P.r 3 8) (erei : P.r 4 8) (erek : P.r 4 10) (ergm : P.r 6 12) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork1_12 P
    (fun erbm => cyrbmgdiekln P erbm erbn erdg erdi erei erek ergm erkl erln)
    (fun ebbm => fork12_13 P
    (fun ermn => cyrbdieklnmg P erbd erbg erdi erei erek ergm erkl erln ermn)
    (fun ebmn => cybabmncdefghij P ebab ebaj ebbm ebcd ebcn ebde ebef ebfg ebgh ebhi ebij ebmn))
theorem piece3566 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (erbd : P.r 1 3) (erdg : P.r 3 6) (ereg : P.r 4 6) (erei : P.r 4 8) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork1_12 P
    (fun erbm => fork12_13 P
    (fun ermn => cyrbdgeiklnm P erbd erbm erdg ereg erei erik erkl erln ermn)
    (fun ebmn => cybabcnmgfejihl P ebab ebal ebbc ebcn ebef ebej ebfg ebgm ebhi ebhl ebij ebmn))
    (fun ebbm => cybabmgfedclhij P ebab ebaj ebbm ebcd ebcl ebde ebef ebfg ebgm ebhi ebhl ebij)
theorem piece3577 (ebab : P.b 0 1) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdj : P.b 3 9) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbm : P.r 1 12) (erdg : P.r 3 6) (erdi : P.r 3 8) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (ergn : P.r 6 13) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork6_12 P
    (fun ergm => cyrbdieklngm P erbd erbm erdi erei erek ergm ergn erkl erln)
    (fun ebgm => fork12_13 P
    (fun ermn => cyrbdgeiklnm P erbd erbm erdg ereg erei erik erkl erln ermn)
    (fun ebmn => cybabcdjihlfgmn P ebab eban ebbc ebcd ebdj ebfg ebfl ebgm ebhi ebhl ebij ebmn))
theorem piece3581 (ebab : P.b 0 1) (ebak : P.b 0 10) (eban : P.b 0 13) (ebbf : P.b 1 5) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebdj : P.b 3 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbg : P.r 1 6) (erdi : P.r 3 8) (erei : P.r 4 8) (erek : P.r 4 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork6_12 P
    (fun ergm => fork12_13 P
    (fun ermn => cyrbdieklnmg P erbd erbg erdi erei erek ergm erkl erln ermn)
    (fun ebmn => cybakcdjghifbmn P ebak eban ebbf ebbm ebcd ebck ebdj ebfi ebgh ebgj ebhi ebmn))
    (fun ebgm => cybabmgflhijdck P ebab ebak ebbm ebcd ebck ebdj ebfg ebfl ebgm ebhi ebhl ebij)
theorem piece3587 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebci : P.b 2 8) (ebck : P.b 2 10) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfn : P.b 5 13) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (erbd : P.r 1 3) (erbg : P.r 1 6) (erbn : P.r 1 13) (erdg : P.r 3 6) (erdi : P.r 3 8) (erei : P.r 4 8) (erek : P.r 4 10) (ergm : P.r 6 12) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork1_12 P
    (fun erbm => cyrbmgdiekln P erbm erbn erdg erdi erei erek ergm erkl erln)
    (fun ebbm => fork12_13 P
    (fun ermn => cyrbdieklnmg P erbd erbg erdi erei erek ergm erkl erln ermn)
    (fun ebmn => cybabmnfejghick P ebab ebak ebbm ebci ebck ebef ebej ebfn ebgh ebgj ebhi ebmn))
theorem piece3591 (ebab : P.b 0 1) (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (erbd : P.r 1 3) (erdg : P.r 3 6) (ereg : P.r 4 6) (erei : P.r 4 8) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork1_12 P
    (fun erbm => fork12_13 P
    (fun ermn => cyrbdgeiklnm P erbd erbm erdg ereg erei erik erkl erln ermn)
    (fun ebmn => cybabclhijefgmn P ebab eban ebbc ebcl ebef ebej ebfg ebgm ebhi ebhl ebij ebmn))
    (fun ebbm => cybabmgfejihlck P ebab ebak ebbm ebck ebcl ebef ebej ebfg ebgm ebhi ebhl ebij)
theorem piece3603 (ebab : P.b 0 1) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcl : P.b 2 11) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdg : P.r 3 6) (erdi : P.r 3 8) (erdn : P.r 3 13) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (ergn : P.r 6 13) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork6_12 P
    (fun ergm => cyrbdieklngm P erbd erbm erdi erei erek ergm ergn erkl erln)
    (fun ebgm => fork12_13 P
    (fun ermn => cyrblkiegdnm P erbl erbm erdg erdn ereg erei erik erkl ermn)
    (fun ebmn => cybabclhijefgmn P ebab eban ebbc ebcl ebef ebej ebfg ebgm ebhi ebhl ebij ebmn))
theorem piece3608 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbm : P.b 1 12) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhn : P.b 7 13) (ebij : P.b 8 9) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbn : P.r 1 13) (erdi : P.r 3 8) (erei : P.r 4 8) (erek : P.r 4 10) (ergl : P.r 6 11) (erkl : P.r 10 11) : False :=
  fork6_12 P
    (fun ergm => fork12_13 P
    (fun ermn => cyrbdieklgmn P erbd erbn erdi erei erek ergl ergm erkl ermn)
    (fun ebmn => cybabmnclfghijk P ebab ebak ebbm ebcl ebcn ebfg ebfl ebgh ebhi ebij ebjk ebmn))
    (fun ebgm => cybabmgflcnhijk P ebab ebak ebbm ebcl ebcn ebfg ebfl ebgm ebhi ebhn ebij ebjk)
theorem piece3629 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbe : P.r 1 4) (erek : P.r 4 10) (ergi : P.r 6 8) (ergk : P.r 6 10) (eril : P.r 8 11) (erjl : P.r 9 11) : False :=
  fork3_13 P
    (fun erdn => fork9_13 P
    (fun erjn => cyrbdnjligke P erbd erbe erdn erek ergi ergk eril erjl erjn)
    (fun ebjn => cybabnjihgfedcl P ebab ebal ebbn ebcd ebcl ebde ebef ebfg ebgh ebhi ebij ebjn))
    (fun ebdn => cybabndclfghijk P ebab ebak ebbn ebcd ebcl ebdn ebfg ebfl ebgh ebhi ebij ebjk)
theorem piece3646 (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbf : P.b 1 5) (ebce : P.b 2 4) (ebde : P.b 3 4) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbm : P.r 1 12) (erdg : P.r 3 6) (ereg : P.r 4 6) (erei : P.r 4 8) (ergn : P.r 6 13) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork3_12 P
    (fun erdm => cyrbeilkngdm P erbe erbm erdg erdm erei ergn eril erkl erkn)
    (fun ebdm => fork0_12 P
    (fun eram => cyrambdgeikn P eram eran erbd erbm erdg ereg erei erik erkn)
    (fun ebam => cybakjihgfbcedm P ebak ebam ebbc ebbf ebce ebde ebdm ebfg ebgh ebhi ebij ebjk))
theorem piece3650 (ebab : P.b 0 1) (ebae : P.b 0 4) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebce : P.b 2 4) (ebcg : P.b 2 6) (ebde : P.b 3 4) (ebdf : P.b 3 5) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfk : P.b 5 10) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbe : P.r 1 4) (ereg : P.r 4 6) (ergi : P.r 6 8) (erik : P.r 8 10) (erkn : P.r 10 13) : False :=
  fork3_12 P
    (fun erdm => fork0_12 P
    (fun eram => cyramdbegikn P eram eran erbd erbe erdm ereg ergi erik erkn)
    (fun ebam => cybakjihgfedcbm P ebak ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi ebij ebjk))
    (fun ebdm => cybabmdfkjihgce P ebab ebae ebbm ebce ebcg ebdf ebdm ebfk ebgh ebhi ebij ebjk)
theorem piece3656 (ebab : P.b 0 1) (ebag : P.b 0 6) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebbh : P.b 1 7) (ebce : P.b 2 4) (ebci : P.b 2 8) (ebcl : P.b 2 11) (ebdh : P.b 3 7) (ebdj : P.b 3 9) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebfn : P.b 5 13) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbg : P.r 1 6) (erdi : P.r 3 8) (erei : P.r 4 8) (erek : P.r 4 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork6_12 P
    (fun ergm => fork12_13 P
    (fun ermn => cyrbdieklnmg P erbd erbg erdi erei erek ergm erkl erln ermn)
    (fun ebmn => cybabhdjicemnfg P ebab ebag ebbh ebce ebci ebdh ebdj ebem ebfg ebfn ebij ebmn))
    (fun ebgm => cybagmeflcbhdji P ebag ebai ebbc ebbh ebcl ebdh ebdj ebef ebem ebfl ebgm ebij)
theorem piece3667 (ebae : P.b 0 4) (ebag : P.b 0 6) (ebci : P.b 2 8) (ebck : P.b 2 10) (ebef : P.b 4 5) (ebfn : P.b 5 13) (ebgh : P.b 6 7) (ebhl : P.b 7 11) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbg : P.r 1 6) (erdi : P.r 3 8) (erdk : P.r 3 10) (erei : P.r 4 8) (erek : P.r 4 10) (erel : P.r 4 11) (ergm : P.r 6 12) (erin : P.r 8 13) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork8_12 P
    (fun erim => cyrbdkelnimg P erbd erbg erdk erek erel ergm erim erin erln)
    (fun ebim => fork12_13 P
    (fun ermn => cyrbdieklnmg P erbd erbg erdi erei erek ergm erkl erln ermn)
    (fun ebmn => cybaefnmickjlhg P ebae ebag ebci ebck ebef ebfn ebgh ebhl ebim ebjk ebjl ebmn))
theorem piece3671 (ebae : P.b 0 4) (ebag : P.b 0 6) (ebai : P.b 0 8) (ebcg : P.b 2 6) (ebci : P.b 2 8) (ebck : P.b 2 10) (ebef : P.b 4 5) (ebfl : P.b 5 11) (ebfn : P.b 5 13) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebhn : P.b 7 13) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbi : P.r 1 8) (erdg : P.r 3 6) (ereg : P.r 4 6) (erek : P.r 4 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork8_12 P
    (fun erim => fork12_13 P
    (fun ermn => cyrbdgeklnmi P erbd erbi erdg ereg erek erim erkl erln ermn)
    (fun ebmn => cybaefnmgckjlhi P ebae ebai ebcg ebck ebef ebfn ebgm ebhi ebhl ebjk ebjl ebmn))
    (fun ebim => cybaeflhnjkcimg P ebae ebag ebci ebck ebef ebfl ebgm ebhl ebhn ebim ebjk ebjn)
theorem piece3685 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebcd : P.b 2 3) (ebcn : P.b 2 13) (ebdj : P.b 3 9) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erbd : P.r 1 3) (erbg : P.r 1 6) (erbn : P.r 1 13) (erdg : P.r 3 6) (erdi : P.r 3 8) (erei : P.r 4 8) (erek : P.r 4 10) (ergm : P.r 6 12) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork1_12 P
    (fun erbm => cyrbmgdiekln P erbm erbn erdg erdi erei erek ergm erkl erln)
    (fun ebbm => fork12_13 P
    (fun ermn => cyrbdieklnmg P erbd erbg erdi erei erek ergm erkl erln ermn)
    (fun ebmn => cybabmncdjefghi P ebab ebai ebbm ebcd ebcn ebdj ebef ebej ebfg ebgh ebhi ebmn))
theorem piece3689 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebdj : P.b 3 9) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erdg : P.r 3 6) (ereg : P.r 4 6) (erei : P.r 4 8) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork1_12 P
    (fun erbm => fork12_13 P
    (fun ermn => cyrbdgeiklnm P erbd erbm erdg ereg erei erik erkl erln ermn)
    (fun ebmn => cybabcnmgfejlhi P ebab ebai ebbc ebcn ebef ebej ebfg ebgm ebhi ebhl ebjl ebmn))
    (fun ebbm => cybabmgfejdclhi P ebab ebai ebbm ebcd ebcl ebdj ebef ebej ebfg ebgm ebhi ebhl)
theorem piece3695 (ebae : P.b 0 4) (ebak : P.b 0 10) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbg : P.r 1 6) (erdi : P.r 3 8) (erdk : P.r 3 10) (erei : P.r 4 8) (erek : P.r 4 10) (erel : P.r 4 11) (ergm : P.r 6 12) (erin : P.r 8 13) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork8_12 P
    (fun erim => cyrbdkelnimg P erbd erbg erdk erek erel ergm erim erin erln)
    (fun ebim => fork12_13 P
    (fun ermn => cyrbdieklnmg P erbd erbg erdi erei erek ergm erkl erln ermn)
    (fun ebmn => cybaefghimncljk P ebae ebak ebcl ebcn ebef ebfg ebgh ebhi ebim ebjk ebjl ebmn))
theorem piece3699 (ebae : P.b 0 4) (ebak : P.b 0 10) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbi : P.r 1 8) (erdg : P.r 3 6) (ereg : P.r 4 6) (erek : P.r 4 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork8_12 P
    (fun erim => fork12_13 P
    (fun ermn => cyrbdgeklnmi P erbd erbi erdg ereg erek erim erkl erln ermn)
    (fun ebmn => cybaefgmnclhijk P ebae ebak ebcl ebcn ebef ebfg ebgm ebhi ebhl ebij ebjk ebmn))
    (fun ebim => cybaefgmihlcnjk P ebae ebak ebcl ebcn ebef ebfg ebgm ebhi ebhl ebim ebjk ebjn)
theorem piece3711 (ebab : P.b 0 1) (ebal : P.b 0 11) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebdh : P.b 3 7) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfi : P.b 5 8) (ebfk : P.b 5 10) (ebfl : P.b 5 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjl : P.b 9 11) (ebkm : P.b 10 12) (erbd : P.r 1 3) (erdg : P.r 3 6) (ereg : P.r 4 6) (erei : P.r 4 8) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork1_12 P
    (fun erbm => fork12_13 P
    (fun ermn => cyrbdgeiklnm P erbd erbm erdg ereg erei erik erkl erln ermn)
    (fun ebmn => cybabcdhijlfkmn P ebab eban ebbc ebcd ebdh ebfk ebfl ebhi ebij ebjl ebkm ebmn))
    (fun ebbm => cybabmkcdhefijl P ebab ebal ebbm ebcd ebck ebdh ebef ebeh ebfi ebij ebjl ebkm)
theorem piece3719 (ebab : P.b 0 1) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcg : P.b 2 6) (ebfk : P.b 5 10) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbi : P.r 1 8) (erdg : P.r 3 6) (ereg : P.r 4 6) (erek : P.r 4 10) (erel : P.r 4 11) (erim : P.r 8 12) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork10_12 P
    (fun erkm => cyrbdgelnkmi P erbd erbi erdg ereg erel erim erkm erkn erln)
    (fun ebkm => fork12_13 P
    (fun ermn => cyrbdgeklnmi P erbd erbi erdg ereg erek erim erkl erln ermn)
    (fun ebmn => cybabcghijlfkmn P ebab eban ebbc ebcg ebfk ebfl ebgh ebhi ebij ebjl ebkm ebmn))
theorem piece3723 (ebab : P.b 0 1) (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebbf : P.b 1 5) (ebcg : P.b 2 6) (ebci : P.b 2 8) (ebfi : P.b 5 8) (ebfk : P.b 5 10) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhl : P.b 7 11) (ebhn : P.b 7 13) (ebim : P.b 8 12) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbk : P.r 1 10) (erdg : P.r 3 6) (ereg : P.r 4 6) (erei : P.r 4 8) (eril : P.r 8 11) (erln : P.r 11 13) : False :=
  fork10_12 P
    (fun erkm => fork12_13 P
    (fun ermn => cyrbdgeilnmk P erbd erbk erdg ereg erei eril erkm erln ermn)
    (fun ebmn => cybabcghljkfimn P ebab eban ebbc ebcg ebfi ebfk ebgh ebhl ebim ebjk ebjl ebmn))
    (fun ebkm => cybabfljnhgcimk P ebab ebak ebbf ebcg ebci ebfl ebgh ebhn ebim ebjl ebjn ebkm)
theorem piece3733 (ebak : P.b 0 10) (eban : P.b 0 13) (ebbj : P.b 1 9) (ebce : P.b 2 4) (ebck : P.b 2 10) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbg : P.r 1 6) (erbn : P.r 1 13) (erdg : P.r 3 6) (erdi : P.r 3 8) (erei : P.r 4 8) (erek : P.r 4 10) (ergm : P.r 6 12) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork1_12 P
    (fun erbm => cyrbmgdiekln P erbm erbn erdg erdi erei erek ergm erkl erln)
    (fun ebbm => fork12_13 P
    (fun ermn => cyrbdieklnmg P erbd erbg erdi erei erek ergm erkl erln ermn)
    (fun ebmn => cybakcefghijbmn P ebak eban ebbj ebbm ebce ebck ebef ebfg ebgh ebhi ebij ebmn))
theorem piece3736 (ebab : P.b 0 1) (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebci : P.b 2 8) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erdg : P.r 3 6) (ereg : P.r 4 6) (erei : P.r 4 8) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork1_12 P
    (fun erbm => fork12_13 P
    (fun ermn => cyrbdgeiklnm P erbd erbm erdg ereg erei erik erkl erln ermn)
    (fun ebmn => cybabcihljefgmn P ebab eban ebbc ebci ebef ebej ebfg ebgm ebhi ebhl ebjl ebmn))
    (fun ebbm => cybabmgfejihlck P ebab ebak ebbm ebck ebcl ebef ebej ebfg ebgm ebhi ebhl ebij)
theorem piece3742 (ebak : P.b 0 10) (eban : P.b 0 13) (ebce : P.b 2 4) (ebci : P.b 2 8) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhl : P.b 7 11) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbg : P.r 1 6) (erdi : P.r 3 8) (erdk : P.r 3 10) (erei : P.r 4 8) (erek : P.r 4 10) (erel : P.r 4 11) (ergm : P.r 6 12) (erin : P.r 8 13) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork8_12 P
    (fun erim => cyrbdkelnimg P erbd erbg erdk erek erel ergm erim erin erln)
    (fun ebim => fork12_13 P
    (fun ermn => cyrbdieklnmg P erbd erbg erdi erei erek ergm erkl erln ermn)
    (fun ebmn => cybakjlhgfecimn P ebak eban ebce ebci ebef ebfg ebgh ebhl ebim ebjk ebjl ebmn))
theorem piece3746 (ebak : P.b 0 10) (ebal : P.b 0 11) (eban : P.b 0 13) (ebce : P.b 2 4) (ebcg : P.b 2 6) (ebef : P.b 4 5) (ebfl : P.b 5 11) (ebfn : P.b 5 13) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbi : P.r 1 8) (erdg : P.r 3 6) (ereg : P.r 4 6) (erek : P.r 4 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork8_12 P
    (fun erim => fork12_13 P
    (fun ermn => cyrbdgeklnmi P erbd erbi erdg ereg erek erim erkl erln ermn)
    (fun ebmn => cybakjihlfecgmn P ebak eban ebce ebcg ebef ebfl ebgm ebhi ebhl ebij ebjk ebmn))
    (fun ebim => cybakjnfecgmihl P ebak ebal ebce ebcg ebef ebfn ebgm ebhi ebhl ebim ebjk ebjn)
theorem piece3757 (ebab : P.b 0 1) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcl : P.b 2 11) (ebdj : P.b 3 9) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbm : P.r 1 12) (erdg : P.r 3 6) (ereg : P.r 4 6) (erei : P.r 4 8) (ergn : P.r 6 13) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbeiklngdm P erbe erbm erdg erdm erei ergn erik erkl erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdgeiklnm P erbd erbm erdg ereg erei erik erkl erln ermn)
    (fun ebmn => cybabclfghijdmn P ebab eban ebbc ebcl ebdj ebdm ebfg ebfl ebgh ebhi ebij ebmn))
theorem piece3761 (ebab : P.b 0 1) (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebdj : P.b 3 9) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfk : P.b 5 10) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbe : P.r 1 4) (ereg : P.r 4 6) (ergi : P.r 6 8) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnlkige P erbd erbe erdm ereg ergi erik erkl erln ermn)
    (fun ebmn => cybakfghijdcbmn P ebak eban ebbc ebbm ebcd ebdj ebfg ebfk ebgh ebhi ebij ebmn))
    (fun ebdm => cybabmdclhgjefk P ebab ebak ebbm ebcd ebcl ebdm ebef ebej ebfk ebgh ebgj ebhl)
theorem piece3769 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcn : P.b 2 13) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhl : P.b 7 11) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbm : P.r 1 12) (erdg : P.r 3 6) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (erik : P.r 8 10) (erin : P.r 8 13) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork8_12 P
    (fun erim => cyrbdgeklnim P erbd erbm erdg ereg erek erim erin erkl erln)
    (fun ebim => fork12_13 P
    (fun ermn => cyrbdgeiklnm P erbd erbm erdg ereg erei erik erkl erln ermn)
    (fun ebmn => cybabcnmifghljk P ebab ebak ebbc ebcn ebfg ebfi ebgh ebhl ebim ebjk ebjl ebmn))
theorem piece3773 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebdf : P.b 3 5) (ebfg : P.b 5 6) (ebfk : P.b 5 10) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjl : P.b 9 11) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbi : P.r 1 8) (erdg : P.r 3 6) (ereg : P.r 4 6) (erek : P.r 4 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork8_12 P
    (fun erim => fork12_13 P
    (fun ermn => cyrbdgeklnmi P erbd erbi erdg ereg erek erim erkl erln ermn)
    (fun ebmn => cybabmncljihgfk P ebab ebak ebbm ebcl ebcn ebfg ebfk ebgh ebhi ebij ebjl ebmn))
    (fun ebim => cybabmihljncdfk P ebab ebak ebbm ebcd ebcn ebdf ebfk ebhi ebhl ebim ebjl ebjn)
theorem piece3781 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcn : P.b 2 13) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdg : P.r 3 6) (erdi : P.r 3 8) (erdn : P.r 3 13) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (ergn : P.r 6 13) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork6_12 P
    (fun ergm => cyrbdieklngm P erbd erbm erdi erei erek ergm ergn erkl erln)
    (fun ebgm => fork12_13 P
    (fun ermn => cyrblkiegdnm P erbl erbm erdg erdn ereg erei erik erkl ermn)
    (fun ebmn => cybabcnmgflhijk P ebab ebak ebbc ebcn ebfg ebfl ebgm ebhi ebhl ebij ebjk ebmn))
theorem piece3783 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbm : P.b 1 12) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebfn : P.b 5 13) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbn : P.r 1 13) (erdi : P.r 3 8) (erei : P.r 4 8) (erek : P.r 4 10) (ergl : P.r 6 11) (erkl : P.r 10 11) : False :=
  fork6_12 P
    (fun ergm => fork12_13 P
    (fun ermn => cyrbdieklgmn P erbd erbn erdi erei erek ergl ergm erkl ermn)
    (fun ebmn => cybabmnclfghijk P ebab ebak ebbm ebcl ebcn ebfg ebfl ebgh ebhi ebij ebjk ebmn))
    (fun ebgm => cybabmgfnclhijk P ebab ebak ebbm ebcl ebcn ebfg ebfn ebgm ebhi ebhl ebij ebjk)
theorem piece3789 (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbf : P.b 1 5) (ebce : P.b 2 4) (ebde : P.b 3 4) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbm : P.r 1 12) (erdg : P.r 3 6) (ereg : P.r 4 6) (erei : P.r 4 8) (ergn : P.r 6 13) (erik : P.r 8 10) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbeiklngdm P erbe erbm erdg erdm erei ergn erik erkl erln)
    (fun ebdm => fork0_12 P
    (fun eram => cyrambdgeikn P eram eran erbd erbm erdg ereg erei erik erkn)
    (fun ebam => cybakjihgfbcedm P ebak ebam ebbc ebbf ebce ebde ebdm ebfg ebgh ebhi ebij ebjk))
theorem piece3792 (ebab : P.b 0 1) (ebae : P.b 0 4) (ebak : P.b 0 10) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcg : P.b 2 6) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (ebij : P.b 8 9) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbe : P.r 1 4) (ereg : P.r 4 6) (ergi : P.r 6 8) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnlkige P erbd erbe erdm ereg ergi erik erkl erln ermn)
    (fun ebmn => cybabmnedcgfihk P ebab ebak ebbm ebcd ebcg ebde eben ebfg ebfi ebhi ebhk ebmn))
    (fun ebdm => cybabmdckjihgfe P ebab ebae ebbm ebcd ebck ebdm ebef ebfg ebgh ebhi ebij ebjk)
theorem piece3813 (ebab : P.b 0 1) (ebae : P.b 0 4) (ebak : P.b 0 10) (ebbm : P.b 1 12) (ebce : P.b 2 4) (ebcg : P.b 2 6) (ebde : P.b 3 4) (ebdj : P.b 3 9) (ebdn : P.b 3 13) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbe : P.r 1 4) (ereg : P.r 4 6) (ergi : P.r 6 8) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnlkige P erbd erbe erdm ereg ergi erik erkl erln ermn)
    (fun ebmn => cybabmndecgfihk P ebab ebak ebbm ebce ebcg ebde ebdn ebfg ebfi ebhi ebhk ebmn))
    (fun ebdm => cybabmdjkhifgce P ebab ebae ebbm ebce ebcg ebdj ebdm ebfg ebfi ebhi ebhk ebjk)
theorem piece3839 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcg : P.b 2 6) (ebde : P.b 3 4) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebhi : P.b 7 8) (ebkn : P.b 10 13) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbm : P.r 1 12) (erdg : P.r 3 6) (ereg : P.r 4 6) (erei : P.r 4 8) (ergn : P.r 6 13) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbeiklngdm P erbe erbm erdg erdm erei ergn erik erkl erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdgeiklnm P erbd erbm erdg ereg erei erik erkl erln ermn)
    (fun ebmn => cybabcgfihedmnk P ebab ebak ebbc ebcg ebde ebdm ebeh ebfg ebfi ebhi ebkn ebmn))
theorem piece3841 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebae : P.b 0 4) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebce : P.b 2 4) (ebcg : P.b 2 6) (ebci : P.b 2 8) (ebde : P.b 3 4) (ebdf : P.b 3 5) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfk : P.b 5 10) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkn : P.b 10 13) (erbd : P.r 1 3) (erbe : P.r 1 4) (ereg : P.r 4 6) (ergi : P.r 6 8) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnlkige P erbd erbe erdm ereg ergi erik erkl erln ermn)
    (fun ebmn => cybadefghicbmnk P ebad ebak ebbc ebbm ebci ebde ebef ebfg ebgh ebhi ebkn ebmn))
    (fun ebdm => cybabmdfkjihgce P ebab ebae ebbm ebce ebcg ebdf ebdm ebfk ebgh ebhi ebij ebjk)
theorem piece3869 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebcg : P.b 2 6) (ebde : P.b 3 4) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebfk : P.b 5 10) (ebhk : P.b 7 10) (ebin : P.b 8 13) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbm : P.r 1 12) (erdg : P.r 3 6) (ereg : P.r 4 6) (erei : P.r 4 8) (ergn : P.r 6 13) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbeiklngdm P erbe erbm erdg erdm erei ergn erik erkl erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdgeiklnm P erbd erbm erdg ereg erei erik erkl erln ermn)
    (fun ebmn => cybabcgfkhedmni P ebab ebai ebbc ebcg ebde ebdm ebeh ebfg ebfk ebhk ebin ebmn))
theorem piece3871 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebae : P.b 0 4) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebce : P.b 2 4) (ebcg : P.b 2 6) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdf : P.b 3 5) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfk : P.b 5 10) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (ebij : P.b 8 9) (ebin : P.b 8 13) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbe : P.r 1 4) (ereg : P.r 4 6) (ergi : P.r 6 8) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnlkige P erbd erbe erdm ereg ergi erik erkl erln ermn)
    (fun ebmn => cybadefghkcbmni P ebad ebai ebbc ebbm ebck ebde ebef ebfg ebgh ebhk ebin ebmn))
    (fun ebdm => cybabmdfkjihgce P ebab ebae ebbm ebce ebcg ebdf ebdm ebfk ebgh ebhi ebij ebjk)
theorem piece3902 (ebab : P.b 0 1) (ebag : P.b 0 6) (ebbc : P.b 1 2) (ebci : P.b 2 8) (ebde : P.b 3 4) (ebeh : P.b 4 7) (ebfi : P.b 5 8) (ebfk : P.b 5 10) (ebgn : P.b 6 13) (ebhk : P.b 7 10) (erbd : P.r 1 3) (erbi : P.r 1 8) (erbm : P.r 1 12) (erdg : P.r 3 6) (ereg : P.r 4 6) (erei : P.r 4 8) (eren : P.r 4 13) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbiklnegdm P erbi erbm erdg erdm ereg eren erik erkl erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdgeiklnm P erbd erbm erdg ereg erei erik erkl erln ermn)
    (fun ebmn => cybabcifkhedmng P ebab ebag ebbc ebci ebde ebdm ebeh ebfi ebfk ebgn ebhk ebmn))
theorem piece3905 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebae : P.b 0 4) (ebag : P.b 0 6) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebce : P.b 2 4) (ebcg : P.b 2 6) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdf : P.b 3 5) (ebef : P.b 4 5) (ebfi : P.b 5 8) (ebfk : P.b 5 10) (ebgh : P.b 6 7) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (ebij : P.b 8 9) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbe : P.r 1 4) (ereg : P.r 4 6) (ergi : P.r 6 8) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnlkige P erbd erbe erdm ereg ergi erik erkl erln ermn)
    (fun ebmn => cybadefihkcbmng P ebad ebag ebbc ebbm ebck ebde ebef ebfi ebgn ebhi ebhk ebmn))
    (fun ebdm => cybabmdfkjihgce P ebab ebae ebbm ebce ebcg ebdf ebdm ebfk ebgh ebhi ebij ebjk)
theorem piece3942 (ebab : P.b 0 1) (ebag : P.b 0 6) (ebbn : P.b 1 13) (ebcg : P.b 2 6) (ebci : P.b 2 8) (ebde : P.b 3 4) (ebeh : P.b 4 7) (ebfi : P.b 5 8) (ebfk : P.b 5 10) (ebhk : P.b 7 10) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbm : P.r 1 12) (erdg : P.r 3 6) (erdn : P.r 3 13) (ereg : P.r 4 6) (erei : P.r 4 8) (ergi : P.r 6 8) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbegiklndm P erbe erbm erdm erdn ereg ergi erik erkl erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdgeiklnm P erbd erbm erdg ereg erei erik erkl erln ermn)
    (fun ebmn => cybabnmdehkficg P ebab ebag ebbn ebcg ebci ebde ebdm ebeh ebfi ebfk ebhk ebmn))
theorem piece4095 (ebab : P.b 0 1) (ebah : P.b 0 7) (ebai : P.b 0 8) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebei : P.b 4 8) (ebek : P.b 4 10) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdn : P.r 3 13) (erel : P.r 4 11) (erfh : P.r 5 7) (erfi : P.r 5 8) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork0_5 P
    (fun eraf => cyrafbdhkiln P eraf eran erbd erbf erdh erhk erik eril erln)
    (fun ebaf => fork0_3 P
    (fun erad => cyradbfhkiln P erad eran erbd erbf erfh erhk erik eril erln)
    (fun ebad => fork0_4 P
    (fun erae => cyraelbdfhkn P erae eran erbd erbl erdf erel erfh erhk erkn)
    (fun ebae => fork2_13 P
    (fun ercn => fork2_8 P
    (fun erci => cyrbdfhklnci P erbd erbi erci ercn erdf erfh erhk erkl erln)
    (fun ebci => fork2_7 P
    (fun erch => cyrbdfiklnch P erbd erbh erch ercn erdf erfi erik erkl erln)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbdhkilncf P erbd erbf ercf ercn erdh erhk erik eril erln)
    (fun ebcf => fork6_13 P
    (fun ergn => fork6_10 P
    (fun ergk => cyrbdfhlingk P erbd erbk erdf erfh ergk ergn erhl eril erin)
    (fun ebgk => fork6_8 P
    (fun ergi => cyrbdfhklngi P erbd erbi erdf erfh ergi ergn erhk erkl erln)
    (fun ebgi => fork3_6 P
    (fun erdg => cyrbdgnlikhf P erbd erbf erdg erfh ergn erhk erik eril erln)
    (fun ebdg => fork9_13 P
    (fun erjn => fork7_9 P
    (fun erhj => cyrbdfiklnjh P erbd erbh erdf erfi erhj erik erjn erkl erln)
    (fun ebhj => fork1_12 P
    (fun erbm => fork3_12 P
    (fun erdm => cyrbfhkilndm P erbf erbm erdm erdn erfh erhk erik eril erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdfhkilnm P erbd erbm erdf erfh erhk erik eril erln ermn)
    (fun ebmn => cybabcfgijhenmd P ebab ebad ebbc ebcf ebdm ebeh eben ebfg ebgi ebhj ebij ebmn)))
    (fun ebbm => fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnlikhf P erbd erbf erdm erfh erhk erik eril erln ermn)
    (fun ebmn => cybabmnehjigfcd P ebab ebad ebbm ebcd ebcf ebeh eben ebfg ebgi ebhj ebij ebmn))
    (fun ebdm => cybabmdcfghijke P ebab ebae ebbm ebcd ebcf ebdm ebek ebfg ebgh ebhi ebij ebjk))))
    (fun ebjn => fork8_12 P
    (fun erim => fork10_12 P
    (fun erkm => cyrbdfhlnkmi P erbd erbi erdf erfh erhl erim erkm erkn erln)
    (fun ebkm => fork12_13 P
    (fun ermn => cyrbdfhklnmi P erbd erbi erdf erfh erhk erim erkl erln ermn)
    (fun ebmn => cybabcljigdenmk P ebab ebak ebbc ebcl ebde ebdg eben ebgi ebij ebjl ebkm ebmn)))
    (fun ebim => fork10_12 P
    (fun erkm => fork12_13 P
    (fun ermn => cyrbdfhlinmk P erbd erbk erdf erfh erhl eril erin erkm ermn)
    (fun ebmn => cybabcljkgdenmi P ebab ebai ebbc ebcl ebde ebdg eben ebgk ebim ebjk ebjl ebmn))
    (fun ebkm => cybadgljnebcimk P ebad ebak ebbc ebbe ebci ebdg eben ebgl ebim ebjl ebjn ebkm)))))))
    (fun ebgn => fork9_13 P
    (fun erjn => fork5_9 P
    (fun erfj => cyrbdhkilnjf P erbd erbf erdh erfj erhk erik eril erjn erln)
    (fun ebfj => fork7_9 P
    (fun erhj => cyrbdfiklnjh P erbd erbh erdf erfi erhj erik erjn erkl erln)
    (fun ebhj => fork3_9 P
    (fun erdj => cyrbdjnlikhf P erbd erbf erdj erfh erhk erik eril erjn erln)
    (fun ebdj => fork5_12 P
    (fun erfm => fork7_12 P
    (fun erhm => cyrbhmfdikln P erbh erbn erdf erdi erfm erhm erik erkl erln)
    (fun ebhm => fork12_13 P
    (fun ermn => cyrbdhkilnmf P erbd erbf erdh erfm erhk erik eril erln ermn)
    (fun ebmn => cybabclgfjdenmh P ebab ebah ebbc ebcl ebde ebdj eben ebfg ebfj ebgl ebhm ebmn)))
    (fun ebfm => fork7_12 P
    (fun erhm => fork12_13 P
    (fun ermn => cyrbdfiklnmh P erbd erbh erdf erfi erhm erik erkl erln ermn)
    (fun ebmn => cybabclghjdenmf P ebab ebaf ebbc ebcl ebde ebdj eben ebfm ebgh ebgl ebhj ebmn))
    (fun ebhm => cybabengljdchmf P ebab ebaf ebbe ebcd ebch ebdj eben ebfm ebgl ebgn ebhm ebjl))))))
    (fun ebjn => fork5_12 P
    (fun erfm => fork7_12 P
    (fun erhm => cyrbhmfdikln P erbh erbn erdf erdi erfm erhm erik erkl erln)
    (fun ebhm => fork12_13 P
    (fun ermn => cyrbdhkilnmf P erbd erbf erdh erfm erhk erik eril erln ermn)
    (fun ebmn => cybahmnebcfglji P ebah ebai ebbc ebbe ebcf eben ebfg ebgl ebhm ebij ebjl ebmn)))
    (fun ebfm => fork7_12 P
    (fun erhm => fork12_13 P
    (fun ermn => cyrbdfiklnmh P erbd erbh erdf erfi erhm erik erkl erln ermn)
    (fun ebmn => cybafmnebchglji P ebaf ebai ebbc ebbe ebch eben ebfm ebgh ebgl ebij ebjl ebmn))
    (fun ebhm => cybabeijnglchmf P ebab ebaf ebbe ebch ebcl ebei ebfm ebgl ebgn ebhm ebij ebjn))))))))
    (fun ebcn => fork1_12 P
    (fun erbm => fork3_12 P
    (fun erdm => cyrbfhkilndm P erbf erbm erdm erdn erfh erhk erik eril erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdfhkilnm P erbd erbm erdf erfh erhk erik eril erln ermn)
    (fun ebmn => cybadmncbefglji P ebad ebai ebbc ebbe ebcn ebdm ebef ebfg ebgl ebij ebjl ebmn)))
    (fun ebbm => fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnlikhf P erbd erbf erdm erfh erhk erik eril erln ermn)
    (fun ebmn => cybabmncdefglji P ebab ebai ebbm ebcd ebcn ebde ebef ebfg ebgl ebij ebjl ebmn))
    (fun ebdm => cybabmdclgfekji P ebab ebai ebbm ebcd ebcl ebdm ebef ebek ebfg ebgl ebij ebjk))))))
theorem piece4207 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbc : P.b 1 2) (ebcf : P.b 2 5) (ebeh : P.b 4 7) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdk : P.r 3 10) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfhjlnkdm P erbf erbm erdk erdm erfh erhj erjl erkn erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdfhjlknm P erbd erbm erdf erfh erhj erjl erkl erkn ermn)
    (fun ebmn => cybabcfgjihenmd P ebab ebad ebbc ebcf ebdm ebeh eben ebfg ebgj ebhi ebij ebmn))
theorem piece4211 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebae : P.b 0 4) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnkljhf P erbd erbf erdm erfh erhj erjl erkl erkn ermn)
    (fun ebmn => cybabmnehijgfcd P ebab ebad ebbm ebcd ebcf ebeh eben ebfg ebgj ebhi ebij ebmn))
    (fun ebdm => cybabmdcfghikje P ebab ebae ebbm ebcd ebcf ebdm ebej ebfg ebgh ebhi ebik ebjk)
theorem piece4216 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (eben : P.b 4 13) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhm : P.r 7 12) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork9_12 P
    (fun erjm => cyrbjmhdfkln P erbj erbn erdf erdh erfk erhm erjm erkl erln)
    (fun ebjm => fork12_13 P
    (fun ermn => cyrbdfjlknmh P erbd erbh erdf erfj erhm erjl erkl erkn ermn)
    (fun ebmn => cybabclihgdenmj P ebab ebaj ebbc ebcl ebde ebdg eben ebgh ebhi ebil ebjm ebmn))
theorem piece4220 (ebab : P.b 0 1) (ebah : P.b 0 7) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (eben : P.b 4 13) (ebgj : P.b 6 9) (ebgl : P.b 6 11) (ebhm : P.b 7 12) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebin : P.b 8 13) (erbd : P.r 1 3) (erbj : P.r 1 9) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhk : P.r 7 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork9_12 P
    (fun erjm => fork12_13 P
    (fun ermn => cyrbdfhklnmj P erbd erbj erdf erfh erhk erjm erkl erln ermn)
    (fun ebmn => cybabclijgdenmh P ebab ebah ebbc ebcl ebde ebdg eben ebgj ebhm ebij ebil ebmn))
    (fun ebjm => cybabenilgdcjmh P ebab ebah ebbe ebcd ebcj ebdg eben ebgl ebhm ebil ebin ebjm)
theorem piece4227 (ebab : P.b 0 1) (ebah : P.b 0 7) (ebbc : P.b 1 2) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgl : P.b 6 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork7_12 P
    (fun erhm => cyrbdjlnkhmf P erbd erbf erdj erfm erhk erhm erjl erkn erln)
    (fun ebhm => fork12_13 P
    (fun ermn => cyrbdhjlknmf P erbd erbf erdh erfm erhj erjl erkl erkn ermn)
    (fun ebmn => cybabclgfidenmh P ebab ebah ebbc ebcl ebde ebdi eben ebfg ebfi ebgl ebhm ebmn))
theorem piece4231 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (eben : P.b 4 13) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbh : P.r 1 7) (erdf : P.r 3 5) (erfj : P.r 5 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork7_12 P
    (fun erhm => fork12_13 P
    (fun ermn => cyrbdfjlknmh P erbd erbh erdf erfj erhm erjl erkl erkn ermn)
    (fun ebmn => cybabclghidenmf P ebab ebaf ebbc ebcl ebde ebdi eben ebfm ebgh ebgl ebhi ebmn))
    (fun ebhm => cybabenglidchmf P ebab ebaf ebbe ebcd ebch ebdi eben ebfm ebgl ebgn ebhm ebil)
theorem piece4238 (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebch : P.b 2 7) (eben : P.b 4 13) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbh : P.r 1 7) (erdf : P.r 3 5) (erdj : P.r 3 9) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhm : P.r 7 12) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork5_12 P
    (fun erfm => cyrbdjlnkfmh P erbd erbh erdj erfk erfm erhm erjl erkn erln)
    (fun ebfm => fork12_13 P
    (fun ermn => cyrbdfjlknmh P erbd erbh erdf erfj erhm erjl erkl erkn ermn)
    (fun ebmn => cybafmnebchglij P ebaf ebaj ebbc ebbe ebch eben ebfm ebgh ebgl ebij ebil ebmn))
theorem piece4241 (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebej : P.b 4 9) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebgl : P.b 6 11) (ebgn : P.b 6 13) (ebhm : P.b 7 12) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebin : P.b 8 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork5_12 P
    (fun erfm => fork12_13 P
    (fun ermn => cyrbdhjlknmf P erbd erbf erdh erfm erhj erjl erkl erkn ermn)
    (fun ebmn => cybahmnebcfglij P ebah ebaj ebbc ebbe ebcf eben ebfg ebgl ebhm ebij ebil ebmn))
    (fun ebfm => cybafmhcbejingl P ebaf ebal ebbc ebbe ebch ebej ebfm ebgl ebgn ebhm ebij ebin)
theorem piece4249 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebbe : P.b 1 4) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnkljhf P erbd erbf erdm erfh erhj erjl erkl erkn ermn)
    (fun ebmn => cybadcnmbejihgf P ebad ebaf ebbe ebbm ebcd ebcn ebej ebfg ebgh ebhi ebij ebmn))
    (fun ebdm => cybabmdclgfejih P ebab ebah ebbm ebcd ebcl ebdm ebef ebej ebfg ebgl ebhi ebij)
theorem piece4260 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebef : P.b 4 5) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbh : P.r 1 7) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdh : P.r 3 7) (erfj : P.r 5 9) (erhm : P.r 7 12) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork1_12 P
    (fun erbm => cyrbknljfdhm P erbk erbm erdf erdh erfj erhm erjl erkn erln)
    (fun ebbm => fork12_13 P
    (fun ermn => cyrbdfjlknmh P erbd erbh erdf erfj erhm erjl erkl erkn ermn)
    (fun ebmn => cybabmnefghijck P ebab ebak ebbm ebcj ebck ebef eben ebfg ebgh ebhi ebij ebmn))
theorem piece4264 (ebab : P.b 0 1) (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgl : P.b 6 11) (ebhm : P.b 7 12) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbd : P.r 1 3) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork1_12 P
    (fun erbm => fork12_13 P
    (fun ermn => cyrbdfhjlknm P erbd erbm erdf erfh erhj erjl erkl erkn ermn)
    (fun ebmn => cybabcjilgfehmn P ebab eban ebbc ebcj ebef ebeh ebfg ebgl ebhm ebij ebil ebmn))
    (fun ebbm => cybabmhefglijck P ebab ebak ebbm ebcj ebck ebef ebeh ebfg ebgl ebhm ebij ebil)
theorem piece4270 (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdk : P.r 3 10) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork3_12 P
    (fun erdm => cyrbfhjlnkdm P erbf erbm erdk erdm erfh erhj erjl erkn erln)
    (fun ebdm => fork12_13 P
    (fun ermn => cyrbdfhjlknm P erbd erbm erdf erfh erhj erjl erkl erkn ermn)
    (fun ebmn => cybakihgfebcdmn P ebak eban ebbc ebbe ebcd ebdm ebef ebfg ebgh ebhi ebik ebmn))
theorem piece4272 (ebab : P.b 0 1) (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork3_12 P
    (fun erdm => fork12_13 P
    (fun ermn => cyrbdmnkljhf P erbd erbf erdm erfh erhj erjl erkl erkn ermn)
    (fun ebmn => cybakefghidcbmn P ebak eban ebbc ebbm ebcd ebdi ebef ebek ebfg ebgh ebhi ebmn))
    (fun ebdm => cybabmdclgfihek P ebab ebak ebbm ebcd ebcl ebdm ebeh ebek ebfg ebfi ebgl ebhi)
theorem piece4278 (ebab : P.b 0 1) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcl : P.b 2 11) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbk : P.r 1 10) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork7_12 P
    (fun erhm => cyrbdfjlnkhm P erbd erbm erdf erfj erhk erhm erjl erkn erln)
    (fun ebhm => fork12_13 P
    (fun ermn => cyrbkljhfdnm P erbk erbm erdf erdn erfh erhj erjl erkl ermn)
    (fun ebmn => cybabclijefghmn P ebab eban ebbc ebcl ebef ebej ebfg ebgh ebhm ebij ebil ebmn))
theorem piece4281 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbm : P.b 1 12) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebin : P.b 8 13) (erbd : P.r 1 3) (erbn : P.r 1 13) (erdf : P.r 3 5) (erfj : P.r 5 9) (erhk : P.r 7 10) (erjl : P.r 9 11) (erkl : P.r 10 11) : False :=
  fork7_12 P
    (fun erhm => fork12_13 P
    (fun ermn => cyrbdfjlkhmn P erbd erbn erdf erfj erhk erhm erjl erkl ermn)
    (fun ebmn => cybabmnclghijek P ebab ebak ebbm ebcl ebcn ebej ebek ebgh ebgl ebhi ebij ebmn))
    (fun ebhm => cybabmhglcnijek P ebab ebak ebbm ebcl ebcn ebej ebek ebgh ebgl ebhm ebij ebin)
theorem piece4304 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbj : P.r 1 9) (erdh : P.r 3 7) (erel : P.r 4 11) (erfh : P.r 5 7) (erfk : P.r 5 10) (erkl : P.r 10 11) : False :=
  fork9_13 P
    (fun erjn => fork4_13 P
    (fun eren => cyrbdhfklenj P erbd erbj erdh erel eren erfh erfk erjn erkl)
    (fun eben => cybabnedclghijk P ebab ebak ebbn ebcd ebcl ebde eben ebgh ebgl ebhi ebij ebjk))
    (fun ebjn => cybabnjihgfedcl P ebab ebal ebbn ebcd ebcl ebde ebef ebfg ebgh ebhi ebij ebjn)
theorem piece4533 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebdl : P.b 3 11) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ercl : P.r 2 11) (erel : P.r 4 11) (erfl : P.r 5 11) : False :=
  fork7_11 P
    (fun erhl => fork10_11 P
    (fun erkl => fork2_10 P
    (fun erck => fork5_10 P
    (fun erfk => fork2_5 P
    (fun ercf => fork1_7 P
    (fun erbh => fork4_7 P
    (fun ereh => fork1_4 P
    (fun erbe => fork8_11 P
    (fun eril => fork9_11 P
    (fun erjl => fork1_13 P
    (fun erbn => fork2_13 P
    (fun ercn => fork8_10 P
    (fun erik => cyrbehlikfcn P erbe erbn ercf ercn ereh erfk erhl erik eril)
    (fun ebik => fork5_9 P
    (fun erfj => cyrbehljfkcn P erbe erbn erck ercn ereh erfj erfk erhl erjl)
    (fun ebfj => cybabcdefjkihgl P ebab ebal ebbc ebcd ebde ebef ebfj ebgh ebgl ebhi ebik ebjk)))
    (fun ebcn => fork4_13 P
    (fun eren => fork7_13 P
    (fun erhn => fork9_13 P
    (fun erjn => fork2_7 P
    (fun erch => cyrbenjlkfch P erbe erbh ercf erch eren erfk erjl erjn erkl)
    (fun ebch => fork1_10 P
    (fun erbk => cyrbehnjlfck P erbe erbk ercf erck ereh erfl erhn erjl erjn)
    (fun ebbk => cybabkjihcdefgl P ebab ebal ebbk ebcd ebch ebde ebef ebfg ebgl ebhi ebij ebjk)))
    (fun ebjn => cybabcnjihgfedl P ebab ebal ebbc ebcn ebde ebdl ebef ebfg ebgh ebhi ebij ebjn))
    (fun ebhn => cybakjihncdefgl P ebak ebal ebcd ebcn ebde ebef ebfg ebgl ebhi ebhn ebij ebjk))
    (fun eben => cybabcnedlghijk P ebab ebak ebbc ebcn ebde ebdl eben ebgh ebgl ebhi ebij ebjk)))
    (fun ebbn => fork2_13 P
    (fun ercn => fork5_13 P
    (fun erfn => fork0_13 P
    (fun eran => fork8_13 P
    (fun erin => fork1_10 P
    (fun erbk => cyrbehlinfck P erbe erbk ercf erck ereh erfn erhl eril erin)
    (fun ebbk => fork0_7 P
    (fun erah => cyrahbelkfcn P erah eran erbe erbh ercf ercn erel erfk erkl)
    (fun ebah => cybahijkbcdefgl P ebah ebal ebbc ebbk ebcd ebde ebef ebfg ebgl ebhi ebij ebjk)))
    (fun ebin => cybakjinbcdefgl P ebak ebal ebbc ebbn ebcd ebde ebef ebfg ebgl ebij ebin ebjk))
    (fun eban => cybakjihgfedcbn P ebak eban ebbc ebbn ebcd ebde ebef ebfg ebgh ebhi ebij ebjk))
    (fun ebfn => cybabnfedlghijk P ebab ebak ebbn ebde ebdl ebef ebfn ebgh ebgl ebhi ebij ebjk))
    (fun ebcn => cybabncdefghijk P ebab ebak ebbn ebcd ebcn ebde ebef ebfg ebgh ebhi ebij ebjk)))
    (fun ebjl => fork1_10 P
    (fun erbk => fork7_10 P
    (fun erhk => fork5_8 P
    (fun erfi => fork10_13 P
    (fun erkn => fork1_13 P
    (fun erbn => cyrbehlifckn P erbe erbn ercf erck ereh erfi erhl eril erkn)
    (fun ebbn => fork2_13 P
    (fun ercn => cyrbehlifcnk P erbe erbk ercf ercn ereh erfi erhl eril erkn)
    (fun ebcn => cybabncdefghijk P ebab ebak ebbn ebcd ebcn ebde ebef ebfg ebgh ebhi ebij ebjk)))
    (fun ebkn => fork1_13 P
    (fun erbn => fork2_13 P
    (fun ercn => cyrbehkfilcn P erbe erbn ercl ercn ereh erfi erfk erhk eril)
    (fun ebcn => cybakncdefghijl P ebak ebal ebcd ebcn ebde ebef ebfg ebgh ebhi ebij ebjl ebkn))
    (fun ebbn => cybabnkjihgfedl P ebab ebal ebbn ebde ebdl ebef ebfg ebgh ebhi ebij ebjk ebkn)))
    (fun ebfi => cybabcdefihgljk P ebab ebak ebbc ebcd ebde ebef ebfi ebgh ebgl ebhi ebjk ebjl))
    (fun ebhk => cybabcdefgljihk P ebab ebak ebbc ebcd ebde ebef ebfg ebgl ebhi ebhk ebij ebjl))
    (fun ebbk => cybakbcdefghijl P ebak ebal ebbc ebbk ebcd ebde ebef ebfg ebgh ebhi ebij ebjl)))
    (fun ebil => fork9_11 P
    (fun erjl => fork2_7 P
    (fun erch => fork7_9 P
    (fun erhj => fork4_9 P
    (fun erej => fork7_13 P
    (fun erhn => fork1_13 P
    (fun erbn => cyrbejlkfchn P erbe erbn ercf erch erej erfk erhn erjl erkl)
    (fun ebbn => fork2_13 P
    (fun ercn => cyrbejlkfcnh P erbe erbh ercf ercn erej erfk erhn erjl erkl)
    (fun ebcn => cybabncdefghijk P ebab ebak ebbn ebcd ebcn ebde ebef ebfg ebgh ebhi ebij ebjk)))
    (fun ebhn => fork1_13 P
    (fun erbn => fork2_13 P
    (fun ercn => cyrbehjlkfcn P erbe erbn ercf ercn ereh erfk erhj erjl erkl)
    (fun ebcn => cybakjihncdefgl P ebak ebal ebcd ebcn ebde ebef ebfg ebgl ebhi ebhn ebij ebjk))
    (fun ebbn => cybabnhgfedlijk P ebab ebak ebbn ebde ebdl ebef ebfg ebgh ebhn ebij ebil ebjk)))
    (fun ebej => cybabcdlihgfejk P ebab ebak ebbc ebcd ebdl ebef ebej ebfg ebgh ebhi ebil ebjk))
    (fun ebhj => cybabcdefglihjk P ebab ebak ebbc ebcd ebde ebef ebfg ebgl ebhi ebhj ebil ebjk))
    (fun ebch => cybabchgfedlijk P ebab ebak ebbc ebch ebde ebdl ebef ebfg ebgh ebij ebil ebjk))
    (fun ebjl => cybabcdefghiljk P ebab ebak ebbc ebcd ebde ebef ebfg ebgh ebhi ebil ebjk ebjl)))
    (fun ebbe => cybakjihgfebcdl P ebak ebal ebbc ebbe ebcd ebdl ebef ebfg ebgh ebhi ebij ebjk))
    (fun ebeh => cybabcdlgfehijk P ebab ebak ebbc ebcd ebdl ebef ebeh ebfg ebgl ebhi ebij ebjk))
    (fun ebbh => cybakjihbcdefgl P ebak ebal ebbc ebbh ebcd ebde ebef ebfg ebgl ebhi ebij ebjk))
    (fun ebcf => cybabcfedlghijk P ebab ebak ebbc ebcf ebde ebdl ebef ebgh ebgl ebhi ebij ebjk))
    (fun ebfk => cybabcdefkjihgl P ebab ebal ebbc ebcd ebde ebef ebfk ebgh ebgl ebhi ebij ebjk))
    (fun ebck => cybabckjihgfedl P ebab ebal ebbc ebck ebde ebdl ebef ebfg ebgh ebhi ebij ebjk))
    (fun ebkl => cybabcdefghijkl P ebab ebal ebbc ebcd ebde ebef ebfg ebgh ebhi ebij ebjk ebkl))
    (fun ebhl => cybabcdefglhijk P ebab ebak ebbc ebcd ebde ebef ebfg ebgl ebhi ebhl ebij ebjk)
theorem piece4626 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbf : P.b 1 5) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdl : P.b 3 11) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebfk : P.b 5 10) (ebfn : P.b 5 13) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjn : P.b 9 13) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erce : P.r 2 4) (ercg : P.r 2 6) (erci : P.r 2 8) (erck : P.r 2 10) (ercn : P.r 2 13) (ereg : P.r 4 6) (erel : P.r 4 11) (eren : P.r 4 13) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergn : P.r 6 13) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erjl : P.r 9 11) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork0_13 P
    (fun eran => fork0_8 P
    (fun erai => cyraibecgkln P erai eran erbe erbi erce ercg ergk erkl erln)
    (fun ebai => fork0_6 P
    (fun erag => cyragbecikln P erag eran erbe erbg erce erci erik erkl erln)
    (fun ebag => fork0_4 P
    (fun erae => cyraebgcikln P erae eran erbe erbg ercg erci erik erkl erln)
    (fun ebae => fork0_2 P
    (fun erac => cyracebgikln P erac eran erbe erbg erce ergi erik erkl erln)
    (fun ebac => fork0_9 P
    (fun eraj => cyrajligcebn P eraj eran erbe erbn erce ercg ergi eril erjl)
    (fun ebaj => fork3_13 P
    (fun erdn => fork3_8 P
    (fun erdi => cyrbecgklndi P erbe erbi erce ercg erdi erdn ergk erkl erln)
    (fun ebdi => fork3_10 P
    (fun erdk => cyrbecgilndk P erbe erbk erce ercg erdk erdn ergi eril erln)
    (fun ebdk => fork1_3 P
    (fun erbd => cyrbdnlkigce P erbd erbe erce ercg erdn ergi erik erkl erln)
    (fun ebbd => fork3_9 P
    (fun erdj => cyrbecgindjl P erbe erbl erce ercg erdj erdn ergi erin erjl)
    (fun ebdj => fork7_13 P
    (fun erhn => fork4_7 P
    (fun ereh => cyrbehnlkicg P erbe erbg ercg erci ereh erhn erik erkl erln)
    (fun ebeh => fork1_12 P
    (fun erbm => fork2_12 P
    (fun ercm => cyrbegiklncm P erbe erbm ercm ercn ereg ergi erik erkl erln)
    (fun ebcm => fork12_13 P
    (fun ermn => cyrbecgiklnm P erbe erbm erce ercg ergi erik erkl erln ermn)
    (fun ebmn => cybacmnfbdehgji P ebac ebai ebbd ebbf ebcm ebde ebeh ebfn ebgh ebgj ebij ebmn)))
    (fun ebbm => fork2_12 P
    (fun ercm => fork12_13 P
    (fun ermn => cyrbecmnlkig P erbe erbg erce ercm ergi erik erkl erln ermn)
    (fun ebmn => cybabmnfcdehgji P ebab ebai ebbm ebcd ebcf ebde ebeh ebfn ebgh ebgj ebij ebmn))
    (fun ebcm => cybabmcdkjihgfe P ebab ebae ebbm ebcd ebcm ebdk ebef ebfg ebgh ebhi ebij ebjk))))
    (fun ebhn => fork6_12 P
    (fun ergm => fork8_12 P
    (fun erim => cyrbecklnimg P erbe erbg erce erck ergm erim erin erkl erln)
    (fun ebim => fork12_13 P
    (fun ermn => cyrbeciklnmg P erbe erbg erce erci ergm erik erkl erln ermn)
    (fun ebmn => cybaimnfbcdjghl P ebai ebal ebbc ebbf ebcd ebdj ebfn ebgh ebgj ebhl ebim ebmn)))
    (fun ebgm => fork8_12 P
    (fun erim => fork12_13 P
    (fun ermn => cyrbecgklnmi P erbe erbi erce ercg ergk erim erkl erln ermn)
    (fun ebmn => cybagmnfbcdjihl P ebag ebal ebbc ebbf ebcd ebdj ebfn ebgm ebhi ebhl ebij ebmn))
    (fun ebim => cybabfcjnhldimg P ebab ebag ebbf ebcf ebcj ebdi ebdl ebgm ebhl ebhn ebim ebjn))))))))
    (fun ebdn => fork2_12 P
    (fun ercm => fork4_12 P
    (fun erem => cyrbgcmenlki P erbg erbi ercg ercm erem eren erik erkl erln)
    (fun ebem => fork12_13 P
    (fun ermn => cyrbecmnlkig P erbe erbg erce ercm ergi erik erkl erln ermn)
    (fun ebmn => cybaemndcbfghij P ebae ebaj ebbc ebbf ebcd ebdn ebem ebfg ebgh ebhi ebij ebmn)))
    (fun ebcm => fork4_12 P
    (fun erem => fork12_13 P
    (fun ermn => cyrbemnlkicg P erbe erbg ercg erci erem erik erkl erln ermn)
    (fun ebmn => cybaednmcbfghij P ebae ebaj ebbc ebbf ebcm ebde ebdn ebfg ebgh ebhi ebij ebmn))
    (fun ebem => cybaemcbfghldnj P ebae ebaj ebbc ebbf ebcm ebdl ebdn ebem ebfg ebgh ebhl ebjn)))))))))
    (fun eban => fork3_13 P
    (fun erdn => fork3_10 P
    (fun erdk => cyrbecgilndk P erbe erbk erce ercg erdk erdn ergi eril erln)
    (fun ebdk => fork3_6 P
    (fun erdg => cyrbeciklndg P erbe erbg erce erci erdg erdn erik erkl erln)
    (fun ebdg => fork3_9 P
    (fun erdj => cyrbecgiljdn P erbe erbn erce ercg erdj erdn ergi eril erjl)
    (fun ebdj => fork1_12 P
    (fun erbm => fork6_12 P
    (fun ergm => cyrbeciklngm P erbe erbm erce erci ergm ergn erik erkl erln)
    (fun ebgm => fork12_13 P
    (fun ermn => cyrbecgiklnm P erbe erbm erce ercg ergi erik erkl erln ermn)
    (fun ebmn => cybabcdjefihgmn P ebab eban ebbc ebcd ebdj ebef ebej ebfi ebgh ebgm ebhi ebmn)))
    (fun ebbm => fork6_12 P
    (fun ergm => fork12_13 P
    (fun ermn => cyrbeciklnmg P erbe erbg erce erci ergm erik erkl erln ermn)
    (fun ebmn => cybakdjihgfcbmn P ebak eban ebbc ebbm ebcf ebdj ebdk ebfg ebgh ebhi ebij ebmn))
    (fun ebgm => cybabmgdlhijcfk P ebab ebak ebbm ebcf ebcj ebdg ebdl ebfk ebgm ebhi ebhl ebij))))))
    (fun ebdn => fork1_12 P
    (fun erbm => fork2_12 P
    (fun ercm => cyrbegiklncm P erbe erbm ercm ercn ereg ergi erik erkl erln)
    (fun ebcm => fork12_13 P
    (fun ermn => cyrbelkigcnm P erbe erbm ercg ercn erel ergi erik erkl ermn)
    (fun ebmn => cybabjghifedcmn P ebab eban ebbj ebcd ebcm ebde ebef ebfi ebgh ebgj ebhi ebmn)))
    (fun ebbm => fork2_12 P
    (fun ercm => fork12_13 P
    (fun ermn => cyrbgiklecmn P erbg erbn erce ercm erel ergi erik erkl ermn)
    (fun ebmn => cybabmndcjghifk P ebab ebak ebbm ebcd ebcj ebdn ebfi ebfk ebgh ebgj ebhi ebmn))
    (fun ebcm => cybabmcdejihgfk P ebab ebak ebbm ebcd ebcm ebde ebej ebfg ebfk ebgh ebhi ebij))))
theorem piece4753 (ebab : P.b 0 1) (ebae : P.b 0 4) (ebag : P.b 0 6) (ebai : P.b 0 8) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbf : P.b 1 5) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebde : P.b 3 4) (ebdl : P.b 3 11) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebfk : P.b 5 10) (ebfn : P.b 5 13) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (eran : P.r 0 13) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (erce : P.r 2 4) (ercg : P.r 2 6) (erci : P.r 2 8) (erck : P.r 2 10) (ercn : P.r 2 13) (ereg : P.r 4 6) (eren : P.r 4 13) (erfl : P.r 5 11) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (ergn : P.r 6 13) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork0_2 P
    (fun erac => cyracebgikln P erac eran erbe erbg erce ergi erik erkl erln)
    (fun ebac => fork3_13 P
    (fun erdn => fork3_8 P
    (fun erdi => cyrbecgklndi P erbe erbi erce ercg erdi erdn ergk erkl erln)
    (fun ebdi => fork3_10 P
    (fun erdk => cyrbecgilndk P erbe erbk erce ercg erdk erdn ergi eril erln)
    (fun ebdk => fork3_6 P
    (fun erdg => cyrbeciklndg P erbe erbg erce erci erdg erdn erik erkl erln)
    (fun ebdg => fork1_3 P
    (fun erbd => cyrbdnlkigce P erbd erbe erce ercg erdn ergi erik erkl erln)
    (fun ebbd => fork7_13 P
    (fun erhn => fork7_10 P
    (fun erhk => cyrbecgilnhk P erbe erbk erce ercg ergi erhk erhn eril erln)
    (fun ebhk => fork2_7 P
    (fun erch => cyrbechnlkig P erbe erbg erce erch ergi erhn erik erkl erln)
    (fun ebch => fork4_7 P
    (fun ereh => cyrbehnlkicg P erbe erbg ercg erci ereh erhn erik erkl erln)
    (fun ebeh => fork5_7 P
    (fun erfh => cyrbecginhfl P erbe erbl erce ercg erfh erfl ergi erhn erin)
    (fun ebfh => fork9_13 P
    (fun erjn => fork6_9 P
    (fun ergj => cyrbeciklnjg P erbe erbg erce erci ergj erik erjn erkl erln)
    (fun ebgj => fork1_12 P
    (fun erbm => fork2_12 P
    (fun ercm => cyrbegiklncm P erbe erbm ercm ercn ereg ergi erik erkl erln)
    (fun ebcm => fork12_13 P
    (fun ermn => cyrbecgiklnm P erbe erbm erce ercg ergi erik erkl erln ermn)
    (fun ebmn => cybabdehijgfnmc P ebab ebac ebbd ebcm ebde ebeh ebfg ebfn ebgj ebhi ebij ebmn)))
    (fun ebbm => fork2_12 P
    (fun ercm => fork12_13 P
    (fun ermn => cyrbecmnlkig P erbe erbg erce ercm ergi erik erkl erln ermn)
    (fun ebmn => cybabmnfgjihedc P ebab ebac ebbm ebcd ebde ebeh ebfg ebfn ebgj ebhi ebij ebmn))
    (fun ebcm => cybabmcdghijkfe P ebab ebae ebbm ebcd ebcm ebdg ebef ebfk ebgh ebhi ebij ebjk))))
    (fun ebjn => fork8_12 P
    (fun erim => fork10_12 P
    (fun erkm => cyrbecglnkmi P erbe erbi erce ercg ergl erim erkm erkn erln)
    (fun ebkm => fork12_13 P
    (fun ermn => cyrbecgklnmi P erbe erbi erce ercg ergk erim erkl erln ermn)
    (fun ebmn => cybabcdljihfnmk P ebab ebak ebbc ebcd ebdl ebfh ebfn ebhi ebij ebjl ebkm ebmn)))
    (fun ebim => fork10_12 P
    (fun erkm => fork12_13 P
    (fun ermn => cyrbecgilnmk P erbe erbk erce ercg ergi eril erkm erln ermn)
    (fun ebmn => cybabcdljkhfnmi P ebab ebai ebbc ebcd ebdl ebfh ebfn ebhk ebim ebjk ebjl ebmn))
    (fun ebkm => cybabchfnjldkmi P ebab ebai ebbc ebch ebdk ebdl ebfh ebfn ebim ebjl ebjn ebkm))))))))
    (fun ebhn => fork9_13 P
    (fun erjn => fork6_9 P
    (fun ergj => cyrbeciklnjg P erbe erbg erce erci ergj erik erjn erkl erln)
    (fun ebgj => fork2_9 P
    (fun ercj => cyrbecjnlkig P erbe erbg erce ercj ergi erik erjn erkl erln)
    (fun ebcj => fork5_9 P
    (fun erfj => cyrbecginjfl P erbe erbl erce ercg erfj erfl ergi erin erjn)
    (fun ebfj => fork6_12 P
    (fun ergm => fork8_12 P
    (fun erim => cyrbecklnimg P erbe erbg erce erck ergm erim erin erkl erln)
    (fun ebim => fork12_13 P
    (fun ermn => cyrbeciklnmg P erbe erbg erce erci ergm erik erkl erln ermn)
    (fun ebmn => cybabcdlhgjfnmi P ebab ebai ebbc ebcd ebdl ebfj ebfn ebgh ebgj ebhl ebim ebmn)))
    (fun ebgm => fork8_12 P
    (fun erim => fork12_13 P
    (fun ermn => cyrbecgklnmi P erbe erbi erce ercg ergk erim erkl erln ermn)
    (fun ebmn => cybabcdlhijfnmg P ebab ebag ebbc ebcd ebdl ebfj ebfn ebgm ebhi ebhl ebij ebmn))
    (fun ebim => cybabcjfnhldimg P ebab ebag ebbc ebcj ebdi ebdl ebfj ebfn ebgm ebhl ebhn ebim))))))
    (fun ebjn => fork8_12 P
    (fun erim => fork6_12 P
    (fun ergm => cyrbecklngmi P erbe erbi erce erck ergm ergn erim erkl erln)
    (fun ebgm => fork12_13 P
    (fun ermn => cyrbecgklnmi P erbe erbi erce ercg ergk erim erkl erln ermn)
    (fun ebmn => cybagmnfbdihljk P ebag ebak ebbd ebbf ebdi ebfn ebgm ebhi ebhl ebjk ebjl ebmn)))
    (fun ebim => fork6_12 P
    (fun ergm => fork12_13 P
    (fun ermn => cyrbeciklnmg P erbe erbg erce erci ergm erik erkl erln ermn)
    (fun ebmn => cybaimnfbdghljk P ebai ebak ebbd ebbf ebdg ebfn ebgh ebhl ebim ebjk ebjl ebmn))
    (fun ebgm => cybagmidbfkjnhl P ebag ebal ebbd ebbf ebdi ebfk ebgm ebhl ebhn ebim ebjk ebjn)))))))))
    (fun ebdn => fork8_12 P
    (fun erim => fork2_12 P
    (fun ercm => cyrbgklnecmi P erbg erbi erce ercm eren ergk erim erkl erln)
    (fun ebcm => fork12_13 P
    (fun ermn => cyrbecgklnmi P erbe erbi erce ercg ergk erim erkl erln ermn)
    (fun ebmn => cybaednmcfghijk P ebae ebak ebcf ebcm ebde ebdn ebfg ebgh ebhi ebij ebjk ebmn)))
    (fun ebim => fork2_12 P
    (fun ercm => fork12_13 P
    (fun ermn => cyrbecmnlkig P erbe erbg erce ercm ergi erik erkl erln ermn)
    (fun ebmn => cybacdnmifghljk P ebac ebak ebcd ebdn ebfg ebfi ebgh ebhl ebim ebjk ebjl ebmn))
    (fun ebcm => cybaghljkfedcmi P ebag ebai ebcd ebcm ebde ebef ebfk ebgh ebhl ebim ebjk ebjl))))
theorem piece4789 (ebab : P.b 0 1) (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebdl : P.b 3 11) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfj : P.b 5 9) (ebfk : P.b 5 10) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (erbe : P.r 1 4) (erbg : P.r 1 6) (erce : P.r 2 4) (ergi : P.r 6 8) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork2_12 P
    (fun ercm => fork12_13 P
    (fun ermn => cyrbecmnlkig P erbe erbg erce ercm ergi erik erkl erln ermn)
    (fun ebmn => cybakfjghldcbmn P ebak eban ebbc ebbm ebcd ebdl ebfj ebfk ebgh ebgj ebhl ebmn))
    (fun ebcm => cybabmcdejihgfk P ebab ebak ebbm ebcd ebcm ebde ebej ebfg ebfk ebgh ebhi ebij)
theorem piece4902 (ebab : P.b 0 1) (ebag : P.b 0 6) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdl : P.b 3 11) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjn : P.b 9 13) (eran : P.r 0 13) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (erce : P.r 2 4) (ercg : P.r 2 6) (erci : P.r 2 8) (erck : P.r 2 10) (ercn : P.r 2 13) (ereg : P.r 4 6) (eren : P.r 4 13) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergn : P.r 6 13) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erjl : P.r 9 11) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork0_4 P
    (fun erae => cyraebgcikln P erae eran erbe erbg ercg erci erik erkl erln)
    (fun ebae => fork0_8 P
    (fun erai => cyraibecgkln P erai eran erbe erbi erce ercg ergk erkl erln)
    (fun ebai => fork0_2 P
    (fun erac => cyracebgikln P erac eran erbe erbg erce ergi erik erkl erln)
    (fun ebac => fork0_9 P
    (fun eraj => cyrajlbecgin P eraj eran erbe erbl erce ercg ergi erin erjl)
    (fun ebaj => fork3_13 P
    (fun erdn => fork3_6 P
    (fun erdg => cyrbeciklndg P erbe erbg erce erci erdg erdn erik erkl erln)
    (fun ebdg => fork3_10 P
    (fun erdk => cyrbecgilndk P erbe erbk erce ercg erdk erdn ergi eril erln)
    (fun ebdk => fork3_9 P
    (fun erdj => cyrbecgindjl P erbe erbl erce ercg erdj erdn ergi erin erjl)
    (fun ebdj => fork1_3 P
    (fun erbd => cyrbdnlkigce P erbd erbe erce ercg erdn ergi erik erkl erln)
    (fun ebbd => fork5_13 P
    (fun erfn => fork5_8 P
    (fun erfi => cyrbecgklnfi P erbe erbi erce ercg erfi erfn ergk erkl erln)
    (fun ebfi => fork1_12 P
    (fun erbm => fork2_12 P
    (fun ercm => cyrbegiklncm P erbe erbm ercm ercn ereg ergi erik erkl erln)
    (fun ebcm => fork12_13 P
    (fun ermn => cyrbecgiklnm P erbe erbm erce ercg ergi erik erkl erln ermn)
    (fun ebmn => cybabdefihgjnmc P ebab ebac ebbd ebcm ebde ebef ebfi ebgh ebgj ebhi ebjn ebmn)))
    (fun ebbm => fork2_12 P
    (fun ercm => fork12_13 P
    (fun ermn => cyrbecmnlkig P erbe erbg erce ercm ergi erik erkl erln ermn)
    (fun ebmn => cybabmnjghifedc P ebab ebac ebbm ebcd ebde ebef ebfi ebgh ebgj ebhi ebjn ebmn))
    (fun ebcm => cybabmcdkjihgfe P ebab ebae ebbm ebcd ebcm ebdk ebef ebfg ebgh ebhi ebij ebjk))))
    (fun ebfn => fork7_13 P
    (fun erhn => fork7_9 P
    (fun erhj => cyrbecginhjl P erbe erbl erce ercg ergi erhj erhn erin erjl)
    (fun ebhj => fork2_7 P
    (fun erch => cyrbechnlkig P erbe erbg erce erch ergi erhn erik erkl erln)
    (fun ebch => fork4_12 P
    (fun erem => fork6_12 P
    (fun ergm => cyrbemgnlkci P erbe erbi erci erck erem ergm ergn erkl erln)
    (fun ebgm => fork12_13 P
    (fun ermn => cyrbemnlkicg P erbe erbg ercg erci erem erik erkl erln ermn)
    (fun ebmn => cybabchijdgmnfe P ebab ebae ebbc ebch ebdg ebdj ebef ebfn ebgm ebhi ebij ebmn)))
    (fun ebem => fork6_12 P
    (fun ergm => fork12_13 P
    (fun ermn => cyrbeciklnmg P erbe erbg erce erci ergm erik erkl erln ermn)
    (fun ebmn => cybabchijdemnfg P ebab ebag ebbc ebch ebde ebdj ebem ebfg ebfn ebhi ebij ebmn))
    (fun ebgm => cybabchjnfldgme P ebab ebae ebbc ebch ebdg ebdl ebem ebfl ebfn ebgm ebhj ebjn)))))
    (fun ebhn => fork6_12 P
    (fun ergm => fork4_12 P
    (fun erem => cyrbgmenlkci P erbg erbi erci erck erem eren ergm erkl erln)
    (fun ebem => fork12_13 P
    (fun ermn => cyrbeciklnmg P erbe erbg erce erci ergm erik erkl erln ermn)
    (fun ebmn => cybaemnfgdbjihl P ebae ebal ebbd ebbj ebdg ebem ebfg ebfn ebhi ebhl ebij ebmn)))
    (fun ebgm => fork4_12 P
    (fun erem => fork12_13 P
    (fun ermn => cyrbemnlkicg P erbe erbg ercg erci erem erik erkl erln ermn)
    (fun ebmn => cybabjihldgmnfe P ebab ebae ebbj ebdg ebdl ebef ebfn ebgm ebhi ebhl ebij ebmn))
    (fun ebem => cybaemgdbjihnfl P ebae ebal ebbd ebbj ebdg ebem ebfl ebfn ebgm ebhi ebhn ebij)))))))))
    (fun ebdn => fork7_13 P
    (fun erhn => fork7_9 P
    (fun erhj => cyrbecginhjl P erbe erbl erce ercg ergi erhj erhn erin erjl)
    (fun ebhj => fork1_7 P
    (fun erbh => cyrbecgiklnh P erbe erbh erce ercg ergi erhn erik erkl erln)
    (fun ebbh => fork4_12 P
    (fun erem => fork2_12 P
    (fun ercm => cyrbemcgnlki P erbe erbi ercg ercm erem ergn erik erkl erln)
    (fun ebcm => fork12_13 P
    (fun ermn => cyrbemnlkicg P erbe erbg ercg erci erem erik erkl erln ermn)
    (fun ebmn => cybaednmcbhlfgj P ebae ebaj ebbc ebbh ebcm ebde ebdn ebfg ebfl ebgj ebhl ebmn)))
    (fun ebem => fork2_12 P
    (fun ercm => fork12_13 P
    (fun ermn => cyrbecmnlkig P erbe erbg erce ercm ergi erik erkl erln ermn)
    (fun ebmn => cybabjihgfemndc P ebab ebac ebbj ebcd ebdn ebef ebem ebfg ebgh ebhi ebij ebmn))
    (fun ebcm => cybaemcbhjndlfg P ebae ebag ebbc ebbh ebcm ebdl ebdn ebem ebfg ebfl ebhj ebjn)))))
    (fun ebhn => fork4_12 P
    (fun erem => fork6_12 P
    (fun ergm => cyrbemgnlkci P erbe erbi erci erck erem ergm ergn erkl erln)
    (fun ebgm => fork12_13 P
    (fun ermn => cyrbemnlkicg P erbe erbg ercg erci erem erik erkl erln ermn)
    (fun ebmn => cybacdnmgfejihl P ebac ebal ebcd ebdn ebef ebej ebfg ebgm ebhi ebhl ebij ebmn)))
    (fun ebem => fork6_12 P
    (fun ergm => fork12_13 P
    (fun ermn => cyrbeciklnmg P erbe erbg erce erci ergm erik erkl erln ermn)
    (fun ebmn => cybabjihgfemndc P ebab ebac ebbj ebcd ebdn ebef ebem ebfg ebgh ebhi ebij ebmn))
    (fun ebgm => cybaemgfldcjnhi P ebae ebai ebcd ebcj ebdl ebem ebfg ebfl ebgm ebhi ebhn ebjn))))))))
theorem piece5066 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (eban : P.b 0 13) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebdk : P.b 3 10) (ebdl : P.b 3 11) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erce : P.r 2 4) (ercg : P.r 2 6) (erci : P.r 2 8) (erck : P.r 2 10) (ercn : P.r 2 13) (erdn : P.r 3 13) (erel : P.r 4 11) (eren : P.r 4 13) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (ergn : P.r 6 13) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork3_6 P
    (fun erdg => cyrbeciklndg P erbe erbg erce erci erdg erdn erik erkl erln)
    (fun ebdg => fork1_3 P
    (fun erbd => cyrbdncgikle P erbd erbe ercg ercn erdn erel ergi erik erkl)
    (fun ebbd => fork5_13 P
    (fun erfn => fork5_10 P
    (fun erfk => cyrbecgilnfk P erbe erbk erce ercg erfk erfn ergi eril erln)
    (fun ebfk => fork5_8 P
    (fun erfi => cyrbecgklnfi P erbe erbi erce ercg erfi erfn ergk erkl erln)
    (fun ebfi => fork1_5 P
    (fun erbf => cyrbecgiklnf P erbe erbf erce ercg erfn ergi erik erkl erln)
    (fun ebbf => fork2_5 P
    (fun ercf => cyrbecfnlkig P erbe erbg erce ercf erfn ergi erik erkl erln)
    (fun ebcf => fork7_13 P
    (fun erhn => fork1_7 P
    (fun erbh => cyrbecgiklnh P erbe erbh erce ercg ergi erhn erik erkl erln)
    (fun ebbh => fork2_7 P
    (fun erch => cyrbechnlkig P erbe erbg erce erch ergi erhn erik erkl erln)
    (fun ebch => fork4_7 P
    (fun ereh => cyrbehnlkicg P erbe erbg ercg erci ereh erhn erik erkl erln)
    (fun ebeh => fork10_12 P
    (fun erkm => fork1_12 P
    (fun erbm => cyrbenligckm P erbe erbm ercg erck eren ergi eril erkm erln)
    (fun ebbm => fork12_13 P
    (fun ermn => cyrbecgilnmk P erbe erbk erce ercg ergi eril erkm erln ermn)
    (fun ebmn => cybakdchijlfbmn P ebak eban ebbf ebbm ebcd ebch ebdk ebfl ebhi ebij ebjl ebmn)))
    (fun ebkm => fork1_12 P
    (fun erbm => fork12_13 P
    (fun ermn => cyrbecgiklnm P erbe erbm erce ercg ergi erik erkl erln ermn)
    (fun ebmn => cybabdchijlfkmn P ebab eban ebbd ebcd ebch ebfk ebfl ebhi ebij ebjl ebkm ebmn))
    (fun ebbm => cybakmbhefcdijl P ebak ebal ebbh ebbm ebcd ebcf ebdi ebef ebeh ebij ebjl ebkm))))))
    (fun ebhn => fork9_13 P
    (fun erjn => fork6_9 P
    (fun ergj => cyrbeciklnjg P erbe erbg erce erci ergj erik erjn erkl erln)
    (fun ebgj => fork2_9 P
    (fun ercj => cyrbecjnlkig P erbe erbg erce ercj ergi erik erjn erkl erln)
    (fun ebcj => fork1_12 P
    (fun erbm => fork6_12 P
    (fun ergm => cyrbeciklngm P erbe erbm erce erci ergm ergn erik erkl erln)
    (fun ebgm => fork12_13 P
    (fun ermn => cyrbecgiklnm P erbe erbm erce ercg ergi erik erkl erln ermn)
    (fun ebmn => cybabdcjihlfgmn P ebab eban ebbd ebcd ebcj ebfg ebfl ebgm ebhi ebhl ebij ebmn)))
    (fun ebbm => fork6_12 P
    (fun ergm => fork12_13 P
    (fun ermn => cyrbeciklnmg P erbe erbg erce erci ergm erik erkl erln ermn)
    (fun ebmn => cybakdcjghifbmn P ebak eban ebbf ebbm ebcd ebcj ebdk ebfi ebgh ebgj ebhi ebmn))
    (fun ebgm => cybabmgdlhijcfk P ebab ebak ebbm ebcf ebcj ebdg ebdl ebfk ebgm ebhi ebhl ebij)))))
    (fun ebjn => fork8_12 P
    (fun erim => fork10_12 P
    (fun erkm => cyrbecglnkmi P erbe erbi erce ercg ergl erim erkm erkn erln)
    (fun ebkm => fork12_13 P
    (fun ermn => cyrbecgklnmi P erbe erbi erce ercg ergk erim erkl erln ermn)
    (fun ebmn => cybabdghijlfkmn P ebab eban ebbd ebdg ebfk ebfl ebgh ebhi ebij ebjl ebkm ebmn)))
    (fun ebim => fork10_12 P
    (fun erkm => fork12_13 P
    (fun ermn => cyrbecgilnmk P erbe erbk erce ercg ergi eril erkm erln ermn)
    (fun ebmn => cybabdghljkfimn P ebab eban ebbd ebdg ebfi ebfk ebgh ebhl ebim ebjk ebjl ebmn))
    (fun ebkm => cybabfljnhgdimk P ebab ebak ebbf ebdg ebdi ebfl ebgh ebhn ebim ebjl ebjn ebkm)))))))))
    (fun ebfn => fork9_13 P
    (fun erjn => fork1_9 P
    (fun erbj => cyrbecgiklnj P erbe erbj erce ercg ergi erik erjn erkl erln)
    (fun ebbj => fork4_9 P
    (fun erej => cyrbejnlkicg P erbe erbg ercg erci erej erik erjn erkl erln)
    (fun ebej => fork6_12 P
    (fun ergm => fork1_12 P
    (fun erbm => cyrbenlkicgm P erbe erbm ercg erci eren ergm erik erkl erln)
    (fun ebbm => fork12_13 P
    (fun ermn => cyrbeciklnmg P erbe erbg erce erci ergm erik erkl erln ermn)
    (fun ebmn => cybakdefghijbmn P ebak eban ebbj ebbm ebde ebdk ebef ebfg ebgh ebhi ebij ebmn)))
    (fun ebgm => fork1_12 P
    (fun erbm => fork12_13 P
    (fun ermn => cyrbecgiklnm P erbe erbm erce ercg ergi erik erkl erln ermn)
    (fun ebmn => cybabdihljefgmn P ebab eban ebbd ebdi ebef ebej ebfg ebgm ebhi ebhl ebjl ebmn))
    (fun ebbm => cybabmgdeflhijk P ebab ebak ebbm ebde ebdg ebef ebfl ebgm ebhi ebhl ebij ebjk)))))
    (fun ebjn => fork6_12 P
    (fun ergm => fork8_12 P
    (fun erim => cyrbecklnimg P erbe erbg erce erck ergm erim erin erkl erln)
    (fun ebim => fork12_13 P
    (fun ermn => cyrbeciklnmg P erbe erbg erce erci ergm erik erkl erln ermn)
    (fun ebmn => cybakjlhgfedimn P ebak eban ebde ebdi ebef ebfg ebgh ebhl ebim ebjk ebjl ebmn)))
    (fun ebgm => fork8_12 P
    (fun erim => fork12_13 P
    (fun ermn => cyrbecgklnmi P erbe erbi erce ercg ergk erim erkl erln ermn)
    (fun ebmn => cybakjihlfedgmn P ebak eban ebde ebdg ebef ebfl ebgm ebhi ebhl ebij ebjk ebmn))
    (fun ebim => cybakjnfedgmihl P ebak ebal ebde ebdg ebef ebfn ebgm ebhi ebhl ebim ebjk ebjn))))))
end WildCycles.Ring.G11
