import TenProofRules
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Table.Ten
variable (P : Desk 13 9 10 3)
theorem piece5 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erak : P.r 0 10) (eral : P.r 0 11) (erbh : P.r 1 7) (erbi : P.r 1 8) (erdf : P.r 3 5) (erdi : P.r 3 8) (erfj : P.r 5 9) (ergj : P.r 6 9) (ergk : P.r 6 10) (erhj : P.r 7 9) (erhk : P.r 7 10) : False :=
  fork5_11 P
    (fun erfl => cyrakgjhbidfl P erak eral erbh erbi erdf erdi erfl ergj ergk erhj)
    (fun ebfl => fork6_11 P
    (fun ergl => cyrakhbidfjgl P erak eral erbh erbi erdf erdi erfj ergj ergl erhk)
    (fun ebgl => cybabcdeflghi P ebab ebai ebbc ebcd ebde ebef ebfl ebgh ebgl ebhi))
theorem piece21 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (erbf : P.r 1 5) (erbi : P.r 1 8) (erck : P.r 2 10) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdi : P.r 3 8) (erdl : P.r 3 11) (ergj : P.r 6 9) (ergk : P.r 6 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) : False :=
  fork6_8 P
    (fun ergi => cyrbfdlckhjgi P erbf erbi erck ercl erdf erdl ergi ergj erhj erhk)
    (fun ebgi => fork1_7 P
    (fun erbh => cyrbfdilckgjh P erbf erbh erck ercl erdf erdi ergj ergk erhj eril)
    (fun ebbh => cybabhigfedcj P ebab ebaj ebbh ebcd ebcj ebde ebef ebfg ebgi ebhi))
theorem piece25 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbi : P.r 1 8) (erdf : P.r 3 5) (erdi : P.r 3 8) (erek : P.r 4 10) (erel : P.r 4 11) (erfl : P.r 5 11) (ergj : P.r 6 9) (ergk : P.r 6 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) : False :=
  fork6_8 P
    (fun ergi => cyrbdflekhjgi P erbd erbi erdf erek erel erfl ergi ergj erhj erhk)
    (fun ebgi => fork1_7 P
    (fun erbh => cyrbfdilekgjh P erbf erbh erdf erdi erek erel ergj ergk erhj eril)
    (fun ebbh => cybabhigfedcj P ebab ebaj ebbh ebcd ebcj ebde ebef ebfg ebgi ebhi))
theorem piece35 (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebci : P.b 2 8) (ebef : P.b 4 5) (ebeg : P.b 4 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdf : P.r 3 5) (erfj : P.r 5 9) (ergj : P.r 6 9) (ergl : P.r 6 11) (erhk : P.r 7 10) (erhl : P.r 7 11) : False :=
  fork1_12 P
    (fun erbm => cyrakhlgjfdbm P erak eram erbd erbm erdf erfj ergj ergl erhk erhl)
    (fun ebbm => fork3_12 P
    (fun erdm => cyrakhlgjfbdm P erak eram erbd erbf erdm erfj ergj ergl erhk erhl)
    (fun ebdm => cybadmbcihgef P ebad ebaf ebbc ebbm ebci ebdm ebef ebeg ebgh ebhi))
theorem piece40 (ebai : P.b 0 8) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erbi : P.r 1 8) (erdf : P.r 3 5) (erfj : P.r 5 9) (ergj : P.r 6 9) (ergk : P.r 6 10) (erhk : P.r 7 10) (erhl : P.r 7 11) (eril : P.r 8 11) : False :=
  fork1_12 P
    (fun erbm => fork3_12 P
    (fun erdm => cyrbilhkgjfdm P erbi erbm erdf erdm erfj ergj ergk erhk erhl eril)
    (fun ebdm => cybaihgfebcdm P ebai ebam ebbc ebbe ebcd ebdm ebef ebfg ebgh ebhi))
    (fun ebbm => cybaihgfedcbm P ebai ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi)
theorem piece76 (ebai : P.b 0 8) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erak : P.r 0 10) (eral : P.r 0 11) (erbk : P.r 1 10) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erjl : P.r 9 11) : False :=
  fork1_12 P
    (fun erbm => fork3_12 P
    (fun erdm => cyrakbmdfigjl P erak eral erbk erbm erdf erdm erfi ergi ergj erjl)
    (fun ebdm => cybaihgfebcdm P ebai ebam ebbc ebbe ebcd ebdm ebef ebfg ebgh ebhi))
    (fun ebbm => cybaihgfedcbm P ebai ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi)
theorem piece112 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (erak : P.r 0 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbi : P.r 1 8) (erdf : P.r 3 5) (erdi : P.r 3 8) (erfk : P.r 5 10) (ergj : P.r 6 9) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhl : P.r 7 11) (erik : P.r 8 10) : False :=
  fork6_8 P
    (fun ergi => cyrakfdbigjhl P erak eral erbd erbi erdf erfk ergi ergj erhj erhl)
    (fun ebgi => fork1_7 P
    (fun erbh => cyrakidfbhjgl P erak eral erbf erbh erdf erdi ergj ergl erhj erik)
    (fun ebbh => cybabhigfedcj P ebab ebaj ebbh ebcd ebcj ebde ebef ebfg ebgi ebhi))
theorem piece120 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbl : P.r 1 11) (ercl : P.r 2 11) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (ergk : P.r 6 10) (erjl : P.r 9 11) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => cyrakljgifdbm P erak eram erbd erbm erdf erfi ergi ergj erjl erkl)
    (fun ebbm => fork2_12 P
    (fun ercm => cyrakgifdblcm P erak eram erbd erbl ercl ercm erdf erfi ergi ergk)
    (fun ebcm => cybabmcdefghi P ebab ebai ebbm ebcd ebcm ebde ebef ebfg ebgh ebhi))
theorem piece123 (ebai : P.b 0 8) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erbk : P.r 1 10) (erck : P.r 2 10) (ercl : P.r 2 11) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erjl : P.r 9 11) : False :=
  fork1_12 P
    (fun erbm => fork3_12 P
    (fun erdm => cyrbkcljgifdm P erbk erbm erck ercl erdf erdm erfi ergi ergj erjl)
    (fun ebdm => cybaihgfebcdm P ebai ebam ebbc ebbe ebcd ebdm ebef ebfg ebgh ebhi))
    (fun ebbm => cybaihgfedcbm P ebai ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi)
theorem piece133 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebcd : P.b 2 3) (ebce : P.b 2 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erjl : P.r 9 11) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => cyrakljgifdbm P erak eram erbd erbm erdf erfi ergi ergj erjl erkl)
    (fun ebbm => fork3_12 P
    (fun erdm => cyrakljgifbdm P erak eram erbd erbf erdm erfi ergi ergj erjl erkl)
    (fun ebdm => cybabmdcefghi P ebab ebai ebbm ebcd ebce ebdm ebef ebfg ebgh ebhi))
theorem piece137 (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbh : P.b 1 7) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erbk : P.r 1 10) (erdf : P.r 3 5) (erek : P.r 4 10) (erel : P.r 4 11) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erjl : P.r 9 11) : False :=
  fork1_12 P
    (fun erbm => fork3_12 P
    (fun erdm => cyrbkeljgifdm P erbk erbm erdf erdm erek erel erfi ergi ergj erjl)
    (fun ebdm => cybajefghbcdm P ebaj ebam ebbc ebbh ebcd ebdm ebef ebej ebfg ebgh))
    (fun ebbm => cybaihgfedcbm P ebai ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi)
theorem piece202 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebcd : P.b 2 3) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (erak : P.r 0 10) (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbl : P.r 1 11) (erck : P.r 2 10) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erij : P.r 8 9) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => cyraklijhfdbm P erak eram erbd erbm erdf erfh erhj erij eril erkl)
    (fun ebbm => fork2_12 P
    (fun ercm => cyralbdfhjkcm P eral eram erbd erbl erck ercm erdf erfh erhj erjk)
    (fun ebcm => cybabmcdgfehi P ebab ebai ebbm ebcd ebcm ebdg ebef ebeh ebfg ebhi))
theorem piece205 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebei : P.b 4 8) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erak : P.r 0 10) (eral : P.r 0 11) (erbi : P.r 1 8) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erik : P.r 8 10) (erjl : P.r 9 11) : False :=
  fork1_12 P
    (fun erbm => fork3_12 P
    (fun erdm => cyrakibmdfhjl P erak eral erbi erbm erdf erdm erfh erhj erik erjl)
    (fun ebdm => cybabeihgfcdm P ebab ebam ebbe ebcd ebcf ebdm ebei ebfg ebgh ebhi))
    (fun ebbm => cybaihefgdcbm P ebai ebam ebbc ebbm ebcd ebdg ebef ebeh ebfg ebhi)
theorem piece238 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbl : P.r 1 11) (ercl : P.r 2 11) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erij : P.r 8 9) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => cyraklijhfdbm P erak eram erbd erbm erdf erfh erhj erij eril erkl)
    (fun ebbm => fork2_12 P
    (fun ercm => cyrakjhfdblcm P erak eram erbd erbl ercl ercm erdf erfh erhj erjk)
    (fun ebcm => cybabmcdefghi P ebab ebai ebbm ebcd ebcm ebde ebef ebfg ebgh ebhi))
theorem piece241 (ebai : P.b 0 8) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erbi : P.r 1 8) (erck : P.r 2 10) (ercl : P.r 2 11) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erik : P.r 8 10) (erjl : P.r 9 11) : False :=
  fork1_12 P
    (fun erbm => fork3_12 P
    (fun erdm => cyrbikcljhfdm P erbi erbm erck ercl erdf erdm erfh erhj erik erjl)
    (fun ebdm => cybaihgfebcdm P ebai ebam ebbc ebbe ebcd ebdm ebef ebfg ebgh ebhi))
    (fun ebbm => cybaihgfedcbm P ebai ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi)
theorem piece259 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebcd : P.b 2 3) (ebce : P.b 2 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erij : P.r 8 9) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => cyraklijhfdbm P erak eram erbd erbm erdf erfh erhj erij eril erkl)
    (fun ebbm => fork3_12 P
    (fun erdm => cyraklijhfbdm P erak eram erbd erbf erdm erfh erhj erij eril erkl)
    (fun ebdm => cybabmdcefghi P ebab ebai ebbm ebcd ebce ebdm ebef ebfg ebgh ebhi))
theorem piece263 (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgi : P.b 6 8) (ebhi : P.b 7 8) (erbi : P.r 1 8) (erdf : P.r 3 5) (erek : P.r 4 10) (erel : P.r 4 11) (erfh : P.r 5 7) (erhj : P.r 7 9) (erik : P.r 8 10) (erjl : P.r 9 11) : False :=
  fork1_12 P
    (fun erbm => fork3_12 P
    (fun erdm => cyrbikeljhfdm P erbi erbm erdf erdm erek erel erfh erhj erik erjl)
    (fun ebdm => cybajefgihcdm P ebaj ebam ebcd ebch ebdm ebef ebej ebfg ebgi ebhi))
    (fun ebbm => cybaihgfedcbm P ebai ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi)
theorem piece275 (ebai : P.b 0 8) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erbi : P.r 1 8) (erdf : P.r 3 5) (erfj : P.r 5 9) (ergj : P.r 6 9) (ergl : P.r 6 11) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) : False :=
  fork1_12 P
    (fun erbm => fork3_12 P
    (fun erdm => cyrbikhlgjfdm P erbi erbm erdf erdm erfj ergj ergl erhk erhl erik)
    (fun ebdm => cybaihgfebcdm P ebai ebam ebbc ebbe ebcd ebdm ebef ebfg ebgh ebhi))
    (fun ebbm => cybaihgfedcbm P ebai ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi)
theorem piece390 (ebai : P.b 0 8) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erbl : P.r 1 11) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => fork3_12 P
    (fun erdm => cyrblkhjgifdm P erbl erbm erdf erdm erfi ergi ergj erhj erhk erkl)
    (fun ebdm => cybaihgfebcdm P ebai ebam ebbc ebbe ebcd ebdm ebef ebfg ebgh ebhi))
    (fun ebbm => cybaihgfedcbm P ebai ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi)
theorem piece406 (ebad : P.b 0 3) (ebae : P.b 0 4) (ebbc : P.b 1 2) (ebci : P.b 2 8) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erij : P.r 8 9) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => cyraklijhfdbm P erak eram erbd erbm erdf erfh erhj erij eril erkl)
    (fun ebbm => fork3_12 P
    (fun erdm => cyraklijhfbdm P erak eram erbd erbf erdm erfh erhj erij eril erkl)
    (fun ebdm => cybadmbcihgfe P ebad ebae ebbc ebbm ebci ebdm ebef ebfg ebgh ebhi))
theorem piece409 (ebai : P.b 0 8) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erbi : P.r 1 8) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergj : P.r 6 9) (ergk : P.r 6 10) (erhj : P.r 7 9) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => fork3_12 P
    (fun erdm => cyrbilkgjhfdm P erbi erbm erdf erdm erfh ergj ergk erhj eril erkl)
    (fun ebdm => cybaihgfebcdm P ebai ebam ebbc ebbe ebcd ebdm ebef ebfg ebgh ebhi))
    (fun ebbm => cybaihgfedcbm P ebai ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi)
theorem piece426 (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebci : P.b 2 8) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erbi : P.r 1 8) (erdf : P.r 3 5) (erfj : P.r 5 9) (ergj : P.r 6 9) (ergl : P.r 6 11) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) : False :=
  fork1_12 P
    (fun erbm => fork3_12 P
    (fun erdm => cyrbikhlgjfdm P erbi erbm erdf erdm erfj ergj ergl erhk erhl erik)
    (fun ebdm => cybajefghicdm P ebaj ebam ebcd ebci ebdm ebef ebej ebfg ebgh ebhi))
    (fun ebbm => cybaihgfedcbm P ebai ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi)
theorem piece492 (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbh : P.b 1 7) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erbk : P.r 1 10) (erck : P.r 2 10) (ercl : P.r 2 11) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erjl : P.r 9 11) : False :=
  fork1_12 P
    (fun erbm => fork3_12 P
    (fun erdm => cyrbkcljgifdm P erbk erbm erck ercl erdf erdm erfi ergi ergj erjl)
    (fun ebdm => cybajefghbcdm P ebaj ebam ebbc ebbh ebcd ebdm ebef ebej ebfg ebgh))
    (fun ebbm => cybaihgfedcbm P ebai ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi)
theorem piece506 (ebai : P.b 0 8) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erbk : P.r 1 10) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erhj : P.r 7 9) (erhl : P.r 7 11) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => fork3_12 P
    (fun erdm => cyrbklhjgifdm P erbk erbm erdf erdm erfi ergi ergj erhj erhl erkl)
    (fun ebdm => cybaihgfebcdm P ebai ebam ebbc ebbe ebcd ebdm ebef ebfg ebgh ebhi))
    (fun ebbm => cybaihgfedcbm P ebai ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi)
theorem piece519 (ebam : P.b 0 12) (ebcm : P.b 2 12) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdj : P.r 3 9) (erdl : P.r 3 11) (erel : P.r 4 11) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (ergk : P.r 6 10) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) : False :=
  fork4_12 P
    (fun erem => cyrbkjgifdlem P erbk erbm erdf erdl erel erem erfi ergi ergj erjk)
    (fun ebem => fork7_12 P
    (fun erhm => cyrblkgifdjhm P erbl erbm erdf erdj erfi ergi ergk erhj erhm erkl)
    (fun ebhm => deg12_0247 P ebam ebcm ebem ebhm))
theorem piece535 (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (erbk : P.r 1 10) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erhj : P.r 7 9) (erhl : P.r 7 11) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => fork3_12 P
    (fun erdm => cyrbklhjgifdm P erbk erbm erdf erdm erfi ergi ergj erhj erhl erkl)
    (fun ebdm => cybajekhgfcdm P ebaj ebam ebcd ebcf ebdm ebej ebek ebfg ebgh ebhk))
    (fun ebbm => cybaihgfedcbm P ebai ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi)
theorem piece566 (ebai : P.b 0 8) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (erak : P.r 0 10) (eral : P.r 0 11) (erbi : P.r 1 8) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erik : P.r 8 10) (erjl : P.r 9 11) : False :=
  fork1_12 P
    (fun erbm => fork3_12 P
    (fun erdm => cyrakibmdfhjl P erak eral erbi erbm erdf erdm erfh erhj erik erjl)
    (fun ebdm => cybaihgkefcdm P ebai ebam ebcd ebcf ebdm ebef ebek ebgh ebgk ebhi))
    (fun ebbm => cybaihgfedcbm P ebai ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi)
theorem piece584 (ebah : P.b 0 7) (ebai : P.b 0 8) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgi : P.b 6 8) (ebhi : P.b 7 8) (erbi : P.r 1 8) (erck : P.r 2 10) (ercl : P.r 2 11) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erik : P.r 8 10) (erjl : P.r 9 11) : False :=
  fork1_12 P
    (fun erbm => fork3_12 P
    (fun erdm => cyrbikcljhfdm P erbi erbm erck ercl erdf erdm erfh erhj erik erjl)
    (fun ebdm => cybahigfejcdm P ebah ebam ebcd ebcj ebdm ebef ebej ebfg ebgi ebhi))
    (fun ebbm => cybaihgfedcbm P ebai ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi)
theorem piece596 (ebam : P.b 0 12) (ebcm : P.b 2 12) (erbi : P.r 1 8) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdj : P.r 3 9) (erdl : P.r 3 11) (erel : P.r 4 11) (erfh : P.r 5 7) (ergj : P.r 6 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) : False :=
  fork4_12 P
    (fun erem => cyrbikjhfdlem P erbi erbm erdf erdl erel erem erfh erhj erik erjk)
    (fun ebem => fork6_12 P
    (fun ergm => cyrbilkhfdjgm P erbi erbm erdf erdj erfh ergj ergm erhk eril erkl)
    (fun ebgm => deg12_0246 P ebam ebcm ebem ebgm))
theorem piece610 (ebai : P.b 0 8) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (erbi : P.r 1 8) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergj : P.r 6 9) (ergl : P.r 6 11) (erhj : P.r 7 9) (erik : P.r 8 10) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => fork3_12 P
    (fun erdm => cyrbiklgjhfdm P erbi erbm erdf erdm erfh ergj ergl erhj erik erkl)
    (fun ebdm => cybaihgkefcdm P ebai ebam ebcd ebcf ebdm ebef ebek ebgh ebgk ebhi))
    (fun ebbm => cybaihgfedcbm P ebai ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi)
theorem piece702 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebde : P.b 3 4) (ebei : P.b 4 8) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erbi : P.r 1 8) (erdf : P.r 3 5) (erfj : P.r 5 9) (ergj : P.r 6 9) (ergl : P.r 6 11) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) : False :=
  fork1_12 P
    (fun erbm => fork3_12 P
    (fun erdm => cyrbikhlgjfdm P erbi erbm erdf erdm erfj ergj ergl erhk erhl erik)
    (fun ebdm => cybabeihgfcdm P ebab ebam ebbe ebcd ebcf ebdm ebei ebfg ebgh ebhi))
    (fun ebbm => cybadeihgfcbm P ebad ebam ebbc ebbm ebcf ebde ebei ebfg ebgh ebhi)
theorem piece707 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebde : P.b 3 4) (ebei : P.b 4 8) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erbl : P.r 1 11) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => fork3_12 P
    (fun erdm => cyrblkhjgifdm P erbl erbm erdf erdm erfi ergi ergj erhj erhk erkl)
    (fun ebdm => cybabeihgfcdm P ebab ebam ebbe ebcd ebcf ebdm ebei ebfg ebgh ebhi))
    (fun ebbm => cybadeihgfcbm P ebad ebam ebbc ebbm ebcf ebde ebei ebfg ebgh ebhi)
theorem piece727 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebde : P.b 3 4) (ebei : P.b 4 8) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erbi : P.r 1 8) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergj : P.r 6 9) (ergk : P.r 6 10) (erhj : P.r 7 9) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => fork3_12 P
    (fun erdm => cyrbilkgjhfdm P erbi erbm erdf erdm erfh ergj ergk erhj eril erkl)
    (fun ebdm => cybabeihgfcdm P ebab ebam ebbe ebcd ebcf ebdm ebei ebfg ebgh ebhi))
    (fun ebbm => cybadeihgfcbm P ebad ebam ebbc ebbm ebcf ebde ebei ebfg ebgh ebhi)
theorem piece747 (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebcj : P.b 2 9) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdf : P.r 3 5) (erfj : P.r 5 9) (ergj : P.r 6 9) (ergl : P.r 6 11) (erhk : P.r 7 10) (erhl : P.r 7 11) : False :=
  fork1_12 P
    (fun erbm => cyrakhlgjfdbm P erak eram erbd erbm erdf erfj ergj ergl erhk erhl)
    (fun ebbm => fork3_12 P
    (fun erdm => cyrakhlgjfbdm P erak eram erbd erbf erdm erfj ergj ergl erhk erhl)
    (fun ebdm => cybadmbcjehgf P ebad ebaf ebbc ebbm ebcj ebdm ebeh ebej ebfg ebgh))
theorem piece779 (ebam : P.b 0 12) (ebcm : P.b 2 12) (erbd : P.r 1 3) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdj : P.r 3 9) (erek : P.r 4 10) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (ergk : P.r 6 10) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) : False :=
  fork4_12 P
    (fun erem => cyrbdfigjlkem P erbd erbm erdf erek erem erfi ergi ergj erjl erkl)
    (fun ebem => fork7_12 P
    (fun erhm => cyrblkgifdjhm P erbl erbm erdf erdj erfi ergi ergk erhj erhm erkl)
    (fun ebhm => deg12_0247 P ebam ebcm ebem ebhm))
theorem piece786 (ebab : P.b 0 1) (ebah : P.b 0 7) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erjl : P.r 9 11) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => cyrakljgifdbm P erak eram erbd erbm erdf erfi ergi ergj erjl erkl)
    (fun ebbm => fork3_12 P
    (fun erdm => cyrakljgifbdm P erak eram erbd erbf erdm erfi ergi ergj erjl erkl)
    (fun ebdm => cybabmdcjefgh P ebab ebah ebbm ebcd ebcj ebdm ebef ebej ebfg ebgh))
theorem piece824 (ebai : P.b 0 8) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erak : P.r 0 10) (eral : P.r 0 11) (erbi : P.r 1 8) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erik : P.r 8 10) (erjl : P.r 9 11) : False :=
  fork1_12 P
    (fun erbm => fork3_12 P
    (fun erdm => cyrakibmdfhjl P erak eral erbi erbm erdf erdm erfh erhj erik erjl)
    (fun ebdm => cybaihgfebcdm P ebai ebam ebbc ebbe ebcd ebdm ebef ebfg ebgh ebhi))
    (fun ebbm => cybaihgfedcbm P ebai ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi)
theorem piece840 (ebam : P.b 0 12) (ebcm : P.b 2 12) (erbd : P.r 1 3) (erbi : P.r 1 8) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdj : P.r 3 9) (erek : P.r 4 10) (erfh : P.r 5 7) (ergj : P.r 6 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erjl : P.r 9 11) (erkl : P.r 10 11) : False :=
  fork4_12 P
    (fun erem => cyrbdfhjlikem P erbd erbm erdf erek erem erfh erhj erik eril erjl)
    (fun ebem => fork6_12 P
    (fun ergm => cyrbilkhfdjgm P erbi erbm erdf erdj erfh ergj ergm erhk eril erkl)
    (fun ebgm => deg12_0246 P ebam ebcm ebem ebgm))
theorem piece849 (ebah : P.b 0 7) (ebai : P.b 0 8) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgi : P.b 6 8) (ebhi : P.b 7 8) (erbi : P.r 1 8) (erdf : P.r 3 5) (erek : P.r 4 10) (erel : P.r 4 11) (erfh : P.r 5 7) (erhj : P.r 7 9) (erik : P.r 8 10) (erjl : P.r 9 11) : False :=
  fork1_12 P
    (fun erbm => fork3_12 P
    (fun erdm => cyrbikeljhfdm P erbi erbm erdf erdm erek erel erfh erhj erik erjl)
    (fun ebdm => cybahigfejcdm P ebah ebam ebcd ebcj ebdm ebef ebej ebfg ebgi ebhi))
    (fun ebbm => cybaihgfedcbm P ebai ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi)
theorem piece860 (ebai : P.b 0 8) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erbi : P.r 1 8) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergj : P.r 6 9) (ergl : P.r 6 11) (erhj : P.r 7 9) (erik : P.r 8 10) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => fork3_12 P
    (fun erdm => cyrbiklgjhfdm P erbi erbm erdf erdm erfh ergj ergl erhj erik erkl)
    (fun ebdm => cybaihgfebcdm P ebai ebam ebbc ebbe ebcd ebdm ebef ebfg ebgh ebhi))
    (fun ebbm => cybaihgfedcbm P ebai ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi)
theorem piece890 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbl : P.r 1 11) (ercl : P.r 2 11) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (ergk : P.r 6 10) (erhj : P.r 7 9) (erhk : P.r 7 10) : False :=
  fork1_12 P
    (fun erbm => cyrakhjgifdbm P erak eram erbd erbm erdf erfi ergi ergj erhj erhk)
    (fun ebbm => fork2_12 P
    (fun ercm => cyrakgifdblcm P erak eram erbd erbl ercl ercm erdf erfi ergi ergk)
    (fun ebcm => cybabmcdefghi P ebab ebai ebbm ebcd ebcm ebde ebef ebfg ebgh ebhi))
theorem piece912 (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (erbl : P.r 1 11) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => fork3_12 P
    (fun erdm => cyrblkhjgifdm P erbl erbm erdf erdm erfi ergi ergj erhj erhk erkl)
    (fun ebdm => cybajelhgfcdm P ebaj ebam ebcd ebcf ebdm ebej ebel ebfg ebgh ebhl))
    (fun ebbm => cybaihgfedcbm P ebai ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi)
theorem piece923 (ebai : P.b 0 8) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (erbi : P.r 1 8) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergj : P.r 6 9) (ergk : P.r 6 10) (erhj : P.r 7 9) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => fork3_12 P
    (fun erdm => cyrbilkgjhfdm P erbi erbm erdf erdm erfh ergj ergk erhj eril erkl)
    (fun ebdm => cybaihglefcdm P ebai ebam ebcd ebcf ebdm ebef ebel ebgh ebgl ebhi))
    (fun ebbm => cybaihgfedcbm P ebai ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi)
theorem piece967 (ebai : P.b 0 8) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erbi : P.r 1 8) (erdf : P.r 3 5) (erfj : P.r 5 9) (ergj : P.r 6 9) (ergl : P.r 6 11) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) : False :=
  fork1_12 P
    (fun erbm => fork3_12 P
    (fun erdm => cyrbikhlgjfdm P erbi erbm erdf erdm erfj ergj ergl erhk erhl erik)
    (fun ebdm => cybaihgfejcdm P ebai ebam ebcd ebcj ebdm ebef ebej ebfg ebgh ebhi))
    (fun ebbm => cybaihgfedcbm P ebai ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi)
theorem piece1045 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbl : P.r 1 11) (ercl : P.r 2 11) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erik : P.r 8 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erjl : P.r 9 11) : False :=
  fork1_12 P
    (fun erbm => cyrakiljhfdbm P erak eram erbd erbm erdf erfh erhj erik eril erjl)
    (fun ebbm => fork2_12 P
    (fun ercm => cyrakjhfdblcm P erak eram erbd erbl ercl ercm erdf erfh erhj erjk)
    (fun ebcm => cybabmcdefghi P ebab ebai ebbm ebcd ebcm ebde ebef ebfg ebgh ebhi))
theorem piece1069 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbk : P.r 1 10) (ercl : P.r 2 11) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erik : P.r 8 10) (eril : P.r 8 11) (erjl : P.r 9 11) : False :=
  fork1_12 P
    (fun erbm => cyrakiljhfdbm P erak eram erbd erbm erdf erfh erhj erik eril erjl)
    (fun ebbm => fork2_12 P
    (fun ercm => cyrakbdfhjlcm P erak eram erbd erbk ercl ercm erdf erfh erhj erjl)
    (fun ebcm => cybabmcdefghi P ebab ebai ebbm ebcd ebcm ebde ebef ebfg ebgh ebhi))
theorem piece1072 (ebam : P.b 0 12) (ebcm : P.b 2 12) (erbd : P.r 1 3) (erbi : P.r 1 8) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdj : P.r 3 9) (erel : P.r 4 11) (erfh : P.r 5 7) (ergj : P.r 6 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) : False :=
  fork4_12 P
    (fun erem => cyrbdfhjkilem P erbd erbm erdf erel erem erfh erhj erik eril erjk)
    (fun ebem => fork6_12 P
    (fun ergm => cyrbilkhfdjgm P erbi erbm erdf erdj erfh ergj ergm erhk eril erkl)
    (fun ebgm => deg12_0246 P ebam ebcm ebem ebgm))
theorem piece1236 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erbh : P.r 1 7) (erbi : P.r 1 8) (erck : P.r 2 10) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdi : P.r 3 8) (erfj : P.r 5 9) (ergj : P.r 6 9) (ergk : P.r 6 10) (erhj : P.r 7 9) (erhk : P.r 7 10) : False :=
  fork5_11 P
    (fun erfl => cyrbhjgkclfdi P erbh erbi erck ercl erdf erdi erfl ergj ergk erhj)
    (fun ebfl => fork6_11 P
    (fun ergl => cyrbhkclgjfdi P erbh erbi erck ercl erdf erdi erfj ergj ergl erhk)
    (fun ebgl => cybabcdeflghi P ebab ebai ebbc ebcd ebde ebef ebfl ebgh ebgl ebhi))
theorem piece1248 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbl : P.r 1 11) (erck : P.r 2 10) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (ergk : P.r 6 10) (erjk : P.r 9 10) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => cyralkjgifdbm P eral eram erbd erbm erdf erfi ergi ergj erjk erkl)
    (fun ebbm => fork2_12 P
    (fun ercm => cyralbdfigkcm P eral eram erbd erbl erck ercm erdf erfi ergi ergk)
    (fun ebcm => cybabmcdefghi P ebab ebai ebbm ebcd ebcm ebde ebef ebfg ebgh ebhi))
theorem piece1260 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbl : P.r 1 11) (erck : P.r 2 10) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erik : P.r 8 10) (eril : P.r 8 11) (erjk : P.r 9 10) : False :=
  fork1_12 P
    (fun erbm => cyralikjhfdbm P eral eram erbd erbm erdf erfh erhj erik eril erjk)
    (fun ebbm => fork2_12 P
    (fun ercm => cyralbdfhjkcm P eral eram erbd erbl erck ercm erdf erfh erhj erjk)
    (fun ebcm => cybabmcdefghi P ebab ebai ebbm ebcd ebcm ebde ebef ebfg ebgh ebhi))
theorem piece1279 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbi : P.r 1 8) (erck : P.r 2 10) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdi : P.r 3 8) (erfk : P.r 5 10) (ergj : P.r 6 9) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhl : P.r 7 11) (erik : P.r 8 10) : False :=
  fork6_8 P
    (fun ergi => cyrbdfkclhjgi P erbd erbi erck ercl erdf erfk ergi ergj erhj erhl)
    (fun ebgi => fork1_7 P
    (fun erbh => cyrbfdikclgjh P erbf erbh erck ercl erdf erdi ergj ergl erhj erik)
    (fun ebbh => cybabhigfedcj P ebab ebaj ebbh ebcd ebcj ebde ebef ebfg ebgi ebhi))
theorem piece1292 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebei : P.b 4 8) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erbd : P.r 1 3) (erbf : P.r 1 5) (erck : P.r 2 10) (erfj : P.r 5 9) (ergj : P.r 6 9) (ergl : P.r 6 11) (erhk : P.r 7 10) (erhl : P.r 7 11) : False :=
  fork2_12 P
    (fun ercm => fork3_12 P
    (fun erdm => cyrbdmckhlgjf P erbd erbf erck ercm erdm erfj ergj ergl erhk erhl)
    (fun ebdm => cybabmdcfghei P ebab ebai ebbm ebcd ebcf ebdm ebeh ebei ebfg ebgh))
    (fun ebcm => cybabmcdefghi P ebab ebai ebbm ebcd ebcm ebde ebef ebfg ebgh ebhi)
theorem piece1308 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbk : P.r 1 10) (erck : P.r 2 10) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (ergl : P.r 6 11) (erjk : P.r 9 10) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => cyralkjgifdbm P eral eram erbd erbm erdf erfi ergi ergj erjk erkl)
    (fun ebbm => fork2_12 P
    (fun ercm => cyralgifdbkcm P eral eram erbd erbk erck ercm erdf erfi ergi ergl)
    (fun ebcm => cybabmcdefghi P ebab ebai ebbm ebcd ebcm ebde ebef ebfg ebgh ebhi))
theorem piece1327 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbk : P.r 1 10) (erck : P.r 2 10) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhl : P.r 7 11) : False :=
  fork1_12 P
    (fun erbm => cyralhjgifdbm P eral eram erbd erbm erdf erfi ergi ergj erhj erhl)
    (fun ebbm => fork2_12 P
    (fun ercm => cyralgifdbkcm P eral eram erbd erbk erck ercm erdf erfi ergi ergl)
    (fun ebcm => cybabmcdefghi P ebab ebai ebbm ebcd ebcm ebde ebef ebfg ebgh ebhi))
theorem piece1358 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebce : P.b 2 4) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erbd : P.r 1 3) (erbf : P.r 1 5) (erck : P.r 2 10) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erjl : P.r 9 11) (erkl : P.r 10 11) : False :=
  fork2_12 P
    (fun ercm => fork3_12 P
    (fun erdm => cyrbdmckljgif P erbd erbf erck ercm erdm erfi ergi ergj erjl erkl)
    (fun ebdm => cybabmdcefghi P ebab ebai ebbm ebcd ebce ebdm ebef ebfg ebgh ebhi))
    (fun ebcm => cybabmcdefghi P ebab ebai ebbm ebcd ebcm ebde ebef ebfg ebgh ebhi)
theorem piece1408 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbk : P.r 1 10) (erck : P.r 2 10) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erij : P.r 8 9) (erik : P.r 8 10) (erjl : P.r 9 11) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => cyralkijhfdbm P eral eram erbd erbm erdf erfh erhj erij erik erkl)
    (fun ebbm => fork2_12 P
    (fun ercm => cyraljhfdbkcm P eral eram erbd erbk erck ercm erdf erfh erhj erjl)
    (fun ebcm => cybabmcdefghi P ebab ebai ebbm ebcd ebcm ebde ebef ebfg ebgh ebhi))
theorem piece1446 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erbd : P.r 1 3) (erbi : P.r 1 8) (erbm : P.r 1 12) (erck : P.r 2 10) (ercl : P.r 2 11) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erik : P.r 8 10) (eril : P.r 8 11) (erjl : P.r 9 11) : False :=
  fork2_12 P
    (fun ercm => cyrbdfhjlikcm P erbd erbm erck ercm erdf erfh erhj erik eril erjl)
    (fun ebcm => fork3_12 P
    (fun erdm => cyrbikcljhfdm P erbi erbm erck ercl erdf erdm erfh erhj erik erjl)
    (fun ebdm => cybabcmdefghi P ebab ebai ebbc ebcm ebde ebdm ebef ebfg ebgh ebhi))
theorem piece1449 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebce : P.b 2 4) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erbd : P.r 1 3) (erbf : P.r 1 5) (erck : P.r 2 10) (erfh : P.r 5 7) (erhj : P.r 7 9) (erij : P.r 8 9) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  fork2_12 P
    (fun ercm => fork3_12 P
    (fun erdm => cyrbdmcklijhf P erbd erbf erck ercm erdm erfh erhj erij eril erkl)
    (fun ebdm => cybabmdcefghi P ebab ebai ebbm ebcd ebce ebdm ebef ebfg ebgh ebhi))
    (fun ebcm => cybabmcdefghi P ebab ebai ebbm ebcd ebcm ebde ebef ebfg ebgh ebhi)
theorem piece1761 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbk : P.r 1 10) (erck : P.r 2 10) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erik : P.r 8 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erjl : P.r 9 11) : False :=
  fork1_12 P
    (fun erbm => cyralikjhfdbm P eral eram erbd erbm erdf erfh erhj erik eril erjk)
    (fun ebbm => fork2_12 P
    (fun ercm => cyraljhfdbkcm P eral eram erbd erbk erck ercm erdf erfh erhj erjl)
    (fun ebcm => cybabmcdefghi P ebab ebai ebbm ebcd ebcm ebde ebef ebfg ebgh ebhi))
theorem piece1793 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erbi : P.r 1 8) (erbm : P.r 1 12) (erck : P.r 2 10) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdk : P.r 3 10) (erfh : P.r 5 7) (erhj : P.r 7 9) (erik : P.r 8 10) (eril : P.r 8 11) (erjl : P.r 9 11) : False :=
  fork2_12 P
    (fun ercm => cyrbiljhfdkcm P erbi erbm erck ercm erdf erdk erfh erhj eril erjl)
    (fun ebcm => fork3_12 P
    (fun erdm => cyrbikcljhfdm P erbi erbm erck ercl erdf erdm erfh erhj erik erjl)
    (fun ebdm => cybabcmdefghi P ebab ebai ebbc ebcm ebde ebdm ebef ebfg ebgh ebhi))
theorem piece1816 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebce : P.b 2 4) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erbd : P.r 1 3) (erbf : P.r 1 5) (erck : P.r 2 10) (erfh : P.r 5 7) (erhj : P.r 7 9) (erik : P.r 8 10) (eril : P.r 8 11) (erjl : P.r 9 11) : False :=
  fork2_12 P
    (fun ercm => fork3_12 P
    (fun erdm => cyrbdmckiljhf P erbd erbf erck ercm erdm erfh erhj erik eril erjl)
    (fun ebdm => cybabmdcefghi P ebab ebai ebbm ebcd ebce ebdm ebef ebfg ebgh ebhi))
    (fun ebcm => cybabmcdefghi P ebab ebai ebbm ebcd ebcm ebde ebef ebfg ebgh ebhi)
theorem piece1891 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbi : P.r 1 8) (erdf : P.r 3 5) (erdi : P.r 3 8) (erek : P.r 4 10) (erel : P.r 4 11) (erfk : P.r 5 10) (ergj : P.r 6 9) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhl : P.r 7 11) (erik : P.r 8 10) : False :=
  fork6_8 P
    (fun ergi => cyrbdfkelhjgi P erbd erbi erdf erek erel erfk ergi ergj erhj erhl)
    (fun ebgi => fork1_7 P
    (fun erbh => cyrbfdikelgjh P erbf erbh erdf erdi erek erel ergj ergl erhj erik)
    (fun ebbh => cybabhigfedcj P ebab ebaj ebbh ebcd ebcj ebde ebef ebfg ebgi ebhi))
theorem piece1951 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebei : P.b 4 8) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erbd : P.r 1 3) (erbf : P.r 1 5) (ercl : P.r 2 11) (erfj : P.r 5 9) (ergj : P.r 6 9) (ergk : P.r 6 10) (erhk : P.r 7 10) (erhl : P.r 7 11) : False :=
  fork2_12 P
    (fun ercm => fork3_12 P
    (fun erdm => cyrbdmclhkgjf P erbd erbf ercl ercm erdm erfj ergj ergk erhk erhl)
    (fun ebdm => cybabmdcfghei P ebab ebai ebbm ebcd ebcf ebdm ebeh ebei ebfg ebgh))
    (fun ebcm => cybabmcdefghi P ebab ebai ebbm ebcd ebcm ebde ebef ebfg ebgh ebhi)
theorem piece2012 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebcd : P.b 2 3) (ebce : P.b 2 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erjk : P.r 9 10) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => cyralkjgifdbm P eral eram erbd erbm erdf erfi ergi ergj erjk erkl)
    (fun ebbm => fork3_12 P
    (fun erdm => cyralkjgifbdm P eral eram erbd erbf erdm erfi ergi ergj erjk erkl)
    (fun ebdm => cybabmdcefghi P ebab ebai ebbm ebcd ebce ebdm ebef ebfg ebgh ebhi))
theorem piece2020 (ebam : P.b 0 12) (ebcm : P.b 2 12) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdj : P.r 3 9) (erdk : P.r 3 10) (erek : P.r 4 10) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (ergk : P.r 6 10) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkl : P.r 10 11) : False :=
  fork4_12 P
    (fun erem => cyrbljgifdkem P erbl erbm erdf erdk erek erem erfi ergi ergj erjl)
    (fun ebem => fork7_12 P
    (fun erhm => cyrblkgifdjhm P erbl erbm erdf erdj erfi ergi ergk erhj erhm erkl)
    (fun ebhm => deg12_0247 P ebam ebcm ebem ebhm))
theorem piece2031 (ebab : P.b 0 1) (ebah : P.b 0 7) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erjk : P.r 9 10) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => cyralkjgifdbm P eral eram erbd erbm erdf erfi ergi ergj erjk erkl)
    (fun ebbm => fork3_12 P
    (fun erdm => cyralkjgifbdm P eral eram erbd erbf erdm erfi ergi ergj erjk erkl)
    (fun ebdm => cybabmdcjefgh P ebab ebah ebbm ebcd ebcj ebdm ebef ebej ebfg ebgh))
theorem piece2121 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebcd : P.b 2 3) (ebce : P.b 2 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erij : P.r 8 9) (erik : P.r 8 10) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => cyralkijhfdbm P eral eram erbd erbm erdf erfh erhj erij erik erkl)
    (fun ebbm => fork3_12 P
    (fun erdm => cyralkijhfbdm P eral eram erbd erbf erdm erfh erhj erij erik erkl)
    (fun ebdm => cybabmdcefghi P ebab ebai ebbm ebcd ebce ebdm ebef ebfg ebgh ebhi))
theorem piece2129 (ebam : P.b 0 12) (ebcm : P.b 2 12) (erbi : P.r 1 8) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdj : P.r 3 9) (erdk : P.r 3 10) (erek : P.r 4 10) (erfh : P.r 5 7) (ergj : P.r 6 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjl : P.r 9 11) (erkl : P.r 10 11) : False :=
  fork4_12 P
    (fun erem => cyrbiljhfdkem P erbi erbm erdf erdk erek erem erfh erhj eril erjl)
    (fun ebem => fork6_12 P
    (fun ergm => cyrbilkhfdjgm P erbi erbm erdf erdj erfh ergj ergm erhk eril erkl)
    (fun ebgm => deg12_0246 P ebam ebcm ebem ebgm))
theorem piece2191 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebce : P.b 2 4) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erbd : P.r 1 3) (erbf : P.r 1 5) (ercl : P.r 2 11) (erfh : P.r 5 7) (erhj : P.r 7 9) (erik : P.r 8 10) (eril : P.r 8 11) (erjk : P.r 9 10) : False :=
  fork2_12 P
    (fun ercm => fork3_12 P
    (fun erdm => cyrbdmclikjhf P erbd erbf ercl ercm erdm erfh erhj erik eril erjk)
    (fun ebdm => cybabmdcefghi P ebab ebai ebbm ebcd ebce ebdm ebef ebfg ebgh ebhi))
    (fun ebcm => cybabmcdefghi P ebab ebai ebbm ebcd ebcm ebde ebef ebfg ebgh ebhi)
theorem piece2230 (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebci : P.b 2 8) (ebef : P.b 4 5) (ebeg : P.b 4 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdf : P.r 3 5) (erfj : P.r 5 9) (ergj : P.r 6 9) (ergk : P.r 6 10) (erhk : P.r 7 10) (erhl : P.r 7 11) : False :=
  fork1_12 P
    (fun erbm => cyralhkgjfdbm P eral eram erbd erbm erdf erfj ergj ergk erhk erhl)
    (fun ebbm => fork3_12 P
    (fun erdm => cyralhkgjfbdm P eral eram erbd erbf erdm erfj ergj ergk erhk erhl)
    (fun ebdm => cybadmbcihgef P ebad ebaf ebbc ebbm ebci ebdm ebef ebeg ebgh ebhi))
theorem piece2477 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erak : P.r 0 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erdg : P.r 3 6) (erei : P.r 4 8) (ergj : P.r 6 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erij : P.r 8 9) : False :=
  fork3_11 P
    (fun erdl => cyrakhjiebgdl P erak eral erbe erbg erdg erdl erei erhj erhk erij)
    (fun ebdl => fork4_11 P
    (fun erel => cyrakhjgdbiel P erak eral erbd erbi erdg erei erel ergj erhj erhk)
    (fun ebel => cybabcdlefghi P ebab ebai ebbc ebcd ebdl ebef ebel ebfg ebgh ebhi))
theorem piece2511 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebcd : P.b 2 3) (ebce : P.b 2 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbe : P.r 1 4) (erdg : P.r 3 6) (ereg : P.r 4 6) (erei : P.r 4 8) (ergj : P.r 6 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erij : P.r 8 9) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => cyrakhjiegdbm P erak eram erbd erbm erdg ereg erei erhj erhk erij)
    (fun ebbm => fork3_12 P
    (fun erdm => cyraklhjgebdm P erak eram erbd erbe erdm ereg ergj erhj erhl erkl)
    (fun ebdm => cybabmdcefghi P ebab ebai ebbm ebcd ebce ebdm ebef ebfg ebgh ebhi))
theorem piece2514 (ebai : P.b 0 8) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbf : P.b 1 5) (ebcd : P.b 2 3) (ebce : P.b 2 4) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erbk : P.r 1 10) (erdg : P.r 3 6) (ereg : P.r 4 6) (erei : P.r 4 8) (erhj : P.r 7 9) (erhl : P.r 7 11) (erij : P.r 8 9) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => fork3_12 P
    (fun erdm => cyrbklhjiegdm P erbk erbm erdg erdm ereg erei erhj erhl erij erkl)
    (fun ebdm => cybaihgfbcedm P ebai ebam ebbc ebbf ebce ebde ebdm ebfg ebgh ebhi))
    (fun ebbm => cybaihgfedcbm P ebai ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi)
theorem piece2584 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbl : P.r 1 11) (ercl : P.r 2 11) (erdg : P.r 3 6) (ereg : P.r 4 6) (erei : P.r 4 8) (erij : P.r 8 9) (erik : P.r 8 10) (erjl : P.r 9 11) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => cyrakljiegdbm P erak eram erbd erbm erdg ereg erei erij erjl erkl)
    (fun ebbm => fork2_12 P
    (fun ercm => cyrakiegdblcm P erak eram erbd erbl ercl ercm erdg ereg erei erik)
    (fun ebcm => cybabmcdefghi P ebab ebai ebbm ebcd ebcm ebde ebef ebfg ebgh ebhi))
theorem piece2588 (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbh : P.b 1 7) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erbk : P.r 1 10) (erck : P.r 2 10) (ercl : P.r 2 11) (erdg : P.r 3 6) (ereg : P.r 4 6) (erei : P.r 4 8) (erij : P.r 8 9) (erjl : P.r 9 11) : False :=
  fork1_12 P
    (fun erbm => fork3_12 P
    (fun erdm => cyrbkcljiegdm P erbk erbm erck ercl erdg erdm ereg erei erij erjl)
    (fun ebdm => cybajcbhgfedm P ebaj ebam ebbc ebbh ebcj ebde ebdm ebef ebfg ebgh))
    (fun ebbm => cybaihgfedcbm P ebai ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi)
theorem piece2600 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebcd : P.b 2 3) (ebce : P.b 2 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbe : P.r 1 4) (erdg : P.r 3 6) (ereg : P.r 4 6) (erei : P.r 4 8) (ergi : P.r 6 8) (erij : P.r 8 9) (erjl : P.r 9 11) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => cyrakljiegdbm P erak eram erbd erbm erdg ereg erei erij erjl erkl)
    (fun ebbm => fork3_12 P
    (fun erdm => cyrakljigebdm P erak eram erbd erbe erdm ereg ergi erij erjl erkl)
    (fun ebdm => cybabmdcefghi P ebab ebai ebbm ebcd ebce ebdm ebef ebfg ebgh ebhi))
theorem piece2604 (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbh : P.b 1 7) (ebcd : P.b 2 3) (ebce : P.b 2 4) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erbk : P.r 1 10) (erdg : P.r 3 6) (ereg : P.r 4 6) (erei : P.r 4 8) (erfk : P.r 5 10) (erfl : P.r 5 11) (erij : P.r 8 9) (erjl : P.r 9 11) : False :=
  fork1_12 P
    (fun erbm => fork3_12 P
    (fun erdm => cyrbkfljiegdm P erbk erbm erdg erdm ereg erei erfk erfl erij erjl)
    (fun ebdm => cybajfghbcedm P ebaj ebam ebbc ebbh ebce ebde ebdm ebfg ebfj ebgh))
    (fun ebbm => cybaihgfedcbm P ebai ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi)
theorem piece2688 (ebai : P.b 0 8) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbf : P.b 1 5) (ebcd : P.b 2 3) (ebce : P.b 2 4) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erbl : P.r 1 11) (erdg : P.r 3 6) (ereg : P.r 4 6) (erei : P.r 4 8) (erhj : P.r 7 9) (erhk : P.r 7 10) (erij : P.r 8 9) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => fork3_12 P
    (fun erdm => cyrblkhjiegdm P erbl erbm erdg erdm ereg erei erhj erhk erij erkl)
    (fun ebdm => cybaihgfbcedm P ebai ebam ebbc ebbf ebce ebde ebdm ebfg ebgh ebhi))
    (fun ebbm => cybaihgfedcbm P ebai ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi)
theorem piece2699 (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebce : P.b 2 4) (ebci : P.b 2 8) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erbk : P.r 1 10) (erdg : P.r 3 6) (ereg : P.r 4 6) (erei : P.r 4 8) (erhj : P.r 7 9) (erhl : P.r 7 11) (erij : P.r 8 9) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => fork3_12 P
    (fun erdm => cyrbklhjiegdm P erbk erbm erdg erdm ereg erei erhj erhl erij erkl)
    (fun ebdm => cybajfghicedm P ebaj ebam ebce ebci ebde ebdm ebfg ebfj ebgh ebhi))
    (fun ebbm => cybaihgfedcbm P ebai ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi)
theorem piece2743 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebfg : P.b 5 6) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbe : P.r 1 4) (erdg : P.r 3 6) (ereg : P.r 4 6) (erei : P.r 4 8) (ergi : P.r 6 8) (erij : P.r 8 9) (erjl : P.r 9 11) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => cyrakljiegdbm P erak eram erbd erbm erdg ereg erei erij erjl erkl)
    (fun ebbm => fork3_12 P
    (fun erdm => cyrakljigebdm P erak eram erbd erbe erdm ereg ergi erij erjl erkl)
    (fun ebdm => cybabmdcjfghi P ebab ebai ebbm ebcd ebcj ebdm ebfg ebfj ebgh ebhi))
theorem piece2749 (ebam : P.b 0 12) (ebcm : P.b 2 12) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdg : P.r 3 6) (erdj : P.r 3 9) (erdl : P.r 3 11) (ereg : P.r 4 6) (erei : P.r 4 8) (erfl : P.r 5 11) (erhj : P.r 7 9) (erij : P.r 8 9) (erik : P.r 8 10) (erjk : P.r 9 10) (erkl : P.r 10 11) : False :=
  fork5_12 P
    (fun erfm => cyrbkjiegdlfm P erbk erbm erdg erdl ereg erei erfl erfm erij erjk)
    (fun ebfm => fork7_12 P
    (fun erhm => cyrblkiegdjhm P erbl erbm erdg erdj ereg erei erhj erhm erik erkl)
    (fun ebhm => deg12_0257 P ebam ebcm ebfm ebhm))
theorem piece2759 (ebai : P.b 0 8) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebce : P.b 2 4) (ebcg : P.b 2 6) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfk : P.b 5 10) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (erbk : P.r 1 10) (erdg : P.r 3 6) (ereg : P.r 4 6) (erei : P.r 4 8) (erhj : P.r 7 9) (erhl : P.r 7 11) (erij : P.r 8 9) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => fork3_12 P
    (fun erdm => cyrbklhjiegdm P erbk erbm erdg erdm ereg erei erhj erhl erij erkl)
    (fun ebdm => cybaihkfgcedm P ebai ebam ebce ebcg ebde ebdm ebfg ebfk ebhi ebhk))
    (fun ebbm => cybaihgfedcbm P ebai ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi)
theorem piece2850 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbf : P.b 1 5) (ebce : P.b 2 4) (ebcg : P.b 2 6) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erbl : P.r 1 11) (erdg : P.r 3 6) (ereg : P.r 4 6) (erei : P.r 4 8) (erhj : P.r 7 9) (erhk : P.r 7 10) (erij : P.r 8 9) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => fork3_12 P
    (fun erdm => cyrblkhjiegdm P erbl erbm erdg erdm ereg erei erhj erhk erij erkl)
    (fun ebdm => cybabfihgcedm P ebab ebam ebbf ebce ebcg ebde ebdm ebfi ebgh ebhi))
    (fun ebbm => cybadefihgcbm P ebad ebam ebbc ebbm ebcg ebde ebef ebfi ebgh ebhi)
theorem piece2858 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebfg : P.b 5 6) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbe : P.r 1 4) (erdg : P.r 3 6) (ereg : P.r 4 6) (erei : P.r 4 8) (ergj : P.r 6 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erij : P.r 8 9) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => cyrakhjiegdbm P erak eram erbd erbm erdg ereg erei erhj erhk erij)
    (fun ebbm => fork3_12 P
    (fun erdm => cyraklhjgebdm P erak eram erbd erbe erdm ereg ergj erhj erhl erkl)
    (fun ebdm => cybabmdcjfghi P ebab ebai ebbm ebcd ebcj ebdm ebfg ebfj ebgh ebhi))
theorem piece2862 (ebai : P.b 0 8) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbf : P.b 1 5) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erbk : P.r 1 10) (erdg : P.r 3 6) (erdi : P.r 3 8) (ereg : P.r 4 6) (erhj : P.r 7 9) (erhl : P.r 7 11) (erij : P.r 8 9) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => fork4_12 P
    (fun erem => cyrbklhjidgem P erbk erbm erdg erdi ereg erem erhj erhl erij erkl)
    (fun ebem => cybaihgfbcdem P ebai ebam ebbc ebbf ebcd ebde ebem ebfg ebgh ebhi))
    (fun ebbm => cybaihgfedcbm P ebai ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi)
theorem piece2914 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (erak : P.r 0 10) (eral : P.r 0 11) (erbk : P.r 1 10) (erdg : P.r 3 6) (ereg : P.r 4 6) (erei : P.r 4 8) (erij : P.r 8 9) (erjl : P.r 9 11) : False :=
  fork1_12 P
    (fun erbm => fork3_12 P
    (fun erdm => cyrakbmdgeijl P erak eral erbk erbm erdg erdm ereg erei erij erjl)
    (fun ebdm => cybabckhgfedm P ebab ebam ebbc ebck ebde ebdm ebef ebfg ebgh ebhk))
    (fun ebbm => cybaihgfedcbm P ebai ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi)
theorem piece2924 (ebam : P.b 0 12) (ebcm : P.b 2 12) (erbd : P.r 1 3) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdg : P.r 3 6) (erdj : P.r 3 9) (ereg : P.r 4 6) (erei : P.r 4 8) (erfk : P.r 5 10) (erhj : P.r 7 9) (erij : P.r 8 9) (erik : P.r 8 10) (erjl : P.r 9 11) (erkl : P.r 10 11) : False :=
  fork5_12 P
    (fun erfm => cyrbdgeijlkfm P erbd erbm erdg ereg erei erfk erfm erij erjl erkl)
    (fun ebfm => fork7_12 P
    (fun erhm => cyrblkiegdjhm P erbl erbm erdg erdj ereg erei erhj erhm erik erkl)
    (fun ebhm => deg12_0257 P ebam ebcm ebfm ebhm))
theorem piece2935 (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbh : P.b 1 7) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erbk : P.r 1 10) (erdg : P.r 3 6) (ereg : P.r 4 6) (erei : P.r 4 8) (erfk : P.r 5 10) (erfl : P.r 5 11) (erij : P.r 8 9) (erjl : P.r 9 11) : False :=
  fork1_12 P
    (fun erbm => fork3_12 P
    (fun erdm => cyrbkfljiegdm P erbk erbm erdg erdm ereg erei erfk erfl erij erjl)
    (fun ebdm => cybajcbhgfedm P ebaj ebam ebbc ebbh ebcj ebde ebdm ebef ebfg ebgh))
    (fun ebbm => cybaihgfedcbm P ebai ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi)
theorem piece2943 (ebag : P.b 0 6) (ebai : P.b 0 8) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbf : P.b 1 5) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (erbk : P.r 1 10) (erdg : P.r 3 6) (ereg : P.r 4 6) (erei : P.r 4 8) (erhj : P.r 7 9) (erhl : P.r 7 11) (erij : P.r 8 9) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => fork3_12 P
    (fun erdm => cyrbklhjiegdm P erbk erbm erdg erdm ereg erei erhj erhl erij erkl)
    (fun ebdm => cybaghkcbfedm P ebag ebam ebbc ebbf ebck ebde ebdm ebef ebgh ebhk))
    (fun ebbm => cybaihgfedcbm P ebai ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi)
theorem piece2970 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbl : P.r 1 11) (ercl : P.r 2 11) (erdg : P.r 3 6) (ereg : P.r 4 6) (erei : P.r 4 8) (erhj : P.r 7 9) (erhk : P.r 7 10) (erij : P.r 8 9) (erik : P.r 8 10) : False :=
  fork1_12 P
    (fun erbm => cyrakhjiegdbm P erak eram erbd erbm erdg ereg erei erhj erhk erij)
    (fun ebbm => fork2_12 P
    (fun ercm => cyrakiegdblcm P erak eram erbd erbl ercl ercm erdg ereg erei erik)
    (fun ebcm => cybabmcdefghi P ebab ebai ebbm ebcd ebcm ebde ebef ebfg ebgh ebhi))
theorem piece2976 (ebai : P.b 0 8) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebce : P.b 2 4) (ebcg : P.b 2 6) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (erbl : P.r 1 11) (erdg : P.r 3 6) (ereg : P.r 4 6) (erei : P.r 4 8) (erhj : P.r 7 9) (erhk : P.r 7 10) (erij : P.r 8 9) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => fork3_12 P
    (fun erdm => cyrblkhjiegdm P erbl erbm erdg erdm ereg erei erhj erhk erij erkl)
    (fun ebdm => cybaihlfgcedm P ebai ebam ebce ebcg ebde ebdm ebfg ebfl ebhi ebhl))
    (fun ebbm => cybaihgfedcbm P ebai ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi)
theorem piece2989 (ebag : P.b 0 6) (ebai : P.b 0 8) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbf : P.b 1 5) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (erbl : P.r 1 11) (erdg : P.r 3 6) (ereg : P.r 4 6) (erei : P.r 4 8) (erhj : P.r 7 9) (erhk : P.r 7 10) (erij : P.r 8 9) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => fork3_12 P
    (fun erdm => cyrblkhjiegdm P erbl erbm erdg erdm ereg erei erhj erhk erij erkl)
    (fun ebdm => cybaghlcbfedm P ebag ebam ebbc ebbf ebcl ebde ebdm ebef ebgh ebhl))
    (fun ebbm => cybaihgfedcbm P ebai ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi)
theorem piece2997 (ebai : P.b 0 8) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erbk : P.r 1 10) (erdg : P.r 3 6) (erdi : P.r 3 8) (ereg : P.r 4 6) (erhj : P.r 7 9) (erhl : P.r 7 11) (erij : P.r 8 9) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => fork4_12 P
    (fun erem => cyrbklhjidgem P erbk erbm erdg erdi ereg erem erhj erhl erij erkl)
    (fun ebem => cybaihgfjcdem P ebai ebam ebcd ebcj ebde ebem ebfg ebfj ebgh ebhi))
    (fun ebbm => cybaihgfedcbm P ebai ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi)
theorem piece3119 (ebai : P.b 0 8) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbf : P.b 1 5) (ebcd : P.b 2 3) (ebce : P.b 2 4) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erbi : P.r 1 8) (erdg : P.r 3 6) (ereg : P.r 4 6) (erej : P.r 4 9) (erhj : P.r 7 9) (erhl : P.r 7 11) (erik : P.r 8 10) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => fork3_12 P
    (fun erdm => cyrbiklhjegdm P erbi erbm erdg erdm ereg erej erhj erhl erik erkl)
    (fun ebdm => cybaihgfbcedm P ebai ebam ebbc ebbf ebce ebde ebdm ebfg ebgh ebhi))
    (fun ebbm => cybaihgfedcbm P ebai ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi)
theorem piece3174 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbl : P.r 1 11) (erck : P.r 2 10) (erdg : P.r 3 6) (ereg : P.r 4 6) (erei : P.r 4 8) (erij : P.r 8 9) (erik : P.r 8 10) (erjk : P.r 9 10) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => cyralkjiegdbm P eral eram erbd erbm erdg ereg erei erij erjk erkl)
    (fun ebbm => fork2_12 P
    (fun ercm => cyralbdgeikcm P eral eram erbd erbl erck ercm erdg ereg erei erik)
    (fun ebcm => cybabmcdefghi P ebab ebai ebbm ebcd ebcm ebde ebef ebfg ebgh ebhi))
theorem piece3197 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbf : P.b 1 5) (ebcg : P.b 2 6) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erbd : P.r 1 3) (erbk : P.r 1 10) (erbm : P.r 1 12) (erck : P.r 2 10) (erdg : P.r 3 6) (ereg : P.r 4 6) (erei : P.r 4 8) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erij : P.r 8 9) (erkl : P.r 10 11) : False :=
  fork2_12 P
    (fun ercm => cyrbdgeijhkcm P erbd erbm erck ercm erdg ereg erei erhj erhk erij)
    (fun ebcm => fork3_12 P
    (fun erdm => cyrbklhjiegdm P erbk erbm erdg erdm ereg erei erhj erhl erij erkl)
    (fun ebdm => cybabfedmcghi P ebab ebai ebbf ebcg ebcm ebde ebdm ebef ebgh ebhi))
theorem piece3200 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebce : P.b 2 4) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erbd : P.r 1 3) (erbe : P.r 1 4) (erck : P.r 2 10) (ereg : P.r 4 6) (ergj : P.r 6 9) (erhj : P.r 7 9) (erhl : P.r 7 11) (erkl : P.r 10 11) : False :=
  fork2_12 P
    (fun ercm => fork3_12 P
    (fun erdm => cyrbdmcklhjge P erbd erbe erck ercm erdm ereg ergj erhj erhl erkl)
    (fun ebdm => cybabmdcefghi P ebab ebai ebbm ebcd ebce ebdm ebef ebfg ebgh ebhi))
    (fun ebcm => cybabmcdefghi P ebab ebai ebbm ebcd ebcm ebde ebef ebfg ebgh ebhi)
theorem piece3226 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbk : P.r 1 10) (erck : P.r 2 10) (erdg : P.r 3 6) (ereg : P.r 4 6) (erei : P.r 4 8) (erij : P.r 8 9) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => cyralkjiegdbm P eral eram erbd erbm erdg ereg erei erij erjk erkl)
    (fun ebbm => fork2_12 P
    (fun ercm => cyraliegdbkcm P eral eram erbd erbk erck ercm erdg ereg erei eril)
    (fun ebcm => cybabmcdefghi P ebab ebai ebbm ebcd ebcm ebde ebef ebfg ebgh ebhi))
theorem piece3261 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebce : P.b 2 4) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erbd : P.r 1 3) (erbe : P.r 1 4) (erck : P.r 2 10) (ereg : P.r 4 6) (ergi : P.r 6 8) (erij : P.r 8 9) (erjl : P.r 9 11) (erkl : P.r 10 11) : False :=
  fork2_12 P
    (fun ercm => fork3_12 P
    (fun erdm => cyrbdmckljige P erbd erbe erck ercm erdm ereg ergi erij erjl erkl)
    (fun ebdm => cybabmdcefghi P ebab ebai ebbm ebcd ebce ebdm ebef ebfg ebgh ebhi))
    (fun ebcm => cybabmcdefghi P ebab ebai ebbm ebcd ebcm ebde ebef ebfg ebgh ebhi)
theorem piece3296 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbk : P.r 1 10) (erck : P.r 2 10) (erdg : P.r 3 6) (ereg : P.r 4 6) (erei : P.r 4 8) (erhj : P.r 7 9) (erhl : P.r 7 11) (erij : P.r 8 9) (eril : P.r 8 11) : False :=
  fork1_12 P
    (fun erbm => cyralhjiegdbm P eral eram erbd erbm erdg ereg erei erhj erhl erij)
    (fun ebbm => fork2_12 P
    (fun ercm => cyraliegdbkcm P eral eram erbd erbk erck ercm erdg ereg erei eril)
    (fun ebcm => cybabmcdefghi P ebab ebai ebbm ebcd ebcm ebde ebef ebfg ebgh ebhi))
theorem piece3477 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebcd : P.b 2 3) (ebce : P.b 2 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbe : P.r 1 4) (erdg : P.r 3 6) (ereg : P.r 4 6) (erei : P.r 4 8) (ergj : P.r 6 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erij : P.r 8 9) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => cyralhjiegdbm P eral eram erbd erbm erdg ereg erei erhj erhl erij)
    (fun ebbm => fork3_12 P
    (fun erdm => cyralkhjgebdm P eral eram erbd erbe erdm ereg ergj erhj erhk erkl)
    (fun ebdm => cybabmdcefghi P ebab ebai ebbm ebcd ebce ebdm ebef ebfg ebgh ebhi))
theorem piece3481 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebcd : P.b 2 3) (ebce : P.b 2 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbe : P.r 1 4) (erdg : P.r 3 6) (ereg : P.r 4 6) (erei : P.r 4 8) (ergi : P.r 6 8) (erij : P.r 8 9) (erjk : P.r 9 10) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => cyralkjiegdbm P eral eram erbd erbm erdg ereg erei erij erjk erkl)
    (fun ebbm => fork3_12 P
    (fun erdm => cyralkjigebdm P eral eram erbd erbe erdm ereg ergi erij erjk erkl)
    (fun ebdm => cybabmdcefghi P ebab ebai ebbm ebcd ebce ebdm ebef ebfg ebgh ebhi))
theorem piece3488 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebfg : P.b 5 6) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbe : P.r 1 4) (erdg : P.r 3 6) (ereg : P.r 4 6) (erei : P.r 4 8) (ergj : P.r 6 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erij : P.r 8 9) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => cyralhjiegdbm P eral eram erbd erbm erdg ereg erei erhj erhl erij)
    (fun ebbm => fork3_12 P
    (fun erdm => cyralkhjgebdm P eral eram erbd erbe erdm ereg ergj erhj erhk erkl)
    (fun ebdm => cybabmdcjfghi P ebab ebai ebbm ebcd ebcj ebdm ebfg ebfj ebgh ebhi))
theorem piece3491 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebfg : P.b 5 6) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbe : P.r 1 4) (erdg : P.r 3 6) (ereg : P.r 4 6) (erei : P.r 4 8) (ergi : P.r 6 8) (erij : P.r 8 9) (erjk : P.r 9 10) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => cyralkjiegdbm P eral eram erbd erbm erdg ereg erei erij erjk erkl)
    (fun ebbm => fork3_12 P
    (fun erdm => cyralkjigebdm P eral eram erbd erbe erdm ereg ergi erij erjk erkl)
    (fun ebdm => cybabmdcjfghi P ebab ebai ebbm ebcd ebcj ebdm ebfg ebfj ebgh ebhi))
theorem piece3534 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebce : P.b 2 4) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erbd : P.r 1 3) (erbe : P.r 1 4) (ercl : P.r 2 11) (ereg : P.r 4 6) (ergj : P.r 6 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erkl : P.r 10 11) : False :=
  fork2_12 P
    (fun ercm => fork3_12 P
    (fun erdm => cyrbdmclkhjge P erbd erbe ercl ercm erdm ereg ergj erhj erhk erkl)
    (fun ebdm => cybabmdcefghi P ebab ebai ebbm ebcd ebce ebdm ebef ebfg ebgh ebhi))
    (fun ebcm => cybabmcdefghi P ebab ebai ebbm ebcd ebcm ebde ebef ebfg ebgh ebhi)
theorem piece3551 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbm : P.r 1 12) (erdg : P.r 3 6) (erdj : P.r 3 9) (ereg : P.r 4 6) (erei : P.r 4 8) (erhj : P.r 7 9) (erhl : P.r 7 11) (erij : P.r 8 9) (erik : P.r 8 10) (erkl : P.r 10 11) : False :=
  fork3_12 P
    (fun erdm => cyrbklhjiegdm P erbk erbm erdg erdm ereg erei erhj erhl erij erkl)
    (fun ebdm => fork4_12 P
    (fun erem => cyrbiklhjdgem P erbi erbm erdg erdj ereg erem erhj erhl erik erkl)
    (fun ebem => cybabcdmefghi P ebab ebai ebbc ebcd ebdm ebef ebem ebfg ebgh ebhi))
theorem piece3555 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebfg : P.b 5 6) (ebfh : P.b 5 7) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erbd : P.r 1 3) (erbi : P.r 1 8) (ereg : P.r 4 6) (ergj : P.r 6 9) (erhj : P.r 7 9) (erhl : P.r 7 11) (erik : P.r 8 10) (erkl : P.r 10 11) : False :=
  fork3_12 P
    (fun erdm => fork4_12 P
    (fun erem => cyrbdmegjhlki P erbd erbi erdm ereg erem ergj erhj erhl erik erkl)
    (fun ebem => cybabmedcjfhi P ebab ebai ebbm ebcd ebcj ebde ebem ebfh ebfj ebhi))
    (fun ebdm => cybabmdcjfghi P ebab ebai ebbm ebcd ebcj ebdm ebfg ebfj ebgh ebhi)
theorem piece3582 (ebam : P.b 0 12) (ebcm : P.b 2 12) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdg : P.r 3 6) (erdj : P.r 3 9) (erdk : P.r 3 10) (ereg : P.r 4 6) (erei : P.r 4 8) (erfk : P.r 5 10) (erhj : P.r 7 9) (erij : P.r 8 9) (erik : P.r 8 10) (erjl : P.r 9 11) (erkl : P.r 10 11) : False :=
  fork5_12 P
    (fun erfm => cyrbljiegdkfm P erbl erbm erdg erdk ereg erei erfk erfm erij erjl)
    (fun ebfm => fork7_12 P
    (fun erhm => cyrblkiegdjhm P erbl erbm erdg erdj ereg erei erhj erhm erik erkl)
    (fun ebhm => deg12_0257 P ebam ebcm ebfm ebhm))
theorem piece3819 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erak : P.r 0 10) (eral : P.r 0 11) (erbf : P.r 1 5) (erbh : P.r 1 7) (erdh : P.r 3 7) (erdj : P.r 3 9) (erej : P.r 4 9) (erek : P.r 4 10) (erfi : P.r 5 8) (erij : P.r 8 9) (erik : P.r 8 10) : False :=
  fork3_11 P
    (fun erdl => cyrakejifbhdl P erak eral erbf erbh erdh erdl erej erek erfi erij)
    (fun ebdl => fork4_11 P
    (fun erel => cyrakifbhdjel P erak eral erbf erbh erdh erdj erej erel erfi erik)
    (fun ebel => cybabcdlefghi P ebab ebai ebbc ebcd ebdl ebef ebel ebfg ebgh ebhi))
theorem piece3858 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebcd : P.b 2 3) (ebce : P.b 2 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (erej : P.r 4 9) (erek : P.r 4 10) (erel : P.r 4 11) (erfh : P.r 5 7) (erfi : P.r 5 8) (erhj : P.r 7 9) (erij : P.r 8 9) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => cyrakejifhdbm P erak eram erbd erbm erdh erej erek erfh erfi erij)
    (fun ebbm => fork3_12 P
    (fun erdm => cyraklejhfbdm P erak eram erbd erbf erdm erej erel erfh erhj erkl)
    (fun ebdm => cybabmdcefghi P ebab ebai ebbm ebcd ebce ebdm ebef ebfg ebgh ebhi))
theorem piece3861 (ebai : P.b 0 8) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erbk : P.r 1 10) (erdh : P.r 3 7) (erej : P.r 4 9) (erel : P.r 4 11) (erfh : P.r 5 7) (erfi : P.r 5 8) (erij : P.r 8 9) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => fork3_12 P
    (fun erdm => cyrbklejifhdm P erbk erbm erdh erdm erej erel erfh erfi erij erkl)
    (fun ebdm => cybaihgbcfedm P ebai ebam ebbc ebbg ebcf ebde ebdm ebef ebgh ebhi))
    (fun ebbm => cybaihgfedcbm P ebai ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi)
theorem piece3894 (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebci : P.b 2 8) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (erbk : P.r 1 10) (erdh : P.r 3 7) (erej : P.r 4 9) (erel : P.r 4 11) (erfh : P.r 5 7) (erfi : P.r 5 8) (erij : P.r 8 9) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => fork3_12 P
    (fun erdm => cyrbklejifhdm P erbk erbm erdh erdm erej erel erfh erfi erij erkl)
    (fun ebdm => cybajghicfedm P ebaj ebam ebcf ebci ebde ebdm ebef ebgh ebgj ebhi))
    (fun ebbm => cybaihgfedcbm P ebai ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi)
theorem piece3903 (ebai : P.b 0 8) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgi : P.b 6 8) (ebhi : P.b 7 8) (erbi : P.r 1 8) (erdf : P.r 3 5) (erej : P.r 4 9) (erek : P.r 4 10) (erfh : P.r 5 7) (erhj : P.r 7 9) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => fork3_12 P
    (fun erdm => cyrbilkejhfdm P erbi erbm erdf erdm erej erek erfh erhj eril erkl)
    (fun ebdm => cybalefgihcdm P ebal ebam ebcd ebch ebdm ebef ebel ebfg ebgi ebhi))
    (fun ebbm => cybaihgfedcbm P ebai ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi)
theorem piece4046 (ebai : P.b 0 8) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erbi : P.r 1 8) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergk : P.r 6 10) (ergl : P.r 6 11) (erhj : P.r 7 9) (erik : P.r 8 10) (erjl : P.r 9 11) : False :=
  fork1_12 P
    (fun erbm => fork3_12 P
    (fun erdm => cyrbikgljhfdm P erbi erbm erdf erdm erfh ergk ergl erhj erik erjl)
    (fun ebdm => cybaihgfebcdm P ebai ebam ebbc ebbe ebcd ebdm ebef ebfg ebgh ebhi))
    (fun ebbm => cybaihgfedcbm P ebai ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi)
theorem piece4095 (ebai : P.b 0 8) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (erbi : P.r 1 8) (erdf : P.r 3 5) (erej : P.r 4 9) (erel : P.r 4 11) (erfh : P.r 5 7) (erhj : P.r 7 9) (erik : P.r 8 10) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => fork3_12 P
    (fun erdm => cyrbiklejhfdm P erbi erbm erdf erdm erej erel erfh erhj erik erkl)
    (fun ebdm => cybaihgkefcdm P ebai ebam ebcd ebcf ebdm ebef ebek ebgh ebgk ebhi))
    (fun ebbm => cybaihgfedcbm P ebai ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi)
theorem piece4101 (ebam : P.b 0 12) (ebcm : P.b 2 12) (erbi : P.r 1 8) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdj : P.r 3 9) (erdl : P.r 3 11) (erej : P.r 4 9) (erfh : P.r 5 7) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) : False :=
  fork4_12 P
    (fun erem => cyrbilkhfdjem P erbi erbm erdf erdj erej erem erfh erhk eril erkl)
    (fun ebem => fork6_12 P
    (fun ergm => cyrbikjhfdlgm P erbi erbm erdf erdl erfh ergl ergm erhj erik erjk)
    (fun ebgm => deg12_0246 P ebam ebcm ebem ebgm))
theorem piece4160 (ebab : P.b 0 1) (ebal : P.b 0 11) (ebcj : P.b 2 9) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgj : P.b 6 9) (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (erej : P.r 4 9) (erek : P.r 4 10) (erel : P.r 4 11) (erfh : P.r 5 7) (erfi : P.r 5 8) (erhj : P.r 7 9) (erij : P.r 8 9) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => cyrakejifhdbm P erak eram erbd erbm erdh erej erek erfh erfi erij)
    (fun ebbm => fork3_12 P
    (fun erdm => cyraklejhfbdm P erak eram erbd erbf erdm erej erel erfh erhj erkl)
    (fun ebdm => cybabmdefgjcl P ebab ebal ebbm ebcj ebcl ebde ebdm ebef ebfg ebgj))
theorem piece4164 (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebef : P.b 4 5) (ebgi : P.b 6 8) (ebhi : P.b 7 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdh : P.r 3 7) (erdj : P.r 3 9) (erej : P.r 4 9) (erel : P.r 4 11) (erfh : P.r 5 7) (erfi : P.r 5 8) (erij : P.r 8 9) (erik : P.r 8 10) (erkl : P.r 10 11) : False :=
  fork3_12 P
    (fun erdm => cyrbklejifhdm P erbk erbm erdh erdm erej erel erfh erfi erij erkl)
    (fun ebdm => fork4_12 P
    (fun erem => cyrblkifhdjem P erbl erbm erdh erdj erej erem erfh erfi erik erkl)
    (fun ebem => cybafemdcbgih P ebaf ebah ebbc ebbg ebcd ebdm ebef ebem ebgi ebhi))
theorem piece4190 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebik : P.b 8 10) (erad : P.r 0 3) (eraf : P.r 0 5) (eral : P.r 0 11) (erbd : P.r 1 3) (erbi : P.r 1 8) (erdh : P.r 3 7) (ereh : P.r 4 7) (erej : P.r 4 9) (erek : P.r 4 10) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfk : P.r 5 10) (erij : P.r 8 9) (erjk : P.r 9 10) : False :=
  fork1_11 P
    (fun erbl => cyradhejkfibl P erad eral erbi erbl erdh ereh erej erfi erfk erjk)
    (fun ebbl => fork3_11 P
    (fun erdl => cyrafhekjibdl P eraf eral erbd erbi erdl ereh erek erfh erij erjk)
    (fun ebdl => cybabldckihgj P ebab ebaj ebbl ebcd ebck ebdl ebgh ebgj ebhi ebik))
theorem piece4223 (ebai : P.b 0 8) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (erbi : P.r 1 8) (erdf : P.r 3 5) (erej : P.r 4 9) (erek : P.r 4 10) (erfh : P.r 5 7) (erhj : P.r 7 9) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => fork3_12 P
    (fun erdm => cyrbilkejhfdm P erbi erbm erdf erdm erej erek erfh erhj eril erkl)
    (fun ebdm => cybaihglefcdm P ebai ebam ebcd ebcf ebdm ebef ebel ebgh ebgl ebhi))
    (fun ebbm => cybaihgfedcbm P ebai ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi)
theorem piece4235 (ebaf : P.b 0 5) (ebai : P.b 0 8) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebef : P.b 4 5) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdh : P.r 3 7) (erdj : P.r 3 9) (erej : P.r 4 9) (erel : P.r 4 11) (erfh : P.r 5 7) (erfi : P.r 5 8) (erij : P.r 8 9) (erik : P.r 8 10) (erkl : P.r 10 11) : False :=
  fork3_12 P
    (fun erdm => cyrbklejifhdm P erbk erbm erdh erdm erej erel erfh erfi erij erkl)
    (fun ebdm => fork4_12 P
    (fun erem => cyrblkifhdjem P erbl erbm erdh erdj erej erem erfh erfi erik erkl)
    (fun ebem => cybafemdcjghi P ebaf ebai ebcd ebcj ebdm ebef ebem ebgh ebgj ebhi))
theorem piece4345 (ebam : P.b 0 12) (ebcm : P.b 2 12) (erbd : P.r 1 3) (erbi : P.r 1 8) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdj : P.r 3 9) (erej : P.r 4 9) (erfh : P.r 5 7) (ergk : P.r 6 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erjl : P.r 9 11) (erkl : P.r 10 11) : False :=
  fork4_12 P
    (fun erem => cyrbilkhfdjem P erbi erbm erdf erdj erej erem erfh erhk eril erkl)
    (fun ebem => fork6_12 P
    (fun ergm => cyrbdfhjlikgm P erbd erbm erdf erfh ergk ergm erhj erik eril erjl)
    (fun ebgm => deg12_0246 P ebam ebcm ebem ebgm))
theorem piece4357 (ebai : P.b 0 8) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erbi : P.r 1 8) (erdf : P.r 3 5) (erej : P.r 4 9) (erel : P.r 4 11) (erfh : P.r 5 7) (erhj : P.r 7 9) (erik : P.r 8 10) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => fork3_12 P
    (fun erdm => cyrbiklejhfdm P erbi erbm erdf erdm erej erel erfh erhj erik erkl)
    (fun ebdm => cybaihgfekcdm P ebai ebam ebcd ebck ebdm ebef ebek ebfg ebgh ebhi))
    (fun ebbm => cybaihgfedcbm P ebai ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi)
theorem piece4465 (ebai : P.b 0 8) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erbi : P.r 1 8) (erdh : P.r 3 7) (erej : P.r 4 9) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erik : P.r 8 10) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => fork3_12 P
    (fun erdm => cyrbiklejfhdm P erbi erbm erdh erdm erej erel erfh erfj erik erkl)
    (fun ebdm => cybaihgbcfedm P ebai ebam ebbc ebbg ebcf ebde ebdm ebef ebgh ebhi))
    (fun ebbm => cybaihgfedcbm P ebai ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi)
theorem piece4542 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebce : P.b 2 4) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erbd : P.r 1 3) (erbf : P.r 1 5) (erck : P.r 2 10) (erej : P.r 4 9) (erel : P.r 4 11) (erfh : P.r 5 7) (erhj : P.r 7 9) (erkl : P.r 10 11) : False :=
  fork2_12 P
    (fun ercm => fork3_12 P
    (fun erdm => cyrbdmcklejhf P erbd erbf erck ercm erdm erej erel erfh erhj erkl)
    (fun ebdm => cybabmdcefghi P ebab ebai ebbm ebcd ebce ebdm ebef ebfg ebgh ebhi))
    (fun ebcm => cybabmcdefghi P ebab ebai ebbm ebcd ebcm ebde ebef ebfg ebgh ebhi)
theorem piece4636 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (erbd : P.r 1 3) (erbj : P.r 1 9) (erck : P.r 2 10) (erdh : P.r 3 7) (erej : P.r 4 9) (erfh : P.r 5 7) (erfi : P.r 5 8) (erik : P.r 8 10) : False :=
  fork2_11 P
    (fun ercl => fork4_11 P
    (fun erel => cyrbdhfikclej P erbd erbj erck ercl erdh erej erel erfh erfi erik)
    (fun ebel => cybabledcjghi P ebab ebai ebbl ebcd ebcj ebde ebel ebgh ebgj ebhi))
    (fun ebcl => cybablcdefghi P ebab ebai ebbl ebcd ebcl ebde ebef ebfg ebgh ebhi)
theorem piece4732 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (ercf : P.r 2 5) (erch : P.r 2 7) (erdh : P.r 3 7) (erdj : P.r 3 9) (erei : P.r 4 8) (erej : P.r 4 9) (erfh : P.r 5 7) (erfi : P.r 5 8) (erik : P.r 8 10) (erjk : P.r 9 10) : False :=
  fork2_11 P
    (fun ercl => cyrbkiejdhfcl P erbk erbl ercf ercl erdh erdj erei erej erfh erik)
    (fun ebcl => fork3_11 P
    (fun erdl => cyrbkjeifchdl P erbk erbl ercf erch erdh erdl erei erej erfi erjk)
    (fun ebdl => cybabcldefghi P ebab ebai ebbc ebcl ebde ebdl ebef ebfg ebgh ebhi))
theorem piece4765 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebcd : P.b 2 3) (ebce : P.b 2 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (erej : P.r 4 9) (erek : P.r 4 10) (erel : P.r 4 11) (erfh : P.r 5 7) (erfi : P.r 5 8) (erhj : P.r 7 9) (erij : P.r 8 9) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => cyralejifhdbm P eral eram erbd erbm erdh erej erel erfh erfi erij)
    (fun ebbm => fork3_12 P
    (fun erdm => cyralkejhfbdm P eral eram erbd erbf erdm erej erek erfh erhj erkl)
    (fun ebdm => cybabmdcefghi P ebab ebai ebbm ebcd ebce ebdm ebef ebfg ebgh ebhi))
theorem piece4767 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebcd : P.b 2 3) (ebce : P.b 2 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdf : P.r 3 5) (erej : P.r 4 9) (erek : P.r 4 10) (erfh : P.r 5 7) (erhj : P.r 7 9) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => cyralkejhfdbm P eral eram erbd erbm erdf erej erek erfh erhj erkl)
    (fun ebbm => fork3_12 P
    (fun erdm => cyralkejhfbdm P eral eram erbd erbf erdm erej erek erfh erhj erkl)
    (fun ebdm => cybabmdcefghi P ebab ebai ebbm ebcd ebce ebdm ebef ebfg ebgh ebhi))
theorem piece4776 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgj : P.b 6 9) (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (erej : P.r 4 9) (erek : P.r 4 10) (erel : P.r 4 11) (erfh : P.r 5 7) (erfi : P.r 5 8) (erhj : P.r 7 9) (erij : P.r 8 9) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => cyralejifhdbm P eral eram erbd erbm erdh erej erel erfh erfi erij)
    (fun ebbm => fork3_12 P
    (fun erdm => cyralkejhfbdm P eral eram erbd erbf erdm erej erek erfh erhj erkl)
    (fun ebdm => cybabmdefgjck P ebab ebak ebbm ebcj ebck ebde ebdm ebef ebfg ebgj))
theorem piece4783 (ebai : P.b 0 8) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erbi : P.r 1 8) (erdf : P.r 3 5) (erej : P.r 4 9) (erek : P.r 4 10) (erfh : P.r 5 7) (erhj : P.r 7 9) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => fork3_12 P
    (fun erdm => cyrbilkejhfdm P erbi erbm erdf erdm erej erek erfh erhj eril erkl)
    (fun ebdm => cybaihgfelcdm P ebai ebam ebcd ebcl ebdm ebef ebel ebfg ebgh ebhi))
    (fun ebbm => cybaihgfedcbm P ebai ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi)
theorem piece4825 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebce : P.b 2 4) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erbd : P.r 1 3) (erbf : P.r 1 5) (ercl : P.r 2 11) (erej : P.r 4 9) (erek : P.r 4 10) (erfh : P.r 5 7) (erhj : P.r 7 9) (erkl : P.r 10 11) : False :=
  fork2_12 P
    (fun ercm => fork3_12 P
    (fun erdm => cyrbdmclkejhf P erbd erbf ercl ercm erdm erej erek erfh erhj erkl)
    (fun ebdm => cybabmdcefghi P ebab ebai ebbm ebcd ebce ebdm ebef ebfg ebgh ebhi))
    (fun ebcm => cybabmcdefghi P ebab ebai ebbm ebcd ebcm ebde ebef ebfg ebgh ebhi)
theorem piece4841 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdh : P.r 3 7) (erdj : P.r 3 9) (erej : P.r 4 9) (erel : P.r 4 11) (erfh : P.r 5 7) (erfi : P.r 5 8) (erij : P.r 8 9) (erik : P.r 8 10) (erkl : P.r 10 11) : False :=
  fork3_12 P
    (fun erdm => cyrbklejifhdm P erbk erbm erdh erdm erej erel erfh erfi erij erkl)
    (fun ebdm => fork4_12 P
    (fun erem => cyrblkifhdjem P erbl erbm erdh erdj erej erem erfh erfi erik erkl)
    (fun ebem => cybabcdmefghi P ebab ebai ebbc ebcd ebdm ebef ebem ebfg ebgh ebhi))
theorem piece4983 (ebam : P.b 0 12) (ebcm : P.b 2 12) (erbi : P.r 1 8) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdj : P.r 3 9) (erdk : P.r 3 10) (erej : P.r 4 9) (erfh : P.r 5 7) (ergk : P.r 6 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjl : P.r 9 11) (erkl : P.r 10 11) : False :=
  fork4_12 P
    (fun erem => cyrbilkhfdjem P erbi erbm erdf erdj erej erem erfh erhk eril erkl)
    (fun ebem => fork6_12 P
    (fun ergm => cyrbiljhfdkgm P erbi erbm erdf erdk erfh ergk ergm erhj eril erjl)
    (fun ebgm => deg12_0246 P ebam ebcm ebem ebgm))
theorem piece5106 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erak : P.r 0 10) (eral : P.r 0 11) (erbe : P.r 1 4) (erbj : P.r 1 9) (ercf : P.r 2 5) (ercj : P.r 2 9) (ereh : P.r 4 7) (erfi : P.r 5 8) (erhj : P.r 7 9) (erhk : P.r 7 10) (erij : P.r 8 9) (erik : P.r 8 10) : False :=
  fork1_11 P
    (fun erbl => cyrakifcjhebl P erak eral erbe erbl ercf ercj ereh erfi erhj erik)
    (fun ebbl => fork2_11 P
    (fun ercl => cyrakhebjifcl P erak eral erbe erbj ercf ercl ereh erfi erhk erij)
    (fun ebcl => cybablcdefghi P ebab ebai ebbl ebcd ebcl ebde ebef ebfg ebgh ebhi))
theorem piece5122 (ebac : P.b 0 2) (ebae : P.b 0 4) (ebbd : P.b 1 3) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erak : P.r 0 10) (eram : P.r 0 12) (erbe : P.r 1 4) (erbf : P.r 1 5) (erce : P.r 2 4) (ercf : P.r 2 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erij : P.r 8 9) (erik : P.r 8 10) : False :=
  fork1_12 P
    (fun erbm => cyrakijhfcebm P erak eram erbe erbm erce ercf erfh erhj erij erik)
    (fun ebbm => fork2_12 P
    (fun ercm => cyrakijhfbecm P erak eram erbe erbf erce ercm erfh erhj erij erik)
    (fun ebcm => cybacmbdihgfe P ebac ebae ebbd ebbm ebcm ebdi ebef ebfg ebgh ebhi))
theorem piece5126 (ebai : P.b 0 8) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbd : P.b 1 3) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erbl : P.r 1 11) (erce : P.r 2 4) (ereh : P.r 4 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhj : P.r 7 9) (erik : P.r 8 10) (eril : P.r 8 11) : False :=
  fork1_12 P
    (fun erbm => fork2_12 P
    (fun ercm => cyrblikfjhecm P erbl erbm erce ercm ereh erfj erfk erhj erik eril)
    (fun ebcm => cybaihgfedbcm P ebai ebam ebbc ebbd ebcm ebde ebef ebfg ebgh ebhi))
    (fun ebbm => cybaihgfedcbm P ebai ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi)
theorem piece5177 (ebai : P.b 0 8) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbd : P.b 1 3) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erbl : P.r 1 11) (erce : P.r 2 4) (ereh : P.r 4 7) (erfh : P.r 5 7) (erfi : P.r 5 8) (erij : P.r 8 9) (erjk : P.r 9 10) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => fork2_12 P
    (fun ercm => cyrblkjifhecm P erbl erbm erce ercm ereh erfh erfi erij erjk erkl)
    (fun ebcm => cybaihgfedbcm P ebai ebam ebbc ebbd ebcm ebde ebef ebfg ebgh ebhi))
    (fun ebbm => cybaihgfedcbm P ebai ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi)
theorem piece5343 (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebde : P.b 3 4) (ebdj : P.b 3 9) (ebgi : P.b 6 8) (ebhi : P.b 7 8) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercf : P.r 2 5) (erch : P.r 2 7) (ercj : P.r 2 9) (ereh : P.r 4 7) (erej : P.r 4 9) (erek : P.r 4 10) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhj : P.r 7 9) (erik : P.r 8 10) (eril : P.r 8 11) : False :=
  fork2_12 P
    (fun ercm => cyrblikejhfcm P erbl erbm ercf ercm erej erek erfh erhj erik eril)
    (fun ebcm => fork4_12 P
    (fun erem => cyrblikfjchem P erbl erbm erch ercj ereh erem erfj erfk erik eril)
    (fun ebem => cybahigbcmedj P ebah ebaj ebbc ebbg ebcm ebde ebdj ebem ebgi ebhi))
theorem piece5366 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erae : P.r 0 4) (eral : P.r 0 11) (erbf : P.r 1 5) (erbh : P.r 1 7) (ercf : P.r 2 5) (erch : P.r 2 7) (erei : P.r 4 8) (erhk : P.r 7 10) (erij : P.r 8 9) (erjk : P.r 9 10) : False :=
  fork1_11 P
    (fun erbl => cyraeijkhcfbl P erae eral erbf erbl ercf erch erei erhk erij erjk)
    (fun ebbl => fork2_11 P
    (fun ercl => cyraeijkhbfcl P erae eral erbf erbh ercf ercl erei erhk erij erjk)
    (fun ebcl => cybablcdefghi P ebab ebai ebbl ebcd ebcl ebde ebef ebfg ebgh ebhi))
theorem piece5445 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebde : P.b 3 4) (ebdj : P.b 3 9) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercf : P.r 2 5) (ercj : P.r 2 9) (ereh : P.r 4 7) (erej : P.r 4 9) (erek : P.r 4 10) (erfi : P.r 5 8) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erij : P.r 8 9) (erik : P.r 8 10) (eril : P.r 8 11) : False :=
  fork2_12 P
    (fun ercm => cyrblhkejifcm P erbl erbm ercf ercm erej erek erfi erhk erhl erij)
    (fun ebcm => fork4_12 P
    (fun erem => cyrblikfcjhem P erbl erbm ercf ercj ereh erem erfk erhj erik eril)
    (fun ebem => cybabcmedjghi P ebab ebai ebbc ebcm ebde ebdj ebem ebgh ebgj ebhi))
theorem piece5719 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebdj : P.b 3 9) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgi : P.b 6 8) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (eral : P.r 0 11) (erbh : P.r 1 7) (erbk : P.r 1 10) (ercf : P.r 2 5) (erei : P.r 4 8) (erel : P.r 4 11) (erij : P.r 8 9) (erjk : P.r 9 10) : False :=
  fork2_7 P
    (fun erch => fork0_5 P
    (fun eraf => cyrafchbkjiel P eraf eral erbh erbk ercf erch erei erel erij erjk)
    (fun ebaf => cybafedcblghi P ebaf ebai ebbc ebbl ebcd ebde ebef ebgh ebgl ebhi))
    (fun ebch => cybabchigfedj P ebab ebaj ebbc ebch ebde ebdj ebef ebfg ebgi ebhi)
theorem piece5841 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebdf : P.b 3 5) (ebdj : P.b 3 9) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (erbe : P.r 1 4) (erbh : P.r 1 7) (ercl : P.r 2 11) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhj : P.r 7 9) (erik : P.r 8 10) (eril : P.r 8 11) : False :=
  fork2_12 P
    (fun ercm => fork4_12 P
    (fun erem => cyrbemclikfjh P erbe erbh ercl ercm erem erfj erfk erhj erik eril)
    (fun ebem => cybabmefdjghi P ebab ebai ebbm ebdf ebdj ebef ebem ebgh ebgj ebhi))
    (fun ebcm => cybabmcdefghi P ebab ebai ebbm ebcd ebcm ebde ebef ebfg ebgh ebhi)
theorem piece5969 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebde : P.b 3 4) (ebdj : P.b 3 9) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (erbf : P.r 1 5) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercf : P.r 2 5) (ercj : P.r 2 9) (erck : P.r 2 10) (ereh : P.r 4 7) (erej : P.r 4 9) (erek : P.r 4 10) (erfh : P.r 5 7) (erfl : P.r 5 11) (erhj : P.r 7 9) (erik : P.r 8 10) (eril : P.r 8 11) : False :=
  fork2_12 P
    (fun ercm => cyrblikejhfcm P erbl erbm ercf ercm erej erek erfh erhj erik eril)
    (fun ebcm => fork4_12 P
    (fun erem => cyrbflikcjhem P erbf erbm ercj erck ereh erem erfl erhj erik eril)
    (fun ebem => cybabcmedjghi P ebab ebai ebbc ebcm ebde ebdj ebem ebgh ebgj ebhi))
theorem piece5972 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcg : P.b 2 6) (ebde : P.b 3 4) (ebdj : P.b 3 9) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erbe : P.r 1 4) (erbf : P.r 1 5) (ercl : P.r 2 11) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) : False :=
  fork2_12 P
    (fun ercm => fork4_12 P
    (fun erem => cyrbemclikhjf P erbe erbf ercl ercm erem erfj erhj erhk erik eril)
    (fun ebem => cybaihgcbmedj P ebai ebaj ebbc ebbm ebcg ebde ebdj ebem ebgh ebhi))
    (fun ebcm => cybabmcdefghi P ebab ebai ebbm ebcd ebcm ebde ebef ebfg ebgh ebhi)
theorem piece6020 (ebac : P.b 0 2) (ebae : P.b 0 4) (ebbd : P.b 1 3) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (eral : P.r 0 11) (eram : P.r 0 12) (erbe : P.r 1 4) (erbf : P.r 1 5) (erce : P.r 2 4) (ercf : P.r 2 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erij : P.r 8 9) (eril : P.r 8 11) : False :=
  fork1_12 P
    (fun erbm => cyralijhfcebm P eral eram erbe erbm erce ercf erfh erhj erij eril)
    (fun ebbm => fork2_12 P
    (fun ercm => cyralijhfbecm P eral eram erbe erbf erce ercm erfh erhj erij eril)
    (fun ebcm => cybacmbdihgfe P ebac ebae ebbd ebbm ebcm ebdi ebef ebfg ebgh ebhi))
theorem piece6028 (ebai : P.b 0 8) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbd : P.b 1 3) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erbk : P.r 1 10) (erce : P.r 2 4) (ereh : P.r 4 7) (erfh : P.r 5 7) (erfi : P.r 5 8) (erij : P.r 8 9) (erjl : P.r 9 11) (erkl : P.r 10 11) : False :=
  fork1_12 P
    (fun erbm => fork2_12 P
    (fun ercm => cyrbkljifhecm P erbk erbm erce ercm ereh erfh erfi erij erjl erkl)
    (fun ebcm => cybaihgfedbcm P ebai ebam ebbc ebbd ebcm ebde ebef ebfg ebgh ebhi))
    (fun ebbm => cybaihgfedcbm P ebai ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi)
end WildCycles.Table.Ten
