import Check10L04P00
import Check10L04P01
import Check10L05P00
import Check10L05P01
import Check10L06P00
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Ring.G10
variable (P : Panel 10)
theorem piece3378 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergk : P.r 6 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) : False :=
  fork3_12 P
    (fun erdm => fork9_12 P
    (fun erjm => piece3305 P ebab ebaj ebak ebbc ebcd ebck ebde ebef ebek ebfg ebgh ebhi ebij ebik erbd erbf erbh erbj erbk erbm erdf erdh erdj erdk erdm erfj erfk ergk erhj erhk erjk erjm)
    (fun ebjm => fork0_12 P
    (fun eram => fork2_12 P
    (fun ercm => fork4_12 P
    (fun erem => fork6_12 P
    (fun ergm => fork8_12 P
    (fun erim => fork2_9 P
    (fun ercj => cyrbfdhkgmcj P erbf erbj ercj ercm erdf erdh ergk ergm erhk)
    (fun ebcj => fork4_9 P
    (fun erej => cyrbfdhkgmej P erbf erbj erdf erdh erej erem ergk ergm erhk)
    (fun ebej => fork1_4 P
    (fun erbe => cyrbemgkdfjh P erbe erbh erdf erdk erem erfj ergk ergm erhj)
    (fun ebbe => fork1_8 P
    (fun erbi => cyrbhjfdkgmi P erbh erbi erdf erdk erfj ergk ergm erhj erim)
    (fun ebbi => fork0_3 P
    (fun erad => cyradbfjhkgm P erad eram erbd erbf erfj ergk ergm erhj erhk)
    (fun ebad => fork5_8 P
    (fun erfi => cyrbdhjkgmif P erbd erbf erdh erfi ergk ergm erhj erim erjk)
    (fun ebfi => fork4_7 P
    (fun ereh => cyrbdfjkgmeh P erbd erbh erdf ereh erem erfj ergk ergm erjk)
    (fun ebeh => fork0_7 P
    (fun erah => cyrahbdfjkgm P erah eram erbd erbh erdf erfj ergk ergm erjk)
    (fun ebah => fork2_7 P
    (fun erch => cyrbdfjkgmch P erbd erbh erch ercm erdf erfj ergk ergm erjk)
    (fun ebch => fork0_5 P
    (fun eraf => cyrafbdhjkgm P eraf eram erbd erbf erdh ergk ergm erhj erjk)
    (fun ebaf => fork2_5 P
    (fun ercf => cyrbdhjkgmcf P erbd erbf ercf ercm erdh ergk ergm erhj erjk)
    (fun ebcf => fork6_8 P
    (fun ergi => cyrbdfjhkgim P erbd erbm erdf erfj ergi ergk erhj erhk erim)
    (fun ebgi => star1 P
    (fun erab _ => cyrabdfjhkgm P erab eram erbd erdf erfj ergk ergm erhj erhk)
    (fun erbc _ => cyrbcmgkhjfd P erbc erbd ercm erdf erfj ergk ergm erhj erhk)
    (fun _ ebbd => cybabdckijehgf P ebab ebaf ebbd ebcd ebck ebeh ebej ebfg ebgh ebij ebik)
    (fun erbe _ => cyrbdfjhkgme P erbd erbe erdf erem erfj ergk ergm erhj erhk)
    (fun _ ebbf => cybabfghikejcd P ebab ebad ebbf ebcd ebcj ebej ebek ebfg ebgh ebhi ebik)
    (fun erbg ebbg => fork5_7 P
    (fun erfh => star3 P
    (fun erad _ => cyradbfhjkgm P erad eram erbd erbf erfh ergk ergm erhj erjk)
    (fun _ ebbd => cybadbckijehgf P ebad ebaf ebbc ebbd ebck ebeh ebej ebfg ebgh ebij ebik)
    (fun ercd _ => cyrbdcmgkjhf P erbd erbf ercd ercm erfh ergk ergm erhj erjk)
    (fun erde _ => cyrbdemgkjhf P erbd erbf erde erem erfh ergk ergm erhj erjk)
    (fun _ ebdf => cybabghejikcfd P ebab ebad ebbg ebcf ebck ebdf ebeh ebej ebgh ebij ebik)
    (fun erdg ebdg => bad3_6_1 P ebbg ebdg erbg erdg)
    (fun _ ebdh => cybabgfejikchd P ebab ebad ebbg ebch ebck ebdh ebef ebej ebfg ebij ebik)
    (fun erdi _ => cyrbdimgkjhf P erbd erbf erdi erfh ergk ergm erhj erim erjk)
    (fun _ ebdj => cybabefghikcjd P ebab ebad ebbe ebcj ebck ebdj ebef ebfg ebgh ebhi ebik)
    (fun _ ebdk => cybabefghijckd P ebab ebad ebbe ebcj ebck ebdk ebef ebfg ebgh ebhi ebij)
    (fun erdl ebdl => fork11_12 P
    (fun erlm => cyrbdlmgkjhf P erbd erbf erdl erfh ergk ergm erhj erjk erlm)
    (fun eblm => cybabefghcdlmj P ebab ebaj ebbe ebcd ebch ebdl ebef ebfg ebgh ebjm eblm))
    (fun _ ebdm => cybabefgihcjmd P ebab ebad ebbe ebch ebcj ebdm ebef ebfg ebgi ebhi ebjm))
    (fun ebfh => cybadcjekibgfh P ebad ebah ebbg ebbi ebcd ebcj ebej ebek ebfg ebfh ebik))
    (fun _ ebbh => cybabhgfikejcd P ebab ebad ebbh ebcd ebcj ebej ebek ebfg ebfi ebgh ebik)
    (fun erbi _ => cyrbdfjhkgmi P erbd erbi erdf erfj ergk ergm erhj erhk erim)
    (fun _ ebbj => cybabjckihgfed P ebab ebad ebbj ebcj ebck ebde ebef ebfg ebgh ebhi ebik)
    (fun _ ebbk => cybabkcjihgfed P ebab ebad ebbk ebcj ebck ebde ebef ebfg ebgh ebhi ebij)
    (fun erbl ebbl => fork11_12 P
    (fun erlm => cyrbdfjhkgml P erbd erbl erdf erfj ergk ergm erhj erhk erlm)
    (fun eblm => cybadefghcblmj P ebad ebaj ebbc ebbl ebch ebde ebef ebfg ebgh ebjm eblm))
    (fun _ ebbm => cybabmjchigfed P ebab ebad ebbm ebch ebcj ebde ebef ebfg ebgi ebhi ebjm))))))))))))))
    (fun ebim => cybabcdefghimj P ebab ebaj ebbc ebcd ebde ebef ebfg ebgh ebhi ebim ebjm))
    (fun ebgm => cybabcdekihgmj P ebab ebaj ebbc ebcd ebde ebek ebgh ebgm ebhi ebik ebjm))
    (fun ebem => cybabckihgfemj P ebab ebaj ebbc ebck ebef ebem ebfg ebgh ebhi ebik ebjm))
    (fun ebcm => cybajmcdefghik P ebaj ebak ebcd ebcm ebde ebef ebfg ebgh ebhi ebik ebjm))
    (fun ebam => cybabcdefghijm P ebab ebam ebbc ebcd ebde ebef ebfg ebgh ebhi ebij ebjm)))
    (fun ebdm => fork0_12 P
    (fun eram => fork2_12 P
    (fun ercm => fork4_12 P
    (fun erem => fork6_12 P
    (fun ergm => fork8_12 P
    (fun erim => fork1_8 P
    (fun erbi => cyrbhjfdkgmi P erbh erbi erdf erdk erfj ergk ergm erhj erim)
    (fun ebbi => fork3_8 P
    (fun erdi => cyrbfjhdimgk P erbf erbk erdh erdi erfj ergk ergm erhj erim)
    (fun ebdi => fork1_4 P
    (fun erbe => cyrbemgkdfjh P erbe erbh erdf erdk erem erfj ergk ergm erhj)
    (fun ebbe => fork0_3 P
    (fun erad => cyradbfjhkgm P erad eram erbd erbf erfj ergk ergm erhj erhk)
    (fun ebad => fork4_9 P
    (fun erej => cyrbfdhkgmej P erbf erbj erdf erdh erej erem ergk ergm erhk)
    (fun ebej => fork2_9 P
    (fun ercj => cyrbfdhkgmcj P erbf erbj ercj ercm erdf erdh ergk ergm erhk)
    (fun ebcj => fork5_8 P
    (fun erfi => cyrbfimgkdhj P erbf erbj erdh erdk erfi ergk ergm erhj erim)
    (fun ebfi => fork4_7 P
    (fun ereh => cyrbdfjkgmeh P erbd erbh erdf ereh erem erfj ergk ergm erjk)
    (fun ebeh => fork2_7 P
    (fun erch => cyrbdfjkgmch P erbd erbh erch ercm erdf erfj ergk ergm erjk)
    (fun ebch => fork0_5 P
    (fun eraf => cyrafbdhjkgm P eraf eram erbd erbf erdh ergk ergm erhj erjk)
    (fun ebaf => fork2_5 P
    (fun ercf => cyrbdhjkgmcf P erbd erbf ercf ercm erdh ergk ergm erhj erjk)
    (fun ebcf => fork6_8 P
    (fun ergi => cyrbdfjhkgim P erbd erbm erdf erfj ergi ergk erhj erhk erim)
    (fun ebgi => fork7_12 P
    (fun erhm => fork4_6 P
    (fun ereg => cyrbdfjhmegk P erbd erbk erdf ereg erem erfj ergk erhj erhm)
    (fun ebeg => star1 P
    (fun erab _ => cyrabdfjhkgm P erab eram erbd erdf erfj ergk ergm erhj erhk)
    (fun erbc _ => cyrbcmgkhjfd P erbc erbd ercm erdf erfj ergk ergm erhj erhk)
    (fun _ ebbd => cybabdckijehgf P ebab ebaf ebbd ebcd ebck ebeh ebej ebfg ebgh ebij ebik)
    (fun erbe _ => cyrbdfjhkgme P erbd erbe erdf erem erfj ergk ergm erhj erhk)
    (fun _ ebbf => cybabfghikejcd P ebab ebad ebbf ebcd ebcj ebej ebek ebfg ebgh ebhi ebik)
    (fun erbg ebbg => star5 P
    (fun eraf _ => cyrafbdhjkgm P eraf eram erbd erbf erdh ergk ergm erhj erjk)
    (fun _ ebbf => cybadcjekihgbf P ebad ebaf ebbf ebbg ebcd ebcj ebej ebek ebgh ebhi ebik)
    (fun ercf _ => cyrbdhjkgmcf P erbd erbf ercf ercm erdh ergk ergm erhj erjk)
    (fun _ ebdf => cybabghejikcdf P ebab ebaf ebbg ebcd ebck ebdf ebeh ebej ebgh ebij ebik)
    (fun eref _ => cyrbdhjkgmef P erbd erbf erdh eref erem ergk ergm erhj erjk)
    (fun erfg ebfg => bad5_6_1 P ebbg ebfg erbg erfg)
    (fun _ ebfh => cybadcjekibghf P ebad ebaf ebbg ebbi ebcd ebcj ebej ebek ebfh ebgh ebik)
    (fun erfi _ => cyrbdhjkgmif P erbd erbf erdh erfi ergk ergm erhj erim erjk)
    (fun _ ebfj => cybajfcbghedik P ebaj ebak ebbc ebbg ebcf ebde ebdi ebeh ebfj ebgh ebik)
    (fun _ ebfk => cybajidehgbcfk P ebaj ebak ebbc ebbg ebcf ebde ebdi ebeh ebfk ebgh ebij)
    (fun erfl ebfl => fork11_12 P
    (fun erlm => cyrbdhjkgmlf P erbd erbf erdh erfl ergk ergm erhj erjk erlm)
    (fun eblm => cybabegihcflmd P ebab ebad ebbe ebcf ebch ebdm ebeg ebfl ebgi ebhi eblm))
    (fun _ ebfm => cybadmfcbeghij P ebad ebaj ebbc ebbe ebcf ebdm ebeg ebfm ebgh ebhi ebij))
    (fun _ ebbh => cybabhgfikejcd P ebab ebad ebbh ebcd ebcj ebej ebek ebfg ebfi ebgh ebik)
    (fun erbi _ => cyrbdfjhkgmi P erbd erbi erdf erfj ergk ergm erhj erhk erim)
    (fun _ ebbj => cybabjckihgfed P ebab ebad ebbj ebcj ebck ebde ebef ebfg ebgh ebhi ebik)
    (fun _ ebbk => cybabkcjihgfed P ebab ebad ebbk ebcj ebck ebde ebef ebfg ebgh ebhi ebij)
    (fun erbl ebbl => fork11_12 P
    (fun erlm => cyrbdfjhkgml P erbd erbl erdf erfj ergk ergm erhj erhk erlm)
    (fun eblm => cybadmlbchigef P ebad ebaf ebbc ebbl ebch ebdm ebef ebeg ebgi ebhi eblm))
    (fun _ ebbm => cybabmdcjihgef P ebab ebaf ebbm ebcd ebcj ebdm ebef ebeg ebgh ebhi ebij)))
    (fun ebhm => cybabcfejighmd P ebab ebad ebbc ebcf ebdm ebef ebej ebgh ebgi ebhm ebij))))))))))))))
    (fun ebim => cybabcdmihgfek P ebab ebak ebbc ebcd ebdm ebef ebek ebfg ebgh ebhi ebim))
    (fun ebgm => cybabcdmgfekij P ebab ebaj ebbc ebcd ebdm ebef ebek ebfg ebgm ebij ebik))
    (fun ebem => cybabcdmefghij P ebab ebaj ebbc ebcd ebdm ebef ebem ebfg ebgh ebhi ebij))
    (fun ebcm => cybabcmdefghij P ebab ebaj ebbc ebcm ebde ebdm ebef ebfg ebgh ebhi ebij))
    (fun ebam => cybajihgfekcdm P ebaj ebam ebcd ebck ebdm ebef ebek ebfg ebgh ebhi ebij))
theorem piece3516 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (ebij : P.b 8 9) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbj : P.r 1 9) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdg : P.r 3 6) (erem : P.r 4 12) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergj : P.r 6 9) (ergk : P.r 6 10) (ergm : P.r 6 12) (erik : P.r 8 10) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  fork4_9 P
    (fun erej => cyrbdfikgmej P erbd erbj erdf erej erem erfi ergk ergm erik)
    (fun ebej => fork10_12 P
    (fun erkm => piece3513 P ebab ebad ebaj ebbc ebbe ebcd ebck ebde ebdm ebef ebfg ebgh ebhi ebhk ebij eram erbd erbf erbg erbi erbj ercm erdf erdg erem erfi erfk ergj ergk erik erjk erjm erkm)
    (fun ebkm => cybabcdmkhgfej P ebab ebaj ebbc ebcd ebdm ebef ebej ebfg ebgh ebhk ebkm))
theorem piece3553 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (ebij : P.b 8 9) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbj : P.r 1 9) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdg : P.r 3 6) (erem : P.r 4 12) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergj : P.r 6 9) (ergk : P.r 6 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  fork4_8 P
    (fun erei => cyrbdfkgjmei P erbd erbi erdf erei erem erfk ergj ergk erjm)
    (fun ebei => fork7_12 P
    (fun erhm => piece3550 P ebab ebaj ebak ebbc ebbe ebbm ebcd ebck ebde ebef ebei ebfg ebgh ebhi ebhk ebij eram erbd erbf erbg erbi erbj ercm erdf erdg erem erfi ergj ergk erhm erik erjk erjm)
    (fun ebhm => cybajiefghmbck P ebaj ebak ebbc ebbm ebck ebef ebei ebfg ebgh ebhm ebij))
theorem piece3679 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (erhm : P.r 7 12) (erik : P.r 8 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  fork0_3 P
    (fun erad => cyradbhfjkim P erad eram erbd erbh erfh erfj erik erim erjk)
    (fun ebad => fork0_7 P
    (fun erah => cyrahbdfjkim P erah eram erbd erbh erdf erfj erik erim erjk)
    (fun ebah => piece3677 P ebab ebad ebaf ebah ebai ebaj ebak ebbc ebcd ebck ebde ebef ebek ebfg ebgh ebgk ebhi ebij eram erbd erbf erbh erbj erbk erbm erdf erdh erdj erdk erdm erfh erfj erfk erfm erhk erhm erik erim erjk erjm))
theorem piece3720 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork9_11 P
    (fun erjl => fork0_11 P
    (fun eral => cyralbdfhjkm P eral eram erbd erbl erdf erfh erhj erjk erkm)
    (fun ebal => piece3718 P ebab ebaj ebal ebbc ebcd ebck ebde ebef ebfg ebgh ebgm ebhi ebij ebil ebim eram erbd erbf erbh erbj erbl erbm ercm erdf erdh erem erfh erfj erfk erhj erhk erik erjk erjl erkm))
    (fun ebjl => cybabcdefghilj P ebab ebaj ebbc ebcd ebde ebef ebfg ebgh ebhi ebil ebjl)
theorem piece3747 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkm : P.r 10 12) : False :=
  fork0_11 P
    (fun eral => cyralbdfhjkm P eral eram erbd erbl erdf erfh erhj erjk erkm)
    (fun ebal => fork2_11 P
    (fun ercl => cyrbdfhjkmcl P erbd erbl ercl ercm erdf erfh erhj erjk erkm)
    (fun ebcl => piece3745 P ebab ebaj ebak ebal ebbc ebcd ebck ebcl ebde ebef ebek ebem ebfg ebgh ebgk ebhi ebij ebil ebim eram erbd erbf erbh erbj erbl erbm ercm erdf erdh erfh erfj erfk ergm erhj erhk erik erjk erjl erkm))
theorem piece3792 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkm : P.r 10 12) : False :=
  fork11_12 P
    (fun erlm => fork10_11 P
    (fun erkl => piece3789 P ebab ebaj ebak ebal ebbc ebcd ebck ebcl ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebil ebim eram erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdk erdl erdm erfh erfj erfk erhj erhk erik erjk erjl erkl erkm erlm)
    (fun ebkl => cybabcdemihgkl P ebab ebal ebbc ebcd ebde ebem ebgh ebgk ebhi ebim ebkl))
    (fun eblm => cybajihgkcdeml P ebaj ebal ebcd ebck ebde ebem ebgh ebgk ebhi ebij eblm)
theorem piece3818 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork9_11 P
    (fun erjl => fork0_11 P
    (fun eral => cyralbdfhjkm P eral eram erbd erbl erdf erfh erhj erjk erkm)
    (fun ebal => piece3816 P ebab ebaj ebak ebal ebbc ebcd ebck ebcm ebde ebef ebek ebfg ebgh ebhi ebij ebil ebim eram erbd erbf erbh erbj erbl erbm erdf erdh erem erfh erfj erfk ergm erhj erhk erik erjk erjl erkm))
    (fun ebjl => cybabcdefghilj P ebab ebaj ebbc ebcd ebde ebef ebfg ebgh ebhi ebil ebjl)
theorem piece3852 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyrafbdhjklm P eraf eram erbd erbf erdh erhj erjk erkl erlm)
    (fun ebaf => fork0_3 P
    (fun erad => cyradbfhjklm P erad eram erbd erbf erfh erhj erjk erkl erlm)
    (fun ebad => piece3850 P ebab ebad ebaf ebaj ebak ebal ebbc ebcd ebck ebcm ebde ebef ebek ebel ebfg ebfi ebgh ebgk ebgm ebhi ebij ebil ebim eram erbd erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erem erfh erfj erfk erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece3884 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_8 P
    (fun erdi => cyrbfhjlmdik P erbf erbk erdi erdm erfh erhj erik erjl erlm)
    (fun ebdi => fork5_8 P
    (fun erfi => cyrbdhjlmfik P erbd erbk erdh erfi erfm erhj erik erjl erlm)
    (fun ebfi => piece3882 P ebab ebaj ebak ebal ebbc ebcd ebck ebcm ebde ebdi ebef ebek ebem ebfg ebfi ebgh ebgk ebhi ebij ebil ebim eram erbd erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk ergm erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece4022 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_11 P
    (fun erel => fork4_7 P
    (fun ereh => cyrbdfjkmleh P erbd erbh erdf ereh erel erfj erjk erkm erlm)
    (fun ebeh => piece3926 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebcd ebck ebcl ebcm ebde ebef ebeh ebek ebfg ebfi ebgh ebgk ebgm ebhi ebij ebil ebim eram erbd erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erel erfh erfj erfk erfl erfm erhj erhk erik erjk erjl erkl erkm erlm))
    (fun ebel => piece4021 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbi ebcd ebck ebcl ebcm ebde ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgk ebhi ebij ebil ebim eram erbd erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfl erfm erhj erhk erik erjk erjl erkl erkm erlm)
theorem piece4099 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkm : P.r 10 12) : False :=
  fork2_11 P
    (fun ercl => cyrbdfhjkmcl P erbd erbl ercl ercm erdf erfh erhj erjk erkm)
    (fun ebcl => fork4_11 P
    (fun erel => cyrbdfhjkmel P erbd erbl erdf erel erem erfh erhj erjk erkm)
    (fun ebel => piece4097 P ebab ebaj ebak ebam ebbc ebcd ebck ebcl ebde ebef ebek ebel ebfg ebgh ebhi ebij ebil erbd erbf erbh erbj erbk erbl erbm ercm erdf erdh erem erfh erfj erfk erfm ergm erhj erhk erik erjk erjl erkm))
theorem piece4140 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_8 P
    (fun erdi => cyrbfhjlmdik P erbf erbk erdi erdm erfh erhj erik erjl erlm)
    (fun ebdi => fork5_8 P
    (fun erfi => cyrbdhjlmfik P erbd erbk erdh erfi erfm erhj erik erjl erlm)
    (fun ebfi => piece4138 P ebab ebaj ebak ebam ebbc ebcd ebck ebcl ebde ebdi ebef ebek ebel ebfg ebfi ebgh ebgk ebgm ebhi ebij ebil ebim erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdk erdl erdm erem erfh erfj erfk erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece4169 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_6 P
    (fun erbg => cyrbdfhjklmg P erbd erbg erdf erfh ergm erhj erjk erkl erlm)
    (fun ebbg => fork3_6 P
    (fun erdg => cyrbdgmlkjhf P erbd erbf erdg erfh ergm erhj erjk erkl erlm)
    (fun ebdg => piece4167 P ebab ebaj ebak ebam ebbc ebbg ebcd ebck ebcl ebde ebdg ebdi ebef ebek ebem ebfg ebfi ebgh ebgk ebgl ebhi ebij ebil ebim erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdk erdl erdm erfh erfj erfk ergm erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece4296 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_11 P
    (fun erel => fork4_9 P
    (fun erej => cyrbdfhkmlej P erbd erbj erdf erej erel erfh erhk erkm erlm)
    (fun ebej => piece4209 P ebab ebaj ebak ebal ebam ebbc ebcd ebcf ebch ebcj ebck ebcl ebde ebdi ebef ebej ebek ebem ebfg ebfi ebgh ebgk ebgm ebhi ebij ebil ebim erbd erbf erbh erbl erbm ercm erdf erdh erdj erdk erdl erdm erel erfh erfj erfk erfl erfm erhj erhk erik erjk erjl erkl erkm erlm))
    (fun ebel => piece4295 P ebab ebaj ebak ebal ebam ebbc ebbi ebcd ebcf ebch ebcj ebck ebcl ebde ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgk ebgm ebhi ebij ebil ebim erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfl erfm erhj erhk erik erjk erjl erkl erkm erlm)
theorem piece4364 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork5_8 P
    (fun erfi => cyrbdhjlmfik P erbd erbk erdh erfi erfm erhj erik erjl erlm)
    (fun ebfi => fork3_6 P
    (fun erdg => cyrbdgmlkjhf P erbd erbf erdg erfh ergm erhj erjk erkl erlm)
    (fun ebdg => piece4362 P ebab ebaj ebak ebam ebbc ebcd ebck ebcm ebde ebdg ebef ebek ebel ebfg ebfi ebgh ebhi ebij ebil ebim erbd erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erem erfh erfj erfk ergm erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece4490 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_11 P
    (fun eral => fork0_7 P
    (fun erah => cyrahbdfjkml P erah eral erbd erbh erdf erfj erjk erkm erlm)
    (fun ebah => piece4394 P ebab ebah ebaj ebak ebam ebbc ebbe ebcd ebck ebcm ebde ebef ebeh ebej ebek ebel ebfg ebfi ebgh ebgk ebgm ebhi ebij ebil ebim eral erbd erbf erbh erbl erbm erdf erdh erdj erdk erdl erdm erem erfh erfj erfk erfl erfm erhj erhk erik erjk erjl erkl erkm erlm))
    (fun ebal => piece4489 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcm ebde ebdi ebef ebeh ebej ebek ebfg ebfi ebgh ebgk ebgm ebhi ebij ebil ebim erbd erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erem erfh erfj erfk erfl erfm erhj erhk erik erjk erjl erkl erkm erlm)
theorem piece4608 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_11 P
    (fun ercl => fork2_9 P
    (fun ercj => cyrbdfhkmlcj P erbd erbj ercj ercl erdf erfh erhk erkm erlm)
    (fun ebcj => piece4549 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebcj ebck ebcm ebde ebdg ebdi ebef ebek ebem ebfg ebfi ebgh ebgj ebgk ebgl ebhi ebij ebil ebim erbd erbf erbh erbl erbm ercl erdf erdh erdj erdk erdl erdm erfh erfj erfk erfl erfm ergm erhj erhk erik erjk erjl erkl erkm erlm))
    (fun ebcl => piece4607 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebck ebcl ebcm ebde ebdg ebdi ebef ebek ebem ebfg ebfi ebgh ebgj ebgk ebgl ebhi ebij ebil ebim erbd erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfl erfm ergm erhj erhk erik erjk erjl erkl erkm erlm)
theorem piece4731 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_11 P
    (fun erel => fork4_7 P
    (fun ereh => cyrbdfjkmleh P erbd erbh erdf ereh erel erfj erjk erkm erlm)
    (fun ebeh => piece4676 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebcd ebck ebcl ebcm ebde ebef ebeh ebek ebfg ebfi ebgh ebgk ebgm ebhi ebij ebil ebim eral erbd erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erel erfh erfj erfk erhj erhk erik erjk erjl erkm erlm))
    (fun ebel => piece4730 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbi ebcd ebck ebcl ebcm ebde ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgk ebhi ebij ebil ebim eral erbd erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfl erfm erhj erhk erik erjk erjl erkl erkm erlm)
theorem piece4812 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_11 P
    (fun erel => fork4_9 P
    (fun erej => cyrbdfhkmlej P erbd erbj erdf erej erel erfh erhk erkm erlm)
    (fun ebej => piece4750 P ebab ebaj ebak ebal ebam ebbc ebcd ebcf ebch ebcj ebck ebcm ebde ebdi ebef ebej ebek ebem ebfg ebfi ebgh ebgk ebgm ebhi ebij ebil ebim erbd erbf erbh erbl erbm ercl erdf erdh erdj erdk erdl erdm erel erfh erfj erfk erhj erhk erik erjk erjl erkm erlm))
    (fun ebel => piece4811 P ebab ebaj ebak ebal ebam ebbc ebbi ebcd ebcf ebch ebcj ebck ebcm ebde ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgk ebgm ebhi ebij ebil ebim erbd erbf erbh erbj erbl erbm ercl erdf erdh erdj erdk erdl erdm erfh erfj erfk erfl erfm erhj erhk erik erjk erjl erkl erkm erlm)
theorem piece4872 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_4 P
    (fun erbe => cyrbeldfhjkm P erbe erbm erdf erdl erel erfh erhj erjk erkm)
    (fun ebbe => fork4_9 P
    (fun erej => cyrbdfhkmlej P erbd erbj erdf erej erel erfh erhk erkm erlm)
    (fun ebej => piece4870 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebdi ebef ebej ebek ebfg ebfi ebgh ebgk ebgm ebhi ebij ebil erbd erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erel erfh erfj erfk erfl erfm erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece5130 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star1 P
    (fun erab ebab => fork0_5 P
    (fun eraf => cyrablmkjhdf P erab eraf erbl erdf erdh erhj erjk erkm erlm)
    (fun ebaf => piece4985 P ebab ebaf ebaj ebak ebal ebbc ebbi ebcd ebck ebcl ebcm ebde ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgk ebgl ebhi ebij ebil ebim erab erbd erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfm erhj erhk erhl erik erjk erjl erkl erkm erlm))
    (fun erbc ebbc => fork2_5 P
    (fun ercf => cyrbcfdhjkml P erbc erbl ercf erdf erdh erhj erjk erkm erlm)
    (fun ebcf => piece5041 P ebab ebaj ebak ebal ebam ebbc ebbi ebcd ebcf ebck ebcl ebcm ebde ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgk ebgl ebhi ebij ebil ebim erbc erbd erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfm erhj erhk erhl erik erjk erjl erkl erkm erlm))
    (fun _ ebbd => cybabdckefghij P ebab ebaj ebbd ebcd ebck ebef ebek ebfg ebgh ebhi ebij)
    (fun erbe ebbe => piece5084 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgk ebgl ebgm ebhi ebij ebil erbd erbe erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfm erhj erhk erhl erik erjk erjl erkl erkm erlm)
    (fun _ ebbf => cybabfelgkcdij P ebab ebaj ebbf ebcd ebck ebdi ebef ebel ebgk ebgl ebij)
    (fun erbg ebbg => piece5127 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebck ebcl ebcm ebde ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgk ebgl ebhi ebij ebil ebim erbd erbf erbg erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfm erhj erhk erhl erik erjk erjl erkl erkm erlm)
    (fun _ ebbh => cybabhgfekcdij P ebab ebaj ebbh ebcd ebck ebdi ebef ebek ebfg ebgh ebij)
    (fun erbi _ => cyrbdfhjlmki P erbd erbi erdf erfh erhj erik erjl erkm erlm)
    (fun _ ebbj => cybajbcdihgfek P ebaj ebak ebbc ebbj ebcd ebdi ebef ebek ebfg ebgh ebhi)
    (fun _ ebbk => cybabkcdefghij P ebab ebaj ebbk ebcd ebck ebde ebef ebfg ebgh ebhi ebij)
    (fun _ ebbl => cybablcdekgfij P ebab ebaj ebbl ebcd ebcl ebde ebek ebfg ebfi ebgk ebij)
    (fun _ ebbm => cybabmcdekgfij P ebab ebaj ebbm ebcd ebcm ebde ebek ebfg ebfi ebgk ebij)
theorem piece5204 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebim : P.b 8 12) (ebjl : P.b 9 11) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbj : P.r 1 9) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfk : P.r 5 10) (ergl : P.r 6 11) (erhj : P.r 7 9) (erik : P.r 8 10) (eril : P.r 8 11) (erjk : P.r 9 10) : False :=
  fork1_6 P
    (fun erbg => cyrbglikdfhj P erbg erbj erdf erdk erfh ergl erhj erik eril)
    (fun ebbg => fork3_6 P
    (fun erdg => cyrbfhjdglik P erbf erbk erdg erdj erfh ergl erhj erik eril)
    (fun ebdg => piece5202 P ebab ebaf ebah ebaj ebbc ebbe ebbg ebbl ebcd ebcf ebch ebcj ebcm ebde ebdg ebef ebeh ebej ebfg ebfl ebgh ebgj ebgm ebhi ebhl ebij ebim ebjl eral erbd erbf erbk erdf erdh erdj erdk erdm erfh erfk erhj erik eril erjk))
theorem piece5269 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjm : P.b 9 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erik : P.r 8 10) (erjk : P.r 9 10) : False :=
  fork8_12 P
    (fun erim => fork0_5 P
    (fun eraf => cyrafbhdjkim P eraf eram erbf erbh erdh erdj erik erim erjk)
    (fun ebaf => piece5267 P ebab ebaf ebak ebbc ebcd ebck ebde ebef ebek ebfg ebgh ebgk ebhi ebij ebjm eram erbd erbf erbh erbj erbk ercm erdf erdh erdj erem erfh erfj erhk erhm erik erim erjk))
    (fun ebim => cybabcdefghimj P ebab ebaj ebbc ebcd ebde ebef ebfg ebgh ebhi ebim ebjm)
theorem piece5303 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhk : P.r 7 10) (erik : P.r 8 10) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  fork1_4 P
    (fun erbe => cyrbemikdhfj P erbe erbj erdh erdk erem erfh erfj erik erim)
    (fun ebbe => fork6_9 P
    (fun ergj => cyrbdfhkimgj P erbd erbj erdf erfh ergj ergm erhk erik erim)
    (fun ebgj => piece5301 P ebab ebaj ebbc ebbe ebbg ebcd ebck ebde ebdg ebef ebek ebfg ebgh ebgj ebgk ebhi ebhm ebij erbd erbf erbh erbj erbk ercm erdf erdh erdj erem erfh erfj erfm ergm erhk erik erim erjk))
theorem piece5337 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erhk : P.r 7 10) (erik : P.r 8 10) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  fork0_3 P
    (fun erad => cyradbhfjkim P erad eram erbd erbh erfh erfj erik erim erjk)
    (fun ebad => fork0_5 P
    (fun eraf => cyrafbhdjkim P eraf eram erbf erbh erdh erdj erik erim erjk)
    (fun ebaf => piece5335 P ebab ebad ebaf ebaj ebbc ebbe ebbg ebcd ebck ebde ebdg ebef ebek ebfg ebfm ebgh ebgk ebhi ebij eram erbd erbf erbh erbj erbk ercm erdf erdh erdj erdm erem erfh erfj ergm erhk erik erim erjk))
theorem piece5382 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erhk : P.r 7 10) (erik : P.r 8 10) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  fork0_3 P
    (fun erad => cyradbhfjkim P erad eram erbd erbh erfh erfj erik erim erjk)
    (fun ebad => fork6_9 P
    (fun ergj => cyrbdfhkimgj P erbd erbj erdf erfh ergj ergm erhk erik erim)
    (fun ebgj => piece5380 P ebab ebad ebaj ebbc ebbe ebbg ebcd ebck ebde ebdg ebdm ebef ebek ebfg ebgh ebgj ebgk ebhi ebij eram erbd erbf erbh erbj erbk erbm ercm erdf erdh erdj erdk erem erfh erfj ergm erhk erik erim erjk))
theorem piece5441 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbg : P.b 1 6) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbk : P.r 1 10) (ercg : P.r 2 6) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erik : P.r 8 10) (erjk : P.r 9 10) : False :=
  fork4_6 P
    (fun ereg => fork0_4 P
    (fun erae => piece5438 P ebab ebad ebaf ebah ebaj ebbc ebbe ebbg ebbm ebcd ebcf ebch ebcj ebde ebdg ebdm ebef ebeh ebej ebek ebfg ebgh ebgj ebgk ebhi ebij erae eram erbd erbf erbk ercg ercm erdf erdh erdj erdk ereg erfh erfj erhj erik erjk)
    (fun ebae => cybaebmdcfghij P ebae ebaj ebbe ebbm ebcd ebcf ebdm ebfg ebgh ebhi ebij))
    (fun ebeg => cybadmbgejihcf P ebad ebaf ebbg ebbm ebcf ebch ebdm ebeg ebej ebhi ebij)
theorem piece5500 (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erem : P.r 4 12) (erfh : P.r 5 7) (erfk : P.r 5 10) (ergm : P.r 6 12) (erhk : P.r 7 10) (erhl : P.r 7 11) (erhm : P.r 7 12) (erim : P.r 8 12) (erjk : P.r 9 10) (erjl : P.r 9 11) (erjm : P.r 9 12) : False :=
  fork2_11 P
    (fun ercl => cyrbdfhkjmcl P erbd erbl ercl ercm erdf erfh erhk erjk erjm)
    (fun ebcl => fork10_11 P
    (fun erkl => piece5498 P ebab ebcd ebck ebcl ebde ebef ebfg ebgh ebgk ebhi ebij ebik eram erbd erbf erbh erbj ercm erdf erdh erem erfh erfk ergm erhk erhl erhm erim erjl erjm erkl)
    (fun ebkl => cybabcdefghikl P ebab ebal ebbc ebcd ebde ebef ebfg ebgh ebhi ebik ebkl))
theorem piece5562 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjl : P.b 9 11) (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (ergl : P.r 6 11) (erhj : P.r 7 9) (eril : P.r 8 11) (erim : P.r 8 12) (erjm : P.r 9 12) : False :=
  fork1_8 P
    (fun erbi => cyralibdfhjm P eral eram erbd erbi erdf erfh erhj eril erjm)
    (fun ebbi => fork1_6 P
    (fun erbg => cyralgbdfhjm P eral eram erbd erbg erdf erfh ergl erhj erjm)
    (fun ebbg => piece5560 P ebab ebaf ebaj ebbc ebbe ebbg ebbi ebcd ebcf ebch ebcj ebde ebef ebeh ebej ebfg ebfi ebgh ebgj ebgk ebhi ebhl ebij ebik ebjl eral eram erbd erbf erbk erbm ercl ercm erdf erdh erdj erdm erfh ergl erhj eril erim erjm))
theorem piece5599 (ebab : P.b 0 1) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork0_11 P
    (fun eral => cyralbdfhjkm P eral eram erbd erbl erdf erfh erhj erjk erkm)
    (fun ebal => fork2_11 P
    (fun ercl => cyrbdfhjkmcl P erbd erbl ercl ercm erdf erfh erhj erjk erkm)
    (fun ebcl => piece5597 P ebab ebal ebbc ebcd ebck ebcl ebde ebef ebfg ebgh ebhi ebij ebik ebim eram erbd erbf erbh erbj erbm ercm erdf erdh erem erfh erfj ergm erhj erhk erjk))
theorem piece5655 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erlm : P.r 11 12) : False :=
  fork10_11 P
    (fun erkl => fork2_9 P
    (fun ercj => cyrbdfhklmcj P erbd erbj ercj ercm erdf erfh erhk erkl erlm)
    (fun ebcj => piece5653 P ebab ebaj ebak ebal ebbc ebcd ebcj ebck ebcl ebde ebef ebfg ebgh ebgk ebgm ebhi ebij ebik eram erbd erbf erbh erbm ercm erdf erdh erdj erdm erem erfh erfj erhj erhk erjk erkl erlm))
    (fun ebkl => cybabcdefghikl P ebab ebal ebbc ebcd ebde ebef ebfg ebgh ebhi ebik ebkl)
theorem piece5686 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork0_11 P
    (fun eral => cyralbdfhjkm P eral eram erbd erbl erdf erfh erhj erjk erkm)
    (fun ebal => fork2_11 P
    (fun ercl => cyrbdfhjkmcl P erbd erbl ercl ercm erdf erfh erhj erjk erkm)
    (fun ebcl => piece5684 P ebab ebaj ebak ebal ebbc ebcd ebck ebcl ebde ebef ebek ebem ebfg ebgh ebgk ebhi ebij ebik eram erbd erbf erbh erbj erbl erbm ercm erdf erdh erfh erfj ergm erhj erhk erim erjk erkm))
theorem piece5719 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erlm : P.r 11 12) : False :=
  fork10_11 P
    (fun erkl => fork2_9 P
    (fun ercj => cyrbdfhklmcj P erbd erbj ercj ercm erdf erfh erhk erkl erlm)
    (fun ebcj => piece5717 P ebab ebaj ebal ebbc ebcd ebcj ebck ebcl ebde ebef ebek ebem ebfg ebgh ebgk ebhi ebij ebik ebim eram erbd erbf erbh erbj erbm ercm erdf erdh erdj erdm erfh erfj ergm erhj erhk erjk erkl erlm))
    (fun ebkl => cybabcdefghikl P ebab ebal ebbc ebcd ebde ebef ebfg ebgh ebhi ebik ebkl)
theorem piece5762 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  fork11_12 P
    (fun erlm => fork10_11 P
    (fun erkl => piece5759 P ebab ebaj ebal ebbc ebcd ebck ebcl ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebik eram erbd erbf erbh erbj erbm ercm erdf erdh erdj erdm erfh erfj erhj erhk erim erjk erkl erlm)
    (fun ebkl => cybabcdefghikl P ebab ebal ebbc ebcd ebde ebef ebfg ebgh ebhi ebik ebkl))
    (fun eblm => cybabcdemlihgk P ebab ebak ebbc ebcd ebde ebem ebgh ebgk ebhi ebil eblm)
theorem piece5889 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_11 P
    (fun erel => fork4_7 P
    (fun ereh => cyrbdfjkmleh P erbd erbh erdf ereh erel erfj erjk erkm erlm)
    (fun ebeh => piece5781 P ebab ebad ebaf ebaj ebak ebal ebbc ebcd ebcf ebch ebcj ebck ebde ebef ebeh ebem ebfg ebgh ebgk ebhi ebij ebik eram erbd erbf erbh erbj erbm ercm erdf erdh erdj erdl erdm erel erfh erfl erhj erhk erjk erkl erkm erlm))
    (fun ebel => piece5888 P ebab ebad ebaf ebah ebaj ebal ebbc ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebek ebel ebem ebfg ebgh ebgk ebhi ebij ebik ebim eram erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdl erdm erfh erfj erfl erfm erhj erhk erjk erkl erkm erlm)
theorem piece5929 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_7 P
    (fun ereh => cyrbdfjklmeh P erbd erbh erdf ereh erem erfj erjk erkl erlm)
    (fun ebeh => fork1_4 P
    (fun erbe => cyrbdfhjklme P erbd erbe erdf erem erfh erhj erjk erkl erlm)
    (fun ebbe => piece5927 P ebab ebaj ebak ebal ebbc ebbe ebcd ebck ebcm ebde ebef ebeh ebej ebek ebel ebfg ebgh ebgj ebhi ebij ebik eram erbd erbf erbh erbm erdf erdh erdj erdl erdm erem erfh erfj ergm erhj erhk erjk erkl erkm erlm))
theorem piece5971 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_7 P
    (fun ereh => cyrbdfjklmeh P erbd erbh erdf ereh erem erfj erjk erkl erlm)
    (fun ebeh => fork1_4 P
    (fun erbe => cyrbdfhjklme P erbd erbe erdf erem erfh erhj erjk erkl erlm)
    (fun ebbe => piece5969 P ebab ebaj ebak ebal ebbc ebbe ebcd ebck ebcm ebde ebef ebeh ebej ebek ebel ebfg ebgh ebgk ebhi ebij ebik eram erbd erbf erbh erbm erdf erdh erdj erdl erdm erem erfh erfj erhj erhk erim erjk erkl erkm erlm))
theorem piece6072 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_11 P
    (fun ercl => fork2_7 P
    (fun erch => cyrbdfjkmlch P erbd erbh erch ercl erdf erfj erjk erkm erlm)
    (fun ebch => piece5991 P ebab ebad ebaf ebaj ebal ebbc ebbe ebcd ebch ebck ebcm ebde ebef ebeh ebej ebek ebfg ebgh ebgk ebhi ebij ebik eram erbd erbf erbh erbj erbm ercl erdf erdh erdj erdl erdm erem erfh erfl erhj erhk erjk erkl erkm erlm))
    (fun ebcl => fork6_11 P
    (fun ergl => piece6005 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebck ebcl ebcm ebde ebef ebeh ebej ebek ebfg ebgh ebgk ebgm ebhi ebij ebik ebim eram erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erem erfh erfj erfl ergl erhj erhk erjk erkl erkm erlm)
    (fun ebgl => piece6070 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebck ebcl ebcm ebde ebef ebeh ebej ebek ebfg ebgh ebgk ebgl ebhi ebij ebik eram erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erem erfh erfj erfl erfm erhj erhk erjk erkl erkm erlm))
theorem piece6107 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbdfhklmgj P erbd erbj erdf erfh ergj ergm erhk erkl erlm)
    (fun ebgj => fork1_6 P
    (fun erbg => cyrbdfhjklmg P erbd erbg erdf erfh ergm erhj erjk erkl erlm)
    (fun ebbg => piece6105 P ebab ebaj ebak ebal ebbc ebbg ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgj ebgk ebhi ebij ebik eram erbd erbf erbh erbm erdf erdh erdj erdl erdm erfh erfj ergm erhj erhk erim erjk erkl erkm erlm))
theorem piece6203 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_11 P
    (fun ercl => fork2_9 P
    (fun ercj => cyrbdfhkmlcj P erbd erbj ercj ercl erdf erfh erhk erkm erlm)
    (fun ebcj => piece6136 P ebab ebad ebaf ebah ebaj ebal ebbc ebbg ebcd ebcj ebck ebcm ebde ebdg ebef ebek ebem ebfg ebgh ebgj ebgk ebhi ebij ebik ebim eram erbd erbf erbh erbm ercl erdf erdh erdj erdl erdm erfh erfj erfl ergm erhj erhk erjk erkl erkm erlm))
    (fun ebcl => piece6202 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbg ebcd ebck ebcl ebcm ebde ebdg ebef ebek ebem ebfg ebgh ebgj ebgk ebhi ebij ebik ebim eram erbd erbf erbh erbj erbm erdf erdh erdj erdl erdm erfh erfj erfl erfm ergm erhj erhk erjk erkl erkm erlm)
theorem piece6302 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_11 P
    (fun erel => fork4_7 P
    (fun ereh => cyrbdfjkmleh P erbd erbh erdf ereh erel erfj erjk erkm erlm)
    (fun ebeh => piece6239 P ebab ebad ebaf ebah ebaj ebal ebbc ebcd ebck ebcl ebcm ebde ebef ebeh ebek ebfg ebfi ebgh ebgk ebhi ebij ebik eram erbd erbf erbh erbj erbm erdf erdh erdj erdl erdm erel erfh erfj erfl erhj erhk erim erjk erkl erkm erlm))
    (fun ebel => piece6301 P ebab ebad ebaf ebah ebaj ebal ebbc ebbi ebcd ebck ebcl ebcm ebde ebdi ebef ebek ebel ebfg ebfi ebgh ebgk ebhi ebij ebik ebil eram erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfl erfm erhj erhk erim erjk erkl erkm erlm)
theorem piece6410 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_11 P
    (fun erel => fork4_7 P
    (fun ereh => cyrbdfjkmleh P erbd erbh erdf ereh erel erfj erjk erkm erlm)
    (fun ebeh => piece6342 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebcd ebcf ebch ebcj ebck ebcm ebde ebef ebeh ebek ebfg ebgh ebgk ebhi ebij ebik eram erbd erbf erbh erbj erbl erbm ercl erdf erdh erdj erdl erdm erel erfh erfm erhj erhk erjk erkl erkm erlm))
    (fun ebel => piece6409 P ebab ebad ebaf ebah ebaj ebal ebbc ebcd ebcf ebch ebcj ebck ebcm ebde ebef ebek ebel ebem ebfg ebgh ebgk ebhi ebij ebik ebim eram erbd erbf erbh erbj erbl erbm ercl erdf erdh erdj erdl erdm erfh erfj erfl erfm erhj erhk erjk erkl erkm erlm)
theorem piece6477 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_4 P
    (fun erbe => cyrbeldfhjkm P erbe erbm erdf erdl erel erfh erhj erjk erkm)
    (fun ebbe => fork6_11 P
    (fun ergl => piece6429 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebck ebcm ebde ebef ebeh ebej ebek ebfg ebgh ebgk ebgm ebhi ebij ebik ebim eram erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erel erfh erfj erfm ergl erhj erhk erjk erkl erkm erlm)
    (fun ebgl => piece6475 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebck ebcl ebcm ebde ebef ebeh ebej ebek ebfg ebgh ebgk ebgl ebhi ebij ebik eram erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erel erfh erfj erfl erfm erhj erhk erjk erkl erkm erlm))
theorem piece6529 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_6 P
    (fun erdg => cyrbfhjkmdgl P erbf erbl erdg erdm erfh ergl erhj erjk erkm)
    (fun ebdg => fork6_9 P
    (fun ergj => cyrbdfhkmlgj P erbd erbj erdf erfh ergj ergl erhk erkm erlm)
    (fun ebgj => piece6527 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebcd ebck ebcl ebcm ebde ebdg ebef ebek ebel ebem ebfg ebgh ebgj ebgk ebhi ebij ebik ebim eram erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfl erfm ergl erhj erhk erjk erkl erkm erlm))
theorem piece6735 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  star1 P
    (fun erab _ => cyrabdfhjklm P erab eram erbd erdf erfh erhj erjk erkl erlm)
    (fun erbc ebbc => fork2_7 P
    (fun erch => cyrbchdfjklm P erbc erbm erch erdf erdh erfj erjk erkl erlm)
    (fun ebch => piece6623 P ebab ebad ebaf ebah ebaj ebbc ebcd ebch ebck ebcl ebcm ebde ebef ebek ebel ebfg ebgh ebgk ebgl ebhi ebij ebik ebil eram erbc erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erlm))
    (fun _ ebbd => cybabdckefglih P ebab ebah ebbd ebcd ebck ebef ebek ebfg ebgl ebhi ebil)
    (fun erbe ebbe => piece6657 P ebab ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebef ebek ebel ebfg ebgh ebgk ebgl ebhi ebij ebik ebil eram erbd erbe erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erlm)
    (fun _ ebbf => cybabfedckglih P ebab ebah ebbf ebcd ebck ebde ebef ebgk ebgl ebhi ebil)
    (fun erbg ebbg => piece6693 P ebab ebad ebaf ebah ebaj ebbc ebbg ebcd ebck ebcl ebcm ebde ebef ebek ebel ebfg ebgh ebgk ebgl ebhi ebij ebik ebil eram erbd erbf erbg erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erlm)
    (fun _ ebbh => cybabhgfelikcd P ebab ebad ebbh ebcd ebck ebef ebel ebfg ebgh ebik ebil)
    (fun erbi ebbi => piece6734 P ebab ebad ebaf ebah ebaj ebbc ebbi ebcd ebck ebcl ebcm ebde ebef ebek ebel ebfg ebgh ebgk ebgl ebhi ebij ebik ebil eram erbd erbf erbh erbi erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erlm)
    (fun _ ebbj => cybabjihgfekcd P ebab ebad ebbj ebcd ebck ebef ebek ebfg ebgh ebhi ebij)
    (fun _ ebbk => cybabkcdefglih P ebab ebah ebbk ebcd ebck ebde ebef ebfg ebgl ebhi ebil)
    (fun _ ebbl => cybablcdefgkih P ebab ebah ebbl ebcd ebcl ebde ebef ebfg ebgk ebhi ebik)
    (fun _ ebbm => cybabmcdefghij P ebab ebaj ebbm ebcd ebcm ebde ebef ebfg ebgh ebhi ebij)
theorem piece6791 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjl : P.b 9 11) (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (eril : P.r 8 11) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork6_9 P
    (fun ergj => cyralgjbdfhm P eral eram erbd erbj erdf erfh ergj ergl erhm)
    (fun ebgj => fork2_7 P
    (fun erch => cyralchbdfjm P eral eram erbd erbh erch ercl erdf erfj erjm)
    (fun ebch => piece6789 P ebab ebaj ebak ebbc ebbl ebcd ebch ebcj ebck ebcm ebde ebef ebej ebfg ebfl ebgh ebgj ebhi ebhl ebij ebik ebjl eral eram erbd erbf erbh erbj erbk erbm ercl erdf erdh erdj erdm erel erfh erfj erfm ergl erhj erhk erhm eril erjk erjm erkm))
theorem piece6830 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbdfhklmcj P erbd erbj ercj ercm erdf erfh erhk erkl erlm)
    (fun ebcj => fork4_9 P
    (fun erej => cyrbdfhklmej P erbd erbj erdf erej erem erfh erhk erkl erlm)
    (fun ebej => piece6828 P ebab ebaj ebak ebam ebbc ebcd ebcj ebck ebcl ebde ebef ebej ebek ebel ebfg ebgh ebhi ebij ebik erbd erbf erbh erbj erbm ercm erdf erdh erdm erem erfh erfj erfm ergm erhj erhk erjk erkl erlm))
theorem piece6878 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbdfhklmcj P erbd erbj ercj ercm erdf erfh erhk erkl erlm)
    (fun ebcj => fork4_9 P
    (fun erej => cyrbdfhklmej P erbd erbj erdf erej erem erfh erhk erkl erlm)
    (fun ebej => piece6876 P ebab ebaj ebak ebam ebbc ebcd ebcj ebck ebcl ebde ebef ebej ebek ebel ebfg ebgh ebgk ebhi ebij ebik erbd erbf erbh erbm ercm erdf erdh erdj erdl erdm erem erfh erfj erhj erhk erim erjk erkl erkm erlm))
theorem piece6988 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_11 P
    (fun eral => fork0_7 P
    (fun erah => cyrahbdfjkml P erah eral erbd erbh erdf erfj erjk erkm erlm)
    (fun ebah => piece6897 P ebab ebah ebaj ebak ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebeh ebej ebek ebfg ebgh ebgk ebgm ebhi ebij ebik eral erbd erbf erbh erbm ercm erdf erdh erdj erdl erdm erem erfh erfl erhj erhk erjk erkl erkm erlm))
    (fun ebal => piece6987 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebeh ebej ebek ebel ebfg ebgh ebgk ebgm ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdl erdm erem erfh erfj erfl erfm erhj erhk erjk erkl erkm erlm)
theorem piece7035 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbdfjklmch P erbd erbh erch ercm erdf erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbdhjklmcf P erbd erbf ercf ercm erdh erhj erjk erkl erlm)
    (fun ebcf => piece7033 P ebab ebaj ebak ebam ebbc ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebek ebem ebfg ebgh ebgj ebgk ebhi ebij ebik erbd erbf erbh erbm ercm erdf erdh erdj erdl erdm erfh erfj ergm erhj erhk erim erjk erkl erkm erlm))
theorem piece7139 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_11 P
    (fun erel => fork4_9 P
    (fun erej => cyrbdfhkmlej P erbd erbj erdf erej erel erfh erhk erkm erlm)
    (fun ebej => piece7080 P ebab ebaj ebak ebal ebam ebbc ebcd ebcf ebch ebcj ebck ebde ebdg ebef ebej ebek ebem ebfg ebgh ebgj ebgk ebhi ebij ebik ebim erbd erbf erbh erbm ercm erdf erdh erdl erdm erel erfh erfj erfl erfm ergm erhj erjk erkl erkm erlm))
    (fun ebel => piece7138 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebef ebek ebel ebem ebfg ebgh ebgj ebgk ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdl erdm erfh erfj erfl erfm ergm erhj erhk erjk erkl erkm erlm)
theorem piece7250 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_11 P
    (fun erel => fork4_9 P
    (fun erej => cyrbdfhkmlej P erbd erbj erdf erej erel erfh erhk erkm erlm)
    (fun ebej => piece7189 P ebab ebaj ebak ebal ebam ebbc ebcd ebcf ebch ebcj ebck ebde ebdi ebef ebej ebek ebfg ebfi ebgh ebgk ebhi ebij ebik erbd erbf erbh erbm ercm erdf erdh erdj erdl erdm erel erfh erfj erfl erhj erhk erim erjk erkl erkm erlm))
    (fun ebel => piece7249 P ebab ebaj ebak ebal ebam ebbc ebbi ebcd ebcf ebch ebcj ebck ebcl ebde ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgk ebhi ebij ebik ebil erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdl erdm erfh erfj erfl erfm erhj erhk erim erjk erkl erkm erlm)
theorem piece7342 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_11 P
    (fun erel => fork4_7 P
    (fun ereh => cyrbdfjkmleh P erbd erbh erdf ereh erel erfj erjk erkm erlm)
    (fun ebeh => piece7285 P ebab ebad ebaf ebaj ebam ebbc ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebeh ebek ebem ebfg ebgh ebgk ebhi ebij ebik eral erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdl erdm erel erfh erfm erhj erhk erjk erkl erkm erlm))
    (fun ebel => piece7341 P ebab ebad ebaf ebah ebaj ebam ebbc ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebek ebel ebem ebfg ebgh ebgk ebhi ebij ebik ebim eral erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdl erdm erfh erfj erfl erfm erhj erhk erjk erkl erkm erlm)
theorem piece7415 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_7 P
    (fun ereh => cyrbdfjkmleh P erbd erbh erdf ereh erel erfj erjk erkm erlm)
    (fun ebeh => fork1_4 P
    (fun erbe => cyrbeldfhjkm P erbe erbm erdf erdl erel erfh erhj erjk erkm)
    (fun ebbe => piece7413 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebeh ebej ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdl erdm erel erfh erfj erfl erfm erhj erhk erjk erkl erkm erlm))
theorem piece7468 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_6 P
    (fun erbg => cyrbgldfhjkm P erbg erbm erdf erdl erfh ergl erhj erjk erkm)
    (fun ebbg => fork3_6 P
    (fun erdg => cyrbfhjkmdgl P erbf erbl erdg erdm erfh ergl erhj erjk erkm)
    (fun ebdg => piece7466 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebef ebek ebel ebem ebfg ebgh ebgj ebgk ebgm ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdl erdm erfh erfj erfl erfm ergl erhj erhk erjk erkl erkm erlm))
theorem piece7690 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  star1 P
    (fun erab ebab => fork0_7 P
    (fun erah => cyrabmlkjfdh P erab erah erbm erdf erdh erfj erjk erkl erlm)
    (fun ebah => piece7576 P ebab ebah ebaj ebak ebal ebam ebbc ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebek ebel ebem ebfg ebgh ebgk ebgl ebhi ebij ebik ebil erab erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erlm))
    (fun erbc _ => cyrbcmlkjhfd P erbc erbd ercm erdf erfh erhj erjk erkl erlm)
    (fun _ ebbd => cybabdcfekghij P ebab ebaj ebbd ebcd ebcf ebef ebek ebgh ebgk ebhi ebij)
    (fun erbe ebbe => piece7613 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebek ebel ebem ebfg ebgh ebgk ebgl ebhi ebij ebik ebil erbd erbe erbf erbh erbj erbl erbm ercm erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erlm)
    (fun _ ebbf => cybabfcdekghij P ebab ebaj ebbf ebcd ebcf ebde ebek ebgh ebgk ebhi ebij)
    (fun erbg ebbg => piece7647 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebek ebel ebem ebfg ebgh ebgk ebgl ebhi ebij ebik ebil erbd erbf erbg erbh erbj erbl erbm ercm erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erlm)
    (fun _ ebbh => cybabhcfglekij P ebab ebaj ebbh ebcf ebch ebek ebel ebfg ebgl ebij ebik)
    (fun erbi ebbi => piece7689 P ebab ebaj ebak ebal ebam ebbc ebbi ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebek ebel ebem ebfg ebgh ebgk ebgl ebhi ebij ebik ebil erbd erbf erbh erbi erbj erbl erbm ercm erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erlm)
    (fun _ ebbj => cybabjclihgfek P ebab ebak ebbj ebcj ebcl ebef ebek ebfg ebgh ebhi ebil)
    (fun _ ebbk => cybabkelihgfcj P ebab ebaj ebbk ebcf ebcj ebek ebel ebfg ebgh ebhi ebil)
    (fun _ ebbl => cybablekihgfcj P ebab ebaj ebbl ebcf ebcj ebek ebel ebfg ebgh ebhi ebik)
    (fun _ ebbm => cybabmefghikcj P ebab ebaj ebbm ebcj ebck ebef ebem ebfg ebgh ebhi ebik)
theorem piece7747 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbg : P.b 1 6) (ebbi : P.b 1 8) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjl : P.b 9 11) (ebkl : P.b 10 11) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork3_6 P
    (fun erdg => cyrbfhjdglcm P erbf erbm ercl ercm erdg erdj erfh ergl erhj)
    (fun ebdg => fork3_8 P
    (fun erdi => cyrbfhjdilcm P erbf erbm ercl ercm erdi erdj erfh erhj eril)
    (fun ebdi => piece7745 P ebab ebaj ebak ebbc ebbe ebbg ebbi ebbl ebcd ebck ebde ebdg ebdi ebef ebeh ebej ebfg ebfl ebgh ebgj ebhi ebhl ebij ebik ebjl ebkl eral erbd erbf erbh erbk erbm ercl ercm erdf erdh erdk erdm erfh erfj erfk ergl erhj erhk eril erjk erjm erkm))
theorem piece7788 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbdfhklmej P erbd erbj erdf erej erem erfh erhk erkl erlm)
    (fun ebej => fork6_9 P
    (fun ergj => cyrbdfhklmgj P erbd erbj erdf erfh ergj ergm erhk erkl erlm)
    (fun ebgj => piece7786 P ebab ebaj ebak ebam ebbc ebcd ebck ebde ebef ebej ebek ebel ebfg ebgh ebgj ebgk ebhi ebij ebik erbd erbf erbh erbm erdf erdh erdj erdl erdm erem erfh erfj ergm erhj erhk erim erjk erkl erkm erlm))
theorem piece7897 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_11 P
    (fun ercl => fork2_9 P
    (fun ercj => cyrbdfhkmlcj P erbd erbj ercj ercl erdf erfh erhk erkm erlm)
    (fun ebcj => piece7835 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcj ebck ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebgh ebgj ebgk ebhi ebij ebik ebim erbd erbf erbh erbm ercl erdf erdh erdl erdm erem erfh erfj erfl erfm ergm erhj erjk erkl erkm erlm))
    (fun ebcl => piece7896 P ebab ebaj ebak ebal ebam ebbc ebbe ebbg ebcd ebck ebcl ebde ebdg ebef ebeh ebej ebek ebel ebfg ebgh ebgj ebgk ebgl ebhi ebij ebik erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erem erfh erfj erfl erfm ergm erhj erhk erjk erkl erkm erlm)
theorem piece8002 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_11 P
    (fun eral => fork0_7 P
    (fun erah => cyrahbdfjkml P erah eral erbd erbh erdf erfj erjk erkm erlm)
    (fun ebah => piece7931 P ebab ebah ebaj ebak ebam ebbc ebbe ebcd ebck ebde ebef ebeh ebej ebek ebel ebfg ebfi ebgh ebgk ebhi ebij ebik eral erbd erbf erbh erbm erdf erdh erdj erdl erdm erem erfh erfj erfl erhj erhk erim erjk erkl erkm erlm))
    (fun ebal => piece8001 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebde ebdi ebef ebeh ebej ebek ebfg ebfi ebgh ebgk ebhi ebij ebik erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erem erfh erfj erfl erfm erhj erhk erim erjk erkl erkm erlm)
theorem piece8094 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_11 P
    (fun ercl => fork2_7 P
    (fun erch => cyrbdfjkmlch P erbd erbh erch ercl erdf erfj erjk erkm erlm)
    (fun ebch => piece8034 P ebab ebad ebaf ebaj ebak ebam ebbc ebbe ebcd ebch ebck ebcm ebde ebef ebeh ebej ebel ebfg ebgh ebgk ebhi ebij ebik eral erbd erbf erbh erbj erbl erbm ercl erdf erdh erdj erdl erdm erem erfh erfm erhj erhk erjk erkl erkm erlm))
    (fun ebcl => fork6_11 P
    (fun ergl => piece8046 P ebab ebad ebaf ebah ebaj ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebef ebeh ebej ebek ebfg ebgh ebgk ebgm ebhi ebij ebik ebim eral erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erem erfh erfj erfm ergl erhj erhk erjk erkl erkm erlm)
    (fun ebgl => piece8092 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebef ebeh ebej ebek ebfg ebgh ebgk ebgl ebhi ebij ebik eral erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erem erfh erfj erfl erfm erhj erhk erjk erkl erkm erlm))
theorem piece8158 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbdfjkmlch P erbd erbh erch ercl erdf erfj erjk erkm erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbdhjkmlcf P erbd erbf ercf ercl erdh erhj erjk erkm erlm)
    (fun ebcf => piece8156 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebef ebeh ebej ebek ebel ebfg ebgh ebgk ebgm ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm ercl erdf erdh erdj erdl erdm erem erfh erfj erfl erfm erhj erhk erjk erkl erkm erlm))
theorem piece8214 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_6 P
    (fun erbg => cyrbgldfhjkm P erbg erbm erdf erdl erfh ergl erhj erjk erkm)
    (fun ebbg => fork3_6 P
    (fun erdg => cyrbfhjkmdgl P erbf erbl erdg erdm erfh ergl erhj erjk erkm)
    (fun ebdg => piece8212 P ebab ebaj ebak ebal ebam ebbc ebbe ebbg ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebel ebfg ebgh ebgj ebgk ebgm ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erem erfh erfj erfl erfm ergl erhj erhk erjk erkl erkm erlm))
theorem piece8419 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  star1 P
    (fun erab ebab => fork0_7 P
    (fun erah => cyrabmlkjfdh P erab erah erbm erdf erdh erfj erjk erkl erlm)
    (fun ebah => piece8292 P ebab ebah ebaj ebak ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebef ebeh ebej ebek ebfg ebgh ebgk ebgl ebhi ebij ebik ebil erab erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erem erfh erfj erfk erfm erhj erhk erjk erkl erlm))
    (fun erbc ebbc => fork2_9 P
    (fun ercj => cyrbcjdfhklm P erbc erbm ercj erdf erdj erfh erhk erkl erlm)
    (fun ebcj => piece8339 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcj ebck ebcl ebcm ebde ebef ebeh ebej ebek ebel ebfg ebgh ebgk ebgl ebhi ebij ebik ebil erbc erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erem erfh erfj erfk erfm erhj erhk erjk erkl erlm))
    (fun _ ebbd => cybabdckglihej P ebab ebaj ebbd ebcd ebck ebeh ebej ebgk ebgl ebhi ebil)
    (fun erbe _ => cyrbdfhjklme P erbd erbe erdf erem erfh erhj erjk erkl erlm)
    (fun _ ebbf => cybabfedckghij P ebab ebaj ebbf ebcd ebck ebde ebef ebgh ebgk ebhi ebij)
    (fun erbg _ => piece8377 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebef ebeh ebej ebek ebel ebfg ebgh ebgk ebgl ebgm ebhi ebij ebik ebil erbd erbf erbg erbh erbj erbl erbm erdf erdh erdj erdl erdm erem erfh erfj erfk erfm erhj erhk erjk erkl erlm)
    (fun _ ebbh => cybabhefglckij P ebab ebaj ebbh ebck ebcl ebef ebeh ebfg ebgl ebij ebik)
    (fun erbi _ => piece8414 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebef ebeh ebej ebek ebel ebfg ebgh ebgk ebgl ebgm ebhi ebij ebik ebil erbd erbf erbh erbi erbj erbl erbm erdf erdh erdj erdl erdm erem erfh erfj erfk erfm erhj erhk erjk erkl erlm)
    (fun _ ebbj => cybabjehimglck P ebab ebak ebbj ebck ebcl ebeh ebej ebgl ebgm ebhi ebim)
    (fun _ ebbk => cybabkclgmihej P ebab ebaj ebbk ebck ebcl ebeh ebej ebgl ebgm ebhi ebim)
    (fun _ ebbl => cybablckgmihej P ebab ebaj ebbl ebck ebcl ebeh ebej ebgk ebgm ebhi ebim)
    (fun _ ebbm => cybabmckghilej P ebab ebaj ebbm ebck ebcm ebej ebel ebgh ebgk ebhi ebil)
theorem piece8479 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjl : P.b 9 11) (ebkl : P.b 10 11) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erel : P.r 4 11) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (eril : P.r 8 11) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork2_5 P
    (fun ercf => cyrbdhjmelcf P erbd erbf ercf ercl erdh erel erem erhj erjm)
    (fun ebcf => fork5_8 P
    (fun erfi => cyrbdhjfilem P erbd erbm erdh erel erem erfi erfj erhj eril)
    (fun ebfi => piece8477 P ebab ebaj ebbc ebbl ebcd ebcf ebch ebcj ebck ebde ebef ebek ebfg ebfi ebgh ebgj ebhi ebhl ebij ebik ebjl ebkl eral erbd erbf erbj erbm erdf erdh erdj erdm erel erem erfh erfj ergl erhj erhk erhm eril erjk erjm erkm))
theorem piece8579 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_11 P
    (fun ercl => fork2_9 P
    (fun ercj => cyrbdfhkmlcj P erbd erbj ercj ercl erdf erfh erhk erkm erlm)
    (fun ebcj => piece8520 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebcj ebck ebde ebdg ebdi ebef ebek ebem ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik erbd erbf erbh erbm ercl erdf erdh erdj erdl erdm erfh erfj erfl ergm erhj erhk erim erjk erkl erkm erlm))
    (fun ebcl => piece8578 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebck ebcl ebde ebdg ebdi ebef ebek ebfg ebfi ebgh ebgj ebgk ebgl ebhi ebij ebik ebil erbd erbf erbh erbj erbm erdf erdh erdj erdl erdm erfh erfj erfl erfm ergm erhj erhk erim erjk erkl erkm erlm)
theorem piece8671 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_11 P
    (fun ercl => fork2_9 P
    (fun ercj => cyrbdfhkmlcj P erbd erbj ercj ercl erdf erfh erhk erkm erlm)
    (fun ebcj => piece8610 P ebab ebad ebaf ebah ebaj ebam ebbc ebbg ebcd ebcj ebck ebcm ebde ebdg ebef ebek ebem ebfg ebgh ebgj ebgk ebgl ebhi ebij ebik ebim eral erbd erbf erbh erbl erbm ercl erdf erdh erdj erdl erdm erfh erfj erfm ergm erhj erhk erjk erkl erkm erlm))
    (fun ebcl => piece8670 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbg ebcd ebck ebcl ebcm ebde ebdg ebef ebek ebem ebfg ebgh ebgj ebgk ebhi ebij ebik ebim eral erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfl erfm ergm erhj erhk erjk erkl erkm erlm)
theorem piece8735 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_11 P
    (fun erel => fork4_9 P
    (fun erej => cyrbdfhkmlej P erbd erbj erdf erej erel erfh erhk erkm erlm)
    (fun ebej => piece8686 P ebab ebaj ebak ebal ebam ebbc ebcd ebcf ebch ebcj ebck ebcm ebde ebdg ebef ebej ebek ebem ebfg ebgh ebgj ebgk ebhi ebij ebik ebim erbd erbf erbh erbl erbm ercl erdf erdh erdl erdm erel erfh erfj erfm ergm erhj erjk erkl erkm erlm))
    (fun ebel => piece8734 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebcm ebde ebdg ebef ebek ebel ebem ebfg ebgh ebgj ebgk ebgl ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm ercl erdf erdh erdj erdl erdm erfh erfj erfl erfm ergm erhj erhk erjk erkl erkm erlm)
theorem piece8790 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_4 P
    (fun erbe => cyrbeldfhjkm P erbe erbm erdf erdl erel erfh erhj erjk erkm)
    (fun ebbe => fork4_7 P
    (fun ereh => cyrbdfjkmleh P erbd erbh erdf ereh erel erfj erjk erkm erlm)
    (fun ebeh => piece8788 P ebab ebaj ebak ebal ebam ebbc ebbe ebbg ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebem ebfg ebgh ebgj ebgk ebgl ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erel erfh erfj erfl erfm ergm erhj erhk erjk erkl erkm erlm))
theorem piece8980 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  star1 P
    (fun erab ebab => fork0_3 P
    (fun erad => cyrabmlkjhfd P erab erad erbm erdf erfh erhj erjk erkl erlm)
    (fun ebad => piece8867 P ebab ebad ebaj ebak ebal ebam ebbc ebbg ebcd ebck ebcl ebcm ebde ebdg ebef ebek ebel ebfg ebgh ebgj ebgk ebhi ebij ebik ebil erab erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfm ergm erhj erhk erjk erkl erlm))
    (fun erbc ebbc => fork2_9 P
    (fun ercj => cyrbcjdfhklm P erbc erbm ercj erdf erdj erfh erhk erkl erlm)
    (fun ebcj => piece8902 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebel ebfg ebgh ebgj ebgk ebhi ebij ebik ebil erbc erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfm ergm erhj erhk erjk erkl erlm))
    (fun _ ebbd => cybabdckelihgj P ebab ebaj ebbd ebcd ebck ebek ebel ebgh ebgj ebhi ebil)
    (fun erbe ebbe => piece8939 P ebab ebaj ebak ebal ebam ebbc ebbe ebbg ebcd ebck ebcl ebcm ebde ebdg ebef ebek ebel ebem ebfg ebgh ebgj ebgk ebgl ebhi ebij ebik ebil erbd erbe erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfm ergm erhj erhk erjk erkl erlm)
    (fun _ ebbf => cybabfelikcdgj P ebab ebaj ebbf ebcd ebck ebdg ebef ebel ebgj ebik ebil)
    (fun erbg _ => cyrbdfhjklmg P erbd erbg erdf erfh ergm erhj erjk erkl erlm)
    (fun _ ebbh => cybabhgfedckij P ebab ebaj ebbh ebcd ebck ebde ebef ebfg ebgh ebij ebik)
    (fun erbi _ => piece8979 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebck ebcl ebcm ebde ebdg ebef ebek ebel ebem ebfg ebgh ebgj ebgk ebhi ebij ebik ebil erbd erbf erbh erbi erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfm ergm erhj erhk erjk erkl erlm)
    (fun _ ebbj => cybabjghiledck P ebab ebak ebbj ebcd ebck ebde ebel ebgh ebgj ebhi ebil)
    (fun _ ebbk => cybabkcdelihgj P ebab ebaj ebbk ebcd ebck ebde ebel ebgh ebgj ebhi ebil)
    (fun _ ebbl => cybablcdekihgj P ebab ebaj ebbl ebcd ebcl ebde ebek ebgh ebgj ebhi ebik)
    (fun _ ebbm => cybabmcdekihgj P ebab ebaj ebbm ebcd ebcm ebde ebek ebgh ebgj ebhi ebik)
theorem piece9035 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjl : P.b 9 11) (ebkl : P.b 10 11) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergl : P.r 6 11) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhm : P.r 7 12) (eril : P.r 8 11) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork5_8 P
    (fun erfi => cyrbdhjfilgm P erbd erbm erdh erfi erfj ergl ergm erhj eril)
    (fun ebfi => fork1_4 P
    (fun erbe => cyrbelgmdfhj P erbe erbj erdf erdm erel erfh ergl ergm erhj)
    (fun ebbe => piece9033 P ebab ebaf ebaj ebbc ebbe ebbl ebcd ebcf ebch ebcj ebck ebde ebef ebeh ebej ebfg ebfi ebgh ebgk ebhi ebhl ebij ebik ebjl ebkl eral erbd erbf erbh erbj erbm erdf erdh erdj erdm erfh erfj erfk erfm ergl ergm erhj erhm eril erjk erjm erkm))
theorem piece9130 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_11 P
    (fun erel => fork4_7 P
    (fun ereh => cyrbdfjkmleh P erbd erbh erdf ereh erel erfj erjk erkm erlm)
    (fun ebeh => piece9078 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebcd ebck ebcl ebcm ebde ebef ebeh ebek ebfg ebfi ebgh ebgk ebhi ebij ebik eral erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erel erfh erfj erfm erhj erhk erim erjk erkl erkm erlm))
    (fun ebel => piece9129 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbi ebcd ebck ebcl ebcm ebde ebdi ebef ebek ebel ebfg ebfi ebgh ebgk ebhi ebij ebik ebil eral erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfl erfm erhj erhk erim erjk erkl erkm erlm)
theorem piece9197 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_11 P
    (fun erel => fork4_9 P
    (fun erej => cyrbdfhkmlej P erbd erbj erdf erej erel erfh erhk erkm erlm)
    (fun ebej => piece9146 P ebab ebaj ebak ebal ebam ebbc ebcd ebcf ebch ebcj ebck ebcm ebde ebdi ebef ebej ebek ebem ebfg ebfi ebgh ebgk ebhi ebij ebik erbd erbf erbh erbl erbm ercl erdf erdh erdj erdl erdm erel erfh erfj erfm erhj erhk erim erjk erkl erkm erlm))
    (fun ebel => piece9196 P ebab ebaj ebak ebal ebam ebbc ebbi ebcd ebcf ebch ebcj ebck ebcm ebde ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgk ebhi ebij ebik ebil erbd erbf erbh erbj erbl erbm ercl erdf erdh erdj erdl erdm erfh erfj erfl erfm erhj erhk erim erjk erkl erkm erlm)
theorem piece9252 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_4 P
    (fun erbe => cyrbeldfhjkm P erbe erbm erdf erdl erel erfh erhj erjk erkm)
    (fun ebbe => fork4_9 P
    (fun erej => cyrbdfhkmlej P erbd erbj erdf erej erel erfh erhk erkm erlm)
    (fun ebej => piece9250 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebdi ebef ebej ebek ebfg ebfi ebgh ebgk ebhi ebij ebik erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erel erfh erfj erfl erfm erhj erhk erim erjk erkl erkm erlm))
theorem piece9456 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  star1 P
    (fun erab ebab => fork0_5 P
    (fun eraf => cyrabmlkjhdf P erab eraf erbm erdf erdh erhj erjk erkl erlm)
    (fun ebaf => piece9334 P ebab ebaf ebaj ebak ebal ebam ebbc ebbi ebcd ebck ebcl ebcm ebde ebdi ebef ebek ebel ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik ebil erab erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erim erjk erkl erlm))
    (fun erbc ebbc => fork2_5 P
    (fun ercf => cyrbcfdhjklm P erbc erbm ercf erdf erdh erhj erjk erkl erlm)
    (fun ebcf => piece9375 P ebab ebaj ebak ebal ebam ebbc ebbi ebcd ebcf ebck ebcl ebcm ebde ebdi ebef ebek ebel ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik ebil erbc erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erim erjk erkl erlm))
    (fun _ ebbd => cybabdckelgfij P ebab ebaj ebbd ebcd ebck ebek ebel ebfg ebfi ebgl ebij)
    (fun erbe ebbe => piece9414 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik erbd erbe erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erim erjk erkl erlm)
    (fun _ ebbf => cybabfelgkcdij P ebab ebaj ebbf ebcd ebck ebdi ebef ebel ebgk ebgl ebij)
    (fun erbg ebbg => piece9454 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebck ebcl ebcm ebde ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik ebil erbd erbf erbg erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erim erjk erkl erlm)
    (fun _ ebbh => cybabhgfekcdij P ebab ebaj ebbh ebcd ebck ebdi ebef ebek ebfg ebgh ebij)
    (fun erbi _ => cyrbdfhjklmi P erbd erbi erdf erfh erhj erim erjk erkl erlm)
    (fun _ ebbj => cybajbcdefihgk P ebaj ebak ebbc ebbj ebcd ebde ebef ebfi ebgh ebgk ebhi)
    (fun _ ebbk => cybabkcdelgfij P ebab ebaj ebbk ebcd ebck ebde ebel ebfg ebfi ebgl ebij)
    (fun _ ebbl => cybablcdekgfij P ebab ebaj ebbl ebcd ebcl ebde ebek ebfg ebfi ebgk ebij)
    (fun _ ebbm => cybabmcdefghij P ebab ebaj ebbm ebcd ebcm ebde ebef ebfg ebgh ebhi ebij)
theorem piece9503 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjl : P.b 9 11) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (eril : P.r 8 11) (erim : P.r 8 12) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork1_6 P
    (fun erbg => cyrbglimdfhj P erbg erbj erdf erdm erfh ergl erhj eril erim)
    (fun ebbg => fork3_6 P
    (fun erdg => cyrbfhjdglim P erbf erbm erdg erdj erfh ergl erhj eril erim)
    (fun ebdg => piece9501 P ebab ebaf ebah ebaj ebbc ebbe ebbg ebbl ebcd ebcf ebch ebcj ebck ebde ebdg ebef ebeh ebej ebfg ebfl ebgh ebgj ebgk ebhi ebhl ebij ebik ebjl eral erbd erbf erbm erdf erdh erdj erdk erdm erfh erfm erhj eril erim erjk erjm erkm))
theorem piece9639 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork11_12 P
    (fun erlm => fork10_11 P
    (fun erkl => piece9635 P ebab ebad ebaf ebah ebaj ebbc ebcd ebcf ebch ebcj ebck ebcm ebde ebef ebek ebel ebem ebfg ebgh ebgk ebhi ebij ebik ebim eral erbd erbf erbh erbj erbm ercl erdf erdh erdj erdm erfh erfj erfm erhj erhk erjk erkl erkm erlm)
    (fun ebkl => cybadelkcjihgf P ebad ebaf ebcj ebck ebde ebel ebfg ebgh ebhi ebij ebkl))
    (fun eblm => cybadelmcfghij P ebad ebaj ebcf ebcm ebde ebel ebfg ebgh ebhi ebij eblm)
theorem piece9701 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_4 P
    (fun erbe => cyrbdfhjkmle P erbd erbe erdf erel erfh erhj erjk erkm erlm)
    (fun ebbe => fork6_11 P
    (fun ergl => piece9653 P ebab ebad ebaf ebah ebaj ebak ebbc ebbe ebcd ebck ebcl ebcm ebde ebef ebeh ebej ebek ebem ebfg ebgh ebgk ebhi ebij ebik ebim eral erbd erbf erbh erbj erbm erdf erdh erdj erdm erel erfh erfj ergl erhj erhk erjk erkl erkm erlm)
    (fun ebgl => piece9699 P ebab ebad ebaf ebah ebaj ebak ebbc ebbe ebcd ebck ebcl ebcm ebde ebef ebeh ebej ebek ebfg ebgh ebgk ebgl ebhi ebij ebik eral erbd erbf erbh erbj erbm erdf erdh erdj erdm erel erfh erfj erfm erhj erhk erjk erkl erkm erlm))
theorem piece9753 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_6 P
    (fun erdg => cyrbdglmkjhf P erbd erbf erdg erfh ergl erhj erjk erkm erlm)
    (fun ebdg => fork6_9 P
    (fun ergj => cyrbdfhkmlgj P erbd erbj erdf erfh ergj ergl erhk erkm erlm)
    (fun ebgj => piece9751 P ebab ebad ebaf ebah ebaj ebak ebbc ebcd ebck ebcl ebcm ebde ebdg ebef ebek ebel ebem ebfg ebgh ebgj ebgk ebhi ebij ebik ebim eral erbd erbf erbh erbj erbm erdf erdh erdj erdm erfh erfj erfm ergl erhj erhk erjk erkl erkm erlm))
theorem piece9939 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star1 P
    (fun erab _ => cyrabdfhjkml P erab eral erbd erdf erfh erhj erjk erkm erlm)
    (fun erbc ebbc => fork2_7 P
    (fun erch => cyrbchdfjklm P erbc erbm erch erdf erdh erfj erjk erkl erlm)
    (fun ebch => piece9834 P ebab ebad ebaf ebah ebaj ebbc ebcd ebch ebck ebcl ebcm ebde ebef ebek ebel ebfg ebgh ebgk ebgl ebhi ebij ebik ebil eral erbc erbd erbf erbh erbj erbm erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm erhj erhk erjk erkl erkm erlm))
    (fun _ ebbd => cybabdckefglih P ebab ebah ebbd ebcd ebck ebef ebek ebfg ebgl ebhi ebil)
    (fun erbe ebbe => piece9866 P ebab ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebef ebek ebel ebfg ebgh ebgk ebgl ebhi ebij ebik ebil eral erbd erbe erbf erbh erbj erbm erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm erhj erhk erjk erkl erkm erlm)
    (fun _ ebbf => cybabfedckglih P ebab ebah ebbf ebcd ebck ebde ebef ebgk ebgl ebhi ebil)
    (fun erbg ebbg => piece9899 P ebab ebad ebaf ebah ebaj ebbc ebbg ebcd ebck ebcl ebcm ebde ebef ebek ebel ebfg ebgh ebgk ebgl ebhi ebij ebik ebil eral erbd erbf erbg erbh erbj erbm erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm erhj erhk erjk erkl erkm erlm)
    (fun _ ebbh => cybabhgfelikcd P ebab ebad ebbh ebcd ebck ebef ebel ebfg ebgh ebik ebil)
    (fun erbi ebbi => piece9938 P ebab ebad ebaf ebah ebaj ebbc ebbi ebcd ebck ebcl ebcm ebde ebef ebek ebel ebfg ebgh ebgk ebgl ebhi ebij ebik ebil eral erbd erbf erbh erbi erbj erbm erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm erhj erhk erjk erkl erkm erlm)
    (fun _ ebbj => cybabjihgfekcd P ebab ebad ebbj ebcd ebck ebef ebek ebfg ebgh ebhi ebij)
    (fun _ ebbk => cybabkcdefglih P ebab ebah ebbk ebcd ebck ebde ebef ebfg ebgl ebhi ebil)
    (fun _ ebbl => cybablcdefghij P ebab ebaj ebbl ebcd ebcl ebde ebef ebfg ebgh ebhi ebij)
    (fun _ ebbm => cybabmcdefgkih P ebab ebah ebbm ebcd ebcm ebde ebef ebfg ebgk ebhi ebik)
theorem piece10009 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_7 P
    (fun ereh => cyrbdfjkmleh P erbd erbh erdf ereh erel erfj erjk erkm erlm)
    (fun ebeh => fork1_4 P
    (fun erbe => cyrbdfhjkmle P erbd erbe erdf erel erfh erhj erjk erkm erlm)
    (fun ebbe => piece10007 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebef ebeh ebej ebek ebem ebfg ebgh ebgk ebhi ebij ebik ebim erbd erbf erbh erbj erbm ercl erdf erdh erdj erdm erel erfh erfj erfm erhj erhk erjk erkl erkm erlm))
theorem piece10064 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_6 P
    (fun erbg => cyrbdfhjkmlg P erbd erbg erdf erfh ergl erhj erjk erkm erlm)
    (fun ebbg => fork3_6 P
    (fun erdg => cyrbdglmkjhf P erbd erbf erdg erfh ergl erhj erjk erkm erlm)
    (fun ebdg => piece10062 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebcm ebde ebdg ebef ebek ebel ebem ebfg ebgh ebgj ebgk ebhi ebij ebik ebim erbd erbf erbh erbj erbm ercl erdf erdh erdj erdm erfh erfj erfm ergl erhj erhk erjk erkl erkm erlm))
theorem piece10259 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star1 P
    (fun erab ebab => fork0_7 P
    (fun erah => cyrabmlkjfdh P erab erah erbm erdf erdh erfj erjk erkl erlm)
    (fun ebah => piece10153 P ebab ebah ebaj ebak ebal ebbc ebcd ebcf ebch ebcj ebck ebcm ebde ebef ebek ebel ebfg ebgh ebgk ebgl ebhi ebij ebik ebil erab erbd erbf erbh erbj erbm ercl erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm erhj erhk erjk erkl erkm erlm))
    (fun erbc _ => cyrbclmkjhfd P erbc erbd ercl erdf erfh erhj erjk erkm erlm)
    (fun _ ebbd => cybabdcfekghij P ebab ebaj ebbd ebcd ebcf ebef ebek ebgh ebgk ebhi ebij)
    (fun erbe ebbe => piece10187 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebef ebek ebel ebem ebfg ebgh ebgk ebgl ebhi ebij ebik ebil erbd erbe erbf erbh erbj erbm ercl erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm erhj erhk erjk erkl erkm erlm)
    (fun _ ebbf => cybabfcdekghij P ebab ebaj ebbf ebcd ebcf ebde ebek ebgh ebgk ebhi ebij)
    (fun erbg ebbg => piece10220 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebcm ebde ebef ebek ebel ebem ebfg ebgh ebgk ebgl ebhi ebij ebik ebil erbd erbf erbg erbh erbj erbm ercl erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm erhj erhk erjk erkl erkm erlm)
    (fun _ ebbh => cybabhcfglekij P ebab ebaj ebbh ebcf ebch ebek ebel ebfg ebgl ebij ebik)
    (fun erbi ebbi => piece10258 P ebab ebaj ebak ebal ebam ebbc ebbi ebcd ebcf ebch ebcj ebck ebcm ebde ebef ebek ebel ebem ebfg ebgh ebgk ebgl ebhi ebij ebik ebil erbd erbf erbh erbi erbj erbm ercl erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm erhj erhk erjk erkl erkm erlm)
    (fun _ ebbj => cybabjcmihgfek P ebab ebak ebbj ebcj ebcm ebef ebek ebfg ebgh ebhi ebim)
    (fun _ ebbk => cybabkelihgfcj P ebab ebaj ebbk ebcf ebcj ebek ebel ebfg ebgh ebhi ebil)
    (fun _ ebbl => cybablefghikcj P ebab ebaj ebbl ebcj ebck ebef ebel ebfg ebgh ebhi ebik)
    (fun _ ebbm => cybabmekihgfcj P ebab ebaj ebbm ebcf ebcj ebek ebem ebfg ebgh ebhi ebik)
theorem piece10317 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_6 P
    (fun erbg => cyrbdfhjkmlg P erbd erbg erdf erfh ergl erhj erjk erkm erlm)
    (fun ebbg => fork3_6 P
    (fun erdg => cyrbdglmkjhf P erbd erbf erdg erfh ergl erhj erjk erkm erlm)
    (fun ebdg => piece10315 P ebab ebaj ebak ebal ebam ebbc ebbe ebbg ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebem ebfg ebgh ebgj ebgk ebgm ebhi ebij ebik ebim erbd erbf erbh erbj erbm erdf erdh erdj erdm erel erfh erfj erfm ergl erhj erhk erjk erkl erkm erlm))
theorem piece10497 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star1 P
    (fun erab ebab => fork0_7 P
    (fun erah => cyrabmlkjfdh P erab erah erbm erdf erdh erfj erjk erkl erlm)
    (fun ebah => piece10388 P ebab ebah ebaj ebak ebal ebbc ebbe ebcd ebck ebcl ebcm ebde ebef ebeh ebej ebek ebfg ebgh ebgk ebgl ebhi ebij ebik ebil erab erbd erbf erbh erbj erbm erdf erdh erdj erdl erdm erel erfh erfj erfk erfl erfm erhj erhk erjk erkl erkm erlm))
    (fun erbc ebbc => fork2_9 P
    (fun ercj => cyrbcjdfhklm P erbc erbm ercj erdf erdj erfh erhk erkl erlm)
    (fun ebcj => piece10423 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcj ebck ebcl ebcm ebde ebef ebeh ebej ebek ebem ebfg ebgh ebgk ebgl ebhi ebij ebik ebil erbc erbd erbf erbh erbj erbm erdf erdh erdj erdl erdm erel erfh erfj erfk erfl erfm erhj erhk erjk erkl erkm erlm))
    (fun _ ebbd => cybabdckglihej P ebab ebaj ebbd ebcd ebck ebeh ebej ebgk ebgl ebhi ebil)
    (fun erbe _ => cyrbdfhjkmle P erbd erbe erdf erel erfh erhj erjk erkm erlm)
    (fun _ ebbf => cybabfedckghij P ebab ebaj ebbf ebcd ebck ebde ebef ebgh ebgk ebhi ebij)
    (fun erbg _ => piece10457 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebef ebeh ebej ebek ebem ebfg ebgh ebgk ebgl ebgm ebhi ebij ebik ebil erbd erbf erbg erbh erbj erbm erdf erdh erdj erdl erdm erel erfh erfj erfk erfl erfm erhj erhk erjk erkl erkm erlm)
    (fun _ ebbh => cybabhefglckij P ebab ebaj ebbh ebck ebcl ebef ebeh ebfg ebgl ebij ebik)
    (fun erbi _ => piece10492 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebef ebeh ebej ebek ebem ebfg ebgh ebgk ebgl ebgm ebhi ebij ebik ebil erbd erbf erbh erbi erbj erbm erdf erdh erdj erdl erdm erel erfh erfj erfk erfl erfm erhj erhk erjk erkl erkm erlm)
    (fun _ ebbj => cybabjemihglck P ebab ebak ebbj ebck ebcl ebej ebem ebgh ebgl ebhi ebim)
    (fun _ ebbk => cybabkclghimej P ebab ebaj ebbk ebck ebcl ebej ebem ebgh ebgl ebhi ebim)
    (fun _ ebbl => cybablckghimej P ebab ebaj ebbl ebck ebcl ebej ebem ebgh ebgk ebhi ebim)
    (fun _ ebbm => cybabmckglihej P ebab ebaj ebbm ebck ebcm ebeh ebej ebgk ebgl ebhi ebil)
theorem piece10691 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star1 P
    (fun erab ebab => fork0_3 P
    (fun erad => cyrabmlkjhfd P erab erad erbm erdf erfh erhj erjk erkl erlm)
    (fun ebad => piece10581 P ebab ebad ebaj ebak ebal ebbc ebbg ebcd ebck ebcl ebcm ebde ebdg ebef ebek ebel ebfg ebgh ebgj ebgk ebhi ebij ebik ebil erab erbd erbf erbh erbj erbm erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm ergl erhj erhk erjk erkl erkm erlm))
    (fun erbc ebbc => fork2_9 P
    (fun ercj => cyrbcjdfhklm P erbc erbm ercj erdf erdj erfh erhk erkl erlm)
    (fun ebcj => piece10615 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebel ebem ebfg ebgh ebgj ebgk ebhi ebij ebik ebil erbc erbd erbf erbh erbj erbm erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm ergl erhj erhk erjk erkl erkm erlm))
    (fun _ ebbd => cybabdckelihgj P ebab ebaj ebbd ebcd ebck ebek ebel ebgh ebgj ebhi ebil)
    (fun erbe ebbe => piece10650 P ebab ebaj ebak ebal ebam ebbc ebbe ebbg ebcd ebck ebcl ebcm ebde ebdg ebef ebek ebel ebem ebfg ebgh ebgj ebgk ebgm ebhi ebij ebik ebil erbd erbe erbf erbh erbj erbm erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm ergl erhj erhk erjk erkl erkm erlm)
    (fun _ ebbf => cybabfelikcdgj P ebab ebaj ebbf ebcd ebck ebdg ebef ebel ebgj ebik ebil)
    (fun erbg _ => cyrbdfhjkmlg P erbd erbg erdf erfh ergl erhj erjk erkm erlm)
    (fun _ ebbh => cybabhgfedckij P ebab ebaj ebbh ebcd ebck ebde ebef ebfg ebgh ebij ebik)
    (fun erbi _ => piece10690 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebck ebcl ebcm ebde ebdg ebef ebek ebel ebem ebfg ebgh ebgj ebgk ebhi ebij ebik ebil erbd erbf erbh erbi erbj erbm erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm ergl erhj erhk erjk erkl erkm erlm)
    (fun _ ebbj => cybabjghiledck P ebab ebak ebbj ebcd ebck ebde ebel ebgh ebgj ebhi ebil)
    (fun _ ebbk => cybabkcdelihgj P ebab ebaj ebbk ebcd ebck ebde ebel ebgh ebgj ebhi ebil)
    (fun _ ebbl => cybablcdekihgj P ebab ebaj ebbl ebcd ebcl ebde ebek ebgh ebgj ebhi ebik)
    (fun _ ebbm => cybabmcdekihgj P ebab ebaj ebbm ebcd ebcm ebde ebek ebgh ebgj ebhi ebik)
theorem piece10851 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star1 P
    (fun erab ebab => fork0_5 P
    (fun eraf => cyrabmlkjhdf P erab eraf erbm erdf erdh erhj erjk erkl erlm)
    (fun ebaf => piece10734 P ebab ebaf ebaj ebak ebal ebbc ebbi ebcd ebck ebcl ebcm ebde ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik ebim erab erbd erbf erbh erbj erbm erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm erhj erhk eril erjk erkl erkm erlm))
    (fun erbc ebbc => fork2_5 P
    (fun ercf => cyrbcfdhjklm P erbc erbm ercf erdf erdh erhj erjk erkl erlm)
    (fun ebcf => piece10773 P ebab ebaj ebak ebal ebam ebbc ebbi ebcd ebcf ebck ebcl ebcm ebde ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik ebim erbc erbd erbf erbh erbj erbm erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm erhj erhk eril erjk erkl erkm erlm))
    (fun _ ebbd => cybabdckelgfij P ebab ebaj ebbd ebcd ebck ebek ebel ebfg ebfi ebgl ebij)
    (fun erbe ebbe => piece10810 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgk ebgl ebgm ebhi ebij ebik erbd erbe erbf erbh erbj erbm erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm erhj erhk eril erjk erkl erkm erlm)
    (fun _ ebbf => cybabfelgkcdij P ebab ebaj ebbf ebcd ebck ebdi ebef ebel ebgk ebgl ebij)
    (fun erbg ebbg => piece10850 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebck ebcl ebcm ebde ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik ebim erbd erbf erbg erbh erbj erbm erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm erhj erhk eril erjk erkl erkm erlm)
    (fun _ ebbh => cybabhgfekcdij P ebab ebaj ebbh ebcd ebck ebdi ebef ebek ebfg ebgh ebij)
    (fun erbi _ => cyrbdfhjkmli P erbd erbi erdf erfh erhj eril erjk erkm erlm)
    (fun _ ebbj => cybajbcdefihgk P ebaj ebak ebbc ebbj ebcd ebde ebef ebfi ebgh ebgk ebhi)
    (fun _ ebbk => cybabkcdelgfij P ebab ebaj ebbk ebcd ebck ebde ebel ebfg ebfi ebgl ebij)
    (fun _ ebbl => cybablcdefghij P ebab ebaj ebbl ebcd ebcl ebde ebef ebfg ebgh ebhi ebij)
    (fun _ ebbm => cybabmcdekgfij P ebab ebaj ebbm ebcd ebcm ebde ebek ebfg ebfi ebgk ebij)
theorem piece11066 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star3 P
    (fun erad _ => cyrabmlkjhfd P erab erad erbm erdf erfh erhj erjk erkl erlm)
    (fun _ ebbd => cybabdckefghij P ebab ebaj ebbd ebcd ebck ebef ebek ebfg ebgh ebhi ebij)
    (fun ercd ebcd => fork2_7 P
    (fun erch => cyrbhcdfjklm P erbh erbm ercd erch erdf erfj erjk erkl erlm)
    (fun ebch => piece10938 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebcd ebch ebck ebcl ebcm ebde ebef ebek ebel ebfg ebgh ebgk ebgl ebhi ebij ebik ebil erab erbd erbf erbh erbj erbl erbm ercd erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
    (fun erde ebde => fork4_7 P
    (fun ereh => cyrbhedfjklm P erbh erbm erde erdf ereh erfj erjk erkl erlm)
    (fun ebeh => piece10984 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebcd ebck ebcl ebcm ebde ebef ebeh ebek ebel ebfg ebgh ebgk ebgl ebhi ebij ebik ebil erab erbd erbf erbh erbj erbl erbm erde erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
    (fun _ ebdf => cybadfekclghij P ebad ebaj ebck ebcl ebdf ebef ebek ebgh ebgl ebhi ebij)
    (fun erdg ebdg => piece11021 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebcd ebck ebcl ebcm ebde ebdg ebef ebek ebel ebfg ebgh ebgk ebgl ebhi ebij ebik ebil erab erbd erbf erbh erbj erbl erbm erdf erdg erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm)
    (fun _ ebdh => cybadhgfekclij P ebad ebaj ebck ebcl ebdh ebef ebek ebfg ebgh ebij ebil)
    (fun erdi ebdi => piece11062 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebcd ebck ebcl ebcm ebde ebdi ebef ebek ebel ebfg ebgh ebgk ebgl ebhi ebij ebik ebil erab erbd erbf erbh erbj erbl erbm erdf erdh erdi erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm)
    (fun _ ebdj => cybajdckefghil P ebaj ebal ebcd ebck ebdj ebef ebek ebfg ebgh ebhi ebil)
    (fun _ ebdk => cybadkclefghij P ebad ebaj ebck ebcl ebdk ebef ebel ebfg ebgh ebhi ebij)
    (fun _ ebdl => cybadlckefghij P ebad ebaj ebck ebcl ebdl ebef ebek ebfg ebgh ebhi ebij)
    (fun _ ebdm => cybadmckefghij P ebad ebaj ebck ebcm ebdm ebef ebek ebfg ebgh ebhi ebij)
theorem piece11240 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star3 P
    (fun erad ebad => piece11105 P ebab ebad ebaj ebak ebal ebbc ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebef ebek ebel ebfg ebgh ebgk ebgl ebhi ebij ebik ebil erad erbc erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm)
    (fun _ ebbd => cybabdcfekghij P ebab ebaj ebbd ebcd ebcf ebef ebek ebgh ebgk ebhi ebij)
    (fun ercd _ => cyrbcdfhjklm P erbc erbm ercd erdf erfh erhj erjk erkl erlm)
    (fun erde ebde => fork4_9 P
    (fun erej => cyrbjedfhklm P erbj erbm erde erdf erej erfh erhk erkl erlm)
    (fun ebej => piece11159 P ebab ebaj ebak ebal ebam ebbc ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebef ebej ebek ebel ebem ebfg ebgh ebgk ebgl ebhi ebij ebik ebil erbc erbd erbf erbh erbj erbl erbm erde erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
    (fun _ ebdf => cybajihglcdfek P ebaj ebak ebcd ebcl ebdf ebef ebek ebgh ebgl ebhi ebij)
    (fun erdg ebdg => piece11198 P ebab ebaj ebak ebal ebam ebbc ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebel ebem ebfg ebgh ebgk ebhi ebij ebik ebil erbc erbd erbf erbh erbj erbl erbm erdf erdg erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm)
    (fun _ ebdh => cybakefghdcjil P ebak ebal ebcd ebcj ebdh ebef ebek ebfg ebgh ebij ebil)
    (fun erdi ebdi => piece11237 P ebab ebaj ebak ebal ebam ebbc ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdi ebef ebek ebel ebem ebfg ebgh ebgk ebgl ebhi ebij ebik erbc erbd erbf erbh erbj erbl erbm erdf erdh erdi erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm)
    (fun _ ebdj => cybajdclihgfek P ebaj ebak ebcd ebcl ebdj ebef ebek ebfg ebgh ebhi ebil)
    (fun _ ebdk => cybajihgfelcdk P ebaj ebak ebcd ebcl ebdk ebef ebel ebfg ebgh ebhi ebij)
    (fun _ ebdl => cybajihgfekcdl P ebaj ebal ebcd ebck ebdl ebef ebek ebfg ebgh ebhi ebij)
    (fun _ ebdm => cybajihgfekcdm P ebaj ebam ebcd ebck ebdm ebef ebek ebfg ebgh ebhi ebij)
theorem piece11384 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star3 P
    (fun erad ebad => piece11276 P ebab ebad ebaj ebak ebal ebbc ebbe ebcd ebck ebcl ebcm ebde ebef ebeh ebej ebek ebel ebfg ebgh ebgk ebgl ebhi ebij ebik ebil erad erbd erbe erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm)
    (fun _ ebbd => cybabdckefghij P ebab ebaj ebbd ebcd ebck ebef ebek ebfg ebgh ebhi ebij)
    (fun ercd ebcd => fork2_9 P
    (fun ercj => cyrbjcdfhklm P erbj erbm ercd ercj erdf erfh erhk erkl erlm)
    (fun ebcj => piece11308 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcj ebck ebcl ebcm ebde ebef ebeh ebej ebek ebel ebem ebfg ebgh ebgk ebgl ebhi ebij ebik ebil erbd erbe erbf erbh erbj erbl erbm ercd erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
    (fun erde _ => cyrbedfhjklm P erbe erbm erde erdf erfh erhj erjk erkl erlm)
    (fun _ ebdf => cybabcdfekghij P ebab ebaj ebbc ebcd ebdf ebef ebek ebgh ebgk ebhi ebij)
    (fun erdg ebdg => fork6_9 P
    (fun ergj => cyrbjgdfhklm P erbj erbm erdf erdg erfh ergj erhk erkl erlm)
    (fun ebgj => piece11345 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebel ebem ebfg ebgh ebgj ebgk ebhi ebij ebik ebil erbd erbe erbf erbh erbj erbl erbm erdf erdg erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
    (fun _ ebdh => cybabcdhefgkij P ebab ebaj ebbc ebcd ebdh ebef ebeh ebfg ebgk ebij ebik)
    (fun erdi ebdi => fork5_8 P
    (fun erfi => cyrbdifhjklm P erbd erbm erdi erfh erfi erhj erjk erkl erlm)
    (fun ebfi => piece11381 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebdi ebef ebeh ebej ebek ebel ebem ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik ebil erbe erbf erbh erbj erbl erbm erdf erdh erdi erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
    (fun _ ebdj => cybajdcbehilgk P ebaj ebak ebbc ebbe ebcd ebdj ebeh ebgk ebgl ebhi ebil)
    (fun _ ebdk => cybabcdkglihej P ebab ebaj ebbc ebcd ebdk ebeh ebej ebgk ebgl ebhi ebil)
    (fun _ ebdl => cybabcdlgkihej P ebab ebaj ebbc ebcd ebdl ebeh ebej ebgk ebgl ebhi ebik)
    (fun _ ebdm => cybabcdmgkihej P ebab ebaj ebbc ebcd ebdm ebeh ebej ebgk ebgm ebhi ebik)
theorem piece11523 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star3 P
    (fun erad ebad => piece11418 P ebab ebad ebaj ebak ebal ebbc ebbg ebcd ebck ebcl ebcm ebde ebdg ebef ebek ebel ebfg ebgh ebgj ebgk ebgl ebhi ebij ebik ebil erad erbd erbf erbg erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm)
    (fun _ ebbd => cybabdckefghij P ebab ebaj ebbd ebcd ebck ebef ebek ebfg ebgh ebhi ebij)
    (fun ercd ebcd => fork2_9 P
    (fun ercj => cyrbjcdfhklm P erbj erbm ercd ercj erdf erfh erhk erkl erlm)
    (fun ebcj => piece11449 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebel ebem ebfg ebgh ebgj ebgk ebhi ebij ebik ebil erbd erbf erbg erbh erbj erbl erbm ercd erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
    (fun erde ebde => fork1_4 P
    (fun erbe => cyrbedfhjklm P erbe erbm erde erdf erfh erhj erjk erkl erlm)
    (fun ebbe => piece11482 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebek ebel ebem ebfg ebgh ebgj ebgk ebhi ebij ebik ebil erbd erbf erbg erbh erbj erbl erbm erde erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
    (fun _ ebdf => cybabcdfekghij P ebab ebaj ebbc ebcd ebdf ebef ebek ebgh ebgk ebhi ebij)
    (fun erdg _ => cyrbgdfhjklm P erbg erbm erdf erdg erfh erhj erjk erkl erlm)
    (fun _ ebdh => cybabcdhgfekij P ebab ebaj ebbc ebcd ebdh ebef ebek ebfg ebgh ebij ebik)
    (fun erdi ebdi => fork5_8 P
    (fun erfi => cyrbdifhjklm P erbd erbm erdi erfh erfi erhj erjk erkl erlm)
    (fun ebfi => piece11520 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebck ebcl ebcm ebde ebdg ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebgl ebgm ebhi ebij ebik erbf erbg erbh erbj erbl erbm erdf erdh erdi erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
    (fun _ ebdj => cybajdcbghilek P ebaj ebak ebbc ebbg ebcd ebdj ebek ebel ebgh ebhi ebil)
    (fun _ ebdk => cybabcdkelihgj P ebab ebaj ebbc ebcd ebdk ebek ebel ebgh ebgj ebhi ebil)
    (fun _ ebdl => cybabcdlekihgj P ebab ebaj ebbc ebcd ebdl ebek ebel ebgh ebgj ebhi ebik)
    (fun _ ebdm => cybabcdmekihgj P ebab ebaj ebbc ebcd ebdm ebek ebem ebgh ebgj ebhi ebik)
theorem piece11670 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star3 P
    (fun erad ebad => piece11562 P ebab ebad ebaj ebak ebal ebbc ebbi ebcd ebck ebcl ebcm ebde ebdi ebef ebek ebel ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik ebil erad erbf erbh erbi erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm)
    (fun _ ebbd => cybabdckefghij P ebab ebaj ebbd ebcd ebck ebef ebek ebfg ebgh ebhi ebij)
    (fun ercd ebcd => fork2_5 P
    (fun ercf => cyrbfcdhjklm P erbf erbm ercd ercf erdh erhj erjk erkl erlm)
    (fun ebcf => piece11596 P ebab ebaj ebak ebal ebam ebbc ebbi ebcd ebcf ebck ebcl ebcm ebde ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik erbf erbh erbi erbj erbl erbm ercd erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
    (fun erde ebde => fork1_4 P
    (fun erbe => cyrbedfhjklm P erbe erbm erde erdf erfh erhj erjk erkl erlm)
    (fun ebbe => piece11630 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik ebil erbf erbh erbi erbj erbl erbm erde erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
    (fun _ ebdf => cybabcdfekghij P ebab ebaj ebbc ebcd ebdf ebef ebek ebgh ebgk ebhi ebij)
    (fun erdg ebdg => piece11667 P ebab ebaj ebak ebal ebam ebbc ebcd ebck ebcl ebcm ebde ebdg ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgk ebgl ebgm ebhi ebij ebik erbf erbh erbi erbj erbl erbm erdf erdg erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm)
    (fun _ ebdh => cybabcdhgkefij P ebab ebaj ebbc ebcd ebdh ebef ebek ebfi ebgh ebgk ebij)
    (fun erdi _ => cyrbidfhjklm P erbi erbm erdf erdi erfh erhj erjk erkl erlm)
    (fun _ ebdj => cybajdcbihgfek P ebaj ebak ebbc ebbi ebcd ebdj ebef ebek ebfg ebgh ebhi)
    (fun _ ebdk => cybabcdkefghij P ebab ebaj ebbc ebcd ebdk ebef ebek ebfg ebgh ebhi ebij)
    (fun _ ebdl => cybabcdlefghij P ebab ebaj ebbc ebcd ebdl ebef ebel ebfg ebgh ebhi ebij)
    (fun _ ebdm => cybabcdmefghij P ebab ebaj ebbc ebcd ebdm ebef ebem ebfg ebgh ebhi ebij)
theorem piece11714 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjl : P.b 9 11) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdj : P.r 3 9) (erel : P.r 4 11) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhk : P.r 7 10) (erhl : P.r 7 11) (erhm : P.r 7 12) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork6_11 P
    (fun ergl => fork8_11 P
    (fun eril => piece11712 P ebab ebbc ebcd ebck ebcm ebde ebef ebfg ebgh ebgk ebhi ebij ebik ebjl eral erbd erbf erbh erbj erbk erbm ercl erdf erdj erel erfj erfk erfl erfm ergl erhk erhl erhm eril erjk erjm erkm)
    (fun ebil => cybabcdefghilj P ebab ebaj ebbc ebcd ebde ebef ebfg ebgh ebhi ebil ebjl))
    (fun ebgl => cybabcdekihglj P ebab ebaj ebbc ebcd ebde ebek ebgh ebgl ebhi ebik ebjl)
theorem piece11751 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork6_11 P
    (fun ergl => fork8_11 P
    (fun eril => piece11749 P ebab ebbc ebcd ebck ebcm ebde ebef ebfg ebgh ebgk ebhi ebhl ebij ebik eral erbd erbf erbh erbj erbk erbl erbm ercl erdf erdh erdj erdl erdm erel erfh erfk erfl erfm ergl erhj erhk eril erjk erjm erkm)
    (fun ebil => cybabcdefghlij P ebab ebaj ebbc ebcd ebde ebef ebfg ebgh ebhl ebij ebil))
    (fun ebgl => cybabcdefglhij P ebab ebaj ebbc ebcd ebde ebef ebfg ebgl ebhi ebhl ebij)
theorem piece11783 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork6_11 P
    (fun ergl => fork8_11 P
    (fun eril => piece11781 P ebab ebbc ebcd ebck ebcm ebde ebef ebfg ebfl ebgh ebgk ebhi ebij ebik eral erbd erbf erbh erbj erbl erbm ercl erdf erdh erdl erdm erel erfh erfj erfm ergl erhj erhk erhm eril erjk erjm erkm)
    (fun ebil => cybabcdeflihgk P ebab ebak ebbc ebcd ebde ebef ebfl ebgh ebgk ebhi ebil))
    (fun ebgl => cybabcdeflghij P ebab ebaj ebbc ebcd ebde ebef ebfl ebgh ebgl ebhi ebij)
theorem piece11816 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdl : P.b 3 11) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eral : P.r 0 11) (erbf : P.r 1 5) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork6_11 P
    (fun ergl => fork8_11 P
    (fun eril => piece11814 P ebab ebaj ebak ebam ebcd ebck ebcm ebde ebef ebfg ebgh ebgk ebhi ebij ebik ebim eral erbf erbl erbm ercl erdf erdh erdj erdm erel erfh erfj ergl erhj erhk eril erjk erkm)
    (fun ebil => cybabcdlihgfek P ebab ebak ebbc ebcd ebdl ebef ebek ebfg ebgh ebhi ebil))
    (fun ebgl => cybabcdlgfekij P ebab ebaj ebbc ebcd ebdl ebef ebek ebfg ebgl ebij ebik)
theorem piece12064 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdl : P.b 3 11) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erac : P.r 0 2) (erae : P.r 0 4) (erag : P.r 0 6) (erai : P.r 0 8) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (erce : P.r 2 4) (ercg : P.r 2 6) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (ereg : P.r 4 6) (erei : P.r 4 8) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergi : P.r 6 8) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (eril : P.r 8 11) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork7_11 P
    (fun erhl => fork3_8 P
    (fun erdi => cyraceglhbdi P erac erai erbd erbh erce erdi ereg ergl erhl)
    (fun ebdi => piece11906 P ebab ebaj ebak ebam ebbc ebbl ebcd ebde ebdi ebdl ebef ebek ebfg ebfl ebgh ebgk ebhi ebij ebik erac erae erag erai erbd erbf erbh erbj erbk erbm erce ercg ercl erdf erdh ereg erei erfh ergi ergl erhl eril))
    (fun ebhl => fork9_11 P
    (fun erjl => piece11941 P ebab ebaj ebak ebam ebbc ebbl ebcd ebde ebef ebek ebfg ebfl ebgh ebgk ebgm ebhi ebhl ebij ebik ebim erac erae erag erai erbd erbf erbh erbj erbk erbm erce ercg ercl erdf erdj ereg erei erel erfh ergi ergl erhj eril erjl)
    (fun ebjl => piece12062 P ebab ebaj ebak ebbc ebbl ebcd ebck ebcm ebde ebdl ebef ebek ebfg ebfl ebgh ebgk ebhi ebhl ebij ebik ebjl erac erae erag erai erbd erbf erbh erbj erbk erbm erce ercg erdf erdh erdj erdk erdm ereg erei erfh erfj erfk erfm ergi ergl erhj erhk erhm eril erjk erjm erkm))
theorem piece12128 (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjm : P.b 9 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdj : P.r 3 9) (erem : P.r 4 12) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhk : P.r 7 10) (erhl : P.r 7 11) (erhm : P.r 7 12) (erim : P.r 8 12) (erjk : P.r 9 10) (erjl : P.r 9 11) : False :=
  fork2_11 P
    (fun ercl => cyrbdfjkhmcl P erbd erbl ercl ercm erdf erfj erhk erhm erjk)
    (fun ebcl => fork10_11 P
    (fun erkl => piece12126 P ebab ebbc ebcd ebck ebcl ebde ebef ebfg ebgh ebgk ebhi ebij ebik ebjm eram erbd erbf erbh erbj erbk erbl ercm erdf erdj erem erfj erfk erfl erfm ergm erhk erhl erhm erim erjk erjl erkl)
    (fun ebkl => cybabcdefghikl P ebab ebal ebbc ebcd ebde ebef ebfg ebgh ebhi ebik ebkl))
theorem piece12171 (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erem : P.r 4 12) (erfh : P.r 5 7) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhk : P.r 7 10) (erhl : P.r 7 11) (erim : P.r 8 12) (erjk : P.r 9 10) (erjl : P.r 9 11) (erjm : P.r 9 12) : False :=
  fork2_11 P
    (fun ercl => cyrbdfhkjmcl P erbd erbl ercl ercm erdf erfh erhk erjk erjm)
    (fun ebcl => fork10_11 P
    (fun erkl => piece12169 P ebab ebbc ebcd ebck ebcl ebde ebef ebfg ebgh ebgk ebhi ebhm ebij ebik eram erbd erbf erbh erbj erbk erbl ercm erdf erdh erem erfh erfk erfl erfm ergm erhk erhl erim erjk erjl erjm erkl)
    (fun ebkl => cybabcdefghikl P ebab ebal ebbc ebcd ebde ebef ebfg ebgh ebhi ebik ebkl))
theorem piece12222 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (ebjm : P.b 9 12) (erai : P.r 0 8) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erci : P.r 2 8) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfm : P.r 5 12) (erim : P.r 8 12) : False :=
  fork2_9 P
    (fun ercj => cyraicjbdhfm P erai eram erbd erbj erci ercj erdh erfh erfm)
    (fun ebcj => fork0_2 P
    (fun erac => piece12219 P ebab ebad ebaf ebaj ebbc ebbi ebcd ebcf ebch ebcj ebde ebdi ebef ebfg ebfi ebgh ebhi ebhm ebij ebjm erac erai erbd erbf erbh erbm erci ercm erdf erdh erdj erdk erdm erem erfh erim)
    (fun ebac => cybacbidefghmj P ebac ebaj ebbc ebbi ebde ebdi ebef ebfg ebgh ebhm ebjm))
theorem piece12258 (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erem : P.r 4 12) (erfh : P.r 5 7) (erfk : P.r 5 10) (ergm : P.r 6 12) (erhk : P.r 7 10) (erhl : P.r 7 11) (erhm : P.r 7 12) (erim : P.r 8 12) (erjk : P.r 9 10) (erjl : P.r 9 11) (erjm : P.r 9 12) : False :=
  fork2_11 P
    (fun ercl => cyrbdfhkjmcl P erbd erbl ercl ercm erdf erfh erhk erjk erjm)
    (fun ebcl => fork10_11 P
    (fun erkl => piece12256 P ebab ebbc ebcd ebck ebcl ebde ebef ebfg ebfm ebgh ebgk ebhi ebij ebik eram erbd erbf erbh erbj erbk erbl ercm erdf erdh erem erfh erfk ergm erhk erhl erhm erim erjk erjl erjm erkl)
    (fun ebkl => cybabcdefghikl P ebab ebal ebbc ebcd ebde ebef ebfg ebgh ebhi ebik ebkl))
theorem piece12296 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjm : P.b 9 12) (erai : P.r 0 8) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erci : P.r 2 8) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhm : P.r 7 12) (erim : P.r 8 12) : False :=
  fork2_7 P
    (fun erch => cyraichdfjbm P erai eram erbj erbm erch erci erdf erdh erfj)
    (fun ebch => fork2_9 P
    (fun ercj => cyraicjbdfhm P erai eram erbd erbj erci ercj erdf erfh erhm)
    (fun ebcj => piece12294 P ebab ebad ebah ebaj ebbc ebbi ebcd ebcf ebch ebcj ebde ebdi ebef ebek ebfg ebfm ebgh ebgk ebhi ebij ebjm erai erbd erbf erbh erbm erci ercm erdf erdh erdj erdk erdm erem erfh erim))
theorem piece12333 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (erai : P.r 0 8) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erci : P.r 2 8) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erim : P.r 8 12) : False :=
  fork2_7 P
    (fun erch => cyraichdfjbm P erai eram erbj erbm erch erci erdf erdh erfj)
    (fun ebch => fork0_2 P
    (fun erac => piece12330 P ebab ebad ebah ebaj ebak ebbc ebbi ebcd ebcf ebch ebck ebde ebdi ebef ebfg ebfi ebfm ebgh ebgk ebhi ebhm ebij erac erai eram erbd erbf erbh erbj erbm erci erdf erdh erdj erdk erdm erfh erim)
    (fun ebac => cybacbidefmhgk P ebac ebak ebbc ebbi ebde ebdi ebef ebfm ebgh ebgk ebhm))
theorem piece12368 (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erem : P.r 4 12) (erfh : P.r 5 7) (erfk : P.r 5 10) (ergm : P.r 6 12) (erhk : P.r 7 10) (erhl : P.r 7 11) (erhm : P.r 7 12) (erim : P.r 8 12) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  fork9_11 P
    (fun erjl => fork2_11 P
    (fun ercl => cyrbdfhkjmcl P erbd erbl ercl ercm erdf erfh erhk erjk erjm)
    (fun ebcl => piece12366 P ebab ebal ebbc ebcd ebck ebcl ebde ebdm ebef ebfg ebgh ebgk ebhi ebij ebik eram erbd erbf erbh erbj erbk erbl ercm erdf erdh erem erfh erfk ergm erhk erhl erhm erim erjk erjl erjm))
    (fun ebjl => cybabcdefghijl P ebab ebal ebbc ebcd ebde ebef ebfg ebgh ebhi ebij ebjl)
theorem piece12407 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjm : P.b 9 12) (erai : P.r 0 8) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erci : P.r 2 8) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhm : P.r 7 12) (erim : P.r 8 12) : False :=
  fork2_7 P
    (fun erch => cyraichdfjbm P erai eram erbj erbm erch erci erdf erdh erfj)
    (fun ebch => fork2_9 P
    (fun ercj => cyraicjbdfhm P erai eram erbd erbj erci ercj erdf erfh erhm)
    (fun ebcj => piece12405 P ebab ebad ebaf ebah ebaj ebbc ebbi ebcd ebcf ebch ebcj ebde ebdm ebef ebek ebfg ebfi ebgh ebgk ebhi ebij ebjm erai erbd erbf erbh erbm erci ercm erdf erdh erdj erdk erem erfm erim))
theorem piece12445 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (erai : P.r 0 8) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erci : P.r 2 8) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erim : P.r 8 12) : False :=
  fork2_7 P
    (fun erch => cyraichdfjbm P erai eram erbj erbm erch erci erdf erdh erfj)
    (fun ebch => fork0_2 P
    (fun erac => piece12442 P ebab ebad ebaf ebah ebaj ebak ebbc ebbi ebcd ebcf ebch ebde ebdm ebef ebfg ebfi ebgh ebgk ebhi ebhm ebij erac erai eram erbd erbf erbh erbj erbm erci ercm erdf erdh erdj erdk erfh erfm erim)
    (fun ebac => cybacbidmhgfek P ebac ebak ebbc ebbi ebdi ebdm ebef ebek ebfg ebgh ebhm))
theorem piece12515 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erac : P.r 0 2) (erae : P.r 0 4) (erai : P.r 0 8) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erem : P.r 4 12) (erfj : P.r 5 9) (ergi : P.r 6 8) (ergm : P.r 6 12) (erim : P.r 8 12) : False :=
  fork2_8 P
    (fun erci => fork2_7 P
    (fun erch => cyrachdfjbme P erac erae erbj erbm erch erdf erdh erem erfj)
    (fun ebch => piece12512 P ebab ebad ebaf ebah ebaj ebak ebbc ebcd ebcf ebch ebcj ebck ebde ebdg ebdi ebdm ebef ebek ebfg ebfi ebfm ebgh ebgj ebgk ebhi ebij ebik erac erae erai erbd erbf erbm erci ercm erdf erdh erdj erdk erem ergi ergm erim))
    (fun ebci => cybahgjcidmfek P ebah ebak ebci ebcj ebdi ebdm ebef ebek ebfm ebgh ebgj)
theorem piece12553 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erem : P.r 4 12) (erfh : P.r 5 7) (erfk : P.r 5 10) (ergm : P.r 6 12) (erhk : P.r 7 10) (erhl : P.r 7 11) (erhm : P.r 7 12) (erim : P.r 8 12) (erjl : P.r 9 11) (erjm : P.r 9 12) : False :=
  fork10_11 P
    (fun erkl => fork2_9 P
    (fun ercj => cyrbdfklhmcj P erbd erbj ercj ercm erdf erfk erhl erhm erkl)
    (fun ebcj => piece12551 P ebab ebaj ebak ebal ebbc ebcd ebcj ebck ebcl ebde ebef ebfg ebgh ebgk ebhi ebij ebik eram erbd erbf erbh erbj ercm erdf erdh erem erfh erfk ergm erhk erhl erhm erim erjl erjm erkl))
    (fun ebkl => cybabcdefghikl P ebab ebal ebbc ebcd ebde ebef ebfg ebgh ebhi ebik ebkl)
theorem piece12600 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjm : P.b 9 12) (erai : P.r 0 8) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erci : P.r 2 8) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfm : P.r 5 12) (erhm : P.r 7 12) (erim : P.r 8 12) : False :=
  fork2_9 P
    (fun ercj => cyraicjbdfhm P erai eram erbd erbj erci ercj erdf erfh erhm)
    (fun ebcj => fork0_2 P
    (fun erac => piece12597 P ebab ebad ebaf ebah ebaj ebbc ebbi ebbm ebcd ebcf ebch ebcj ebde ebdi ebef ebfg ebfi ebgh ebhi ebij ebjm erac erai erbd erbf erbh erbj erbk erci ercm erdf erdm erem erfh erfm erim)
    (fun ebac => cybacbmjidefgh P ebac ebah ebbc ebbm ebde ebdi ebef ebfg ebgh ebij ebjm))
theorem piece12636 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (erai : P.r 0 8) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erci : P.r 2 8) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfm : P.r 5 12) (erim : P.r 8 12) : False :=
  fork0_2 P
    (fun erac => fork2_9 P
    (fun ercj => cyracjbfhdmi P erac erai erbf erbj ercj erdh erdm erfh erim)
    (fun ebcj => piece12633 P ebab ebad ebaf ebah ebaj ebak ebbc ebbi ebbm ebcd ebcf ebch ebcj ebck ebde ebdi ebef ebfg ebfi ebgh ebgk ebhi ebhm ebij erac erai eram erbd erbf erbh erbj erbk erci ercm erdf erdm erfh erfm erim))
    (fun ebac => cybacbmhgfedij P ebac ebaj ebbc ebbm ebde ebdi ebef ebfg ebgh ebhm ebij)
theorem piece12692 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erac : P.r 0 2) (erai : P.r 0 8) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (ergm : P.r 6 12) (erim : P.r 8 12) : False :=
  fork2_6 P
    (fun ercg => fork1_6 P
    (fun erbg => cyracgbhfdmi P erac erai erbg erbh ercg erdf erdm erfh erim)
    (fun ebbg => piece12689 P ebab ebaf ebah ebbc ebbg ebbi ebbm ebcd ebcf ebch ebcj ebck ebde ebef ebek ebfi ebfm ebgh ebgk ebhi ebij ebik erac erai erbd erbf erbh erbj erbk ercg ercm erdf erdm erem ergm erim))
    (fun ebcg => cybabmfgcdekih P ebab ebah ebbm ebcd ebcg ebde ebek ebfg ebfm ebhi ebik)
theorem piece13098 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdl : P.b 3 11) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjm : P.b 9 12) (erac : P.r 0 2) (erae : P.r 0 4) (erag : P.r 0 6) (erai : P.r 0 8) (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erce : P.r 2 4) (ercg : P.r 2 6) (erci : P.r 2 8) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (ereg : P.r 4 6) (erei : P.r 4 8) (erel : P.r 4 11) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergi : P.r 6 8) (ergl : P.r 6 11) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erim : P.r 8 12) (erjk : P.r 9 10) (erlm : P.r 11 12) : False :=
  fork5_11 P
    (fun erfl => fork1_8 P
    (fun erbi => cyraceglfdbi P erac erai erbd erbi erce erdf ereg erfl ergl)
    (fun ebbi => piece12955 P ebab ebaj ebak ebbc ebbi ebbl ebcd ebde ebdm ebef ebfg ebfm ebgh ebgk ebhi ebhm ebij ebik ebjm erac erae erag erai eral erbd erbf erbh erbj erbk erce ercg ercl erdf ereg erei erel erfl ergi ergl eril erim))
    (fun ebfl => fork7_11 P
    (fun erhl => piece12986 P ebab ebaj ebak ebbc ebbl ebcd ebde ebdm ebef ebek ebfg ebgh ebgk ebhi ebhm ebij ebik ebjm erac erae erag erai eral erbd erbf erbj erbk erce ercg erci ercl erdf erdh ereg erei erel erfh ergi ergl ergm erhl)
    (fun ebhl => piece13096 P ebab ebaj ebak ebbc ebbl ebbm ebcd ebck ebde ebdl ebdm ebef ebek ebfg ebfl ebfm ebgh ebgk ebhi ebhl ebhm ebij ebik ebjm erac erae erag erai eral eram erbd erbf erbh erbj erbk erce ercg erci ercl ercm erdf erdh ereg erei erel erem erfh erfj ergi ergl ergm erhj erhk eril erim erjk erlm))
theorem piece13221 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjm : P.b 9 12) (erac : P.r 0 2) (erae : P.r 0 4) (erag : P.r 0 6) (erai : P.r 0 8) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erce : P.r 2 4) (ercg : P.r 2 6) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (ereg : P.r 4 6) (erei : P.r 4 8) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (ergi : P.r 6 8) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erim : P.r 8 12) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) : False :=
  fork2_11 P
    (fun ercl => fork10_12 P
    (fun erkm => cyraclbdfhkm P erac eram erbd erbl ercl erdf erfh erhk erkm)
    (fun ebkm => piece13143 P ebab ebaj ebak ebbc ebbm ebcd ebck ebde ebef ebfg ebgh ebhi ebhm ebij ebik ebjm ebkm erac erae erag erai eram erbd erbf erbh erbj erbk erbl ercl erdf erdh erdj erdk erdl erfh erfj erfk erhj erhk erhl erjk erjl erkl))
    (fun ebcl => piece13220 P ebab ebaj ebak ebbc ebbm ebcd ebck ebcl ebde ebdm ebef ebek ebfg ebfm ebgh ebgk ebhi ebhm ebij ebik ebjm erac erae erag erai erbd erbf erbh erbj erbk erbl erce ercg erdf erdh erdj erdk erdl ereg erei erfh erfj erfk erfl ergi ergm erhj erhk erhl erim erjk erjl erkl)
theorem piece13486 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfk : P.b 5 10) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (ebij : P.b 8 9) (eram : P.r 0 12) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbj : P.r 1 9) (erdg : P.r 3 6) (erdi : P.r 3 8) (ereg : P.r 4 6) (erej : P.r 4 9) (erek : P.r 4 10) (ergi : P.r 6 8) (erik : P.r 8 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  fork2_12 P
    (fun ercm => fork5_12 P
    (fun erfm => piece13483 P ebab ebaj ebak ebbc ebcd ebck ebde ebef ebfg ebfk ebgh ebgm ebhi ebhk ebij eram erbd erbe erbg erbi erbj ercm erdg erdi ereg erej erek erfm ergi erik erim erjk erjm)
    (fun ebfm => cybabcdefmghij P ebab ebaj ebbc ebcd ebde ebef ebfm ebgh ebgm ebhi ebij))
    (fun ebcm => cybajihgmcdefk P ebaj ebak ebcd ebcm ebde ebef ebfk ebgh ebgm ebhi ebij)
theorem piece13523 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfk : P.b 5 10) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (ebij : P.b 8 9) (eram : P.r 0 12) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbj : P.r 1 9) (ercm : P.r 2 12) (erdg : P.r 3 6) (erdi : P.r 3 8) (ereg : P.r 4 6) (erej : P.r 4 9) (erek : P.r 4 10) (erfm : P.r 5 12) (ergi : P.r 6 8) (erhm : P.r 7 12) (erik : P.r 8 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  fork1_7 P
    (fun erbh => cyrbdgejkimh P erbd erbh erdg ereg erej erhm erik erim erjk)
    (fun ebbh => fork4_8 P
    (fun erei => piece13521 P ebab ebaj ebbc ebbm ebcd ebck ebde ebef ebfg ebgh ebhi ebhk ebij eram erbd erbe erbg erbi erbj ercm erdg erdi ereg erei erej erek erfm ergi erhm erik erjk erjm)
    (fun ebei => cybabhgfkcdeij P ebab ebaj ebbh ebcd ebck ebde ebei ebfg ebfk ebgh ebij))
theorem piece15305 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erek : P.r 4 10) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) : False :=
  fork7_12 P
    (fun erhm => fork9_12 P
    (fun erjm => piece15242 P ebab ebaj ebak ebbc ebcd ebck ebde ebef ebfg ebgh ebgk ebhi ebij ebik erbd erbf erbh erbj erbk erbm erdh erdj erdk erek erfh erfj erfk erhj erhk erhm erjk erjm)
    (fun ebjm => fork0_12 P
    (fun eram => fork2_12 P
    (fun ercm => fork4_12 P
    (fun erem => fork6_12 P
    (fun ergm => fork8_12 P
    (fun erim => fork2_9 P
    (fun ercj => cyrbdhfkemcj P erbd erbj ercj ercm erdh erek erem erfh erfk)
    (fun ebcj => fork6_9 P
    (fun ergj => cyrbdhfkemgj P erbd erbj erdh erek erem erfh erfk ergj ergm)
    (fun ebgj => fork2_7 P
    (fun erch => cyrbdjfkemch P erbd erbh erch ercm erdj erek erem erfj erfk)
    (fun ebch => fork0_7 P
    (fun erah => cyrahbdjfkem P erah eram erbd erbh erdj erek erem erfj erfk)
    (fun ebah => fork1_8 P
    (fun erbi => cyrbimekdhfj P erbi erbj erdh erdk erek erem erfh erfj erim)
    (fun ebbi => fork3_8 P
    (fun erdi => cyrbdimekjhf P erbd erbf erdi erek erem erfh erhj erim erjk)
    (fun ebdi => fork0_3 P
    (fun erad => cyradbfhjkem P erad eram erbd erbf erek erem erfh erhj erjk)
    (fun ebad => fork5_8 P
    (fun erfi => cyrbdhjkemif P erbd erbf erdh erek erem erfi erhj erim erjk)
    (fun ebfi => fork4_8 P
    (fun erei => cyrbdhfjkeim P erbd erbm erdh erei erek erfh erfj erim erjk)
    (fun ebei => fork5_12 P
    (fun erfm => fork4_6 P
    (fun ereg => cyrbdhjfmgek P erbd erbk erdh ereg erek erfj erfm ergm erhj)
    (fun ebeg => star1 P
    (fun erab _ => cyrabdhfjkem P erab eram erbd erdh erek erem erfh erfj erjk)
    (fun erbc _ => cyrbcmekjfhd P erbc erbd ercm erdh erek erem erfh erfj erjk)
    (fun _ ebbd => cybabdefikgjch P ebab ebah ebbd ebch ebcj ebde ebef ebfi ebgj ebgk ebik)
    (fun erbe ebbe => star3 P
    (fun erad _ => cyradbekfjhm P erad eram erbd erbe erek erfj erfk erhj erhm)
    (fun _ ebbd => cybadbefikgjch P ebad ebah ebbd ebbe ebch ebcj ebef ebfi ebgj ebgk ebik)
    (fun ercd _ => cyrbdcmhjfke P erbd erbe ercd ercm erek erfj erfk erhj erhm)
    (fun erde ebde => bad3_4_1 P ebbe ebde erbe erde)
    (fun _ ebdf => cybadfebikgjch P ebad ebah ebbe ebbi ebch ebcj ebdf ebef ebgj ebgk ebik)
    (fun erdg _ => cyrbdgmhjfke P erbd erbe erdg erek erfj erfk ergm erhj erhm)
    (fun _ ebdh => cybahdcbefgjik P ebah ebak ebbc ebbe ebcd ebdh ebef ebfg ebgj ebij ebik)
    (fun erdi _ => cyrbdimhjfke P erbd erbe erdi erek erfj erfk erhj erhm erim)
    (fun _ ebdj => cybabefghikcjd P ebab ebad ebbe ebcj ebck ebdj ebef ebfg ebgh ebhi ebik)
    (fun _ ebdk => cybajihgfebcdk P ebaj ebak ebbc ebbe ebcd ebdk ebef ebfg ebgh ebhi ebij)
    (fun erdl ebdl => fork11_12 P
    (fun erlm => cyrbdlmhjfke P erbd erbe erdl erek erfj erfk erhj erhm erlm)
    (fun eblm => cybabefghcdlmj P ebab ebaj ebbe ebcd ebch ebdl ebef ebfg ebgh ebjm eblm))
    (fun _ ebdm => cybahifgebcdmj P ebah ebaj ebbc ebbe ebcd ebdm ebeg ebfg ebfi ebhi ebjm))
    (fun _ ebbf => cybabfedikgjch P ebab ebah ebbf ebch ebcj ebde ebdi ebef ebgj ebgk ebik)
    (fun erbg _ => cyrbdhfjkemg P erbd erbg erdh erek erem erfh erfj ergm erjk)
    (fun _ ebbh => cybabhckijgfed P ebab ebad ebbh ebch ebck ebde ebef ebfg ebgj ebij ebik)
    (fun erbi _ => cyrbdhfjkemi P erbd erbi erdh erek erem erfh erfj erim erjk)
    (fun _ ebbj => cybabjckihgfed P ebab ebad ebbj ebcj ebck ebde ebef ebfg ebgh ebhi ebik)
    (fun _ ebbk => cybabkcjihgfed P ebab ebad ebbk ebcj ebck ebde ebef ebfg ebgh ebhi ebij)
    (fun erbl ebbl => fork11_12 P
    (fun erlm => cyrbdhfjkeml P erbd erbl erdh erek erem erfh erfj erjk erlm)
    (fun eblm => cybadefghcblmj P ebad ebaj ebbc ebbl ebch ebde ebef ebfg ebgh ebjm eblm))
    (fun _ ebbm => cybabmjchifged P ebab ebad ebbm ebch ebcj ebde ebeg ebfg ebfi ebhi ebjm)))
    (fun ebfm => cybabcdeihgfmj P ebab ebaj ebbc ebcd ebde ebei ebfg ebfm ebgh ebhi ebjm)))))))))))
    (fun ebim => cybabcdefghimj P ebab ebaj ebbc ebcd ebde ebef ebfg ebgh ebhi ebim ebjm))
    (fun ebgm => cybabcdefgmjik P ebab ebak ebbc ebcd ebde ebef ebfg ebgm ebij ebik ebjm))
    (fun ebem => cybabckihgfemj P ebab ebaj ebbc ebck ebef ebem ebfg ebgh ebhi ebik ebjm))
    (fun ebcm => cybajmcdefghik P ebaj ebak ebcd ebcm ebde ebef ebfg ebgh ebhi ebik ebjm))
    (fun ebam => cybabcdefghijm P ebab ebam ebbc ebcd ebde ebef ebfg ebgh ebhi ebij ebjm)))
    (fun ebhm => fork0_12 P
    (fun eram => fork2_12 P
    (fun ercm => fork4_12 P
    (fun erem => fork6_12 P
    (fun ergm => fork8_12 P
    (fun erim => fork1_8 P
    (fun erbi => cyrbimekdhfj P erbi erbj erdh erdk erek erem erfh erfj erim)
    (fun ebbi => fork1_6 P
    (fun erbg => cyrbgmekdhfj P erbg erbj erdh erdk erek erem erfh erfj ergm)
    (fun ebbg => fork6_9 P
    (fun ergj => cyrbdhfkemgj P erbd erbj erdh erek erem erfh erfk ergj ergm)
    (fun ebgj => fork2_9 P
    (fun ercj => cyrbdhfkemcj P erbd erbj ercj ercm erdh erek erem erfh erfk)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbdjfkemch P erbd erbh erch ercm erdj erek erem erfj erfk)
    (fun ebch => fork0_7 P
    (fun erah => cyrahbdjfkem P erah eram erbd erbh erdj erek erem erfj erfk)
    (fun ebah => fork3_6 P
    (fun erdg => cyrbdgmekfhj P erbd erbj erdg erek erem erfh erfk ergm erhj)
    (fun ebdg => fork3_8 P
    (fun erdi => cyrbdimekfhj P erbd erbj erdi erek erem erfh erfk erhj erim)
    (fun ebdi => fork0_3 P
    (fun erad => cyradbfhjkem P erad eram erbd erbf erek erem erfh erhj erjk)
    (fun ebad => fork5_8 P
    (fun erfi => cyrbfimekdhj P erbf erbj erdh erdk erek erem erfi erhj erim)
    (fun ebfi => fork2_5 P
    (fun ercf => cyrbdhjkemcf P erbd erbf ercf ercm erdh erek erem erhj erjk)
    (fun ebcf => fork4_8 P
    (fun erei => cyrbdhfjkeim P erbd erbm erdh erei erek erfh erfj erim erjk)
    (fun ebei => fork9_12 P
    (fun erjm => fork4_6 P
    (fun ereg => cyrbdhfjmgek P erbd erbk erdh ereg erek erfh erfj ergm erjm)
    (fun ebeg => star1 P
    (fun erab _ => cyrabdhfjkem P erab eram erbd erdh erek erem erfh erfj erjk)
    (fun erbc _ => cyrbcmekjfhd P erbc erbd ercm erdh erek erem erfh erfj erjk)
    (fun _ ebbd => cybabdefikgjch P ebab ebah ebbd ebch ebcj ebde ebef ebfi ebgj ebgk ebik)
    (fun erbe ebbe => star3 P
    (fun erad _ => cyradbekfhjm P erad eram erbd erbe erek erfh erfk erhj erjm)
    (fun _ ebbd => cybadbefikgjch P ebad ebah ebbd ebbe ebch ebcj ebef ebfi ebgj ebgk ebik)
    (fun ercd _ => cyrbdcmjhfke P erbd erbe ercd ercm erek erfh erfk erhj erjm)
    (fun erde ebde => bad3_4_1 P ebbe ebde erbe erde)
    (fun _ ebdf => cybadfebikgjch P ebad ebah ebbe ebbi ebch ebcj ebdf ebef ebgj ebgk ebik)
    (fun erdg _ => cyrbdgmjhfke P erbd erbe erdg erek erfh erfk ergm erhj erjm)
    (fun _ ebdh => cybabefgjikchd P ebab ebad ebbe ebch ebck ebdh ebef ebfg ebgj ebij ebik)
    (fun erdi _ => cyrbdimjhfke P erbd erbe erdi erek erfh erfk erhj erim erjm)
    (fun _ ebdj => cybajdcbefghik P ebaj ebak ebbc ebbe ebcd ebdj ebef ebfg ebgh ebhi ebik)
    (fun _ ebdk => cybajihgfebcdk P ebaj ebak ebbc ebbe ebcd ebdk ebef ebfg ebgh ebhi ebij)
    (fun erdl ebdl => fork11_12 P
    (fun erlm => cyrbdlmjhfke P erbd erbe erdl erek erfh erfk erhj erjm erlm)
    (fun eblm => cybabefgjcdlmh P ebab ebah ebbe ebcd ebcj ebdl ebef ebfg ebgj ebhm eblm))
    (fun _ ebdm => cybahmdcbegfij P ebah ebaj ebbc ebbe ebcd ebdm ebeg ebfg ebfi ebhm ebij))
    (fun _ ebbf => cybabfedikgjch P ebab ebah ebbf ebch ebcj ebde ebdi ebef ebgj ebgk ebik)
    (fun erbg _ => cyrbdhfjkemg P erbd erbg erdh erek erem erfh erfj ergm erjk)
    (fun _ ebbh => cybabhckijgfed P ebab ebad ebbh ebch ebck ebde ebef ebfg ebgj ebij ebik)
    (fun erbi _ => cyrbdhfjkemi P erbd erbi erdh erek erem erfh erfj erim erjk)
    (fun _ ebbj => cybabjckihgfed P ebab ebad ebbj ebcj ebck ebde ebef ebfg ebgh ebhi ebik)
    (fun _ ebbk => cybabkcjihgfed P ebab ebad ebbk ebcj ebck ebde ebef ebfg ebgh ebhi ebij)
    (fun erbl ebbl => fork11_12 P
    (fun erlm => cyrbdhfjkeml P erbd erbl erdh erek erem erfh erfj erjk erlm)
    (fun eblm => cybadefgjcblmh P ebad ebah ebbc ebbl ebcj ebde ebef ebfg ebgj ebhm eblm))
    (fun _ ebbm => cybabmhcjifged P ebab ebad ebbm ebch ebcj ebde ebeg ebfg ebfi ebhm ebij)))
    (fun ebjm => cybabgdeifcjmh P ebab ebah ebbg ebcf ebcj ebde ebdg ebei ebfi ebhm ebjm))))))))))))))
    (fun ebim => cybabcdefghmij P ebab ebaj ebbc ebcd ebde ebef ebfg ebgh ebhm ebij ebim))
    (fun ebgm => cybabcdefgmhij P ebab ebaj ebbc ebcd ebde ebef ebfg ebgm ebhi ebhm ebij))
    (fun ebem => cybabcdemhgkij P ebab ebaj ebbc ebcd ebde ebem ebgh ebgk ebhm ebij ebik))
    (fun ebcm => cybajihmcdefgk P ebaj ebak ebcd ebcm ebde ebef ebfg ebgk ebhi ebhm ebij))
    (fun ebam => cybajikcdefghm P ebaj ebam ebcd ebck ebde ebef ebfg ebgh ebhm ebij ebik))
end WildCycles.Ring.G10
