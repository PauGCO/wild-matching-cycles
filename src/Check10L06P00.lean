import Check10L02P00
import Check10L02P01
import Check10L02P02
import Check10L03P00
import Check10L03P01
import Check10L03P02
import Check10L03P03
import Check10L04P00
import Check10L04P01
import Check10L05P00
import Check10L05P01
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Ring.G10
variable (P : Panel 10)
theorem piece3305 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergk : P.r 6 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  fork5_12 P
    (fun erfm => fork7_12 P
    (fun erhm => piece3217 P ebab ebaj ebak ebbc ebcd ebck ebde ebef ebek ebfg ebgh ebhi ebij ebik erbd erbf erbh erbj erbk erbm erdf erdh erdj erdk erdm erfj erfk erfm ergk erhj erhk erhm erjk erjm)
    (fun ebhm => fork0_12 P
    (fun eram => fork2_12 P
    (fun ercm => fork6_12 P
    (fun ergm => fork8_12 P
    (fun erim => fork2_9 P
    (fun ercj => cyrbfdhkgmcj P erbf erbj ercj ercm erdf erdh ergk ergm erhk)
    (fun ebcj => fork1_8 P
    (fun erbi => cyrbdfjhkgmi P erbd erbi erdf erfj ergk ergm erhj erhk erim)
    (fun ebbi => fork5_8 P
    (fun erfi => cyrbdhjkgmif P erbd erbf erdh erfi ergk ergm erhj erim erjk)
    (fun ebfi => fork4_12 P
    (fun erem => fork4_9 P
    (fun erej => cyrbfdhkgmej P erbf erbj erdf erdh erej erem ergk ergm erhk)
    (fun ebej => fork1_4 P
    (fun erbe => cyrbdfjhkgme P erbd erbe erdf erem erfj ergk ergm erhj erhk)
    (fun ebbe => fork2_7 P
    (fun erch => cyrbdfjkgmch P erbd erbh erch ercm erdf erfj ergk ergm erjk)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbdhjkgmcf P erbd erbf ercf ercm erdh ergk ergm erhj erjk)
    (fun ebcf => fork0_5 P
    (fun eraf => cyrafbdhjkgm P eraf eram erbd erbf erdh ergk ergm erhj erjk)
    (fun ebaf => fork0_3 P
    (fun erad => cyradbfjhkgm P erad eram erbd erbf erfj ergk ergm erhj erhk)
    (fun ebad => fork6_8 P
    (fun ergi => cyrbdhjfmigk P erbd erbk erdh erfj erfm ergi ergk erhj erim)
    (fun ebgi => fork0_6 P
    (fun erag => cyragkbdhjfm P erag eram erbd erbk erdh erfj erfm ergk erhj)
    (fun ebag => star1 P
    (fun erab _ => cyrabdfjhkgm P erab eram erbd erdf erfj ergk ergm erhj erhk)
    (fun erbc _ => cyrbcmgkhjfd P erbc erbd ercm erdf erfj ergk ergm erhj erhk)
    (fun _ ebbd => cybabdcjekihgf P ebab ebaf ebbd ebcd ebcj ebej ebek ebfg ebgh ebhi ebik)
    (fun erbe _ => cyrbdfjhkgme P erbd erbe erdf erem erfj ergk ergm erhj erhk)
    (fun _ ebbf => cybabfghikejcd P ebab ebad ebbf ebcd ebcj ebej ebek ebfg ebgh ebhi ebik)
    (fun erbg ebbg => fork5_7 P
    (fun erfh => star3 P
    (fun erad _ => cyradbfhjkgm P erad eram erbd erbf erfh ergk ergm erhj erjk)
    (fun _ ebbd => cybadbcjekihgf P ebad ebaf ebbc ebbd ebcj ebej ebek ebfg ebgh ebhi ebik)
    (fun ercd _ => cyrbdcmgkjhf P erbd erbf ercd ercm erfh ergk ergm erhj erjk)
    (fun erde _ => cyrbdemgkjhf P erbd erbf erde erem erfh ergk ergm erhj erjk)
    (fun _ ebdf => cybabghikejcfd P ebab ebad ebbg ebcf ebcj ebdf ebej ebek ebgh ebhi ebik)
    (fun erdg ebdg => bad3_6_1 P ebbg ebdg erbg erdg)
    (fun _ ebdh => cybabcjekifghd P ebab ebad ebbc ebcj ebdh ebej ebek ebfg ebfi ebgh ebik)
    (fun erdi _ => cyrbdimgkjhf P erbd erbf erdi erfh ergk ergm erhj erim erjk)
    (fun _ ebdj => cybabefghikcjd P ebab ebad ebbe ebcj ebck ebdj ebef ebfg ebgh ebhi ebik)
    (fun _ ebdk => cybabefghijckd P ebab ebad ebbe ebcj ebck ebdk ebef ebfg ebgh ebhi ebij)
    (fun erdl ebdl => fork11_12 P
    (fun erlm => cyrbdlmgkjhf P erbd erbf erdl erfh ergk ergm erhj erjk erlm)
    (fun eblm => cybadlmhcbefig P ebad ebag ebbc ebbe ebch ebdl ebef ebfi ebgi ebhm eblm))
    (fun _ ebdm => cybabefgijchmd P ebab ebad ebbe ebch ebcj ebdm ebef ebfg ebgi ebhm ebij))
    (fun ebfh => cybafhgbcdejik P ebaf ebak ebbc ebbg ebcd ebde ebej ebfh ebgh ebij ebik))
    (fun _ ebbh => cybabhgfikejcd P ebab ebad ebbh ebcd ebcj ebej ebek ebfg ebfi ebgh ebik)
    (fun erbi _ => cyrbdfjhkgmi P erbd erbi erdf erfj ergk ergm erhj erhk erim)
    (fun _ ebbj => cybabjckihgfed P ebab ebad ebbj ebcj ebck ebde ebef ebfg ebgh ebhi ebik)
    (fun _ ebbk => cybabkcjihgfed P ebab ebad ebbk ebcj ebck ebde ebef ebfg ebgh ebhi ebij)
    (fun erbl ebbl => fork11_12 P
    (fun erlm => cyrbdfjhkgml P erbd erbl erdf erfj ergk ergm erhj erhk erlm)
    (fun eblm => cybablmhcdefig P ebab ebag ebbl ebcd ebch ebde ebef ebfi ebgi ebhm eblm))
    (fun _ ebbm => cybabmhcjigfed P ebab ebad ebbm ebch ebcj ebde ebef ebfg ebgi ebhm ebij))))))))))
    (fun ebem => cybabifghmedcj P ebab ebaj ebbi ebcd ebcj ebde ebem ebfg ebfi ebgh ebhm)))))
    (fun ebim => cybabcdefghmij P ebab ebaj ebbc ebcd ebde ebef ebfg ebgh ebhm ebij ebim))
    (fun ebgm => cybabcdefgmhij P ebab ebaj ebbc ebcd ebde ebef ebfg ebgm ebhi ebhm ebij))
    (fun ebcm => cybabcmhgfekij P ebab ebaj ebbc ebcm ebef ebek ebfg ebgh ebhm ebij ebik))
    (fun ebam => cybajikcdefghm P ebaj ebam ebcd ebck ebde ebef ebfg ebgh ebhm ebij ebik)))
    (fun ebfm => fork0_12 P
    (fun eram => fork2_12 P
    (fun ercm => fork4_12 P
    (fun erem => fork6_12 P
    (fun ergm => fork2_9 P
    (fun ercj => cyrbfdhkgmcj P erbf erbj ercj ercm erdf erdh ergk ergm erhk)
    (fun ebcj => fork4_9 P
    (fun erej => cyrbfdhkgmej P erbf erbj erdf erdh erej erem ergk ergm erhk)
    (fun ebej => fork1_4 P
    (fun erbe => cyrbemgkdfjh P erbe erbh erdf erdk erem erfj ergk ergm erhj)
    (fun ebbe => fork4_7 P
    (fun ereh => cyrbdfjkgmeh P erbd erbh erdf ereh erem erfj ergk ergm erjk)
    (fun ebeh => fork8_12 P
    (fun erim => fork1_8 P
    (fun erbi => cyrbdfjhkgmi P erbd erbi erdf erfj ergk ergm erhj erhk erim)
    (fun ebbi => fork5_8 P
    (fun erfi => cyrbdhjkgmif P erbd erbf erdh erfi ergk ergm erhj erim erjk)
    (fun ebfi => fork2_5 P
    (fun ercf => cyrbdhjkgmcf P erbd erbf ercf ercm erdh ergk ergm erhj erjk)
    (fun ebcf => fork2_7 P
    (fun erch => cyrbdfjkgmch P erbd erbh erch ercm erdf erfj ergk ergm erjk)
    (fun ebch => fork0_5 P
    (fun eraf => cyrafbdhjkgm P eraf eram erbd erbf erdh ergk ergm erhj erjk)
    (fun ebaf => fork0_3 P
    (fun erad => cyradbfjhkgm P erad eram erbd erbf erfj ergk ergm erhj erhk)
    (fun ebad => fork0_7 P
    (fun erah => cyrahbdfjkgm P erah eram erbd erbh erdf erfj ergk ergm erjk)
    (fun ebah => fork6_8 P
    (fun ergi => cyrbfdhjmigk P erbf erbk erdf erdh ergi ergk erhj erim erjm)
    (fun ebgi => fork7_12 P
    (fun erhm => fork4_6 P
    (fun ereg => cyrbdfjhmegk P erbd erbk erdf ereg erem erfj ergk erhj erhm)
    (fun ebeg => star1 P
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
    (fun _ ebdf => cybabcjekihgfd P ebab ebad ebbc ebcj ebdf ebej ebek ebfg ebgh ebhi ebik)
    (fun erdg ebdg => bad3_6_1 P ebbg ebdg erbg erdg)
    (fun _ ebdh => cybabgfikejchd P ebab ebad ebbg ebch ebcj ebdh ebej ebek ebfg ebfi ebik)
    (fun erdi _ => cyrbdimgkjhf P erbd erbf erdi erfh ergk ergm erhj erim erjk)
    (fun _ ebdj => cybabefghikcjd P ebab ebad ebbe ebcj ebck ebdj ebef ebfg ebgh ebhi ebik)
    (fun _ ebdk => cybabefghijckd P ebab ebad ebbe ebcj ebck ebdk ebef ebfg ebgh ebhi ebij)
    (fun erdl ebdl => fork11_12 P
    (fun erlm => cyrbdlmgkjhf P erbd erbf erdl erfh ergk ergm erhj erjk erlm)
    (fun eblm => cybadlmfcbegih P ebad ebah ebbc ebbe ebcf ebdl ebeg ebfm ebgi ebhi eblm))
    (fun _ ebdm => cybabeghijcfmd P ebab ebad ebbe ebcf ebcj ebdm ebeg ebfm ebgh ebhi ebij))
    (fun ebfh => cybadcjekibgfh P ebad ebah ebbg ebbi ebcd ebcj ebej ebek ebfg ebfh ebik))
    (fun _ ebbh => cybabhgfikejcd P ebab ebad ebbh ebcd ebcj ebej ebek ebfg ebfi ebgh ebik)
    (fun erbi _ => cyrbdfjhkgmi P erbd erbi erdf erfj ergk ergm erhj erhk erim)
    (fun _ ebbj => cybabjckihgfed P ebab ebad ebbj ebcj ebck ebde ebef ebfg ebgh ebhi ebik)
    (fun _ ebbk => cybabkcjihgfed P ebab ebad ebbk ebcj ebck ebde ebef ebfg ebgh ebhi ebij)
    (fun erbl ebbl => fork11_12 P
    (fun erlm => cyrbdfjhkgml P erbd erbl erdf erfj ergk ergm erhj erhk erlm)
    (fun eblm => cybablmfcdegih P ebab ebah ebbl ebcd ebcf ebde ebeg ebfm ebgi ebhi eblm))
    (fun _ ebbm => cybabmfcjihged P ebab ebad ebbm ebcf ebcj ebde ebeg ebfm ebgh ebhi ebij)))
    (fun ebhm => cybabcdejighmf P ebab ebaf ebbc ebcd ebde ebej ebfm ebgh ebgi ebhm ebij))))))))))
    (fun ebim => cybabcdehgfmij P ebab ebaj ebbc ebcd ebde ebeh ebfg ebfm ebgh ebij ebim))))))
    (fun ebgm => cybabcdefmghij P ebab ebaj ebbc ebcd ebde ebef ebfm ebgh ebgm ebhi ebij))
    (fun ebem => cybabcdemfghij P ebab ebaj ebbc ebcd ebde ebem ebfg ebfm ebgh ebhi ebij))
    (fun ebcm => cybajihgfmcdek P ebaj ebak ebcd ebcm ebde ebek ebfg ebfm ebgh ebhi ebij))
    (fun ebam => cybabcdekihgfm P ebab ebam ebbc ebcd ebde ebek ebfg ebfm ebgh ebhi ebik))
theorem piece3513 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (ebij : P.b 8 9) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbj : P.r 1 9) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdg : P.r 3 6) (erem : P.r 4 12) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergj : P.r 6 9) (ergk : P.r 6 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork4_8 P
    (fun erei => cyrbdfkgjmei P erbd erbi erdf erei erem erfk ergj ergk erjm)
    (fun ebei => fork7_12 P
    (fun erhm => piece3510 P ebab ebad ebaj ebbc ebbe ebcd ebck ebde ebdm ebef ebei ebfg ebgh ebhi ebhk ebij eram erbd erbf erbg erbi erbj ercm erdf erdg erem erfi ergj ergk erhm erik erjk erjm erkm)
    (fun ebhm => cybabcdmhgfeij P ebab ebaj ebbc ebcd ebdm ebef ebei ebfg ebgh ebhm ebij))
theorem piece3550 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebei : P.b 4 8) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (ebij : P.b 8 9) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbj : P.r 1 9) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdg : P.r 3 6) (erem : P.r 4 12) (erfi : P.r 5 8) (ergj : P.r 6 9) (ergk : P.r 6 10) (erhm : P.r 7 12) (erik : P.r 8 10) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  fork5_9 P
    (fun erfj => fork1_7 P
    (fun erbh => cyrbdfikgjmh P erbd erbh erdf erfi ergj ergk erhm erik erjm)
    (fun ebbh => piece3547 P ebab ebaj ebbc ebbe ebbh ebbm ebcd ebck ebde ebef ebei ebfg ebgh ebhi ebhk ebij eram erbd erbf erbg erbi erbj ercm erdf erdg erem erfi erfj ergj ergk erhm erik erjk erjm))
    (fun ebfj => cybabcdeijfghk P ebab ebak ebbc ebcd ebde ebei ebfg ebfj ebgh ebhk ebij)
theorem piece3677 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (erhm : P.r 7 12) (erik : P.r 8 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  fork2_12 P
    (fun ercm => fork2_5 P
    (fun ercf => cyrbfcmikjdh P erbf erbh ercf ercm erdh erdj erik erim erjk)
    (fun ebcf => piece3640 P ebab ebad ebaf ebah ebai ebaj ebak ebbc ebcd ebcf ebck ebde ebef ebek ebfg ebgh ebgk ebhi ebij eram erbd erbf erbh erbj erbk erbm ercm erdf erdh erdj erdk erdm erfh erfj erfk erfm erhk erhm erik erim erjk erjm))
    (fun ebcm => piece3676 P ebab ebad ebaf ebah ebai ebaj ebbc ebcd ebck ebcm ebde ebef ebek ebfg ebgh ebgk ebhi ebij eram erbd erbf erbh erbj erbk erbm erdf erdh erdj erdm erfh erfj erhk erhm erik erim erjk erjm)
theorem piece3718 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkm : P.r 10 12) : False :=
  fork2_11 P
    (fun ercl => cyrbdfhjkmcl P erbd erbl ercl ercm erdf erfh erhj erjk erkm)
    (fun ebcl => fork11_12 P
    (fun erlm => piece3715 P ebab ebaj ebal ebbc ebcd ebck ebcl ebde ebef ebfg ebgh ebgm ebhi ebij ebil ebim eram erbd erbf erbh erbj erbl erbm ercm erdf erdh erem erfh erfj erfk erhj erhk erik erjk erjl erkm erlm)
    (fun eblm => cybabcdefgmlij P ebab ebaj ebbc ebcd ebde ebef ebfg ebgm ebij ebil eblm))
theorem piece3745 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkm : P.r 10 12) : False :=
  fork6_11 P
    (fun ergl => cyrbdfhjkmgl P erbd erbl erdf erfh ergl ergm erhj erjk erkm)
    (fun ebgl => fork11_12 P
    (fun erlm => piece3743 P ebab ebaj ebak ebal ebbc ebcd ebck ebcl ebde ebef ebek ebem ebfg ebgh ebgk ebhi ebij ebil ebim eram erbd erbf erbh erbj erbl erbm ercm erdf erdh erfh erfj erfk ergm erhj erhk erik erjk erjl erkm erlm)
    (fun eblm => cybabcdemlghij P ebab ebaj ebbc ebcd ebde ebem ebgh ebgl ebhi ebij eblm))
theorem piece3789 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyrafbdhjklm P eraf eram erbd erbf erdh erhj erjk erkl erlm)
    (fun ebaf => fork2_5 P
    (fun ercf => cyrbdhjklmcf P erbd erbf ercf ercm erdh erhj erjk erkl erlm)
    (fun ebcf => piece3787 P ebab ebaf ebaj ebak ebal ebbc ebcd ebcf ebck ebcl ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebil ebim eram erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdk erdl erdm erfh erfj erfk erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece3816 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkm : P.r 10 12) : False :=
  fork4_11 P
    (fun erel => cyrbdfhjkmel P erbd erbl erdf erel erem erfh erhj erjk erkm)
    (fun ebel => fork11_12 P
    (fun erlm => piece3814 P ebab ebaj ebak ebal ebbc ebcd ebck ebcm ebde ebef ebek ebfg ebgh ebhi ebij ebil ebim eram erbd erbf erbh erbj erbl erbm erdf erdh erem erfh erfj erfk ergm erhj erhk erik erjk erjl erkm erlm)
    (fun eblm => cybabcmlefghij P ebab ebaj ebbc ebcm ebef ebel ebfg ebgh ebhi ebij eblm))
theorem piece3850 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyrahbdfjklm P erah eram erbd erbh erdf erfj erjk erkl erlm)
    (fun ebah => fork4_7 P
    (fun ereh => cyrbdfjklmeh P erbd erbh erdf ereh erem erfj erjk erkl erlm)
    (fun ebeh => piece3848 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebcd ebck ebcm ebde ebef ebeh ebek ebel ebfg ebfi ebgh ebgk ebgm ebhi ebij ebil ebim eram erbd erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erem erfh erfj erfk erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece3882 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_6 P
    (fun erbg => cyrbdfhjklmg P erbd erbg erdf erfh ergm erhj erjk erkl erlm)
    (fun ebbg => fork3_6 P
    (fun erdg => cyrbdgmlkjhf P erbd erbf erdg erfh ergm erhj erjk erkl erlm)
    (fun ebdg => piece3880 P ebab ebaj ebak ebal ebbc ebbg ebcd ebck ebcm ebde ebdg ebdi ebef ebek ebem ebfg ebfi ebgh ebgk ebhi ebij ebil ebim eram erbd erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk ergm erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece4021 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_11 P
    (fun ergl => fork3_6 P
    (fun erdg => cyrbfhjkmdgl P erbf erbl erdg erdm erfh ergl erhj erjk erkm)
    (fun ebdg => piece3947 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebcd ebck ebcl ebcm ebde ebdg ebef ebek ebel ebem ebfg ebgh ebgk ebhi ebij ebil ebim eram erbd erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfl erfm ergl erhj erhk erik erjk erjl erkl erkm erlm))
    (fun ebgl => piece4020 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbi ebcd ebck ebcl ebcm ebde ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgk ebgl ebhi ebij ebil ebim eram erbd erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfm erhj erhk erik erjk erjl erkl erkm erlm)
theorem piece4097 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkm : P.r 10 12) : False :=
  fork11_12 P
    (fun erlm => fork10_11 P
    (fun erkl => piece4095 P ebab ebaj ebak ebam ebbc ebcd ebck ebcl ebde ebef ebel ebfg ebgh ebhi ebij ebil erbd erbf erbh erbj erbk erbl erbm ercm erdf erdh erem erfh erfj erfk erfm ergm erhj erhk erik erjk erjl erkl erkm erlm)
    (fun ebkl => cybabclkefghij P ebab ebaj ebbc ebcl ebef ebek ebfg ebgh ebhi ebij ebkl))
    (fun eblm => cybabcdefghilm P ebab ebam ebbc ebcd ebde ebef ebfg ebgh ebhi ebil eblm)
theorem piece4138 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_5 P
    (fun ercf => cyrbdhjklmcf P erbd erbf ercf ercm erdh erhj erjk erkl erlm)
    (fun ebcf => fork2_9 P
    (fun ercj => cyrbdfhklmcj P erbd erbj ercj ercm erdf erfh erhk erkl erlm)
    (fun ebcj => piece4136 P ebab ebaj ebak ebam ebbc ebcd ebcf ebcj ebck ebcl ebde ebdi ebef ebek ebel ebfg ebfi ebgh ebgk ebgm ebhi ebij ebil ebim erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdk erdl erdm erem erfh erfj erfk erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece4167 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbdfhklmgj P erbd erbj erdf erfh ergj ergm erhk erkl erlm)
    (fun ebgj => fork2_9 P
    (fun ercj => cyrbdfhklmcj P erbd erbj ercj ercm erdf erfh erhk erkl erlm)
    (fun ebcj => piece4165 P ebab ebaj ebak ebam ebbc ebbg ebcd ebcj ebck ebcl ebde ebdg ebdi ebef ebek ebem ebfg ebfi ebgh ebgj ebgk ebgl ebhi ebij ebil ebim erbd erbf erbh erbl erbm ercm erdf erdh erdj erdk erdl erdm erfh erfj erfk ergm erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece4295 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_11 P
    (fun ergl => fork6_9 P
    (fun ergj => cyrbdfhkmlgj P erbd erbj erdf erfh ergj ergl erhk erkm erlm)
    (fun ebgj => piece4224 P ebab ebaj ebak ebal ebam ebbc ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebgm ebhi ebij ebil ebim erbd erbf erbh erbl erbm ercm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfl erfm ergl erhj erhk erik erjk erjl erkl erkm erlm))
    (fun ebgl => piece4294 P ebab ebaj ebak ebal ebam ebbc ebbi ebcd ebcf ebch ebcj ebck ebcl ebde ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgk ebgl ebhi ebij ebil ebim erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfm erhj erhk erik erjk erjl erkl erkm erlm)
theorem piece4362 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbdfhklmgj P erbd erbj erdf erfh ergj ergm erhk erkl erlm)
    (fun ebgj => fork1_4 P
    (fun erbe => cyrbdfhjklme P erbd erbe erdf erem erfh erhj erjk erkl erlm)
    (fun ebbe => piece4360 P ebab ebaj ebak ebam ebbc ebbe ebcd ebck ebcm ebde ebdg ebef ebek ebel ebfg ebfi ebgh ebgj ebhi ebij ebil ebim erbd erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erem erfh erfj erfk ergm erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece4489 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_11 P
    (fun ercl => fork2_9 P
    (fun ercj => cyrbdfhkmlcj P erbd erbj ercj ercl erdf erfh erhk erkm erlm)
    (fun ebcj => piece4412 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcj ebck ebcm ebde ebdi ebef ebeh ebej ebek ebfg ebfi ebgh ebgk ebgm ebhi ebij ebil ebim erbd erbf erbh erbl erbm ercl erdf erdh erdj erdk erdl erdm erem erfh erfj erfk erfl erfm erhj erhk erik erjk erjl erkl erkm erlm))
    (fun ebcl => fork6_11 P
    (fun ergl => piece4428 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebef ebeh ebej ebek ebfg ebfi ebgh ebhi ebij ebil erbd erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erem erfh erfj erfk erfl erfm ergl erhj erhk erik erjk erjl erkl erkm erlm)
    (fun ebgl => piece4487 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebdi ebef ebeh ebej ebek ebfg ebfi ebgh ebgk ebgl ebhi ebij ebil erbd erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erem erfh erfj erfk erfm erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece4607 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_11 P
    (fun erel => fork1_4 P
    (fun erbe => cyrbeldfhjkm P erbe erbm erdf erdl erel erfh erhj erjk erkm)
    (fun ebbe => piece4564 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebek ebfg ebfi ebgh ebgj ebhi ebij ebil erbd erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erel erfh erfj erfk erfl erfm ergm erhj erhk erik erjk erjl erkl erkm erlm))
    (fun ebel => piece4606 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebck ebcl ebcm ebde ebdg ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebgl ebhi ebij ebil ebim erbd erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfm ergm erhj erhk erik erjk erjl erkl erkm erlm)
theorem piece4730 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_11 P
    (fun ergl => fork3_6 P
    (fun erdg => cyrbdglmkjhf P erbd erbf erdg erfh ergl erhj erjk erkm erlm)
    (fun ebdg => piece4691 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebcd ebck ebcl ebcm ebde ebdg ebef ebek ebel ebem ebfg ebgh ebgk ebhi ebij ebil ebim eral erbd erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk ergl erhj erhk erik erjk erjl erkm erlm))
    (fun ebgl => piece4729 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbi ebcd ebck ebcl ebcm ebde ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgk ebgl ebhi ebij ebil ebim eral erbd erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfl erfm erhj erhk erik erjk erjl erkl erkm erlm)
theorem piece4811 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_11 P
    (fun ergl => fork6_9 P
    (fun ergj => cyrbdfhkmlgj P erbd erbj erdf erfh ergj ergl erhk erkm erlm)
    (fun ebgj => piece4764 P ebab ebaj ebak ebal ebam ebbc ebcd ebcf ebch ebcj ebck ebcm ebde ebef ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebgm ebhi ebij ebil ebim erbd erbf erbh erbl erbm ercl erdf erdh erdj erdk erdl erdm erfh erfj erfk ergl erhj erhk erik erjk erjl erkm erlm))
    (fun ebgl => piece4810 P ebab ebaj ebak ebal ebam ebbc ebbi ebcd ebcf ebch ebcj ebck ebcm ebde ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgk ebgl ebhi ebij ebil ebim erbd erbf erbh erbj erbl erbm ercl erdf erdh erdj erdk erdl erdm erfh erfj erfk erfl erfm erhj erhk erik erjk erjl erkl erkm erlm)
theorem piece4870 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_7 P
    (fun ereh => cyrbdfjkmleh P erbd erbh erdf ereh erel erfj erjk erkm erlm)
    (fun ebeh => fork6_11 P
    (fun ergl => piece4828 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebef ebeh ebej ebek ebfg ebfi ebgh ebhi ebij ebil erbd erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erel erfh erfj erfk ergl erhj erhk erik erjk erjl erkm erlm)
    (fun ebgl => piece4868 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebdi ebef ebeh ebej ebek ebfg ebfi ebgh ebgk ebgl ebgm ebhi ebij ebil erbd erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erel erfh erfj erfk erfl erfm erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece4914 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_6 P
    (fun erdg => cyrbfhjkmdgl P erbf erbl erdg erdm erfh ergl erhj erjk erkm)
    (fun ebdg => fork6_9 P
    (fun ergj => cyrbdfhkmlgj P erbd erbj erdf erfh ergj ergl erhk erkm erlm)
    (fun ebgj => piece4912 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebck ebcl ebcm ebde ebdg ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebgm ebhi ebij ebil ebim erbd erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfl erfm ergl erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece4985 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_3 P
    (fun erad => cyrablmkjhfd P erab erad erbl erdf erfh erhj erjk erkm erlm)
    (fun ebad => fork0_7 P
    (fun erah => cyrablmkjfdh P erab erah erbl erdf erdh erfj erjk erkm erlm)
    (fun ebah => piece4983 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbi ebcd ebck ebcl ebcm ebde ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgk ebgl ebhi ebij ebil ebim erab erbd erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfm erhj erhk erhl erik erjk erjl erkl erkm erlm))
theorem piece5041 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbcjdfhkml P erbc erbl ercj erdf erdj erfh erhk erkm erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbchdfjkml P erbc erbl erch erdf erdh erfj erjk erkm erlm)
    (fun ebch => piece5039 P ebab ebaj ebak ebal ebam ebbc ebbi ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgk ebgl ebhi ebij ebil ebim erbc erbd erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfm erhj erhk erhl erik erjk erjl erkl erkm erlm))
theorem piece5084 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbejdfhkml P erbe erbl erdf erdj erej erfh erhk erkm erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbehdfjkml P erbe erbl erdf erdh ereh erfj erjk erkm erlm)
    (fun ebeh => piece5082 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebdi ebef ebeh ebej ebek ebel ebem ebfg ebfi ebgh ebgk ebgl ebgm ebhi ebij ebil erbd erbe erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfm erhj erhk erhl erik erjk erjl erkl erkm erlm))
theorem piece5127 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_6 P
    (fun erdg => cyrbfhjkmldg P erbf erbg erdg erdl erfh erhj erjk erkm erlm)
    (fun ebdg => fork6_9 P
    (fun ergj => cyrbgjdfhkml P erbg erbl erdf erdj erfh ergj erhk erkm erlm)
    (fun ebgj => piece5125 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebck ebcl ebcm ebde ebdg ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebgl ebhi ebij ebil ebim erbd erbf erbg erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfm erhj erhk erhl erik erjk erjl erkl erkm erlm))
theorem piece5202 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbg : P.b 1 6) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebim : P.b 8 12) (ebjl : P.b 9 11) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfk : P.r 5 10) (erhj : P.r 7 9) (erik : P.r 8 10) (eril : P.r 8 11) (erjk : P.r 9 10) : False :=
  fork0_3 P
    (fun erad => cyradbfhjkil P erad eral erbd erbf erfh erhj erik eril erjk)
    (fun ebad => fork0_6 P
    (fun erag => piece5199 P ebab ebad ebaf ebah ebaj ebbc ebbe ebbg ebbl ebcd ebcf ebch ebcj ebcm ebde ebdg ebef ebeh ebej ebfg ebfl ebgh ebgj ebgm ebhi ebhl ebij ebim ebjl erag eral erbd erbf erbk erdf erdh erdj erdk erdm erfh erfk erhj erik erjk)
    (fun ebag => cybagbcdeflhij P ebag ebaj ebbc ebbg ebcd ebde ebef ebfl ebhi ebhl ebij))
theorem piece5267 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjm : P.b 9 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erik : P.r 8 10) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  fork2_5 P
    (fun ercf => cyrbfcmikjdh P erbf erbh ercf ercm erdh erdj erik erim erjk)
    (fun ebcf => fork0_3 P
    (fun erad => cyradbhfjkim P erad eram erbd erbh erfh erfj erik erim erjk)
    (fun ebad => piece5265 P ebab ebad ebaf ebak ebbc ebcd ebcf ebck ebde ebef ebek ebfg ebgh ebgk ebhi ebij ebjm eram erbd erbf erbh erbj erbk ercm erdf erdh erdj erem erfh erfj erhk erhm erik erim erjk))
theorem piece5301 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhk : P.r 7 10) (erik : P.r 8 10) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  fork0_12 P
    (fun eram => fork0_3 P
    (fun erad => cyradbhfjkim P erad eram erbd erbh erfh erfj erik erim erjk)
    (fun ebad => piece5298 P ebab ebad ebaj ebbc ebbe ebbg ebcd ebck ebde ebdg ebef ebek ebfg ebgh ebgj ebgk ebhi ebhm ebij eram erbd erbf erbh erbj erbk ercm erdf erdh erdj erem erfh erfj erfm ergm erhk erik erim erjk))
    (fun ebam => cybabcdefgjihm P ebab ebam ebbc ebcd ebde ebef ebfg ebgj ebhi ebhm ebij)
theorem piece5335 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erhk : P.r 7 10) (erik : P.r 8 10) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  fork2_5 P
    (fun ercf => cyrbfcmikjdh P erbf erbh ercf ercm erdh erdj erik erim erjk)
    (fun ebcf => fork6_9 P
    (fun ergj => cyrbdfhkimgj P erbd erbj erdf erfh ergj ergm erhk erik erim)
    (fun ebgj => piece5333 P ebab ebad ebaf ebaj ebbc ebbe ebbg ebcd ebcf ebck ebde ebdg ebef ebek ebfg ebfm ebgh ebgj ebgk ebhi ebij eram erbd erbf erbh erbj erbk ercm erdf erdh erdj erdm erem erfh erfj ergm erhk erik erim erjk))
theorem piece5380 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erhk : P.r 7 10) (erik : P.r 8 10) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  fork4_9 P
    (fun erej => cyrbdfhkimej P erbd erbj erdf erej erem erfh erhk erik erim)
    (fun ebej => fork2_9 P
    (fun ercj => cyrbdfhkimcj P erbd erbj ercj ercm erdf erfh erhk erik erim)
    (fun ebcj => piece5378 P ebab ebad ebaj ebbc ebbe ebbg ebcd ebcj ebck ebde ebdg ebdm ebef ebej ebek ebfg ebgh ebgj ebgk ebhi ebij eram erbd erbf erbh erbj erbk erbm ercm erdf erdh erdj erdk erem erfh erfj ergm erik erim erjk))
theorem piece5438 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbg : P.b 1 6) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (erae : P.r 0 4) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbk : P.r 1 10) (ercg : P.r 2 6) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (ereg : P.r 4 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erik : P.r 8 10) (erjk : P.r 9 10) : False :=
  fork2_4 P
    (fun erce => fork0_2 P
    (fun erac => piece5436 P ebab ebad ebaf ebah ebaj ebbc ebbe ebbg ebbm ebcd ebcf ebch ebcj ebde ebdg ebdm ebef ebeh ebej ebek ebfg ebgh ebgj ebgk ebhi ebij erac erae eram erbd erbf erbk erce ercg ercm erdf erdh erdj erdk ereg erfh erfj erhj erik erjk)
    (fun ebac => cybacbmdefghij P ebac ebaj ebbc ebbm ebde ebdm ebef ebfg ebgh ebhi ebij))
    (fun ebce => cybadmbecjihgf P ebad ebaf ebbe ebbm ebce ebcj ebdm ebfg ebgh ebhi ebij)
theorem piece5498 (ebab : P.b 0 1) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erem : P.r 4 12) (erfh : P.r 5 7) (erfk : P.r 5 10) (ergm : P.r 6 12) (erhk : P.r 7 10) (erhl : P.r 7 11) (erhm : P.r 7 12) (erim : P.r 8 12) (erjl : P.r 9 11) (erjm : P.r 9 12) (erkl : P.r 10 11) : False :=
  fork2_9 P
    (fun ercj => cyrbdfklhmcj P erbd erbj ercj ercm erdf erfk erhl erhm erkl)
    (fun ebcj => fork4_9 P
    (fun erej => cyrbdfklhmej P erbd erbj erdf erej erem erfk erhl erhm erkl)
    (fun ebej => piece5496 P ebab ebcd ebcj ebck ebcl ebde ebef ebej ebfg ebgh ebgk ebhi ebij ebik eram erbd erbf erbh erbj ercm erdf erdh erem erfh erfk ergm erhk erhl erhm erim erjl erjm erkl))
theorem piece5560 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbg : P.b 1 6) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjl : P.b 9 11) (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (ergl : P.r 6 11) (erhj : P.r 7 9) (eril : P.r 8 11) (erim : P.r 8 12) (erjm : P.r 9 12) : False :=
  fork3_8 P
    (fun erdi => cyralidbfhjm P eral eram erbd erbf erdi erfh erhj eril erjm)
    (fun ebdi => fork3_6 P
    (fun erdg => cyralgdbfhjm P eral eram erbd erbf erdg erfh ergl erhj erjm)
    (fun ebdg => piece5558 P ebab ebaf ebaj ebbc ebbe ebbg ebbi ebcd ebcf ebch ebcj ebde ebdg ebdi ebef ebeh ebej ebfg ebfi ebgh ebgj ebgk ebhi ebhl ebij ebik ebjl eral erbd erbf erbk erbm ercl ercm erdf erdh erdj erdm erfh erhj erim erjm))
theorem piece5597 (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) : False :=
  fork11_12 P
    (fun erlm => fork10_11 P
    (fun erkl => piece5594 P ebab ebbc ebcd ebck ebcl ebde ebef ebfg ebgh ebhi ebij ebik ebim eram erbd erbf erbh erbj erbm ercm erdf erdh erem erfh erfj ergm erhj erhk erjk erkl erlm)
    (fun ebkl => cybabcdefghikl P ebab ebal ebbc ebcd ebde ebef ebfg ebgh ebhi ebik ebkl))
    (fun eblm => cybabcdefghiml P ebab ebal ebbc ebcd ebde ebef ebfg ebgh ebhi ebim eblm)
theorem piece5653 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbdfjklmch P erbd erbh erch ercm erdf erfj erjk erkl erlm)
    (fun ebch => fork4_7 P
    (fun ereh => cyrbdfjklmeh P erbd erbh erdf ereh erem erfj erjk erkl erlm)
    (fun ebeh => piece5651 P ebab ebaj ebak ebal ebbc ebcd ebch ebcj ebck ebcl ebde ebef ebeh ebfg ebgh ebgk ebgm ebhi ebij ebik eram erbd erbf erbh erbm ercm erdf erdh erdj erdm erem erfh erhj erhk erjk erkl erlm))
theorem piece5684 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork6_11 P
    (fun ergl => cyrbdfhjkmgl P erbd erbl erdf erfh ergl ergm erhj erjk erkm)
    (fun ebgl => fork11_12 P
    (fun erlm => piece5682 P ebab ebaj ebak ebal ebbc ebcd ebck ebcl ebde ebef ebek ebem ebfg ebgh ebgk ebhi ebij ebik eram erbd erbf erbh erbj erbm ercm erdf erdh erfh erfj ergm erhj erhk erim erjk erlm)
    (fun eblm => cybabcdemlghij P ebab ebaj ebbc ebcd ebde ebem ebgh ebgl ebhi ebij eblm))
theorem piece5717 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbdfhklmgj P erbd erbj erdf erfh ergj ergm erhk erkl erlm)
    (fun ebgj => fork2_7 P
    (fun erch => cyrbdfjklmch P erbd erbh erch ercm erdf erfj erjk erkl erlm)
    (fun ebch => piece5715 P ebab ebaj ebal ebbc ebcd ebch ebcj ebck ebcl ebde ebef ebek ebem ebfg ebgh ebgj ebgk ebhi ebij ebik ebim eram erbd erbf erbh erbm ercm erdf erdh erdj erdm erfh erfj ergm erhj erhk erjk erkl erlm))
theorem piece5759 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbdfhklmcj P erbd erbj ercj ercm erdf erfh erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbdfjklmch P erbd erbh erch ercm erdf erfj erjk erkl erlm)
    (fun ebch => piece5757 P ebab ebaj ebal ebbc ebcd ebch ebcj ebck ebcl ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebik eram erbd erbf erbh erbm ercm erdf erdh erdj erdm erfh erfj erhj erhk erim erjk erkl erlm))
theorem piece5888 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_11 P
    (fun ergl => fork6_9 P
    (fun ergj => cyrbdfhkmlgj P erbd erbj erdf erfh ergj ergl erhk erkm erlm)
    (fun ebgj => piece5793 P ebab ebad ebaf ebah ebaj ebal ebbc ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebek ebel ebem ebfg ebgh ebgj ebgk ebhi ebij ebik eram erbd erbf erbh erbl erbm ercm erdf erdh erdj erdl erdm erfh erfj erfl ergl erhj erhk erjk erkl erkm erlm))
    (fun ebgl => fork8_11 P
    (fun eril => piece5805 P ebab ebad ebaf ebah ebaj ebal ebbc ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebek ebel ebem ebfg ebgh ebgk ebgl ebhi ebij ebik ebim eram erbd erbf erbh erbm ercm erdf erdh erdj erdl erdm erfh erfl erhj erhk eril erjk erkl erkm erlm)
    (fun ebil => piece5886 P ebab ebad ebaf ebah ebaj ebbc ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebek ebel ebem ebfg ebgh ebgk ebgl ebhi ebij ebik ebil eram erbd erbf erbh erbj erbm ercm erdf erdh erdj erdm erfh erfj erfm erhj erhk erjk erkl erlm))
theorem piece5927 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_6 P
    (fun erdg => cyrbdgmlkjhf P erbd erbf erdg erfh ergm erhj erjk erkl erlm)
    (fun ebdg => fork0_7 P
    (fun erah => cyrahbdfjklm P erah eram erbd erbh erdf erfj erjk erkl erlm)
    (fun ebah => piece5925 P ebab ebah ebaj ebak ebal ebbc ebbe ebcd ebck ebcm ebde ebdg ebef ebeh ebej ebek ebel ebfg ebgh ebgj ebhi ebij ebik eram erbd erbf erbh erbm erdf erdh erdj erdl erdm erem erfh erfj ergm erhj erhk erjk erkl erkm erlm))
theorem piece5969 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork5_8 P
    (fun erfi => cyrbdhjklmif P erbd erbf erdh erfi erhj erim erjk erkl erlm)
    (fun ebfi => fork0_7 P
    (fun erah => cyrahbdfjklm P erah eram erbd erbh erdf erfj erjk erkl erlm)
    (fun ebah => piece5967 P ebab ebah ebaj ebak ebal ebbc ebbe ebcd ebck ebcm ebde ebef ebeh ebej ebek ebel ebfg ebfi ebgh ebgk ebhi ebij ebik eram erbd erbf erbh erbm erdf erdh erdj erdl erdm erem erfh erfj erhj erhk erim erjk erkl erkm erlm))
theorem piece6070 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork8_11 P
    (fun eril => fork5_8 P
    (fun erfi => cyrbdhjkmfil P erbd erbl erdh erfi erfm erhj eril erjk erkm)
    (fun ebfi => piece6015 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebck ebcl ebcm ebde ebef ebeh ebej ebek ebfg ebfi ebgh ebgk ebhi ebij ebik eram erbd erbf erbh erbm erdf erdh erdj erdl erdm erem erfh erfj erfl erhj erhk eril erjk erkl erkm erlm))
    (fun ebil => piece6069 P ebab ebad ebaf ebah ebaj ebak ebbc ebbe ebcd ebck ebcl ebcm ebde ebef ebeh ebej ebek ebfg ebgh ebgk ebgl ebhi ebij ebik ebil eram erbd erbf erbh erbj erbm erdf erdh erdj erdm erem erfh erfj erfm erhj erhk erjk erkl erlm)
theorem piece6105 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_6 P
    (fun erdg => cyrbdgmlkjhf P erbd erbf erdg erfh ergm erhj erjk erkl erlm)
    (fun ebdg => fork3_8 P
    (fun erdi => cyrbdimlkjhf P erbd erbf erdi erfh erhj erim erjk erkl erlm)
    (fun ebdi => piece6103 P ebab ebaj ebak ebal ebbc ebbg ebcd ebck ebcm ebde ebdg ebdi ebef ebek ebem ebfg ebgh ebgj ebgk ebhi ebij ebik eram erbd erbf erbh erbm erdf erdh erdj erdl erdm erfh erfj ergm erhj erhk erim erjk erkl erkm erlm))
theorem piece6202 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_11 P
    (fun erel => fork4_9 P
    (fun erej => cyrbdfhkmlej P erbd erbj erdf erej erel erfh erhk erkm erlm)
    (fun ebej => piece6151 P ebab ebad ebaf ebah ebaj ebal ebbc ebcd ebck ebcl ebcm ebde ebdg ebef ebej ebek ebem ebfg ebgh ebgj ebgk ebhi ebij ebik ebim eram erbd erbf erbh erbm erdf erdh erdj erdl erdm erel erfh erfj erfl ergm erhj erhk erjk erkl erkm erlm))
    (fun ebel => fork8_11 P
    (fun eril => piece6162 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbg ebcd ebck ebcl ebcm ebde ebdg ebef ebek ebel ebem ebfg ebgh ebgj ebgk ebhi ebij ebik ebim eram erbd erbf erbh erbm erdf erdh erdj erdl erdm erfh erfj erfl ergm erhj erhk eril erjk erkl erkm erlm)
    (fun ebil => piece6200 P ebab ebad ebaf ebah ebaj ebak ebbc ebbg ebcd ebck ebcl ebcm ebde ebdg ebef ebek ebel ebfg ebgh ebgj ebgk ebhi ebij ebik ebil eram erbd erbf erbh erbj erbm erdf erdh erdj erdm erfh erfj erfm ergm erhj erhk erjk erkl erlm))
theorem piece6301 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_11 P
    (fun ergl => fork3_6 P
    (fun erdg => cyrbfhjkmdgl P erbf erbl erdg erdm erfh ergl erhj erjk erkm)
    (fun ebdg => piece6254 P ebab ebad ebaf ebah ebaj ebal ebbc ebcd ebck ebcl ebcm ebde ebdg ebef ebek ebel ebfg ebgh ebgk ebhi ebij ebik ebil eram erbd erbf erbh erbj erbm erdf erdh erdj erdl erdm erfh erfj erfl ergl erhj erhk erim erjk erkl erkm erlm))
    (fun ebgl => piece6300 P ebab ebad ebaf ebah ebaj ebbc ebbi ebcd ebck ebcl ebcm ebde ebdi ebef ebek ebel ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik ebil eram erbd erbf erbh erbj erbm erdf erdh erdj erdm erfh erfj erfm erhj erhk erim erjk erkl erlm)
theorem piece6409 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_11 P
    (fun ergl => fork6_9 P
    (fun ergj => cyrbdfhkmlgj P erbd erbj erdf erfh ergj ergl erhk erkm erlm)
    (fun ebgj => piece6359 P ebab ebad ebaf ebah ebaj ebal ebbc ebcd ebcf ebch ebcj ebck ebcm ebde ebef ebek ebel ebfg ebgh ebgj ebgk ebhi ebij ebik eram erbd erbf erbh erbl erbm ercl erdf erdh erdj erdl erdm erfh erfj erfm ergl erhj erhk erjk erkl erkm erlm))
    (fun ebgl => fork8_11 P
    (fun eril => piece6372 P ebab ebad ebaf ebah ebaj ebal ebbc ebcd ebcf ebch ebcj ebck ebcm ebde ebef ebek ebel ebem ebfg ebgh ebgk ebgl ebhi ebij ebik ebim eram erbd erbf erbh erbl erbm ercl erdf erdh erdj erdl erdm erfh erfm erhj erhk eril erjk erkl erkm erlm)
    (fun ebil => piece6407 P ebab ebad ebaf ebah ebaj ebal ebbc ebcd ebcf ebch ebcj ebck ebcm ebde ebef ebek ebel ebfg ebgh ebgk ebgl ebhi ebij ebik ebil eram erbd erbf erbh erbj erbl erbm ercl erdf erdh erdj erdl erdm erfh erfj erfl erfm erhj erhk erjk erkl erkm erlm))
theorem piece6475 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork8_11 P
    (fun eril => fork5_8 P
    (fun erfi => cyrbdhjkmlif P erbd erbf erdh erfi erhj eril erjk erkm erlm)
    (fun ebfi => piece6440 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebck ebcm ebde ebef ebeh ebej ebek ebfg ebfi ebgh ebgk ebhi ebij ebik eram erbd erbf erbh erbl erbm erdf erdh erdj erdl erdm erel erfh erfj erfm erhj erhk eril erjk erkl erkm erlm))
    (fun ebil => piece6474 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebck ebcl ebcm ebde ebef ebeh ebej ebek ebfg ebgh ebgk ebgl ebhi ebij ebik ebil eram erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erel erfh erfj erfl erfm erhj erhk erjk erkl erkm erlm)
theorem piece6527 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_6 P
    (fun erbg => cyrbgldfhjkm P erbg erbm erdf erdl erfh ergl erhj erjk erkm)
    (fun ebbg => fork8_11 P
    (fun eril => piece6489 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbg ebcd ebck ebcl ebcm ebde ebdg ebef ebek ebel ebem ebfg ebgh ebgj ebgk ebhi ebij ebik ebim eram erbd erbf erbh erbl erbm erdf erdh erdj erdl erdm erfh erfj erfm ergl erhj erhk eril erjk erkl erkm erlm)
    (fun ebil => piece6525 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbg ebcd ebck ebcl ebcm ebde ebdg ebef ebek ebel ebfg ebgh ebgj ebgk ebhi ebij ebik ebil eram erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfl erfm ergl erhj erhk erjk erkl erkm erlm))
theorem piece6568 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork5_8 P
    (fun erfi => cyrbdhjkmfil P erbd erbl erdh erfi erfm erhj eril erjk erkm)
    (fun ebfi => fork1_8 P
    (fun erbi => cyrbildfhjkm P erbi erbm erdf erdl erfh erhj eril erjk erkm)
    (fun ebbi => piece6566 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbi ebcd ebck ebcl ebcm ebde ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik ebim eram erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfl erfm erhj erhk eril erjk erkl erkm erlm))
theorem piece6623 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eram : P.r 0 12) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork2_5 P
    (fun ercf => cyrbcfdhjklm P erbc erbm ercf erdf erdh erhj erjk erkl erlm)
    (fun ebcf => fork2_9 P
    (fun ercj => cyrbcjdfhklm P erbc erbm ercj erdf erdj erfh erhk erkl erlm)
    (fun ebcj => piece6621 P ebab ebad ebaf ebah ebaj ebbc ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebef ebek ebel ebfg ebgh ebgk ebgl ebhi ebij ebik ebil eram erbc erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erlm))
theorem piece6657 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork4_7 P
    (fun ereh => cyrbehdfjklm P erbe erbm erdf erdh ereh erfj erjk erkl erlm)
    (fun ebeh => fork4_9 P
    (fun erej => cyrbejdfhklm P erbe erbm erdf erdj erej erfh erhk erkl erlm)
    (fun ebej => piece6655 P ebab ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebef ebeh ebej ebek ebel ebfg ebgh ebgk ebgl ebhi ebij ebik ebil eram erbd erbe erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erlm))
theorem piece6693 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork3_6 P
    (fun erdg => cyrbfhjklmdg P erbf erbg erdg erdm erfh erhj erjk erkl erlm)
    (fun ebdg => fork6_9 P
    (fun ergj => cyrbgjdfhklm P erbg erbm erdf erdj erfh ergj erhk erkl erlm)
    (fun ebgj => piece6691 P ebab ebad ebaf ebah ebaj ebbc ebbg ebcd ebck ebcl ebcm ebde ebdg ebef ebek ebel ebfg ebgh ebgj ebgk ebgl ebhi ebij ebik ebil eram erbd erbf erbg erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erlm))
theorem piece6734 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork3_8 P
    (fun erdi => cyrbfhjklmdi P erbf erbi erdi erdm erfh erhj erjk erkl erlm)
    (fun ebdi => fork5_8 P
    (fun erfi => cyrbdhjklmfi P erbd erbi erdh erfi erfm erhj erjk erkl erlm)
    (fun ebfi => piece6732 P ebab ebad ebaf ebah ebaj ebbc ebbi ebcd ebck ebcl ebcm ebde ebdi ebef ebek ebel ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik ebil eram erbd erbf erbh erbi erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erlm))
theorem piece6789 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjl : P.b 9 11) (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (eril : P.r 8 11) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork4_7 P
    (fun ereh => cyralehbdfjm P eral eram erbd erbh erdf ereh erel erfj erjm)
    (fun ebeh => fork2_5 P
    (fun ercf => cyralcfbdhjm P eral eram erbd erbf ercf ercl erdh erhj erjm)
    (fun ebcf => piece6787 P ebab ebaj ebak ebbc ebbl ebcd ebcf ebch ebcj ebck ebcm ebde ebef ebeh ebej ebfg ebfl ebgh ebgj ebhi ebhl ebij ebik ebjl eral eram erbd erbf erbj erbk erbm erdf erdh erdj erdm erel erfh erfj erfm ergl erhj erhk erhm eril erjk erjm erkm))
theorem piece6828 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbdfhklmgj P erbd erbj erdf erfh ergj ergm erhk erkl erlm)
    (fun ebgj => fork2_7 P
    (fun erch => cyrbdfjklmch P erbd erbh erch ercm erdf erfj erjk erkl erlm)
    (fun ebch => piece6826 P ebab ebaj ebak ebam ebbc ebcd ebch ebcj ebck ebcl ebde ebef ebej ebek ebel ebfg ebgh ebgj ebhi ebij ebik erbd erbf erbh erbm ercm erdf erdh erdm erem erfh erfj erfm ergm erhj erjk erkl erlm))
theorem piece6876 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbdfjklmch P erbd erbh erch ercm erdf erfj erjk erkl erlm)
    (fun ebch => fork4_7 P
    (fun ereh => cyrbdfjklmeh P erbd erbh erdf ereh erem erfj erjk erkl erlm)
    (fun ebeh => piece6874 P ebab ebaj ebak ebam ebbc ebcd ebch ebcj ebck ebcl ebde ebef ebeh ebej ebek ebel ebfg ebgh ebgk ebhi ebij ebik erbd erbf erbh erbm ercm erdf erdh erdj erdl erdm erem erfh erhj erhk erim erjk erkl erkm erlm))
theorem piece6987 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_11 P
    (fun ergl => piece6912 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebef ebeh ebej ebek ebfg ebgh ebgk ebgm ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm ercm erdf erdh erdl erdm erem erfh erfl erfm ergl erhj erhk erjk erkl erkm erlm)
    (fun ebgl => fork8_11 P
    (fun eril => piece6924 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebeh ebej ebek ebel ebfg ebgh ebgk ebhi ebij ebik erbd erbf erbh erbl erbm ercm erdf erdh erdj erdl erdm erem erfh erfl erfm erhj erhk eril erjk erkl erkm erlm)
    (fun ebil => piece6985 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebeh ebej ebek ebel ebfg ebgh ebgk ebgl ebgm ebhi ebij ebik ebil erbd erbf erbh erbj erbm ercm erdf erdh erdj erdm erem erfh erfj erfm erhj erhk erjk erkl erlm))
theorem piece7033 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork5_8 P
    (fun erfi => cyrbdhjklmif P erbd erbf erdh erfi erhj erim erjk erkl erlm)
    (fun ebfi => fork3_8 P
    (fun erdi => cyrbdimlkjhf P erbd erbf erdi erfh erhj erim erjk erkl erlm)
    (fun ebdi => piece7031 P ebab ebaj ebak ebam ebbc ebcd ebcf ebch ebcj ebck ebcl ebde ebdi ebef ebek ebem ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik erbd erbf erbh erbm ercm erdf erdh erdj erdl erdm erfh erfj ergm erhj erhk erim erjk erkl erkm erlm))
theorem piece7138 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork8_11 P
    (fun eril => fork5_8 P
    (fun erfi => cyrbdhjkmfil P erbd erbl erdh erfi erfm erhj eril erjk erkm)
    (fun ebfi => piece7093 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebde ebdg ebef ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik ebim erbd erbf erbh erbm ercm erdf erdh erdj erdl erdm erfh erfj erfl ergm erhj erhk eril erjk erkl erkm erlm))
    (fun ebil => piece7137 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebef ebek ebel ebem ebfg ebgh ebgj ebgk ebhi ebij ebik ebil erbd erbf erbh erbj erbm ercm erdf erdh erdj erdm erfh erfj erfm ergm erhj erhk erjk erkl erlm)
theorem piece7249 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_11 P
    (fun ergl => fork6_9 P
    (fun ergj => cyrbdfhkmlgj P erbd erbj erdf erfh ergj ergl erhk erkm erlm)
    (fun ebgj => piece7203 P ebab ebaj ebak ebal ebam ebbc ebcd ebcf ebch ebcj ebck ebde ebef ebek ebel ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik ebil erbd erbf erbh erbl erbm ercm erdf erdh erdj erdl erdm erfh erfj erfl ergl erhj erhk erim erjk erkl erkm erlm))
    (fun ebgl => piece7248 P ebab ebaj ebak ebal ebam ebbc ebbi ebcd ebcf ebch ebcj ebck ebcl ebde ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik ebil erbd erbf erbh erbj erbm ercm erdf erdh erdj erdm erfh erfj erfm erhj erhk erim erjk erkl erlm)
theorem piece7341 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_11 P
    (fun ergl => fork6_9 P
    (fun ergj => cyrbdfhkmlgj P erbd erbj erdf erfh ergj ergl erhk erkm erlm)
    (fun ebgj => piece7296 P ebab ebad ebaf ebah ebaj ebam ebbc ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebek ebel ebem ebfg ebgh ebgj ebgk ebhi ebij ebik eral erbd erbf erbh erbl erbm ercm erdf erdh erdj erdl erdm erfh erfj erfm ergl erhj erhk erjk erkl erkm erlm))
    (fun ebgl => fork8_11 P
    (fun eril => piece7305 P ebab ebad ebaf ebah ebaj ebam ebbc ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebek ebel ebem ebfg ebgh ebgk ebgl ebhi ebij ebik ebim eral erbd erbf erbh erbl erbm ercm erdf erdh erdj erdl erdm erfh erfm erhj erhk eril erjk erkl erkm erlm)
    (fun ebil => piece7339 P ebab ebad ebaf ebah ebaj ebam ebbc ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebek ebel ebem ebfg ebgh ebgk ebgl ebhi ebij ebik ebil eral erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdl erdm erfh erfj erfl erfm erhj erhk erjk erkl erkm erlm))
theorem piece7413 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_11 P
    (fun ergl => piece7363 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebef ebeh ebej ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm ercm erdf erdh erdl erdm erel erfh erfm ergl erhj erhk erjk erkl erkm erlm)
    (fun ebgl => fork8_11 P
    (fun eril => piece7376 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebef ebeh ebej ebek ebem ebfg ebgh ebgk ebhi ebij ebik erbd erbf erbh erbl erbm ercm erdf erdh erdj erdl erdm erel erfh erfm erhj erhk eril erjk erkl erkm erlm)
    (fun ebil => piece7411 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebeh ebej ebek ebem ebfg ebgh ebgk ebgl ebhi ebij ebik ebil ebim erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdl erdm erel erfh erfj erfl erfm erhj erhk erjk erkl erkm erlm))
theorem piece7466 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork8_11 P
    (fun eril => fork5_8 P
    (fun erfi => cyrbdhjkmlif P erbd erbf erdh erfi erhj eril erjk erkm erlm)
    (fun ebfi => piece7429 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebde ebdg ebef ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik ebim erbd erbf erbh erbl erbm ercm erdf erdh erdj erdl erdm erfh erfj erfm ergl erhj erhk eril erjk erkl erkm erlm))
    (fun ebil => piece7465 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebef ebek ebel ebem ebfg ebgh ebgj ebgk ebgm ebhi ebij ebik ebil ebim erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdl erdm erfh erfj erfl erfm ergl erhj erhk erjk erkl erkm erlm)
theorem piece7506 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_8 P
    (fun erbi => cyrbildfhjkm P erbi erbm erdf erdl erfh erhj eril erjk erkm)
    (fun ebbi => fork3_8 P
    (fun erdi => cyrbfhjkmdil P erbf erbl erdi erdm erfh erhj eril erjk erkm)
    (fun ebdi => piece7504 P ebab ebaj ebak ebal ebam ebbc ebbi ebcd ebcf ebch ebcj ebck ebcl ebde ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdl erdm erfh erfj erfl erfm erhj erhk eril erjk erkl erkm erlm))
theorem piece7576 (ebab : P.b 0 1) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyrabmlkjhdf P erab eraf erbm erdf erdh erhj erjk erkl erlm)
    (fun ebaf => fork0_3 P
    (fun erad => cyrabmlkjhfd P erab erad erbm erdf erfh erhj erjk erkl erlm)
    (fun ebad => piece7574 P ebab ebad ebaf ebah ebaj ebak ebal ebam ebbc ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebek ebel ebem ebfg ebgh ebgk ebgl ebhi ebij ebik ebil erab erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erlm))
theorem piece7613 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbejdfhklm P erbe erbm erdf erdj erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbehdfjklm P erbe erbm erdf erdh ereh erfj erjk erkl erlm)
    (fun ebeh => piece7611 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebeh ebej ebek ebel ebem ebfg ebgh ebgk ebgl ebhi ebij ebik ebil erbd erbe erbf erbh erbj erbl erbm ercm erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erlm))
theorem piece7647 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbgjdfhklm P erbg erbm erdf erdj erfh ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfhjklmdg P erbf erbg erdg erdm erfh erhj erjk erkl erlm)
    (fun ebdg => piece7645 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebef ebek ebel ebem ebfg ebgh ebgj ebgk ebgl ebhi ebij ebik ebil erbd erbf erbg erbh erbj erbl erbm ercm erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erlm))
theorem piece7689 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork5_8 P
    (fun erfi => cyrbdhjklmfi P erbd erbi erdh erfi erfm erhj erjk erkl erlm)
    (fun ebfi => fork3_8 P
    (fun erdi => cyrbfhjklmdi P erbf erbi erdi erdm erfh erhj erjk erkl erlm)
    (fun ebdi => piece7687 P ebab ebaj ebak ebal ebam ebbc ebbi ebcd ebcf ebch ebcj ebck ebcl ebde ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik ebil erbd erbf erbh erbi erbj erbl erbm ercm erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erlm))
theorem piece7745 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbg : P.b 1 6) (ebbi : P.b 1 8) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjl : P.b 9 11) (ebkl : P.b 10 11) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork5_8 P
    (fun erfi => cyrbdhjfilcm P erbd erbm ercl ercm erdh erfi erfj erhj eril)
    (fun ebfi => fork4_8 P
    (fun erei => piece7742 P ebab ebaj ebak ebbc ebbe ebbg ebbl ebcd ebck ebde ebdg ebdi ebef ebeh ebej ebfg ebfi ebfl ebgh ebgj ebhi ebhl ebij ebik ebjl ebkl eral erbd erbf erbh erbk erbm ercl ercm erdf erdh erdk erdm erei erfh erfj erfk ergl erhj erhk eril erjk erjm erkm)
    (fun ebei => cybabieflkcdgj P ebab ebaj ebbi ebcd ebck ebdg ebef ebei ebfl ebgj ebkl))
theorem piece7786 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_7 P
    (fun ereh => cyrbdfjklmeh P erbd erbh erdf ereh erem erfj erjk erkl erlm)
    (fun ebeh => fork1_4 P
    (fun erbe => cyrbdfhjklme P erbd erbe erdf erem erfh erhj erjk erkl erlm)
    (fun ebbe => piece7784 P ebab ebaj ebak ebam ebbc ebbe ebcd ebck ebde ebef ebeh ebej ebek ebel ebfg ebgh ebgj ebgk ebhi ebij ebik erbd erbf erbh erbm erdf erdh erdj erdl erdm erem erfh erfj ergm erhj erhk erim erjk erkl erkm erlm))
theorem piece7896 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork8_11 P
    (fun eril => fork5_8 P
    (fun erfi => cyrbdhjkmfil P erbd erbl erdh erfi erfm erhj eril erjk erkm)
    (fun ebfi => piece7847 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcl ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik erbd erbf erbh erbm erdf erdh erdj erdl erdm erem erfh erfj erfl ergm erhj erhk eril erjk erkl erkm erlm))
    (fun ebil => piece7895 P ebab ebaj ebak ebal ebam ebbc ebbe ebbg ebcd ebck ebcl ebde ebdg ebef ebeh ebej ebek ebel ebfg ebgh ebgj ebgk ebgl ebhi ebij ebik ebil erbd erbf erbh erbj erbm erdf erdh erdj erdm erem erfh erfj erfm ergm erhj erhk erjk erkl erlm)
theorem piece8001 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_11 P
    (fun ercl => fork2_9 P
    (fun ercj => cyrbdfhkmlcj P erbd erbj ercj ercl erdf erfh erhk erkm erlm)
    (fun ebcj => piece7943 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcj ebck ebde ebdi ebef ebeh ebej ebek ebfg ebfi ebgh ebgk ebhi ebij ebik erbd erbf erbh erbm ercl erdf erdh erdj erdl erdm erem erfh erfj erfl erhj erhk erim erjk erkl erkm erlm))
    (fun ebcl => fork6_11 P
    (fun ergl => piece7957 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcl ebde ebef ebeh ebej ebek ebfg ebfi ebgh ebgk ebhi ebij ebik erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erem erfh erfj erfl ergl erhj erhk erim erjk erkl erkm erlm)
    (fun ebgl => piece7999 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcl ebde ebdi ebef ebeh ebej ebek ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik erbd erbf erbh erbj erbm erdf erdh erdj erdm erem erfh erfj erfm erhj erhk erim erjk erkl erlm))
theorem piece8092 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork8_11 P
    (fun eril => fork5_8 P
    (fun erfi => cyrbdhjkmlif P erbd erbf erdh erfi erhj eril erjk erkm erlm)
    (fun ebfi => piece8057 P ebab ebad ebaf ebah ebaj ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebef ebeh ebej ebek ebfg ebfi ebgh ebgk ebhi ebij ebik eral erbd erbf erbh erbl erbm erdf erdh erdj erdl erdm erem erfh erfj erfm erhj erhk eril erjk erkl erkm erlm))
    (fun ebil => piece8091 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebef ebeh ebej ebek ebfg ebgh ebgk ebgl ebhi ebij ebik ebil eral erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erem erfh erfj erfl erfm erhj erhk erjk erkl erkm erlm)
theorem piece8156 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_11 P
    (fun ergl => piece8107 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebef ebeh ebej ebek ebfg ebgh ebgk ebgm ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm ercl erdf erdh erdl erdm erem erfh erfm ergl erhj erhk erjk erkl erkm erlm)
    (fun ebgl => fork8_11 P
    (fun eril => piece8119 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebef ebeh ebej ebek ebfg ebgh ebgk ebgm ebhi ebij ebik erbd erbf erbh erbl erbm ercl erdf erdh erdj erdl erdm erem erfh erfm erhj erhk eril erjk erkl erkm erlm)
    (fun ebil => piece8154 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebef ebeh ebej ebek ebel ebfg ebgh ebgk ebgl ebgm ebhi ebij ebik ebil ebim erbd erbf erbh erbj erbl erbm ercl erdf erdh erdj erdl erdm erem erfh erfj erfl erfm erhj erhk erjk erkl erkm erlm))
theorem piece8212 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork8_11 P
    (fun eril => fork5_8 P
    (fun erfi => cyrbdhjkmlif P erbd erbf erdh erfi erhj eril erjk erkm erlm)
    (fun ebfi => piece8172 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik erbd erbf erbh erbl erbm erdf erdh erdj erdl erdm erem erfh erfj erfm ergl erhj erhk eril erjk erkl erkm erlm))
    (fun ebil => piece8211 P ebab ebaj ebak ebal ebam ebbc ebbe ebbg ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebel ebfg ebgh ebgj ebgk ebgm ebhi ebij ebik ebil ebim erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erem erfh erfj erfl erfm ergl erhj erhk erjk erkl erkm erlm)
theorem piece8252 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_8 P
    (fun erdi => cyrbfhjkmdil P erbf erbl erdi erdm erfh erhj eril erjk erkm)
    (fun ebdi => fork5_8 P
    (fun erfi => cyrbdhjkmfil P erbd erbl erdh erfi erfm erhj eril erjk erkm)
    (fun ebfi => piece8250 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebdi ebef ebeh ebej ebek ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erem erfh erfj erfl erfm erhj erhk eril erjk erkl erkm erlm))
theorem piece8292 (ebab : P.b 0 1) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyrabmlkjhdf P erab eraf erbm erdf erdh erhj erjk erkl erlm)
    (fun ebaf => fork0_3 P
    (fun erad => cyrabmlkjhfd P erab erad erbm erdf erfh erhj erjk erkl erlm)
    (fun ebad => piece8290 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebef ebeh ebej ebek ebfg ebgh ebgk ebgl ebhi ebij ebik ebil erab erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erem erfh erfj erfk erfm erhj erhk erjk erkl erlm))
theorem piece8339 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbchdfjklm P erbc erbm erch erdf erdh erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbcfdhjklm P erbc erbm ercf erdf erdh erhj erjk erkl erlm)
    (fun ebcf => piece8337 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebef ebeh ebej ebek ebel ebfg ebgh ebgk ebgl ebhi ebij ebik ebil erbc erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erem erfh erfj erfk erfm erhj erhk erjk erkl erlm))
theorem piece8377 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbgjdfhklm P erbg erbm erdf erdj erfh ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfhjklmdg P erbf erbg erdg erdm erfh erhj erjk erkl erlm)
    (fun ebdg => piece8375 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebel ebfg ebgh ebgj ebgk ebgl ebgm ebhi ebij ebik ebil erbd erbf erbg erbh erbj erbl erbm erdf erdh erdj erdl erdm erem erfh erfj erfk erfm erhj erhk erjk erkl erlm))
theorem piece8414 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork3_8 P
    (fun erdi => cyrbfhjklmdi P erbf erbi erdi erdm erfh erhj erjk erkl erlm)
    (fun ebdi => fork5_8 P
    (fun erfi => cyrbdhjklmfi P erbd erbi erdh erfi erfm erhj erjk erkl erlm)
    (fun ebfi => piece8412 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebdi ebef ebeh ebej ebek ebel ebfg ebfi ebgh ebgk ebgl ebgm ebhi ebij ebik ebil erbd erbf erbh erbi erbj erbl erbm erdf erdh erdj erdl erdm erem erfh erfj erfk erfm erhj erhk erjk erkl erlm))
theorem piece8477 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjl : P.b 9 11) (ebkl : P.b 10 11) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erel : P.r 4 11) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (eril : P.r 8 11) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork0_5 P
    (fun eraf => cyrafbdhjmel P eraf eral erbd erbf erdh erel erem erhj erjm)
    (fun ebaf => fork0_3 P
    (fun erad => cyradbfhjmel P erad eral erbd erbf erel erem erfh erhj erjm)
    (fun ebad => piece8475 P ebab ebad ebaf ebaj ebbc ebbl ebcd ebcf ebch ebcj ebck ebde ebef ebek ebfg ebfi ebgh ebgj ebhi ebhl ebij ebik ebjl ebkl eral erbd erbf erbj erbm erdf erdh erdj erdm erel erem erfh erfj ergl erhj erhk erhm eril erjk erjm erkm))
theorem piece8578 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_11 P
    (fun erel => fork1_4 P
    (fun erbe => cyrbeldfhjkm P erbe erbm erdf erdl erel erfh erhj erjk erkm)
    (fun ebbe => piece8533 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcl ebde ebdg ebef ebek ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik erbd erbf erbh erbj erbm erdf erdh erdj erdl erdm erel erfh erfj erfl ergm erhj erhk erim erjk erkl erkm erlm))
    (fun ebel => piece8577 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebck ebcl ebde ebdg ebdi ebef ebek ebel ebfg ebfi ebgh ebgj ebgk ebgl ebhi ebij ebik ebil erbd erbf erbh erbj erbm erdf erdh erdj erdm erfh erfj erfm ergm erhj erhk erim erjk erkl erlm)
theorem piece8670 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_11 P
    (fun erel => fork4_9 P
    (fun erej => cyrbdfhkmlej P erbd erbj erdf erej erel erfh erhk erkm erlm)
    (fun ebej => piece8621 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebcd ebck ebcl ebcm ebde ebdg ebef ebej ebek ebem ebfg ebgh ebgj ebgk ebhi ebij ebik ebim eral erbd erbf erbh erbl erbm erdf erdh erdj erdl erdm erel erfh erfj erfm ergm erhj erhk erjk erkl erkm erlm))
    (fun ebel => fork8_11 P
    (fun eril => piece8632 P ebab ebad ebaf ebah ebaj ebam ebbc ebbg ebcd ebck ebcl ebcm ebde ebdg ebef ebek ebel ebem ebfg ebgh ebgj ebgk ebhi ebij ebik ebim eral erbd erbf erbh erbl erbm erdf erdh erdj erdl erdm erfh erfj erfm ergm erhj erhk eril erjk erkl erkm erlm)
    (fun ebil => piece8668 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbg ebcd ebck ebcl ebcm ebde ebdg ebef ebek ebel ebfg ebgh ebgj ebgk ebhi ebij ebik ebil eral erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfl erfm ergm erhj erhk erjk erkl erkm erlm))
theorem piece8734 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork8_11 P
    (fun eril => fork5_8 P
    (fun erfi => cyrbdhjkmlif P erbd erbf erdh erfi erhj eril erjk erkm erlm)
    (fun ebfi => piece8697 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebde ebdg ebef ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik ebim erbd erbf erbh erbl erbm ercl erdf erdh erdj erdl erdm erfh erfj erfm ergm erhj erhk eril erjk erkl erkm erlm))
    (fun ebil => piece8733 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebcm ebde ebdg ebef ebek ebel ebem ebfg ebgh ebgj ebgk ebgl ebhi ebij ebik ebil ebim erbd erbf erbh erbj erbl erbm ercl erdf erdh erdj erdl erdm erfh erfj erfl erfm ergm erhj erhk erjk erkl erkm erlm)
theorem piece8788 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork8_11 P
    (fun eril => fork5_8 P
    (fun erfi => cyrbdhjkmlif P erbd erbf erdh erfi erhj eril erjk erkm erlm)
    (fun ebfi => piece8749 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik erbd erbf erbh erbl erbm erdf erdh erdj erdl erdm erel erfh erfj erfm ergm erhj erhk eril erjk erkl erkm erlm))
    (fun ebil => piece8787 P ebab ebaj ebak ebal ebam ebbc ebbe ebbg ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebem ebfg ebgh ebgj ebgk ebgl ebhi ebij ebik ebil ebim erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erel erfh erfj erfl erfm ergm erhj erhk erjk erkl erkm erlm)
theorem piece8832 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_8 P
    (fun erdi => cyrbfhjkmdil P erbf erbl erdi erdm erfh erhj eril erjk erkm)
    (fun ebdi => fork5_8 P
    (fun erfi => cyrbdhjkmfil P erbd erbl erdh erfi erfm erhj eril erjk erkm)
    (fun ebfi => piece8830 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebck ebcl ebcm ebde ebdg ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfl erfm ergm erhj erhk eril erjk erkl erkm erlm))
theorem piece8867 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyrabmlkjfdh P erab erah erbm erdf erdh erfj erjk erkl erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyrabmlkjhdf P erab eraf erbm erdf erdh erhj erjk erkl erlm)
    (fun ebaf => piece8865 P ebab ebad ebaf ebah ebaj ebak ebal ebam ebbc ebbg ebcd ebck ebcl ebcm ebde ebdg ebef ebek ebel ebfg ebgh ebgj ebgk ebhi ebij ebik ebil erab erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfm ergm erhj erhk erjk erkl erlm))
theorem piece8902 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbchdfjklm P erbc erbm erch erdf erdh erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbcfdhjklm P erbc erbm ercf erdf erdh erhj erjk erkl erlm)
    (fun ebcf => piece8900 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebel ebfg ebgh ebgj ebgk ebhi ebij ebik ebil erbc erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfm ergm erhj erhk erjk erkl erlm))
theorem piece8939 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbejdfhklm P erbe erbm erdf erdj erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbehdfjklm P erbe erbm erdf erdh ereh erfj erjk erkl erlm)
    (fun ebeh => piece8937 P ebab ebaj ebak ebal ebam ebbc ebbe ebbg ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebel ebem ebfg ebgh ebgj ebgk ebgl ebhi ebij ebik ebil erbd erbe erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfm ergm erhj erhk erjk erkl erlm))
theorem piece8979 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork3_8 P
    (fun erdi => cyrbfhjklmdi P erbf erbi erdi erdm erfh erhj erjk erkl erlm)
    (fun ebdi => fork5_8 P
    (fun erfi => cyrbdhjklmfi P erbd erbi erdh erfi erfm erhj erjk erkl erlm)
    (fun ebfi => piece8977 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebck ebcl ebcm ebde ebdg ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik ebil erbd erbf erbh erbi erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfm ergm erhj erhk erjk erkl erlm))
theorem piece9033 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjl : P.b 9 11) (ebkl : P.b 10 11) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergl : P.r 6 11) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhm : P.r 7 12) (eril : P.r 8 11) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork1_8 P
    (fun erbi => cyrbilgmdfhj P erbi erbj erdf erdm erfh ergl ergm erhj eril)
    (fun ebbi => fork3_8 P
    (fun erdi => cyrbfhjdilgm P erbf erbm erdi erdj erfh ergl ergm erhj eril)
    (fun ebdi => piece9031 P ebab ebaf ebaj ebbc ebbe ebbi ebbl ebcd ebcf ebch ebcj ebck ebde ebdi ebef ebeh ebej ebfg ebfi ebgh ebgk ebhi ebhl ebij ebik ebjl ebkl eral erbd erbf erbh erbm erdf erdh erdm erfh erfj erfk erfm ergl ergm erhj erhm erjk erjm erkm))
theorem piece9129 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_11 P
    (fun ergl => fork3_6 P
    (fun erdg => cyrbdglmkjhf P erbd erbf erdg erfh ergl erhj erjk erkm erlm)
    (fun ebdg => piece9091 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebcd ebck ebcl ebcm ebde ebdg ebef ebek ebel ebfg ebgh ebgk ebhi ebij ebik ebil eral erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfm ergl erhj erhk erim erjk erkl erkm erlm))
    (fun ebgl => piece9128 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbi ebcd ebck ebcl ebcm ebde ebdi ebef ebek ebel ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik ebil eral erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfl erfm erhj erhk erim erjk erkl erkm erlm)
theorem piece9196 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_11 P
    (fun ergl => fork6_9 P
    (fun ergj => cyrbdfhkmlgj P erbd erbj erdf erfh ergj ergl erhk erkm erlm)
    (fun ebgj => piece9159 P ebab ebaj ebak ebal ebam ebbc ebcd ebcf ebch ebcj ebck ebde ebef ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik ebil erbd erbf erbh erbl erbm ercl erdf erdh erdj erdl erdm erfh erfj erfm ergl erhj erhk erim erjk erkl erkm erlm))
    (fun ebgl => piece9195 P ebab ebaj ebak ebal ebam ebbc ebbi ebcd ebcf ebch ebcj ebck ebcm ebde ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik ebil erbd erbf erbh erbj erbl erbm ercl erdf erdh erdj erdl erdm erfh erfj erfl erfm erhj erhk erim erjk erkl erkm erlm)
theorem piece9250 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_7 P
    (fun ereh => cyrbdfjkmleh P erbd erbh erdf ereh erel erfj erjk erkm erlm)
    (fun ebeh => fork6_11 P
    (fun ergl => piece9213 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcm ebde ebef ebeh ebej ebek ebfg ebfi ebgh ebgk ebhi ebij ebik erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erel erfh erfj erfm ergl erhj erhk erim erjk erkl erkm erlm)
    (fun ebgl => piece9248 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebdi ebef ebeh ebej ebek ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erel erfh erfj erfl erfm erhj erhk erim erjk erkl erkm erlm))
theorem piece9293 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_6 P
    (fun erdg => cyrbfhjkmdgl P erbf erbl erdg erdm erfh ergl erhj erjk erkm)
    (fun ebdg => fork6_9 P
    (fun ergj => cyrbdfhkmlgj P erbd erbj erdf erfh ergj ergl erhk erkm erlm)
    (fun ebgj => piece9291 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebck ebcl ebcm ebde ebdg ebdi ebef ebek ebel ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik ebil erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfl erfm ergl erhj erhk erim erjk erkl erkm erlm))
theorem piece9334 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_3 P
    (fun erad => cyrabmlkjhfd P erab erad erbm erdf erfh erhj erjk erkl erlm)
    (fun ebad => fork0_7 P
    (fun erah => cyrabmlkjfdh P erab erah erbm erdf erdh erfj erjk erkl erlm)
    (fun ebah => piece9332 P ebab ebad ebaf ebah ebaj ebak ebal ebam ebbc ebbi ebcd ebck ebcl ebcm ebde ebdi ebef ebek ebel ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik ebil erab erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erim erjk erkl erlm))
theorem piece9375 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbcjdfhklm P erbc erbm ercj erdf erdj erfh erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbchdfjklm P erbc erbm erch erdf erdh erfj erjk erkl erlm)
    (fun ebch => piece9373 P ebab ebaj ebak ebal ebam ebbc ebbi ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdi ebef ebek ebel ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik ebil erbc erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erim erjk erkl erlm))
theorem piece9414 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbejdfhklm P erbe erbm erdf erdj erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbehdfjklm P erbe erbm erdf erdh ereh erfj erjk erkl erlm)
    (fun ebeh => piece9412 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebdi ebef ebeh ebej ebek ebel ebem ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik erbd erbe erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erim erjk erkl erlm))
theorem piece9454 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork3_6 P
    (fun erdg => cyrbfhjklmdg P erbf erbg erdg erdm erfh erhj erjk erkl erlm)
    (fun ebdg => fork6_9 P
    (fun ergj => cyrbgjdfhklm P erbg erbm erdf erdj erfh ergj erhk erkl erlm)
    (fun ebgj => piece9452 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebck ebcl ebcm ebde ebdg ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebgl ebhi ebij ebik ebil erbd erbf erbg erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erim erjk erkl erlm))
theorem piece9501 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbg : P.b 1 6) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjl : P.b 9 11) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfm : P.r 5 12) (erhj : P.r 7 9) (eril : P.r 8 11) (erim : P.r 8 12) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork0_3 P
    (fun erad => cyradbfhjmil P erad eral erbd erbf erfh erhj eril erim erjm)
    (fun ebad => fork0_6 P
    (fun erag => piece9499 P ebab ebad ebaf ebah ebaj ebbc ebbe ebbg ebbl ebcd ebcf ebch ebcj ebck ebde ebdg ebef ebeh ebej ebfg ebfl ebgh ebgj ebgk ebhi ebhl ebij ebik ebjl erag eral erbd erbf erbm erdf erdh erdj erdk erdm erfh erfm erhj erim erjk erkm)
    (fun ebag => cybagbcdeflhij P ebag ebaj ebbc ebbg ebcd ebde ebef ebfl ebhi ebhl ebij))
theorem piece9572 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erhm : P.r 7 12) (erjk : P.r 9 10) (erjl : P.r 9 11) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork4_9 P
    (fun erej => cyrbdfkmhlej P erbd erbj erdf erej erel erfk erhl erhm erkm)
    (fun ebej => fork1_4 P
    (fun erbe => cyrbeldfhjkm P erbe erbm erdf erdl erel erfh erhj erjk erkm)
    (fun ebbe => piece9570 P ebab ebad ebaf ebaj ebak ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebef ebeh ebej ebfg ebgh ebgk ebhi ebij ebik eral erbd erbf erbh erbj erbl erbm ercl erdf erdh erdj erdm erel erfh erfk erhj erhk erhl erhm erjk erjl erjm erkm))
theorem piece9635 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_11 P
    (fun ergl => fork6_9 P
    (fun ergj => cyrbdfhkmlgj P erbd erbj erdf erfh ergj ergl erhk erkm erlm)
    (fun ebgj => piece9582 P ebab ebad ebaf ebah ebaj ebbc ebcd ebcf ebch ebcj ebck ebcm ebde ebef ebek ebel ebfg ebgh ebgj ebgk ebhi ebij ebik eral erbd erbf erbh erbm ercl erdf erdh erdj erdm erfh ergl erhj erhk erjk erkl erkm erlm))
    (fun ebgl => fork8_11 P
    (fun eril => piece9592 P ebab ebad ebaf ebah ebaj ebbc ebcd ebcf ebch ebcj ebck ebcm ebde ebef ebek ebel ebem ebfg ebgh ebgk ebgl ebhi ebij ebik ebim eral erbd erbf erbh erbm ercl erdf erdh erdj erdm erfh erhj erhk eril erjk erkl erkm erlm)
    (fun ebil => piece9633 P ebab ebad ebaf ebah ebaj ebbc ebcd ebcf ebch ebcj ebck ebcm ebde ebef ebek ebel ebfg ebgh ebgk ebgl ebhi ebij ebik ebil eral erbd erbf erbh erbj erbm ercl erdf erdh erdj erdm erfh erfj erfm erhj erhk erjk erkl erkm erlm))
theorem piece9699 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork8_11 P
    (fun eril => fork5_8 P
    (fun erfi => cyrbdhjkmlif P erbd erbf erdh erfi erhj eril erjk erkm erlm)
    (fun ebfi => piece9663 P ebab ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebef ebeh ebej ebek ebfg ebfi ebgh ebgk ebhi ebij ebik eral erbd erbf erbh erbm erdf erdh erdj erdm erel erfh erfj erhj erhk eril erjk erkl erkm erlm))
    (fun ebil => piece9698 P ebab ebad ebaf ebah ebaj ebak ebbc ebbe ebcd ebck ebcl ebcm ebde ebef ebeh ebej ebek ebfg ebgh ebgk ebgl ebhi ebij ebik ebil eral erbd erbf erbh erbj erbm erdf erdh erdj erdm erel erfh erfj erfm erhj erhk erjk erkl erkm erlm)
theorem piece9751 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_6 P
    (fun erbg => cyrbdfhjkmlg P erbd erbg erdf erfh ergl erhj erjk erkm erlm)
    (fun ebbg => fork8_11 P
    (fun eril => piece9713 P ebab ebad ebaf ebah ebaj ebak ebbc ebbg ebcd ebck ebcl ebcm ebde ebdg ebef ebek ebel ebem ebfg ebgh ebgj ebgk ebhi ebij ebik ebim eral erbd erbf erbh erbm erdf erdh erdj erdm erfh erfj ergl erhj erhk eril erjk erkl erkm erlm)
    (fun ebil => piece9749 P ebab ebad ebaf ebah ebaj ebak ebbc ebbg ebcd ebck ebcl ebcm ebde ebdg ebef ebek ebel ebfg ebgh ebgj ebgk ebhi ebij ebik ebil eral erbd erbf erbh erbj erbm erdf erdh erdj erdm erfh erfj erfm ergl erhj erhk erjk erkl erkm erlm))
theorem piece9798 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork5_8 P
    (fun erfi => cyrbdhjkmlif P erbd erbf erdh erfi erhj eril erjk erkm erlm)
    (fun ebfi => fork1_8 P
    (fun erbi => cyrbdfhjkmli P erbd erbi erdf erfh erhj eril erjk erkm erlm)
    (fun ebbi => piece9796 P ebab ebad ebaf ebah ebaj ebbc ebbi ebcd ebck ebcl ebcm ebde ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgk ebgl ebgm ebhi ebij ebik ebim eral erbd erbf erbh erbj erbm erdf erdh erdj erdm erfh erfj erfm erhj erhk eril erjk erkl erkm erlm))
theorem piece9834 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eral : P.r 0 11) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_5 P
    (fun ercf => cyrbcfdhjklm P erbc erbm ercf erdf erdh erhj erjk erkl erlm)
    (fun ebcf => fork2_9 P
    (fun ercj => cyrbcjdfhklm P erbc erbm ercj erdf erdj erfh erhk erkl erlm)
    (fun ebcj => piece9832 P ebab ebad ebaf ebah ebaj ebbc ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebef ebek ebel ebfg ebgh ebgk ebgl ebhi ebij ebik ebil eral erbc erbd erbf erbh erbj erbm erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm erhj erhk erjk erkl erkm erlm))
theorem piece9866 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eral : P.r 0 11) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_7 P
    (fun ereh => cyrbehdfjklm P erbe erbm erdf erdh ereh erfj erjk erkl erlm)
    (fun ebeh => fork4_9 P
    (fun erej => cyrbejdfhklm P erbe erbm erdf erdj erej erfh erhk erkl erlm)
    (fun ebej => piece9864 P ebab ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebef ebeh ebej ebek ebel ebfg ebgh ebgk ebgl ebhi ebij ebik ebil eral erbd erbe erbf erbh erbj erbm erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm erhj erhk erjk erkl erkm erlm))
theorem piece9899 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_6 P
    (fun erdg => cyrbfhjklmdg P erbf erbg erdg erdm erfh erhj erjk erkl erlm)
    (fun ebdg => fork6_9 P
    (fun ergj => cyrbgjdfhklm P erbg erbm erdf erdj erfh ergj erhk erkl erlm)
    (fun ebgj => piece9897 P ebab ebad ebaf ebah ebaj ebbc ebbg ebcd ebck ebcl ebcm ebde ebdg ebef ebek ebel ebfg ebgh ebgj ebgk ebgl ebhi ebij ebik ebil eral erbd erbf erbg erbh erbj erbm erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm erhj erhk erjk erkl erkm erlm))
theorem piece9938 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_8 P
    (fun erdi => cyrbfhjklmdi P erbf erbi erdi erdm erfh erhj erjk erkl erlm)
    (fun ebdi => fork5_8 P
    (fun erfi => cyrbdhjklmfi P erbd erbi erdh erfi erfm erhj erjk erkl erlm)
    (fun ebfi => piece9936 P ebab ebad ebaf ebah ebaj ebbc ebbi ebcd ebck ebcl ebcm ebde ebdi ebef ebek ebel ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik ebil eral erbd erbf erbh erbi erbj erbm erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm erhj erhk erjk erkl erkm erlm))
theorem piece10007 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_11 P
    (fun ergl => piece9958 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebef ebeh ebej ebek ebem ebfg ebgh ebgk ebhi ebij ebik ebim erbd erbf erbh erbj erbm ercl erdf erdh erdm erel erfh erfm ergl erhj erhk erjk erkl erkm erlm)
    (fun ebgl => fork8_11 P
    (fun eril => piece9969 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebef ebeh ebej ebek ebem ebfg ebgh ebgk ebhi ebij ebik erbd erbf erbh erbm ercl erdf erdh erdj erdm erel erfh erhj erhk eril erjk erkl erkm erlm)
    (fun ebil => piece10005 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebef ebeh ebej ebek ebem ebfg ebgh ebgk ebgl ebhi ebij ebik ebil ebim erbd erbf erbh erbj erbm ercl erdf erdh erdj erdm erel erfh erfj erfm erhj erhk erjk erkl erkm erlm))
theorem piece10062 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork8_11 P
    (fun eril => fork5_8 P
    (fun erfi => cyrbdhjkmlif P erbd erbf erdh erfi erhj eril erjk erkm erlm)
    (fun ebfi => piece10025 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebcm ebde ebdg ebef ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik ebim erbd erbf erbh erbm ercl erdf erdh erdj erdm erfh erfj ergl erhj erhk eril erjk erkl erkm erlm))
    (fun ebil => piece10061 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebcm ebde ebdg ebef ebek ebel ebem ebfg ebgh ebgj ebgk ebhi ebij ebik ebil ebim erbd erbf erbh erbj erbm ercl erdf erdh erdj erdm erfh erfj erfm ergl erhj erhk erjk erkl erkm erlm)
theorem piece10104 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_8 P
    (fun erbi => cyrbdfhjkmli P erbd erbi erdf erfh erhj eril erjk erkm erlm)
    (fun ebbi => fork3_8 P
    (fun erdi => cyrbdilmkjhf P erbd erbf erdi erfh erhj eril erjk erkm erlm)
    (fun ebdi => piece10102 P ebab ebaj ebak ebal ebam ebbc ebbi ebcd ebcf ebch ebcj ebck ebcm ebde ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik ebim erbd erbf erbh erbj erbm ercl erdf erdh erdj erdm erfh erfj erfm erhj erhk eril erjk erkl erkm erlm))
theorem piece10153 (ebab : P.b 0 1) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyrabmlkjhdf P erab eraf erbm erdf erdh erhj erjk erkl erlm)
    (fun ebaf => fork0_3 P
    (fun erad => cyrabmlkjhfd P erab erad erbm erdf erfh erhj erjk erkl erlm)
    (fun ebad => piece10151 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebcd ebcf ebch ebcj ebck ebcm ebde ebef ebek ebel ebfg ebgh ebgk ebgl ebhi ebij ebik ebil erab erbd erbf erbh erbj erbm ercl erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm erhj erhk erjk erkl erkm erlm))
theorem piece10187 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbejdfhklm P erbe erbm erdf erdj erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbehdfjklm P erbe erbm erdf erdh ereh erfj erjk erkl erlm)
    (fun ebeh => piece10185 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebef ebeh ebej ebek ebel ebem ebfg ebgh ebgk ebgl ebhi ebij ebik ebil erbd erbe erbf erbh erbj erbm ercl erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm erhj erhk erjk erkl erkm erlm))
theorem piece10220 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbgjdfhklm P erbg erbm erdf erdj erfh ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfhjklmdg P erbf erbg erdg erdm erfh erhj erjk erkl erlm)
    (fun ebdg => piece10218 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebcm ebde ebdg ebef ebek ebel ebem ebfg ebgh ebgj ebgk ebgl ebhi ebij ebik ebil erbd erbf erbg erbh erbj erbm ercl erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm erhj erhk erjk erkl erkm erlm))
theorem piece10258 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork5_8 P
    (fun erfi => cyrbdhjklmfi P erbd erbi erdh erfi erfm erhj erjk erkl erlm)
    (fun ebfi => fork3_8 P
    (fun erdi => cyrbfhjklmdi P erbf erbi erdi erdm erfh erhj erjk erkl erlm)
    (fun ebdi => piece10256 P ebab ebaj ebak ebal ebam ebbc ebbi ebcd ebcf ebch ebcj ebck ebcm ebde ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik ebil erbd erbf erbh erbi erbj erbm ercl erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm erhj erhk erjk erkl erkm erlm))
theorem piece10315 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork8_11 P
    (fun eril => fork5_8 P
    (fun erfi => cyrbdhjkmlif P erbd erbf erdh erfi erhj eril erjk erkm erlm)
    (fun ebfi => piece10275 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik erbd erbf erbh erbm erdf erdh erdj erdm erel erfh erfj ergl erhj erhk eril erjk erkl erkm erlm))
    (fun ebil => piece10314 P ebab ebaj ebak ebal ebam ebbc ebbe ebbg ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebem ebfg ebgh ebgj ebgk ebgm ebhi ebij ebik ebil ebim erbd erbf erbh erbj erbm erdf erdh erdj erdm erel erfh erfj erfm ergl erhj erhk erjk erkl erkm erlm)
theorem piece10355 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_8 P
    (fun erdi => cyrbdilmkjhf P erbd erbf erdi erfh erhj eril erjk erkm erlm)
    (fun ebdi => fork5_8 P
    (fun erfi => cyrbdhjkmlif P erbd erbf erdh erfi erhj eril erjk erkm erlm)
    (fun ebfi => piece10353 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebdi ebef ebeh ebej ebek ebfg ebfi ebgh ebgk ebgl ebgm ebhi ebij ebik erbd erbf erbh erbj erbm erdf erdh erdj erdm erel erfh erfj erfm erhj erhk eril erjk erkl erkm erlm))
theorem piece10388 (ebab : P.b 0 1) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyrabmlkjhdf P erab eraf erbm erdf erdh erhj erjk erkl erlm)
    (fun ebaf => fork0_3 P
    (fun erad => cyrabmlkjhfd P erab erad erbm erdf erfh erhj erjk erkl erlm)
    (fun ebad => piece10386 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebck ebcl ebcm ebde ebef ebeh ebej ebek ebfg ebgh ebgk ebgl ebhi ebij ebik ebil erab erbd erbf erbh erbj erbm erdf erdh erdj erdl erdm erel erfh erfj erfk erfl erfm erhj erhk erjk erkl erkm erlm))
theorem piece10423 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbchdfjklm P erbc erbm erch erdf erdh erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbcfdhjklm P erbc erbm ercf erdf erdh erhj erjk erkl erlm)
    (fun ebcf => piece10421 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebef ebeh ebej ebek ebem ebfg ebgh ebgk ebgl ebhi ebij ebik ebil erbc erbd erbf erbh erbj erbm erdf erdh erdj erdl erdm erel erfh erfj erfk erfl erfm erhj erhk erjk erkl erkm erlm))
theorem piece10457 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbgjdfhklm P erbg erbm erdf erdj erfh ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfhjklmdg P erbf erbg erdg erdm erfh erhj erjk erkl erlm)
    (fun ebdg => piece10455 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebem ebfg ebgh ebgj ebgk ebgl ebgm ebhi ebij ebik ebil erbd erbf erbg erbh erbj erbm erdf erdh erdj erdl erdm erel erfh erfj erfk erfl erfm erhj erhk erjk erkl erkm erlm))
theorem piece10492 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_8 P
    (fun erdi => cyrbfhjklmdi P erbf erbi erdi erdm erfh erhj erjk erkl erlm)
    (fun ebdi => fork5_8 P
    (fun erfi => cyrbdhjklmfi P erbd erbi erdh erfi erfm erhj erjk erkl erlm)
    (fun ebfi => piece10490 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebdi ebef ebeh ebej ebek ebem ebfg ebfi ebgh ebgk ebgl ebgm ebhi ebij ebik ebil erbd erbf erbh erbi erbj erbm erdf erdh erdj erdl erdm erel erfh erfj erfk erfl erfm erhj erhk erjk erkl erkm erlm))
theorem piece10547 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_8 P
    (fun erdi => cyrbdilmkjhf P erbd erbf erdi erfh erhj eril erjk erkm erlm)
    (fun ebdi => fork5_8 P
    (fun erfi => cyrbdhjkmlif P erbd erbf erdh erfi erhj eril erjk erkm erlm)
    (fun ebfi => piece10545 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebck ebcl ebcm ebde ebdg ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebgm ebhi ebij ebik ebim erbd erbf erbh erbj erbm erdf erdh erdj erdm erfh erfj erfm ergl erhj erhk eril erjk erkl erkm erlm))
theorem piece10581 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyrabmlkjfdh P erab erah erbm erdf erdh erfj erjk erkl erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyrabmlkjhdf P erab eraf erbm erdf erdh erhj erjk erkl erlm)
    (fun ebaf => piece10579 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbg ebcd ebck ebcl ebcm ebde ebdg ebef ebek ebel ebfg ebgh ebgj ebgk ebhi ebij ebik ebil erab erbd erbf erbh erbj erbm erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm ergl erhj erhk erjk erkl erkm erlm))
theorem piece10615 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbchdfjklm P erbc erbm erch erdf erdh erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbcfdhjklm P erbc erbm ercf erdf erdh erhj erjk erkl erlm)
    (fun ebcf => piece10613 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebel ebem ebfg ebgh ebgj ebgk ebhi ebij ebik ebil erbc erbd erbf erbh erbj erbm erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm ergl erhj erhk erjk erkl erkm erlm))
theorem piece10650 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbejdfhklm P erbe erbm erdf erdj erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbehdfjklm P erbe erbm erdf erdh ereh erfj erjk erkl erlm)
    (fun ebeh => piece10648 P ebab ebaj ebak ebal ebam ebbc ebbe ebbg ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebel ebem ebfg ebgh ebgj ebgk ebgm ebhi ebij ebik ebil erbd erbe erbf erbh erbj erbm erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm ergl erhj erhk erjk erkl erkm erlm))
theorem piece10690 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_8 P
    (fun erdi => cyrbfhjklmdi P erbf erbi erdi erdm erfh erhj erjk erkl erlm)
    (fun ebdi => fork5_8 P
    (fun erfi => cyrbdhjklmfi P erbd erbi erdh erfi erfm erhj erjk erkl erlm)
    (fun ebfi => piece10688 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebck ebcl ebcm ebde ebdg ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik ebil erbd erbf erbh erbi erbj erbm erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm ergl erhj erhk erjk erkl erkm erlm))
theorem piece10734 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_3 P
    (fun erad => cyrabmlkjhfd P erab erad erbm erdf erfh erhj erjk erkl erlm)
    (fun ebad => fork0_7 P
    (fun erah => cyrabmlkjfdh P erab erah erbm erdf erdh erfj erjk erkl erlm)
    (fun ebah => piece10732 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbi ebcd ebck ebcl ebcm ebde ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik ebim erab erbd erbf erbh erbj erbm erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm erhj erhk eril erjk erkl erkm erlm))
theorem piece10773 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbcjdfhklm P erbc erbm ercj erdf erdj erfh erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbchdfjklm P erbc erbm erch erdf erdh erfj erjk erkl erlm)
    (fun ebch => piece10771 P ebab ebaj ebak ebal ebam ebbc ebbi ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik ebim erbc erbd erbf erbh erbj erbm erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm erhj erhk eril erjk erkl erkm erlm))
theorem piece10810 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbejdfhklm P erbe erbm erdf erdj erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbehdfjklm P erbe erbm erdf erdh ereh erfj erjk erkl erlm)
    (fun ebeh => piece10808 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebdi ebef ebeh ebej ebek ebel ebem ebfg ebfi ebgh ebgk ebgl ebgm ebhi ebij ebik erbd erbe erbf erbh erbj erbm erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm erhj erhk eril erjk erkl erkm erlm))
theorem piece10850 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_6 P
    (fun erdg => cyrbfhjklmdg P erbf erbg erdg erdm erfh erhj erjk erkl erlm)
    (fun ebdg => fork6_9 P
    (fun ergj => cyrbgjdfhklm P erbg erbm erdf erdj erfh ergj erhk erkl erlm)
    (fun ebgj => piece10848 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebck ebcl ebcm ebde ebdg ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebgl ebhi ebij ebik ebim erbd erbf erbg erbh erbj erbm erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm erhj erhk eril erjk erkl erkm erlm))
theorem piece10938 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_5 P
    (fun ercf => cyrbfcdhjklm P erbf erbm ercd ercf erdh erhj erjk erkl erlm)
    (fun ebcf => fork2_9 P
    (fun ercj => cyrbjcdfhklm P erbj erbm ercd ercj erdf erfh erhk erkl erlm)
    (fun ebcj => piece10936 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebef ebek ebel ebfg ebgh ebgk ebgl ebhi ebij ebik ebil erab erbd erbf erbh erbj erbl erbm ercd erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece10984 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_4 P
    (fun erbe => cyrbedfhjklm P erbe erbm erde erdf erfh erhj erjk erkl erlm)
    (fun ebbe => fork4_9 P
    (fun erej => cyrbjedfhklm P erbj erbm erde erdf erej erfh erhk erkl erlm)
    (fun ebej => piece10982 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebck ebcl ebcm ebde ebef ebeh ebej ebek ebel ebfg ebgh ebgk ebgl ebhi ebij ebik ebil erab erbd erbf erbh erbj erbl erbm erde erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece11062 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_8 P
    (fun erbi => cyrbidfhjklm P erbi erbm erdf erdi erfh erhj erjk erkl erlm)
    (fun ebbi => fork5_8 P
    (fun erfi => cyrbdifhjklm P erbd erbm erdi erfh erfi erhj erjk erkl erlm)
    (fun ebfi => piece11060 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbi ebcd ebck ebcl ebcm ebde ebdi ebef ebek ebel ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik ebil erab erbf erbh erbj erbl erbm erdf erdh erdi erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece11105 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erad : P.r 0 3) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebaf => piece11103 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebef ebek ebel ebfg ebgh ebgk ebgl ebhi ebij ebik ebil erad erbc erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece11159 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_7 P
    (fun ereh => cyrbhedfjklm P erbh erbm erde erdf ereh erfj erjk erkl erlm)
    (fun ebeh => fork1_4 P
    (fun erbe => cyrbedfhjklm P erbe erbm erde erdf erfh erhj erjk erkl erlm)
    (fun ebbe => piece11157 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebef ebeh ebej ebek ebel ebem ebfg ebgh ebgk ebgl ebhi ebij ebik ebil erbc erbd erbf erbh erbj erbl erbm erde erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece11198 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbjgdfhklm P erbj erbm erdf erdg erfh ergj erhk erkl erlm)
    (fun ebgj => fork1_6 P
    (fun erbg => cyrbgdfhjklm P erbg erbm erdf erdg erfh erhj erjk erkl erlm)
    (fun ebbg => piece11196 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebel ebem ebfg ebgh ebgj ebgk ebhi ebij ebik ebil erbc erbd erbf erbh erbj erbl erbm erdf erdg erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece11237 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_8 P
    (fun erbi => cyrbidfhjklm P erbi erbm erdf erdi erfh erhj erjk erkl erlm)
    (fun ebbi => fork5_8 P
    (fun erfi => cyrbdifhjklm P erbd erbm erdi erfh erfi erhj erjk erkl erlm)
    (fun ebfi => piece11235 P ebab ebaj ebak ebal ebam ebbc ebbi ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik erbc erbf erbh erbj erbl erbm erdf erdh erdi erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece11276 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erad : P.r 0 3) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebaf => piece11274 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebck ebcl ebcm ebde ebef ebeh ebej ebek ebel ebfg ebgh ebgk ebgl ebhi ebij ebik ebil erad erbd erbe erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece11308 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbhcdfjklm P erbh erbm ercd erch erdf erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbfcdhjklm P erbf erbm ercd ercf erdh erhj erjk erkl erlm)
    (fun ebcf => piece11306 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebef ebeh ebej ebek ebel ebem ebfg ebgh ebgk ebgl ebhi ebij ebik ebil erbd erbe erbf erbh erbj erbl erbm ercd erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece11449 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbhcdfjklm P erbh erbm ercd erch erdf erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbfcdhjklm P erbf erbm ercd ercf erdh erhj erjk erkl erlm)
    (fun ebcf => piece11447 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebel ebem ebfg ebgh ebgj ebgk ebhi ebij ebik ebil erbd erbf erbg erbh erbj erbl erbm ercd erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece11482 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbjedfhklm P erbj erbm erde erdf erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhedfjklm P erbh erbm erde erdf ereh erfj erjk erkl erlm)
    (fun ebeh => piece11480 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebel ebem ebfg ebgh ebgj ebgk ebhi ebij ebik ebil erbd erbf erbg erbh erbj erbl erbm erde erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece11562 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erad : P.r 0 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebaf => fork0_7 P
    (fun erah => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebah => piece11560 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbi ebcd ebck ebcl ebcm ebde ebdi ebef ebek ebel ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik ebil erad erbf erbh erbi erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece11596 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbjcdfhklm P erbj erbm ercd ercj erdf erfh erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcdfjklm P erbh erbm ercd erch erdf erfj erjk erkl erlm)
    (fun ebch => piece11594 P ebab ebaj ebak ebal ebam ebbc ebbi ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik erbf erbh erbi erbj erbl erbm ercd erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece11630 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbjedfhklm P erbj erbm erde erdf erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhedfjklm P erbh erbm erde erdf ereh erfj erjk erkl erlm)
    (fun ebeh => piece11628 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebdi ebef ebeh ebej ebek ebel ebem ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik ebil erbf erbh erbi erbj erbl erbm erde erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece11667 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_6 P
    (fun erbg => cyrbgdfhjklm P erbg erbm erdf erdg erfh erhj erjk erkl erlm)
    (fun ebbg => fork6_9 P
    (fun ergj => cyrbjgdfhklm P erbj erbm erdf erdg erfh ergj erhk erkl erlm)
    (fun ebgj => piece11665 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebck ebcl ebcm ebde ebdg ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebgl ebgm ebhi ebij ebik erbf erbh erbi erbj erbl erbm erdf erdg erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece11712 (ebab : P.b 0 1) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjl : P.b 9 11) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdj : P.r 3 9) (erel : P.r 4 11) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhk : P.r 7 10) (erhl : P.r 7 11) (erhm : P.r 7 12) (eril : P.r 8 11) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork2_9 P
    (fun ercj => cyrbdfkmhlcj P erbd erbj ercj ercl erdf erfk erhl erhm erkm)
    (fun ebcj => fork4_9 P
    (fun erej => cyrbdfkmhlej P erbd erbj erdf erej erel erfk erhl erhm erkm)
    (fun ebej => piece11710 P ebab ebbc ebcd ebcj ebck ebcm ebde ebef ebej ebfg ebgh ebgk ebhi ebij ebik ebjl eral erbd erbf erbh erbj erbk erbm ercl erdf erdj erel erfj erfk erfl erfm ergl erhk erhl erhm eril erjk erjm erkm))
theorem piece11749 (ebab : P.b 0 1) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork5_8 P
    (fun erfi => cyrbdhjkmfil P erbd erbl erdh erfi erfm erhj eril erjk erkm)
    (fun ebfi => fork3_6 P
    (fun erdg => cyrbfhjkmdgl P erbf erbl erdg erdm erfh ergl erhj erjk erkm)
    (fun ebdg => piece11747 P ebab ebbc ebcd ebck ebcm ebde ebdg ebef ebfg ebfi ebgh ebgk ebhi ebhl ebij ebik eral erbd erbf erbh erbj erbk erbm ercl erdf erdh erdj erdl erdm erel erfh erfk erfl erfm ergl erhj erhk eril erjk erjm erkm))
theorem piece11781 (ebab : P.b 0 1) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (eril : P.r 8 11) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork5_8 P
    (fun erfi => cyrbdhjkmfil P erbd erbl erdh erfi erfm erhj eril erjk erkm)
    (fun ebfi => fork3_6 P
    (fun erdg => cyrbfhjkmdgl P erbf erbl erdg erdm erfh ergl erhj erjk erkm)
    (fun ebdg => piece11779 P ebab ebbc ebcd ebck ebcm ebde ebdg ebef ebfg ebfi ebfl ebgh ebgk ebhi ebij ebik eral erbd erbf erbh erbj erbl erbm ercl erdf erdh erdl erdm erel erfh erfj erfm ergl erhj erhk erhm eril erjk erjm erkm))
theorem piece11814 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eral : P.r 0 11) (erbf : P.r 1 5) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork3_8 P
    (fun erdi => cyrbfhjkmdil P erbf erbl erdi erdm erfh erhj eril erjk erkm)
    (fun ebdi => fork0_3 P
    (fun erad => cyradfhjkmbl P erad eral erbl erbm erdf erfh erhj erjk erkm)
    (fun ebad => piece11812 P ebab ebad ebaj ebak ebam ebcd ebck ebcm ebde ebdi ebef ebfg ebgh ebgk ebhi ebij ebik ebim eral erbf erbl erbm ercl erdf erdh erdj erdm erel erfh erfj ergl erhj erhk eril erjk erkm))
theorem piece11838 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eral : P.r 0 11) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork1_8 P
    (fun erbi => cyrbildfhjkm P erbi erbm erdf erdl erfh erhj eril erjk erkm)
    (fun ebbi => fork1_4 P
    (fun erbe => cyrbeldfhjkm P erbe erbm erdf erdl erel erfh erhj erjk erkm)
    (fun ebbe => piece11836 P ebab ebaj ebak ebam ebbe ebbi ebcd ebck ebcm ebef ebfg ebgh ebgk ebhi ebij ebik ebim eral erbf erbh erbj erbm ercl erdf erdl erdm erel erfh erfj ergl erhj erhk eril erjk erkm))
theorem piece11941 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erac : P.r 0 2) (erae : P.r 0 4) (erag : P.r 0 6) (erai : P.r 0 8) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (erce : P.r 2 4) (ercg : P.r 2 6) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdj : P.r 3 9) (ereg : P.r 4 6) (erei : P.r 4 8) (erel : P.r 4 11) (erfh : P.r 5 7) (ergi : P.r 6 8) (ergl : P.r 6 11) (erhj : P.r 7 9) (eril : P.r 8 11) (erjl : P.r 9 11) : False :=
  fork3_8 P
    (fun erdi => cyracegljbdi P erac erai erbd erbj erce erdi ereg ergl erjl)
    (fun ebdi => fork5_8 P
    (fun erfi => cyracegljbfi P erac erai erbf erbj erce ereg erfi ergl erjl)
    (fun ebfi => piece11939 P ebab ebaj ebak ebam ebbc ebbl ebcd ebde ebdi ebef ebek ebfg ebfi ebfl ebgh ebgk ebgm ebhi ebhl ebij ebik ebim erac erae erag erai erbd erbf erbh erbj erbk erbm erce ercg ercl erdf erdj ereg erei erel erfh ergi ergl erhj eril erjl))
theorem piece12126 (ebab : P.b 0 1) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjm : P.b 9 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdj : P.r 3 9) (erem : P.r 4 12) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhk : P.r 7 10) (erhl : P.r 7 11) (erhm : P.r 7 12) (erim : P.r 8 12) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) : False :=
  fork2_9 P
    (fun ercj => cyrbdfklhmcj P erbd erbj ercj ercm erdf erfk erhl erhm erkl)
    (fun ebcj => fork4_9 P
    (fun erej => cyrbdfklhmej P erbd erbj erdf erej erem erfk erhl erhm erkl)
    (fun ebej => piece12124 P ebab ebbc ebcd ebcj ebck ebcl ebde ebef ebej ebfg ebgh ebgk ebhi ebij ebik ebjm eram erbd erbf erbh erbj erbk erbl ercm erdf erdj erem erfj erfk erfl erfm ergm erhk erhl erhm erim erjk erjl erkl))
theorem piece12169 (ebab : P.b 0 1) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erem : P.r 4 12) (erfh : P.r 5 7) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhk : P.r 7 10) (erhl : P.r 7 11) (erim : P.r 8 12) (erjk : P.r 9 10) (erjl : P.r 9 11) (erjm : P.r 9 12) (erkl : P.r 10 11) : False :=
  fork2_9 P
    (fun ercj => cyrbdhklfmcj P erbd erbj ercj ercm erdh erfl erfm erhk erkl)
    (fun ebcj => fork4_9 P
    (fun erej => cyrbdhklfmej P erbd erbj erdh erej erem erfl erfm erhk erkl)
    (fun ebej => piece12167 P ebab ebbc ebcd ebcj ebck ebcl ebde ebef ebej ebfg ebgh ebgk ebhi ebhm ebij ebik eram erbd erbf erbh erbj erbk erbl ercm erdf erdh erem erfh erfk erfl erfm ergm erhk erhl erim erjk erjl erjm erkl))
theorem piece12219 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (ebjm : P.b 9 12) (erac : P.r 0 2) (erai : P.r 0 8) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (erci : P.r 2 8) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erim : P.r 8 12) : False :=
  fork4_8 P
    (fun erei => fork4_7 P
    (fun ereh => cyracmbfdhei P erac erai erbf erbm ercm erdf erdh ereh erei)
    (fun ebeh => piece12216 P ebab ebad ebaf ebaj ebbc ebbi ebcd ebcf ebch ebcj ebde ebdi ebef ebeh ebfg ebfi ebgh ebhi ebhm ebij ebjm erac erai erbd erbf erbh erbm erci ercm erdf erdh erdj erdk erdm erei erem erfh erim))
    (fun ebei => cybadeibcfghmj P ebad ebaj ebbc ebbi ebcf ebde ebei ebfg ebgh ebhm ebjm)
theorem piece12256 (ebab : P.b 0 1) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erem : P.r 4 12) (erfh : P.r 5 7) (erfk : P.r 5 10) (ergm : P.r 6 12) (erhk : P.r 7 10) (erhl : P.r 7 11) (erhm : P.r 7 12) (erim : P.r 8 12) (erjk : P.r 9 10) (erjl : P.r 9 11) (erjm : P.r 9 12) (erkl : P.r 10 11) : False :=
  fork2_9 P
    (fun ercj => cyrbdfklhmcj P erbd erbj ercj ercm erdf erfk erhl erhm erkl)
    (fun ebcj => fork4_9 P
    (fun erej => cyrbdfklhmej P erbd erbj erdf erej erem erfk erhl erhm erkl)
    (fun ebej => piece12254 P ebab ebbc ebcd ebcj ebck ebcl ebde ebef ebej ebfg ebfm ebgh ebgk ebhi ebij ebik eram erbd erbf erbh erbj erbk erbl ercm erdf erdh erem erfh erfk ergm erhk erhl erhm erim erjk erjl erjm erkl))
theorem piece12294 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjm : P.b 9 12) (erai : P.r 0 8) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (erci : P.r 2 8) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erim : P.r 8 12) : False :=
  fork0_2 P
    (fun erac => fork4_8 P
    (fun erei => piece12290 P ebab ebad ebah ebaj ebbc ebbi ebcd ebcf ebch ebcj ebde ebdi ebef ebfg ebfm ebgh ebhi ebij ebjm erac erai erbd erbf erbh erbm erci ercm erdf erdh erdj erdk erdm erei erem erfh erim)
    (fun ebei => cybadeibchgfmj P ebad ebaj ebbc ebbi ebch ebde ebei ebfg ebfm ebgh ebjm))
    (fun ebac => cybacbidekgfmj P ebac ebaj ebbc ebbi ebde ebdi ebek ebfg ebfm ebgk ebjm)
theorem piece12330 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (erac : P.r 0 2) (erai : P.r 0 8) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erci : P.r 2 8) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erim : P.r 8 12) : False :=
  fork2_9 P
    (fun ercj => cyracjdfhbmi P erac erai erbh erbm ercj erdf erdj erfh erim)
    (fun ebcj => fork4_8 P
    (fun erei => piece12327 P ebab ebad ebah ebaj ebak ebbc ebbi ebcd ebcf ebch ebcj ebck ebde ebdi ebef ebfg ebfi ebfm ebgh ebgk ebhi ebhm ebij erac eram erbd erbf erbh erbj erbm erci erdf erdh erdj erdk erdm erei erfh erim)
    (fun ebei => cybadeibcfmhgk P ebad ebak ebbc ebbi ebcf ebde ebei ebfm ebgh ebgk ebhm))
theorem piece12366 (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erem : P.r 4 12) (erfh : P.r 5 7) (erfk : P.r 5 10) (ergm : P.r 6 12) (erhk : P.r 7 10) (erhl : P.r 7 11) (erhm : P.r 7 12) (erim : P.r 8 12) (erjk : P.r 9 10) (erjl : P.r 9 11) (erjm : P.r 9 12) : False :=
  fork10_11 P
    (fun erkl => fork2_9 P
    (fun ercj => cyrbdfklhmcj P erbd erbj ercj ercm erdf erfk erhl erhm erkl)
    (fun ebcj => piece12364 P ebab ebbc ebcd ebcj ebck ebcl ebde ebdm ebef ebfg ebgh ebgk ebhi ebij ebik eram erbd erbf erbh erbj erbk erbl ercm erdf erdh erem erfh erfk ergm erhk erhl erhm erim erjk erjl erjm erkl))
    (fun ebkl => cybabcdefghikl P ebab ebal ebbc ebcd ebde ebef ebfg ebgh ebhi ebik ebkl)
theorem piece12405 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjm : P.b 9 12) (erai : P.r 0 8) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (erci : P.r 2 8) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erem : P.r 4 12) (erfm : P.r 5 12) (erim : P.r 8 12) : False :=
  fork0_2 P
    (fun erac => fork4_8 P
    (fun erei => piece12401 P ebab ebad ebaf ebah ebbc ebbi ebcd ebcf ebch ebcj ebde ebdm ebef ebfg ebfi ebgh ebhi ebij ebjm erac erai erbd erbf erbh erbm erci ercm erdf erdh erdj erdk erei erem erfm erim)
    (fun ebei => cybahgfcbiedmj P ebah ebaj ebbc ebbi ebcf ebde ebdm ebei ebfg ebgh ebjm))
    (fun ebac => cybacbifgkedmj P ebac ebaj ebbc ebbi ebde ebdm ebek ebfg ebfi ebgk ebjm)
theorem piece12442 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (erac : P.r 0 2) (erai : P.r 0 8) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erci : P.r 2 8) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erfh : P.r 5 7) (erfm : P.r 5 12) (erim : P.r 8 12) : False :=
  fork2_9 P
    (fun ercj => cyracjdfhbmi P erac erai erbh erbm ercj erdf erdj erfh erim)
    (fun ebcj => fork4_8 P
    (fun erei => piece12439 P ebab ebad ebaf ebaj ebak ebbc ebbi ebcd ebcf ebch ebcj ebde ebdm ebef ebfg ebfi ebgh ebgk ebhi ebhm ebij erac erai eram erbd erbf erbh erbj erbm erci ercm erdf erdh erdj erdk erei erfm erim)
    (fun ebei => cybahmdeibcfgk P ebah ebak ebbc ebbi ebcf ebde ebdm ebei ebfg ebgk ebhm))
theorem piece12512 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erac : P.r 0 2) (erae : P.r 0 4) (erai : P.r 0 8) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erci : P.r 2 8) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erem : P.r 4 12) (ergi : P.r 6 8) (ergm : P.r 6 12) (erim : P.r 8 12) : False :=
  fork2_6 P
    (fun ercg => fork2_4 P
    (fun erce => piece12508 P ebab ebad ebaf ebah ebaj ebak ebbc ebcd ebcf ebch ebck ebde ebdg ebdi ebdm ebef ebfg ebfi ebfm ebgh ebgj ebgk ebhi ebij ebik erac erae erai erbd erbf erbm erce ercg erci ercm erdf erdh erdj erdk erem ergi ergm erim)
    (fun ebce => cybafmdeckijgh P ebaf ebah ebce ebck ebde ebdm ebfm ebgh ebgj ebij ebik))
    (fun ebcg => cybahijcgdmfek P ebah ebak ebcg ebcj ebdg ebdm ebef ebek ebfm ebhi ebij)
theorem piece12551 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erem : P.r 4 12) (erfh : P.r 5 7) (erfk : P.r 5 10) (ergm : P.r 6 12) (erhk : P.r 7 10) (erhl : P.r 7 11) (erhm : P.r 7 12) (erim : P.r 8 12) (erjl : P.r 9 11) (erjm : P.r 9 12) (erkl : P.r 10 11) : False :=
  fork4_9 P
    (fun erej => cyrbdfklhmej P erbd erbj erdf erej erem erfk erhl erhm erkl)
    (fun ebej => fork6_9 P
    (fun ergj => cyrbdfklhmgj P erbd erbj erdf erfk ergj ergm erhl erhm erkl)
    (fun ebgj => piece12549 P ebab ebaj ebak ebal ebbc ebcd ebcj ebck ebcl ebde ebef ebej ebfg ebgh ebgj ebgk ebhi ebij ebik eram erbd erbf erbh ercm erdf erdh erem erfh erfk ergm erhk erim erjl erjm erkl))
theorem piece12597 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjm : P.b 9 12) (erac : P.r 0 2) (erai : P.r 0 8) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erci : P.r 2 8) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfm : P.r 5 12) (erim : P.r 8 12) : False :=
  fork4_8 P
    (fun erei => fork4_7 P
    (fun ereh => cyracmdfbhei P erac erai erbf erbh ercm erdf erdm ereh erei)
    (fun ebeh => piece12594 P ebab ebad ebaf ebah ebaj ebbc ebbi ebbm ebcd ebcf ebch ebcj ebde ebdi ebef ebeh ebfg ebfi ebgh ebhi ebij ebjm erac erai erbd erbf erbh erbj erbk erci ercm erdf erdm erei erem erfh erfm erim))
    (fun ebei => cybadeibmjcfgh P ebad ebah ebbi ebbm ebcf ebcj ebde ebei ebfg ebgh ebjm)
theorem piece12633 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (erac : P.r 0 2) (erai : P.r 0 8) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erci : P.r 2 8) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfm : P.r 5 12) (erim : P.r 8 12) : False :=
  fork4_8 P
    (fun erei => fork4_7 P
    (fun ereh => cyracmdfbhei P erac erai erbf erbh ercm erdf erdm ereh erei)
    (fun ebeh => piece12630 P ebab ebad ebaf ebah ebaj ebbc ebbi ebbm ebcd ebcf ebch ebcj ebck ebde ebdi ebef ebeh ebfg ebfi ebgh ebgk ebhi ebhm ebij erac eram erbd erbf erbh erbj erbk erci erdf erdm erei erfh erfm erim))
    (fun ebei => cybadeibmhcfgk P ebad ebak ebbi ebbm ebcf ebch ebde ebei ebfg ebgk ebhm)
theorem piece12689 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebbi : P.b 1 8) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfi : P.b 5 8) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erac : P.r 0 2) (erai : P.r 0 8) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercg : P.r 2 6) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdm : P.r 3 12) (erem : P.r 4 12) (ergm : P.r 6 12) (erim : P.r 8 12) : False :=
  fork6_9 P
    (fun ergj => cyracgjbfdmi P erac erai erbf erbj ercg erdf erdm ergj erim)
    (fun ebgj => fork6_8 P
    (fun ergi => piece12686 P ebab ebaf ebah ebbc ebbg ebbi ebbm ebcd ebcf ebch ebcj ebck ebde ebef ebek ebfi ebfm ebgh ebgj ebgk ebhi ebij ebik erac erai erbd erbf erbh erbj erbk ercg ercm erdf erdm erem ergi ergm erim)
    (fun ebgi => cybafmbigkedch P ebaf ebah ebbi ebbm ebcd ebch ebde ebek ebfm ebgi ebgk))
theorem piece12789 (ebab : P.b 0 1) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erac : P.r 0 2) (erae : P.r 0 4) (erag : P.r 0 6) (erai : P.r 0 8) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erce : P.r 2 4) (ercg : P.r 2 6) (erci : P.r 2 8) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (ereg : P.r 4 6) (erei : P.r 4 8) (erfh : P.r 5 7) (ergi : P.r 6 8) (ergm : P.r 6 12) (erhm : P.r 7 12) (erim : P.r 8 12) : False :=
  fork3_8 P
    (fun erdi => cyracegmhbdi P erac erai erbd erbh erce erdi ereg ergm erhm)
    (fun ebdi => fork5_8 P
    (fun erfi => cyracegmhbfi P erac erai erbf erbh erce ereg erfi ergm erhm)
    (fun ebfi => piece12787 P ebab ebbc ebbi ebbm ebcd ebde ebdi ebdm ebef ebek ebfg ebfi ebfm ebgh ebgk ebhi ebij ebik erac erae erag eram erbd erbf erbh erbj erbk erce ercg erci ercm erdf erdh ereg erei erfh ergi ergm erhm erim))
theorem piece12836 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (ebik : P.b 8 10) (erac : P.r 0 2) (erae : P.r 0 4) (erag : P.r 0 6) (erai : P.r 0 8) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erce : P.r 2 4) (ercg : P.r 2 6) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (ereg : P.r 4 6) (erei : P.r 4 8) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergi : P.r 6 8) (ergm : P.r 6 12) (erhj : P.r 7 9) (erim : P.r 8 12) (erjm : P.r 9 12) : False :=
  fork3_8 P
    (fun erdi => cyracegmjbdi P erac erai erbd erbj erce erdi ereg ergm erjm)
    (fun ebdi => fork5_8 P
    (fun erfi => cyracegmjbfi P erac erai erbf erbj erce ereg erfi ergm erjm)
    (fun ebfi => piece12834 P ebab ebaj ebbc ebbi ebbm ebcd ebde ebdi ebdm ebef ebek ebfg ebfi ebfm ebgh ebgk ebhi ebhm ebij ebik erac erae erag eram erbd erbf erbh erbj erbk erce ercg ercm erdf erdh erdj ereg erei erem erfh erfj ergi erhj erim erjm))
theorem piece12922 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjm : P.b 9 12) (erac : P.r 0 2) (erae : P.r 0 4) (erai : P.r 0 8) (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erce : P.r 2 4) (ercg : P.r 2 6) (erci : P.r 2 8) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdl : P.r 3 11) (ereg : P.r 4 6) (erei : P.r 4 8) (erem : P.r 4 12) (ergi : P.r 6 8) (ergl : P.r 6 11) (ergm : P.r 6 12) (eril : P.r 8 11) (erim : P.r 8 12) (erlm : P.r 11 12) : False :=
  fork1_4 P
    (fun erbe => cyracgimldbe P erac erae erbd erbe ercg erdl ergi erim erlm)
    (fun ebbe => fork4_9 P
    (fun erej => cyracgiejbdl P erac eral erbd erbj ercg erdl erei erej ergi)
    (fun ebej => piece12920 P ebab ebaj ebak ebbc ebbe ebbi ebbl ebcd ebde ebdm ebef ebej ebfg ebfm ebgh ebgk ebhi ebhm ebij ebik ebjm erac erae erai eral eram erbd erbf erbh erbj erbk erce ercg erci ercl ercm erdl ereg erei erem ergi ergl ergm eril erim erlm))
theorem piece12955 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjm : P.b 9 12) (erac : P.r 0 2) (erae : P.r 0 4) (erag : P.r 0 6) (erai : P.r 0 8) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erce : P.r 2 4) (ercg : P.r 2 6) (ercl : P.r 2 11) (erdf : P.r 3 5) (ereg : P.r 4 6) (erei : P.r 4 8) (erel : P.r 4 11) (erfl : P.r 5 11) (ergi : P.r 6 8) (ergl : P.r 6 11) (eril : P.r 8 11) (erim : P.r 8 12) : False :=
  fork3_8 P
    (fun erdi => cyraceglfbdi P erac erai erbd erbf erce erdi ereg erfl ergl)
    (fun ebdi => fork3_6 P
    (fun erdg => cyraceilfbdg P erac erag erbd erbf erce erdg erei erfl eril)
    (fun ebdg => piece12953 P ebab ebaj ebak ebbc ebbi ebbl ebcd ebde ebdg ebdi ebdm ebef ebfg ebfm ebgh ebgk ebhi ebhm ebij ebik ebjm erac erae erag erai eral erbd erbf erbh erbj erbk erce ercg ercl erdf ereg erei erel erfl ergi ergl eril erim))
theorem piece12986 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjm : P.b 9 12) (erac : P.r 0 2) (erae : P.r 0 4) (erag : P.r 0 6) (erai : P.r 0 8) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbj : P.r 1 9) (erbk : P.r 1 10) (erce : P.r 2 4) (ercg : P.r 2 6) (erci : P.r 2 8) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (ereg : P.r 4 6) (erei : P.r 4 8) (erel : P.r 4 11) (erfh : P.r 5 7) (ergi : P.r 6 8) (ergl : P.r 6 11) (ergm : P.r 6 12) (erhl : P.r 7 11) : False :=
  fork1_8 P
    (fun erbi => cyracelhfdbi P erac erai erbd erbi erce erdf erel erfh erhl)
    (fun ebbi => fork3_8 P
    (fun erdi => cyracelhfbdi P erac erai erbd erbf erce erdi erel erfh erhl)
    (fun ebdi => piece12984 P ebab ebaj ebak ebbc ebbi ebbl ebcd ebde ebdi ebdm ebef ebek ebfg ebgh ebgk ebhi ebhm ebij ebik ebjm erac erae erag erai eral erbd erbf erbj erbk erce ercg erci ercl erdf erdh ereg erei erel erfh ergi ergl ergm erhl))
theorem piece13096 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdl : P.b 3 11) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebhm : P.b 7 12) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjm : P.b 9 12) (erac : P.r 0 2) (erae : P.r 0 4) (erag : P.r 0 6) (erai : P.r 0 8) (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erce : P.r 2 4) (ercg : P.r 2 6) (erci : P.r 2 8) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (ereg : P.r 4 6) (erei : P.r 4 8) (erel : P.r 4 11) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergi : P.r 6 8) (ergl : P.r 6 11) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erim : P.r 8 12) (erjk : P.r 9 10) (erlm : P.r 11 12) : False :=
  fork9_11 P
    (fun erjl => fork1_8 P
    (fun erbi => cyracljhfdbi P erac erai erbd erbi ercl erdf erfh erhj erjl)
    (fun ebbi => piece13017 P ebab ebak ebbc ebbi ebbl ebbm ebcd ebde ebdm ebef ebek ebfg ebfm ebgh ebgk ebhi ebhm ebij ebik ebjm erac erae erag erai eral erbd erbf erbh erbk erce ercg ercl erdf erdh ereg erei erel erem erfh erfj erhj erjl))
    (fun ebjl => piece13095 P ebab ebaj ebak ebbc ebbl ebcd ebck ebde ebdl ebef ebek ebfg ebfl ebgh ebgk ebhi ebhl ebhm ebij ebik ebjl ebjm erac erae erai eral eram erbd erbf erbh erbj erbk erce ercg erci ercl ercm erdf erdh ereg erei erel erem erfh erfj ergi ergl ergm erhj erhk eril erim erjk erlm)
theorem piece13143 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjm : P.b 9 12) (ebkm : P.b 10 12) (erac : P.r 0 2) (erae : P.r 0 4) (erag : P.r 0 6) (erai : P.r 0 8) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) : False :=
  fork0_7 P
    (fun erah => cyraclkjfdbh P erac erah erbd erbh ercl erdf erfj erjk erkl)
    (fun ebah => fork0_5 P
    (fun eraf => cyraclkjhdbf P erac eraf erbd erbf ercl erdh erhj erjk erkl)
    (fun ebaf => piece13141 P ebab ebaf ebah ebaj ebak ebbc ebbm ebcd ebck ebde ebef ebfg ebgh ebhi ebhm ebij ebik ebjm ebkm erac erae erag erai eram erbd erbf erbh erbj erbk erbl ercl erdf erdh erdj erdk erdl erfh erfj erfk erhj erhk erhl erjk erjl erkl))
theorem piece13483 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfk : P.b 5 10) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (ebij : P.b 8 9) (eram : P.r 0 12) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbj : P.r 1 9) (ercm : P.r 2 12) (erdg : P.r 3 6) (erdi : P.r 3 8) (ereg : P.r 4 6) (erej : P.r 4 9) (erek : P.r 4 10) (erfm : P.r 5 12) (ergi : P.r 6 8) (erik : P.r 8 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  fork7_12 P
    (fun erhm => fork1_7 P
    (fun erbh => cyrbdgejkimh P erbd erbh erdg ereg erej erhm erik erim erjk)
    (fun ebbh => piece13481 P ebab ebaj ebak ebbc ebbh ebcd ebck ebde ebef ebfg ebfk ebgh ebgm ebhi ebhk ebij eram erbd erbe erbg erbi erbj ercm erdg erdi ereg erej erek erfm ergi erhm erik erjk erjm))
    (fun ebhm => cybabcdefgmhij P ebab ebaj ebbc ebcd ebde ebef ebfg ebgm ebhi ebhm ebij)
theorem piece13521 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (ebij : P.b 8 9) (eram : P.r 0 12) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbj : P.r 1 9) (ercm : P.r 2 12) (erdg : P.r 3 6) (erdi : P.r 3 8) (ereg : P.r 4 6) (erei : P.r 4 8) (erej : P.r 4 9) (erek : P.r 4 10) (erfm : P.r 5 12) (ergi : P.r 6 8) (erhm : P.r 7 12) (erik : P.r 8 10) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  fork1_5 P
    (fun erbf => cyrbdgeikjmf P erbd erbf erdg ereg erei erfm erik erjk erjm)
    (fun ebbf => fork5_8 P
    (fun erfi => cyrbdgekjmfi P erbd erbi erdg ereg erek erfi erfm erjk erjm)
    (fun ebfi => piece13519 P ebab ebaj ebbc ebbf ebbm ebcd ebck ebde ebef ebfg ebfi ebgh ebhi ebhk ebij eram erbd erbe erbg erbi erbj ercm erdg erdi ereg erei erej erfm ergi erhm erik erjk erjm))
theorem piece15242 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erek : P.r 4 10) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  fork3_12 P
    (fun erdm => fork5_12 P
    (fun erfm => piece15159 P ebab ebaj ebak ebbc ebcd ebck ebde ebef ebfg ebgh ebgk ebhi ebij ebik erbd erbf erbh erbj erbk erbm erdh erdj erdk erdm erek erfh erfj erfk erfm erhj erhk erhm erjk erjm)
    (fun ebfm => fork0_12 P
    (fun eram => fork4_12 P
    (fun erem => fork6_12 P
    (fun ergm => fork8_12 P
    (fun erim => fork6_9 P
    (fun ergj => cyrbdhfkemgj P erbd erbj erdh erek erem erfh erfk ergj ergm)
    (fun ebgj => fork1_6 P
    (fun erbg => cyrbdhfjkemg P erbd erbg erdh erek erem erfh erfj ergm erjk)
    (fun ebbg => fork1_8 P
    (fun erbi => cyrbdhfjkemi P erbd erbi erdh erek erem erfh erfj erim erjk)
    (fun ebbi => fork3_6 P
    (fun erdg => cyrbdgmekjhf P erbd erbf erdg erek erem erfh ergm erhj erjk)
    (fun ebdg => fork2_12 P
    (fun ercm => fork2_9 P
    (fun ercj => cyrbdhfkemcj P erbd erbj ercj ercm erdh erek erem erfh erfk)
    (fun ebcj => fork3_8 P
    (fun erdi => cyrbdimekjhf P erbd erbf erdi erek erem erfh erhj erim erjk)
    (fun ebdi => fork5_8 P
    (fun erfi => cyrbdhjkemif P erbd erbf erdh erek erem erfi erhj erim erjk)
    (fun ebfi => fork2_7 P
    (fun erch => cyrbdjfkemch P erbd erbh erch ercm erdj erek erem erfj erfk)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbdhjkemcf P erbd erbf ercf ercm erdh erek erem erhj erjk)
    (fun ebcf => fork0_7 P
    (fun erah => cyrahbdjfkem P erah eram erbd erbh erdj erek erem erfj erfk)
    (fun ebah => fork0_5 P
    (fun eraf => cyrafbdhjkem P eraf eram erbd erbf erdh erek erem erhj erjk)
    (fun ebaf => fork0_3 P
    (fun erad => cyradbfhjkem P erad eram erbd erbf erek erem erfh erhj erjk)
    (fun ebad => fork4_8 P
    (fun erei => cyrbdhfjmiek P erbd erbk erdh erei erek erfh erfj erim erjm)
    (fun ebei => fork4_6 P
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
    (fun _ ebdh => cybahdcbefikgj P ebah ebaj ebbc ebbe ebcd ebdh ebef ebfi ebgj ebgk ebik)
    (fun erdi _ => cyrbdimjhfke P erbd erbe erdi erek erfh erfk erhj erim erjm)
    (fun _ ebdj => cybahgkifebcdj P ebah ebaj ebbc ebbe ebcd ebdj ebef ebfi ebgh ebgk ebik)
    (fun _ ebdk => cybahgjifebcdk P ebah ebak ebbc ebbe ebcd ebdk ebef ebfi ebgh ebgj ebij)
    (fun erdl ebdl => fork11_12 P
    (fun erlm => cyrbdlmjhfke P erbd erbe erdl erek erfh erfk erhj erjm erlm)
    (fun eblm => cybabgeihcdlmf P ebab ebaf ebbg ebcd ebch ebdl ebeg ebei ebfm ebhi eblm))
    (fun _ ebdm => cybabeghijcfmd P ebab ebad ebbe ebcf ebcj ebdm ebeg ebfm ebgh ebhi ebij))
    (fun _ ebbf => cybabfedikgjch P ebab ebah ebbf ebch ebcj ebde ebdi ebef ebgj ebgk ebik)
    (fun erbg _ => cyrbdhfjkemg P erbd erbg erdh erek erem erfh erfj ergm erjk)
    (fun _ ebbh => cybabhcjgkifed P ebab ebad ebbh ebch ebcj ebde ebef ebfi ebgj ebgk ebik)
    (fun erbi _ => cyrbdhfjkemi P erbd erbi erdh erek erem erfh erfj erim erjk)
    (fun _ ebbj => cybabjchgkifed P ebab ebad ebbj ebch ebcj ebde ebef ebfi ebgh ebgk ebik)
    (fun _ ebbk => cybabkchgjifed P ebab ebad ebbk ebch ebck ebde ebef ebfi ebgh ebgj ebij)
    (fun erbl ebbl => fork11_12 P
    (fun erlm => cyrbdhfjkeml P erbd erbl erdh erek erem erfh erfj erjk erlm)
    (fun eblm => cybablmfcdgeih P ebab ebah ebbl ebcd ebcf ebdg ebeg ebei ebfm ebhi eblm))
    (fun _ ebbm => cybabmfcjihged P ebab ebad ebbm ebcf ebcj ebde ebeg ebfm ebgh ebhi ebij))))))))))))
    (fun ebcm => cybabcmfedghij P ebab ebaj ebbc ebcm ebde ebdg ebef ebfm ebgh ebhi ebij))))))
    (fun ebim => cybabcdefmihgk P ebab ebak ebbc ebcd ebde ebef ebfm ebgh ebgk ebhi ebim))
    (fun ebgm => cybabcdefmghij P ebab ebaj ebbc ebcd ebde ebef ebfm ebgh ebgm ebhi ebij))
    (fun ebem => cybabcdemfghij P ebab ebaj ebbc ebcd ebde ebem ebfg ebfm ebgh ebhi ebij))
    (fun ebam => cybajihgkcdefm P ebaj ebam ebcd ebck ebde ebef ebfm ebgh ebgk ebhi ebij)))
    (fun ebdm => fork0_12 P
    (fun eram => fork2_12 P
    (fun ercm => fork4_12 P
    (fun erem => fork8_12 P
    (fun erim => fork2_9 P
    (fun ercj => cyrbdhfkemcj P erbd erbj ercj ercm erdh erek erem erfh erfk)
    (fun ebcj => fork2_7 P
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
    (fun ebfi => fork6_12 P
    (fun ergm => fork6_9 P
    (fun ergj => cyrbdhfkemgj P erbd erbj erdh erek erem erfh erfk ergj ergm)
    (fun ebgj => fork1_6 P
    (fun erbg => cyrbdhfjkemg P erbd erbg erdh erek erem erfh erfj ergm erjk)
    (fun ebbg => fork0_5 P
    (fun eraf => cyrafbdhjkem P eraf eram erbd erbf erdh erek erem erhj erjk)
    (fun ebaf => fork2_5 P
    (fun ercf => cyrbdhjkemcf P erbd erbf ercf ercm erdh erek erem erhj erjk)
    (fun ebcf => fork4_8 P
    (fun erei => cyrbdhfjmiek P erbd erbk erdh erei erek erfh erfj erim erjm)
    (fun ebei => fork4_6 P
    (fun ereg => cyrbdhfjmgek P erbd erbk erdh ereg erek erfh erfj ergm erjm)
    (fun ebeg => fork0_4 P
    (fun erae => cyraekbdhfjm P erae eram erbd erbk erdh erek erfh erfj erjm)
    (fun ebae => fork2_4 P
    (fun erce => cyrbdhfjmcek P erbd erbk erce ercm erdh erek erfh erfj erjm)
    (fun ebce => star1 P
    (fun erab _ => cyrabdhfjkem P erab eram erbd erdh erek erem erfh erfj erjk)
    (fun erbc _ => cyrbcmekjfhd P erbc erbd ercm erdh erek erem erfh erfj erjk)
    (fun _ ebbd => cybabdefikgjch P ebab ebah ebbd ebch ebcj ebde ebef ebfi ebgj ebgk ebik)
    (fun erbe ebbe => star5 P
    (fun eraf _ => cyrafbdhjkem P eraf eram erbd erbf erdh erek erem erhj erjk)
    (fun _ ebbf => cybafbedikgjch P ebaf ebah ebbe ebbf ebch ebcj ebde ebdi ebgj ebgk ebik)
    (fun ercf _ => cyrbdhjkemcf P erbd erbf ercf ercm erdh erek erem erhj erjk)
    (fun _ ebdf => cybafdebikgjch P ebaf ebah ebbe ebbi ebch ebcj ebde ebdf ebgj ebgk ebik)
    (fun eref ebef => bad5_4_1 P ebbe ebef erbe eref)
    (fun erfg _ => cyrbdhjkemgf P erbd erbf erdh erek erem erfg ergm erhj erjk)
    (fun _ ebfh => cybahfcbedikgj P ebah ebaj ebbc ebbe ebcf ebde ebdi ebfh ebgj ebgk ebik)
    (fun erfi _ => cyrbdhjkemif P erbd erbf erdh erek erem erfi erhj erim erjk)
    (fun _ ebfj => cybahgkidebcfj P ebah ebaj ebbc ebbe ebcf ebde ebdi ebfj ebgh ebgk ebik)
    (fun _ ebfk => cybahgjidebcfk P ebah ebak ebbc ebbe ebcf ebde ebdi ebfk ebgh ebgj ebij)
    (fun erfl ebfl => fork11_12 P
    (fun erlm => cyrbdhjkemlf P erbd erbf erdh erek erem erfl erhj erjk erlm)
    (fun eblm => cybabgeihcflmd P ebab ebad ebbg ebcf ebch ebdm ebeg ebei ebfl ebhi eblm))
    (fun _ ebfm => cybabeghijcdmf P ebab ebaf ebbe ebcd ebcj ebdm ebeg ebfm ebgh ebhi ebij))
    (fun _ ebbf => cybabfedikgjch P ebab ebah ebbf ebch ebcj ebde ebdi ebef ebgj ebgk ebik)
    (fun erbg _ => cyrbdhfjkemg P erbd erbg erdh erek erem erfh erfj ergm erjk)
    (fun _ ebbh => cybabhckijgfed P ebab ebad ebbh ebch ebck ebde ebef ebfg ebgj ebij ebik)
    (fun erbi _ => cyrbdhfjkemi P erbd erbi erdh erek erem erfh erfj erim erjk)
    (fun _ ebbj => cybabjckihgfed P ebab ebad ebbj ebcj ebck ebde ebef ebfg ebgh ebhi ebik)
    (fun _ ebbk => cybabkcjihgfed P ebab ebad ebbk ebcj ebck ebde ebef ebfg ebgh ebhi ebij)
    (fun erbl ebbl => fork11_12 P
    (fun erlm => cyrbdhfjkeml P erbd erbl erdh erek erem erfh erfj erjk erlm)
    (fun eblm => cybablmdcegfih P ebab ebah ebbl ebcd ebce ebdm ebeg ebfg ebfi ebhi eblm))
    (fun _ ebbm => cybabmdcjihgfe P ebab ebae ebbm ebcd ebcj ebdm ebef ebfg ebgh ebhi ebij))))))))))
    (fun ebgm => cybahgmdefibcj P ebah ebaj ebbc ebbi ebcj ebde ebdm ebef ebfi ebgh ebgm)))))))))
    (fun ebim => cybabckgfedmij P ebab ebaj ebbc ebck ebde ebdm ebef ebfg ebgk ebij ebim))
    (fun ebem => cybabcdmefghij P ebab ebaj ebbc ebcd ebdm ebef ebem ebfg ebgh ebhi ebij))
    (fun ebcm => cybabcmdefghij P ebab ebaj ebbc ebcm ebde ebdm ebef ebfg ebgh ebhi ebij))
    (fun ebam => cybabckihgfedm P ebab ebam ebbc ebck ebde ebdm ebef ebfg ebgh ebhi ebik))
end WildCycles.Ring.G10
