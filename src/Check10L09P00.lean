import Check10L00P00
import Check10L00P08
import Check10L01P00
import Check10L01P07
import Check10L03P00
import Check10L04P00
import Check10L07P00
import Check10L08P00
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Ring.G10
variable (P : Panel 10)
theorem piece3520 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (ebij : P.b 8 9) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbj : P.r 1 9) (erdf : P.r 3 5) (erdg : P.r 3 6) (erfi : P.r 5 8) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergj : P.r 6 9) (ergk : P.r 6 10) (ergm : P.r 6 12) (erik : P.r 8 10) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  fork2_12 P
    (fun ercm => fork4_12 P
    (fun erem => piece3518 P ebab ebaj ebbc ebcd ebck ebde ebdm ebef ebfg ebgh ebhi ebhk ebij eram erbd erbf erbg erbi erbj ercm erdf erdg erem erfi erfk erfm ergj ergk ergm erik erjk erjm)
    (fun ebem => cybabcdmefghij P ebab ebaj ebbc ebcd ebdm ebef ebem ebfg ebgh ebhi ebij))
    (fun ebcm => cybabcmdefghij P ebab ebaj ebbc ebcm ebde ebdm ebef ebfg ebgh ebhi ebij)
theorem piece3557 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbj : P.r 1 9) (erdf : P.r 3 5) (erdg : P.r 3 6) (erfi : P.r 5 8) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergj : P.r 6 9) (ergk : P.r 6 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  fork0_12 P
    (fun eram => fork2_12 P
    (fun ercm => piece3555 P ebab ebaj ebak ebbc ebbm ebcd ebck ebde ebef ebfg ebgh ebhi ebhk ebij eram erbd erbf erbg erbi erbj ercm erdf erdg erfi erfk erfm ergj ergk erik erjk erjm)
    (fun ebcm => cybabmcdefghij P ebab ebaj ebbm ebcd ebcm ebde ebef ebfg ebgh ebhi ebij))
    (fun ebam => cybajihgfedcbm P ebaj ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi ebij)
theorem piece3724 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebci : P.b 2 8) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhk : P.r 7 10) (erhm : P.r 7 12) (erik : P.r 8 10) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork6_12 P
    (fun ergm => fork1_11 P
    (fun erbl => piece3691 P ebab ebaj ebak ebbc ebcd ebck ebde ebef ebek ebfg ebgh ebgk ebhi ebij ebim eram erbd erbl ercm erdf erdj erem erfh erfk ergm erhk erhm erik erjk erjm)
    (fun ebbl => piece3694 P ebab ebaj ebak ebbc ebbl ebcd ebci ebde ebef ebek ebfg ebgh ebhi ebij eram erbd erbf erfh erhk erjk erjm))
    (fun ebgm => fork7_9 P
    (fun erhj => piece3722 P ebab ebaj ebak ebbc ebcd ebci ebck ebde ebef ebek ebfg ebgh ebgm ebhi ebij ebim eram erbd erbf erbh erbj erbm ercm erdf erdh erem erfh erfj erfk erhj erhk erik erjk erjm erkm)
    (fun ebhj => cybabcdefgmihj P ebab ebaj ebbc ebcd ebde ebef ebfg ebgm ebhi ebhj ebim))
theorem piece3796 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork3_11 P
    (fun erdl => fork9_11 P
    (fun erjl => piece3794 P ebab ebaj ebak ebbc ebcd ebck ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebil ebim eram erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdk erdl erdm erfh erfj erfk erhj erhk erik erjk erjl erkm)
    (fun ebjl => cybabcdefghilj P ebab ebaj ebbc ebcd ebde ebef ebfg ebgh ebhi ebil ebjl))
    (fun ebdl => cybabcdlihgfek P ebab ebak ebbc ebcd ebdl ebef ebek ebfg ebgh ebhi ebil)
theorem piece3856 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkm : P.r 10 12) : False :=
  fork4_11 P
    (fun erel => cyrbdfhjkmel P erbd erbl erdf erel erem erfh erhj erjk erkm)
    (fun ebel => fork11_12 P
    (fun erlm => piece3854 P ebab ebaj ebak ebal ebbc ebcd ebck ebcm ebde ebef ebek ebel ebfg ebgh ebgk ebgm ebhi ebij ebil ebim eram erbd erbf erbh erbj erbk erbl erbm erdf erdh erdj erdk erdl erdm erem erfh erfj erfk erfm erhj erhk erik erjk erjl erkm erlm)
    (fun eblm => cybabcmlefghij P ebab ebaj ebbc ebcm ebef ebel ebfg ebgh ebhi ebij eblm))
theorem piece3889 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork9_11 P
    (fun erjl => fork0_11 P
    (fun eral => cyralbdfhjkm P eral eram erbd erbl erdf erfh erhj erjk erkm)
    (fun ebal => piece3887 P ebab ebaj ebak ebal ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebhi ebij ebil ebim eram erbd erbf erbh erbj erbk erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfm ergm erhj erhk erik erjk erjl erkm))
    (fun ebjl => cybabcdefghilj P ebab ebaj ebbc ebcd ebde ebef ebfg ebgh ebhi ebil ebjl)
theorem piece4025 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_3 P
    (fun erad => cyradbfhjklm P erad eram erbd erbf erfh erhj erjk erkl erlm)
    (fun ebad => fork0_7 P
    (fun erah => cyrahbdfjklm P erah eram erbd erbh erdf erfj erjk erkl erlm)
    (fun ebah => piece4023 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbi ebcd ebck ebcm ebde ebdi ebef ebek ebem ebfg ebfi ebgh ebgk ebgm ebhi ebij ebil ebim eram erbd erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfl erfm erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece4144 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkm : P.r 10 12) : False :=
  fork2_11 P
    (fun ercl => cyrbdfhjkmcl P erbd erbl ercl ercm erdf erfh erhj erjk erkm)
    (fun ebcl => fork4_11 P
    (fun erel => cyrbdfhjkmel P erbd erbl erdf erel erem erfh erhj erjk erkm)
    (fun ebel => piece4142 P ebab ebaj ebak ebam ebbc ebcd ebck ebcl ebde ebef ebek ebel ebfg ebgh ebgk ebgm ebhi ebij ebil ebim erbd erbf erbh erbj erbk erbl erbm ercm erdf erdh erdj erdk erdl erdm erem erfh erfj erfk erfm erhj erhk erik erjk erjl erkm))
theorem piece4173 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkm : P.r 10 12) : False :=
  fork11_12 P
    (fun erlm => fork10_11 P
    (fun erkl => piece4171 P ebab ebaj ebak ebam ebbc ebcd ebck ebcl ebde ebef ebek ebem ebfg ebgh ebgk ebgl ebhi ebij ebil ebim erbd erbf erbh erbj erbk erbl erbm ercm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfm ergm erhj erhk erik erjk erjl erkl erkm erlm)
    (fun ebkl => cybabclkefghij P ebab ebaj ebbc ebcl ebef ebek ebfg ebgh ebhi ebij ebkl))
    (fun eblm => cybabcdefghilm P ebab ebam ebbc ebcd ebde ebef ebfg ebgh ebhi ebil eblm)
theorem piece4299 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_8 P
    (fun erbi => cyrbikdfhjlm P erbi erbm erdf erdk erfh erhj erik erjl erlm)
    (fun ebbi => fork3_8 P
    (fun erdi => cyrbfhjlmdik P erbf erbk erdi erdm erfh erhj erik erjl erlm)
    (fun ebdi => piece4297 P ebab ebaj ebak ebam ebbc ebbi ebcd ebcf ebch ebcj ebck ebcl ebde ebdi ebef ebek ebem ebfg ebfi ebgh ebgk ebgm ebhi ebij ebil ebim erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfl erfm erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece4369 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork9_11 P
    (fun erjl => fork4_11 P
    (fun erel => cyrbdfhjkmel P erbd erbl erdf erel erem erfh erhj erjk erkm)
    (fun ebel => piece4367 P ebab ebaj ebak ebam ebbc ebcd ebck ebcm ebde ebef ebek ebel ebfg ebgh ebgk ebhi ebij ebil ebim erbd erbf erbh erbj erbk erbl erbm erdf erdh erdj erdk erdl erdm erem erfh erfj erfk erfm ergm erhj erhk erik erjk erjl erkm))
    (fun ebjl => cybabcdefghilj P ebab ebaj ebbc ebcd ebde ebef ebfg ebgh ebhi ebil ebjl)
theorem piece4494 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_7 P
    (fun ereh => cyrbdfjklmeh P erbd erbh erdf ereh erem erfj erjk erkl erlm)
    (fun ebeh => fork1_4 P
    (fun erbe => cyrbemdfhjkl P erbe erbl erdf erdm erem erfh erhj erjk erkl)
    (fun ebbe => piece4492 P ebab ebaj ebak ebam ebbc ebbe ebcd ebck ebcm ebde ebef ebeh ebej ebek ebel ebfg ebgh ebgk ebgm ebhi ebij ebil ebim erbd erbf erbh erbj erbk erbl erbm erdf erdh erdj erdk erdl erdm erem erfh erfj erfk erfl erfm erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece4611 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_8 P
    (fun erdi => cyrbfhjlmdik P erbf erbk erdi erdm erfh erhj erik erjl erlm)
    (fun ebdi => fork5_8 P
    (fun erfi => cyrbdhjlmfik P erbd erbk erdh erfi erfm erhj erik erjl erlm)
    (fun ebfi => piece4609 P ebab ebaj ebak ebam ebbc ebbg ebcd ebck ebcm ebde ebdg ebdi ebef ebek ebem ebfg ebfi ebgh ebgj ebgk ebgl ebhi ebij ebil ebim erbd erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfl erfm ergm erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece4734 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_3 P
    (fun erad => cyradbfhjkml P erad eral erbd erbf erfh erhj erjk erkm erlm)
    (fun ebad => fork0_7 P
    (fun erah => cyrahbdfjkml P erah eral erbd erbh erdf erfj erjk erkm erlm)
    (fun ebah => piece4732 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbi ebcd ebck ebcm ebde ebdi ebef ebek ebem ebfg ebfi ebgh ebgk ebgm ebhi ebij ebil ebim eral erbd erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfl erfm erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece5133 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_11 P
    (fun ercl => fork2_5 P
    (fun ercf => cyrbdhjkmlcf P erbd erbf ercf ercl erdh erhj erjk erkm erlm)
    (fun ebcf => piece4814 P ebab ebaj ebak ebal ebam ebbc ebbi ebcd ebcf ebck ebcm ebde ebdi ebef ebek ebem ebfg ebfi ebgh ebgk ebgm ebhi ebij ebil ebim erbd erbf erbh erbj erbl erbm ercl erdf erdh erdj erdk erdl erdm erfh erfj erfk erfl erfm erhj erhk erik erjk erjl erkl erkm erlm))
    (fun ebcl => fork4_11 P
    (fun erel => piece4872 P ebab ebaj ebak ebal ebam ebbc ebcd ebck ebcl ebcm ebde ebdi ebef ebek ebfg ebfi ebgh ebgk ebgm ebhi ebij ebil erbd erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erel erfh erfj erfk erfl erfm erhj erhk erik erjk erjl erkl erkm erlm)
    (fun ebel => piece5131 P ebab ebaj ebak ebal ebam ebbc ebbi ebcd ebck ebcl ebcm ebde ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgk ebgm ebhi ebij ebil ebim erbd erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfl erfm erhj erhk erhl erik erjk erjl erkl erkm erlm))
theorem piece5208 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebim : P.b 8 12) (ebjl : P.b 9 11) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergl : P.r 6 11) (erhj : P.r 7 9) (erik : P.r 8 10) (eril : P.r 8 11) (erjk : P.r 9 10) : False :=
  fork0_7 P
    (fun erah => cyrahbdfjkil P erah eral erbd erbh erdf erfj erik eril erjk)
    (fun ebah => fork2_5 P
    (fun ercf => cyrbdhjkilcf P erbd erbf ercf ercl erdh erhj erik eril erjk)
    (fun ebcf => piece5206 P ebab ebah ebaj ebbc ebbl ebcd ebcf ebch ebcj ebcm ebde ebef ebeh ebej ebfg ebfl ebgh ebgj ebgm ebhi ebhl ebij ebim ebjl eral erbd erbf erbj erbk erdf erdh erdj erdk erdm erel erfh erfk ergl erhj erik eril erjk))
theorem piece5307 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) : False :=
  fork6_12 P
    (fun ergm => fork8_12 P
    (fun erim => piece5305 P ebab ebaj ebbc ebcd ebck ebde ebef ebek ebfg ebgh ebgk ebhi ebhm ebij erbd erbf erbh erbj erbk ercm erdf erdh erdj erdk erem erfh erfj erfm ergm erhk erik erim erjk)
    (fun ebim => cybabcdefghmij P ebab ebaj ebbc ebcd ebde ebef ebfg ebgh ebhm ebij ebim))
    (fun ebgm => cybabcdefgmhij P ebab ebaj ebbc ebcd ebde ebef ebfg ebgm ebhi ebhm ebij)
theorem piece5342 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) : False :=
  fork8_12 P
    (fun erim => fork1_6 P
    (fun erbg => cyrbgmikdhfj P erbg erbj erdh erdk erfh erfj ergm erik erim)
    (fun ebbg => piece5339 P ebab ebaj ebbc ebbg ebcd ebck ebde ebef ebek ebfg ebfm ebgh ebgk ebhi ebij eram erbd erbf erbh erbj erbk ercm erdf erdh erdj erdk erdm erem erfh erfj ergm erhk erik erim erjk))
    (fun ebim => cybabcdefmihgk P ebab ebak ebbc ebcd ebde ebef ebfm ebgh ebgk ebhi ebim)
theorem piece5386 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) : False :=
  fork8_12 P
    (fun erim => fork1_6 P
    (fun erbg => cyrbgmikdhfj P erbg erbj erdh erdk erfh erfj ergm erik erim)
    (fun ebbg => piece5384 P ebab ebaj ebbc ebbg ebcd ebck ebde ebdm ebef ebek ebfg ebgh ebgk ebhi ebij eram erbd erbf erbh erbj erbk erbm ercm erdf erdh erdj erdk erem erfh erfj ergm erhk erik erim erjk))
    (fun ebim => cybabcdmihgfek P ebab ebak ebbc ebcd ebdm ebef ebek ebfg ebgh ebhi ebim)
theorem piece5447 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbg : P.b 1 6) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbk : P.r 1 10) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erik : P.r 8 10) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  fork0_3 P
    (fun erad => cyradbhfjkim P erad eram erbd erbh erfh erfj erik erim erjk)
    (fun ebad => fork3_12 P
    (fun erdm => piece5411 P ebab ebad ebaf ebaj ebbc ebbe ebbm ebcd ebcf ebch ebcj ebck ebde ebdg ebef ebeh ebek ebfg ebgh ebgj ebgk ebhi ebij eram erbd erbf erbh erbk ercm erdh erdj erdm erem erfh erfj ergm erik erim erjk)
    (fun ebdm => piece5445 P ebab ebad ebaf ebah ebaj ebbc ebbe ebbg ebbm ebcd ebcf ebch ebcj ebde ebdg ebdm ebef ebeh ebej ebek ebfg ebgh ebgj ebgk ebhi ebij eram erbd erbf erbk ercm erdf erdh erdj erdk erfh erfj erik erjk))
theorem piece5566 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjl : P.b 9 11) (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (ergl : P.r 6 11) (erhj : P.r 7 9) (eril : P.r 8 11) (erim : P.r 8 12) (erjm : P.r 9 12) : False :=
  fork2_5 P
    (fun ercf => cyralcfbdhjm P eral eram erbd erbf ercf ercl erdh erhj erjm)
    (fun ebcf => fork0_5 P
    (fun eraf => cyrafbdhjmcl P eraf eral erbd erbf ercl ercm erdh erhj erjm)
    (fun ebaf => piece5564 P ebab ebaf ebaj ebbc ebcd ebcf ebch ebcj ebde ebef ebeh ebej ebfg ebgh ebgj ebgk ebhi ebhl ebij ebik ebjl eral eram erbd erbf erbk erbm ercl ercm erdf erdh erdj erdm erel erfh ergl erhj eril erim erjm))
theorem piece5670 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork1_11 P
    (fun erbl => fork0_11 P
    (fun eral => cyralbdfhjkm P eral eram erbd erbl erdf erfh erhj erjk erkm)
    (fun ebal => piece5658 P ebab ebaj ebak ebal ebbc ebcd ebck ebde ebef ebfg ebgh ebgk ebgm ebhi ebij ebik eram erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdm erem erfh erfj erhj erhk erjk erkm))
    (fun ebbl => piece5669 P ebab ebaj ebak ebbc ebbl ebcd ebck ebde ebef ebek ebfg ebgh ebgk ebgm ebhi ebij ebik eram erbd erbf erbh ercm erdf erdh erfh erfj erhj erjk erjm erkm)
theorem piece5723 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork0_11 P
    (fun eral => cyralbdfhjkm P eral eram erbd erbl erdf erfh erhj erjk erkm)
    (fun ebal => fork2_11 P
    (fun ercl => cyrbdfhjkmcl P erbd erbl ercl ercm erdf erfh erhj erjk erkm)
    (fun ebcl => piece5721 P ebab ebaj ebal ebbc ebcd ebck ebcl ebde ebef ebek ebem ebfg ebgh ebgk ebhi ebij ebik ebim eram erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdm erfh erfj ergm erhj erhk erjk erkm))
theorem piece5766 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork1_11 P
    (fun erbl => fork0_11 P
    (fun eral => cyralbdfhjkm P eral eram erbd erbl erdf erfh erhj erjk erkm)
    (fun ebal => piece5764 P ebab ebaj ebak ebal ebbc ebcd ebck ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebik eram erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdm erfh erfj erhj erhk erim erjk erkm))
    (fun ebbl => piece5696 P ebab ebaj ebak ebbc ebbl ebcd ebck ebde ebef ebek ebem ebfg ebgh ebgk ebhi ebij ebik eram erbd erbf erbh ercm erdf erdh erfh erfj erhj erjk erjm erkm)
theorem piece5893 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_5 P
    (fun ercf => cyrbdhjklmcf P erbd erbf ercf ercm erdh erhj erjk erkl erlm)
    (fun ebcf => fork0_7 P
    (fun erah => cyrahbdfjklm P erah eram erbd erbh erdf erfj erjk erkl erlm)
    (fun ebah => piece5891 P ebab ebah ebaj ebak ebal ebbc ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebek ebem ebfg ebgh ebgk ebhi ebij ebik ebim eram erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdl erdm erfh erfj erfl erfm erhj erhk erjk erkl erkm erlm))
theorem piece5933 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork11_12 P
    (fun erlm => fork10_11 P
    (fun erkl => piece5931 P ebab ebaj ebak ebal ebbc ebcd ebck ebcm ebde ebef ebek ebel ebfg ebgh ebhi ebij ebik eram erbd erbf erbh erbj erbm erdf erdh erdj erdl erdm erem erfh erfj ergm erhj erhk erjk erkl erkm erlm)
    (fun ebkl => cybabcdefghikl P ebab ebal ebbc ebcd ebde ebef ebfg ebgh ebhi ebik ebkl))
    (fun eblm => cybabcmlefghij P ebab ebaj ebbc ebcm ebef ebel ebfg ebgh ebhi ebij eblm)
theorem piece5975 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork4_11 P
    (fun erel => cyrbdfhjkmel P erbd erbl erdf erel erem erfh erhj erjk erkm)
    (fun ebel => fork11_12 P
    (fun erlm => piece5973 P ebab ebaj ebak ebal ebbc ebcd ebck ebcm ebde ebef ebek ebel ebfg ebgh ebgk ebhi ebij ebik eram erbd erbf erbh erbj erbm erdf erdh erdj erdl erdm erem erfh erfj erhj erhk erim erjk erkm erlm)
    (fun eblm => cybabcmlefghij P ebab ebaj ebbc ebcm ebef ebel ebfg ebgh ebhi ebij eblm))
theorem piece6076 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_4 P
    (fun erbe => cyrbdfhjklme P erbd erbe erdf erem erfh erhj erjk erkl erlm)
    (fun ebbe => fork0_7 P
    (fun erah => cyrahbdfjklm P erah eram erbd erbh erdf erfj erjk erkl erlm)
    (fun ebah => piece6074 P ebab ebah ebaj ebak ebal ebbc ebbe ebcd ebck ebcm ebde ebef ebeh ebej ebek ebfg ebgh ebgk ebgm ebhi ebij ebik ebim eram erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erem erfh erfj erfl erfm erhj erhk erjk erkl erkm erlm))
theorem piece6111 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork3_11 P
    (fun erdl => fork6_11 P
    (fun ergl => cyrbdfhjkmgl P erbd erbl erdf erfh ergl ergm erhj erjk erkm)
    (fun ebgl => piece6109 P ebab ebaj ebak ebal ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebgl ebhi ebij ebik eram erbd erbf erbh erbj erbm erdf erdh erdj erdl erdm erfh erfj ergm erhj erhk erim erjk erkm))
    (fun ebdl => cybajihgfekcdl P ebaj ebal ebcd ebck ebdl ebef ebek ebfg ebgh ebhi ebij)
theorem piece6207 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_6 P
    (fun erdg => cyrbdgmlkjhf P erbd erbf erdg erfh ergm erhj erjk erkl erlm)
    (fun ebdg => fork0_3 P
    (fun erad => cyradbfhjklm P erad eram erbd erbf erfh erhj erjk erkl erlm)
    (fun ebad => piece6205 P ebab ebad ebaj ebak ebal ebbc ebbg ebcd ebck ebcm ebde ebdg ebef ebek ebem ebfg ebgh ebgj ebgk ebhi ebij ebik ebim eram erbd erbf erbh erbj erbm erdf erdh erdj erdl erdm erfh erfj erfl erfm ergm erhj erhk erjk erkl erkm erlm))
theorem piece6305 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_3 P
    (fun erad => cyradbfhjklm P erad eram erbd erbf erfh erhj erjk erkl erlm)
    (fun ebad => fork0_7 P
    (fun erah => cyrahbdfjklm P erah eram erbd erbh erdf erfj erjk erkl erlm)
    (fun ebah => piece6303 P ebab ebad ebaf ebah ebaj ebal ebbc ebbi ebcd ebck ebcm ebde ebdi ebef ebek ebem ebfg ebfi ebgh ebgk ebgm ebhi ebij ebik ebil eram erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfl erfm erhj erhk erim erjk erkl erkm erlm))
theorem piece6738 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_11 P
    (fun erel => piece6479 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebcd ebck ebcl ebcm ebde ebef ebek ebfg ebgh ebgk ebgm ebhi ebij ebik ebim eram erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erel erfh erfj erfl erfm erhj erhk erjk erkl erkm erlm)
    (fun ebel => fork6_11 P
    (fun ergl => piece6529 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebcd ebck ebcl ebcm ebde ebef ebek ebel ebem ebfg ebgh ebgk ebhi ebij ebik ebim eram erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfl erfm ergl erhj erhk erjk erkl erkm erlm)
    (fun ebgl => piece6736 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebcd ebck ebcl ebcm ebde ebef ebek ebel ebem ebfg ebgh ebgk ebgl ebhi ebij ebik ebim eram erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm erhj erhk erjk erkl erkm erlm))
theorem piece6795 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjl : P.b 9 11) (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork6_11 P
    (fun ergl => fork8_11 P
    (fun eril => piece6793 P ebab ebaj ebak ebbc ebbl ebcd ebck ebcm ebde ebef ebfg ebfl ebgh ebhi ebhl ebij ebik ebjl eral eram erbd erbf erbh erbj erbk erbm ercl erdf erdh erdj erdm erel erfh erfj erfm ergl erhj erhk erhm eril erjk erjm erkm)
    (fun ebil => cybablihgfedck P ebab ebak ebbl ebcd ebck ebde ebef ebfg ebgh ebhi ebil))
    (fun ebgl => cybablgfedckij P ebab ebaj ebbl ebcd ebck ebde ebef ebfg ebgl ebij ebik)
theorem piece6834 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork4_11 P
    (fun erel => cyrbdfhjkmel P erbd erbl erdf erel erem erfh erhj erjk erkm)
    (fun ebel => fork6_11 P
    (fun ergl => cyrbdfhjkmgl P erbd erbl erdf erfh ergl ergm erhj erjk erkm)
    (fun ebgl => piece6832 P ebab ebaj ebak ebam ebbc ebcd ebck ebcl ebde ebef ebek ebel ebfg ebgh ebgl ebhi ebij ebik erbd erbf erbh erbj erbm ercm erdf erdh erdm erem erfh erfj erfm ergm erhj erhk erjk))
theorem piece6882 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork4_11 P
    (fun erel => cyrbdfhjkmel P erbd erbl erdf erel erem erfh erhj erjk erkm)
    (fun ebel => fork8_11 P
    (fun eril => cyrbdfhjkmil P erbd erbl erdf erfh erhj eril erim erjk erkm)
    (fun ebil => piece6880 P ebab ebaj ebak ebam ebbc ebcd ebck ebcl ebde ebef ebek ebel ebfg ebgh ebgk ebhi ebij ebik ebil erbd erbf erbh erbj erbm ercm erdf erdh erdj erdl erdm erem erfh erfj erhj erhk erim erjk erkm))
theorem piece6992 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbdfjklmch P erbd erbh erch ercm erdf erfj erjk erkl erlm)
    (fun ebch => fork4_7 P
    (fun ereh => cyrbdfjklmeh P erbd erbh erdf ereh erem erfj erjk erkl erlm)
    (fun ebeh => piece6990 P ebab ebaj ebak ebam ebbc ebcd ebch ebcj ebck ebcl ebde ebef ebeh ebej ebek ebel ebfg ebgh ebgk ebgm ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdl erdm erem erfh erfj erfl erfm erhj erhk erjk erkl erkm erlm))
theorem piece7039 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork11_12 P
    (fun erlm => fork10_11 P
    (fun erkl => piece7037 P ebab ebaj ebak ebam ebbc ebcd ebck ebcl ebde ebef ebek ebem ebfg ebgh ebgk ebhi ebij ebik erbd erbf erbh erbj erbm ercm erdf erdh erdj erdl erdm erfh erfj ergm erhj erhk erim erjk erkl erkm erlm)
    (fun ebkl => cybabclkefghij P ebab ebaj ebbc ebcl ebef ebek ebfg ebgh ebhi ebij ebkl))
    (fun eblm => cybabcdefghilm P ebab ebam ebbc ebcd ebde ebef ebfg ebgh ebhi ebil eblm)
theorem piece7142 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_6 P
    (fun erbg => cyrbdfhjklmg P erbd erbg erdf erfh ergm erhj erjk erkl erlm)
    (fun ebbg => fork3_6 P
    (fun erdg => cyrbdgmlkjhf P erbd erbf erdg erfh ergm erhj erjk erkl erlm)
    (fun ebdg => piece7140 P ebab ebaj ebak ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebef ebek ebem ebfg ebgh ebgj ebgk ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdl erdm erfh erfj erfl erfm ergm erhj erhk erjk erkl erkm erlm))
theorem piece7253 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_8 P
    (fun erbi => cyrbdfhjklmi P erbd erbi erdf erfh erhj erim erjk erkl erlm)
    (fun ebbi => fork3_8 P
    (fun erdi => cyrbdimlkjhf P erbd erbf erdi erfh erhj erim erjk erkl erlm)
    (fun ebdi => piece7251 P ebab ebaj ebak ebam ebbc ebbi ebcd ebcf ebch ebcj ebck ebcl ebde ebdi ebef ebek ebem ebfg ebfi ebgh ebgk ebgm ebhi ebij ebik ebil erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdl erdm erfh erfj erfl erfm erhj erhk erim erjk erkl erkm erlm))
theorem piece7692 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_11 P
    (fun ergl => fork6_9 P
    (fun ergj => cyrbdfhkmlgj P erbd erbj erdf erfh ergj ergl erhk erkm erlm)
    (fun ebgj => piece7468 P ebab ebaj ebak ebal ebam ebbc ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebek ebel ebem ebfg ebgh ebgj ebgk ebgm ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdl erdm erfh erfj erfl erfm ergl erhj erhk erjk erkl erkm erlm))
    (fun ebgl => piece7691 P ebab ebaj ebak ebal ebam ebbc ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebek ebel ebem ebfg ebgh ebgk ebgl ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm erhj erhk erjk erkl erkm erlm)
theorem piece7751 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjl : P.b 9 11) (ebkl : P.b 10 11) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork4_7 P
    (fun ereh => cyrbdfjmcleh P erbd erbh ercl ercm erdf ereh erel erfj erjm)
    (fun ebeh => fork1_4 P
    (fun erbe => cyrbelcmdfhj P erbe erbj ercl ercm erdf erdm erel erfh erhj)
    (fun ebbe => piece7749 P ebab ebaj ebak ebbc ebbe ebbl ebcd ebck ebde ebef ebeh ebej ebfg ebfl ebgh ebgj ebhi ebhl ebij ebik ebjl ebkl eral erbd erbf erbh erbj erbk erbm ercl ercm erdf erdh erdj erdk erdm erfh erfj erfk ergl erhj erhk eril erjk erjm erkm))
theorem piece7792 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork3_11 P
    (fun erdl => fork8_11 P
    (fun eril => cyrbdfhjkmil P erbd erbl erdf erfh erhj eril erim erjk erkm)
    (fun ebil => piece7790 P ebab ebaj ebak ebam ebbc ebcd ebck ebde ebef ebek ebel ebfg ebgh ebgk ebhi ebij ebik ebil erbd erbf erbh erbj erbm erdf erdh erdj erdl erdm erem erfh erfj ergm erhj erhk erim erjk erkm))
    (fun ebdl => cybabcdlefghij P ebab ebaj ebbc ebcd ebdl ebef ebel ebfg ebgh ebhi ebij)
theorem piece7900 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_6 P
    (fun erbg => cyrbdfhjklmg P erbd erbg erdf erfh ergm erhj erjk erkl erlm)
    (fun ebbg => fork3_6 P
    (fun erdg => cyrbdgmlkjhf P erbd erbf erdg erfh ergm erhj erjk erkl erlm)
    (fun ebdg => piece7898 P ebab ebaj ebak ebam ebbc ebbe ebbg ebcd ebck ebcm ebde ebdg ebef ebeh ebej ebek ebel ebfg ebgh ebgj ebgk ebgl ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erem erfh erfj erfl erfm ergm erhj erhk erjk erkl erkm erlm))
theorem piece8006 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_7 P
    (fun ereh => cyrbdfjklmeh P erbd erbh erdf ereh erem erfj erjk erkl erlm)
    (fun ebeh => fork1_4 P
    (fun erbe => cyrbdfhjklme P erbd erbe erdf erem erfh erhj erjk erkl erlm)
    (fun ebbe => piece8004 P ebab ebaj ebak ebam ebbc ebbe ebcd ebck ebde ebef ebeh ebej ebek ebel ebfg ebgh ebgk ebhi ebij ebik erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erem erfh erfj erfl erfm erhj erhk erim erjk erkl erkm erlm))
theorem piece8422 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_11 P
    (fun ercl => fork2_9 P
    (fun ercj => cyrbdfhkmlcj P erbd erbj ercj ercl erdf erfh erhk erkm erlm)
    (fun ebcj => piece8158 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcj ebck ebcm ebde ebef ebeh ebej ebek ebel ebfg ebgh ebgk ebgm ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm ercl erdf erdh erdj erdl erdm erem erfh erfj erfl erfm erhj erhk erjk erkl erkm erlm))
    (fun ebcl => piece8421 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebef ebeh ebej ebek ebel ebfg ebgh ebgk ebgm ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erem erfh erfj erfk erfl erfm erhj erhk erjk erkl erkm erlm)
theorem piece8483 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjl : P.b 9 11) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erel : P.r 4 11) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (eril : P.r 8 11) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork10_11 P
    (fun erkl => cyrbdfhjklem P erbd erbm erdf erel erem erfh erhj erjk erkl)
    (fun ebkl => fork2_9 P
    (fun ercj => cyrbdfhmelcj P erbd erbj ercj ercl erdf erel erem erfh erhm)
    (fun ebcj => piece8481 P ebab ebaj ebbc ebbl ebcd ebcj ebck ebde ebef ebek ebfg ebgh ebhi ebhl ebij ebik ebjl ebkl eral erbd erbf erbh erbj erbm ercl erdf erdh erdj erdm erel erem erfh erfj ergl erhj erhk erhm eril erjk erjm erkm))
theorem piece8582 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_8 P
    (fun erdi => cyrbdimlkjhf P erbd erbf erdi erfh erhj erim erjk erkl erlm)
    (fun ebdi => fork5_8 P
    (fun erfi => cyrbdhjklmif P erbd erbf erdh erfi erhj erim erjk erkl erlm)
    (fun ebfi => piece8580 P ebab ebaj ebak ebam ebbc ebbg ebcd ebck ebcm ebde ebdg ebdi ebef ebek ebem ebfg ebfi ebgh ebgj ebgk ebgl ebhi ebij ebik ebil erbd erbf erbh erbj erbm erdf erdh erdj erdl erdm erfh erfj erfl erfm ergm erhj erhk erim erjk erkl erkm erlm))
theorem piece8983 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_11 P
    (fun ercl => fork2_9 P
    (fun ercj => cyrbdfhkmlcj P erbd erbj ercj ercl erdf erfh erhk erkm erlm)
    (fun ebcj => piece8737 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebcj ebck ebcm ebde ebdg ebef ebek ebem ebfg ebgh ebgj ebgk ebgl ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm ercl erdf erdh erdj erdl erdm erfh erfj erfl erfm ergm erhj erhk erjk erkl erkm erlm))
    (fun ebcl => piece8982 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebck ebcl ebcm ebde ebdg ebef ebek ebem ebfg ebgh ebgj ebgk ebgl ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm ergm erhj erhk erjk erkl erkm erlm)
theorem piece9039 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjl : P.b 9 11) (ebkl : P.b 10 11) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergl : P.r 6 11) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhm : P.r 7 12) (eril : P.r 8 11) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork2_7 P
    (fun erch => cyrbdfjmglch P erbd erbh erch ercl erdf erfj ergl ergm erjm)
    (fun ebch => fork4_7 P
    (fun ereh => cyrbdfjmgleh P erbd erbh erdf ereh erel erfj ergl ergm erjm)
    (fun ebeh => piece9037 P ebab ebaj ebbc ebbl ebcd ebch ebcj ebck ebde ebef ebeh ebej ebfg ebgh ebgk ebhi ebhl ebij ebik ebjl ebkl eral erbd erbf erbh erbj erbm ercl erdf erdh erdj erdm erel erfh erfj erfk erfm ergl ergm erhj erhm eril erjk erjm erkm))
theorem piece9133 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_3 P
    (fun erad => cyradbfhjkml P erad eral erbd erbf erfh erhj erjk erkm erlm)
    (fun ebad => fork0_7 P
    (fun erah => cyrahbdfjkml P erah eral erbd erbh erdf erfj erjk erkm erlm)
    (fun ebah => piece9131 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbi ebcd ebck ebcm ebde ebdi ebef ebek ebem ebfg ebfi ebgh ebgk ebgm ebhi ebij ebik ebil eral erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfl erfm erhj erhk erim erjk erkl erkm erlm))
theorem piece9459 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_11 P
    (fun ercl => fork2_5 P
    (fun ercf => cyrbdhjkmlcf P erbd erbf ercf ercl erdh erhj erjk erkm erlm)
    (fun ebcf => piece9199 P ebab ebaj ebak ebal ebam ebbc ebbi ebcd ebcf ebck ebcm ebde ebdi ebef ebek ebem ebfg ebfi ebgh ebgk ebhi ebij ebik ebil erbd erbf erbh erbj erbl erbm ercl erdf erdh erdj erdl erdm erfh erfj erfl erfm erhj erhk erim erjk erkl erkm erlm))
    (fun ebcl => fork4_11 P
    (fun erel => piece9252 P ebab ebaj ebak ebal ebam ebbc ebcd ebck ebcl ebcm ebde ebdi ebef ebek ebfg ebfi ebgh ebgk ebhi ebij ebik erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erel erfh erfj erfl erfm erhj erhk erim erjk erkl erkm erlm)
    (fun ebel => piece9457 P ebab ebaj ebak ebal ebam ebbc ebbi ebcd ebck ebcl ebcm ebde ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgk ebhi ebij ebik ebil erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm erhj erhk erim erjk erkl erkm erlm))
theorem piece9507 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjl : P.b 9 11) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (eril : P.r 8 11) (erim : P.r 8 12) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork0_7 P
    (fun erah => cyrahbdfjmil P erah eral erbd erbh erdf erfj eril erim erjm)
    (fun ebah => fork2_5 P
    (fun ercf => cyrbdhjmilcf P erbd erbf ercf ercl erdh erhj eril erim erjm)
    (fun ebcf => piece9505 P ebab ebah ebaj ebbc ebbl ebcd ebcf ebch ebcj ebck ebde ebef ebeh ebej ebfg ebfl ebgh ebgj ebgk ebhi ebhl ebij ebik ebjl eral erbd erbf erbj erbm erdf erdh erdj erdk erdm erel erfh erfm ergl erhj eril erim erjk erjm erkm))
theorem piece9642 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erhm : P.r 7 12) (erjk : P.r 9 10) (erjl : P.r 9 11) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork2_5 P
    (fun ercf => cyrblcfdhjkm P erbl erbm ercf ercl erdf erdh erhj erjk erkm)
    (fun ebcf => fork2_9 P
    (fun ercj => cyrblcjdfhkm P erbl erbm ercj ercl erdf erdj erfh erhk erkm)
    (fun ebcj => piece9640 P ebab ebad ebaf ebah ebaj ebak ebbc ebcd ebcf ebch ebcj ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebhi ebij ebik ebim eral erbd erbf erbh erbj erbl erbm ercl erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erhl erhm erjk erjl erjm erkm))
theorem piece9942 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_11 P
    (fun erel => piece9703 P ebab ebad ebaf ebah ebaj ebak ebbc ebcd ebck ebcl ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebhi ebij ebik ebim eral erbd erbf erbh erbj erbm erdf erdh erdj erdm erel erfh erfj erfm erhj erhk erjk erkl erkm erlm)
    (fun ebel => fork6_11 P
    (fun ergl => piece9753 P ebab ebad ebaf ebah ebaj ebak ebbc ebcd ebck ebcl ebcm ebde ebef ebek ebel ebem ebfg ebgh ebgk ebhi ebij ebik ebim eral erbd erbf erbh erbj erbm erdf erdh erdj erdm erfh erfj erfm ergl erhj erhk erjk erkl erkm erlm)
    (fun ebgl => piece9940 P ebab ebad ebaf ebah ebaj ebbc ebcd ebck ebcl ebcm ebde ebef ebek ebel ebem ebfg ebgh ebgk ebgl ebgm ebhi ebij ebik ebim eral erbd erbf erbh erbj erbm erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm erhj erhk erjk erkl erkm erlm))
theorem piece10261 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_11 P
    (fun ergl => fork6_9 P
    (fun ergj => cyrbdfhkmlgj P erbd erbj erdf erfh ergj ergl erhk erkm erlm)
    (fun ebgj => piece10064 P ebab ebaj ebak ebal ebam ebbc ebcd ebcf ebch ebcj ebck ebcm ebde ebef ebek ebel ebem ebfg ebgh ebgj ebgk ebhi ebij ebik ebim erbd erbf erbh erbj erbm ercl erdf erdh erdj erdm erfh erfj erfm ergl erhj erhk erjk erkl erkm erlm))
    (fun ebgl => piece10260 P ebab ebaj ebak ebal ebam ebbc ebcd ebcf ebch ebcj ebck ebcm ebde ebef ebek ebel ebem ebfg ebgh ebgk ebgl ebhi ebij ebik ebim erbd erbf erbh erbj erbm ercl erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm erhj erhk erjk erkl erkm erlm)
theorem piece10501 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_7 P
    (fun ereh => cyrbdfjkmleh P erbd erbh erdf ereh erel erfj erjk erkm erlm)
    (fun ebeh => fork1_4 P
    (fun erbe => cyrbeldfhjkm P erbe erbm erdf erdl erel erfh erhj erjk erkm)
    (fun ebbe => piece10499 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebef ebeh ebej ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebik ebim erbd erbf erbh erbj erbm erdf erdh erdj erdl erdm erel erfh erfj erfk erfl erfm erhj erhk erjk erkl erkm erlm))
theorem piece10695 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbdfhkmlgj P erbd erbj erdf erfh ergj ergl erhk erkm erlm)
    (fun ebgj => fork1_6 P
    (fun erbg => cyrbgldfhjkm P erbg erbm erdf erdl erfh ergl erhj erjk erkm)
    (fun ebbg => piece10693 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebck ebcl ebcm ebde ebef ebek ebel ebem ebfg ebgh ebgj ebgk ebgm ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm ergl erhj erhk erjk erkl erkm erlm))
theorem piece11673 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star1 P
    (fun erab ebab => fork0_7 P
    (fun erah => cyrabmlkjfdh P erab erah erbm erdf erdh erfj erjk erkl erlm)
    (fun ebah => piece11068 P ebab ebah ebaj ebak ebal ebbc ebcd ebck ebcl ebcm ebde ebef ebek ebel ebfg ebgh ebgk ebgl ebhi ebij ebik ebil erab erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
    (fun erbc ebbc => fork2_9 P
    (fun ercj => cyrbcjdfhklm P erbc erbm ercj erdf erdj erfh erhk erkl erlm)
    (fun ebcj => piece11242 P ebab ebaj ebak ebal ebam ebbc ebcd ebcj ebck ebcl ebcm ebde ebef ebek ebel ebem ebfg ebgh ebgk ebgl ebhi ebij ebik ebil erbc erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
    (fun _ ebbd => cybabdckefghij P ebab ebaj ebbd ebcd ebck ebef ebek ebfg ebgh ebhi ebij)
    (fun erbe ebbe => piece11386 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebef ebek ebel ebem ebfg ebgh ebgk ebgl ebgm ebhi ebij ebik ebil erbd erbe erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm)
    (fun _ ebbf => cybabfedckghij P ebab ebaj ebbf ebcd ebck ebde ebef ebgh ebgk ebhi ebij)
    (fun erbg ebbg => piece11525 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebck ebcl ebcm ebde ebef ebek ebel ebem ebfg ebgh ebgk ebgl ebgm ebhi ebij ebik ebil erbd erbf erbg erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm)
    (fun _ ebbh => cybabhgfedckij P ebab ebaj ebbh ebcd ebck ebde ebef ebfg ebgh ebij ebik)
    (fun erbi ebbi => piece11672 P ebab ebaj ebak ebal ebam ebbc ebbi ebcd ebck ebcl ebcm ebde ebef ebek ebel ebem ebfg ebgh ebgk ebgl ebgm ebhi ebij ebik ebil erbd erbf erbh erbi erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm)
    (fun _ ebbj => cybabjihgfedck P ebab ebak ebbj ebcd ebck ebde ebef ebfg ebgh ebhi ebij)
    (fun _ ebbk => cybabkcdefghij P ebab ebaj ebbk ebcd ebck ebde ebef ebfg ebgh ebhi ebij)
    (fun _ ebbl => cybablcdefghij P ebab ebaj ebbl ebcd ebcl ebde ebef ebfg ebgh ebhi ebij)
    (fun _ ebbm => cybabmcdefghij P ebab ebaj ebbm ebcd ebcm ebde ebef ebfg ebgh ebhi ebij)
theorem piece12071 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdl : P.b 3 11) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erag : P.r 0 6) (erai : P.r 0 8) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercg : P.r 2 6) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (ereg : P.r 4 6) (erei : P.r 4 8) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergi : P.r 6 8) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (eril : P.r 8 11) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork0_4 P
    (fun erae => fork2_4 P
    (fun erce => piece12067 P ebab ebaj ebak ebam ebbc ebbl ebcd ebck ebcm ebde ebdl ebef ebek ebfg ebgh ebgk ebgm ebhi ebij ebik ebim erae erag erai erbd erbf erbh erbj erbk erbm erce ercg ercl erdf erdh erdj erdk erdm ereg erei erel erfh erfj erfk erfm ergi ergl erhj erhk erhm eril erjk erjm erkm)
    (fun ebce => cybabldeckghij P ebab ebaj ebbl ebce ebck ebde ebdl ebgh ebgk ebhi ebij))
    (fun ebae => cybaedlbckghij P ebae ebaj ebbc ebbl ebck ebde ebdl ebgh ebgk ebhi ebij)
theorem piece12132 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjm : P.b 9 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdj : P.r 3 9) (erem : P.r 4 12) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhk : P.r 7 10) (erhm : P.r 7 12) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  fork0_11 P
    (fun eral => cyralbdfjkhm P eral eram erbd erbl erdf erfj erhk erhm erjk)
    (fun ebal => fork5_11 P
    (fun erfl => piece12130 P ebab ebaj ebal ebbc ebcd ebck ebde ebef ebfg ebgh ebgk ebhi ebij ebik ebjm eram erbd erbf erbh erbj erbk erbl ercm erdf erdj erem erfj erfk erfl erfm ergm erhk erhm erim erjk)
    (fun ebfl => cybajihgkcdefl P ebaj ebal ebcd ebck ebde ebef ebfl ebgh ebgk ebhi ebij))
theorem piece12176 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erem : P.r 4 12) (erfh : P.r 5 7) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  fork0_11 P
    (fun eral => cyralbdfhkjm P eral eram erbd erbl erdf erfh erhk erjk erjm)
    (fun ebal => fork5_11 P
    (fun erfl => piece12174 P ebab ebal ebbc ebcd ebck ebde ebef ebfg ebgh ebgk ebhi ebhm ebij ebik eram erbd erbf erbh erbj erbk erbl ercm erdf erdh erem erfh erfk erfl erfm ergm erhk erim erjk erjm)
    (fun ebfl => cybajihgkcdefl P ebaj ebal ebcd ebck ebde ebef ebfl ebgh ebgk ebhi ebij))
theorem piece12227 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (ebjm : P.b 9 12) (erai : P.r 0 8) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  fork0_3 P
    (fun erad => cyradbhjkfmi P erad erai erbd erbh erfk erfm erhj erim erjk)
    (fun ebad => fork2_8 P
    (fun erci => piece12224 P ebab ebad ebaf ebaj ebbc ebbi ebcd ebde ebdi ebef ebfg ebfi ebgh ebhi ebhm ebij ebjm erai eram erbd erbf erbh erbj erbm erci ercm erdf erdh erdj erdk erdm erem erfh erfj erfm erhj erim)
    (fun ebci => cybabcidefghmj P ebab ebaj ebbc ebci ebde ebdi ebef ebfg ebgh ebhm ebjm))
theorem piece12265 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erem : P.r 4 12) (erfh : P.r 5 7) (erfk : P.r 5 10) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erim : P.r 8 12) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  fork1_11 P
    (fun erbl => fork0_11 P
    (fun eral => cyralbdfhkjm P eral eram erbd erbl erdf erfh erhk erjk erjm)
    (fun ebal => piece12260 P ebab ebaj ebal ebbc ebcd ebck ebde ebef ebfg ebfm ebgh ebgk ebhi ebij ebik eram erbd erbf erbh erbj erbk erbl ercm erdf erdh erem erfh erfk ergm erhk erhm erim erjk erjm))
    (fun ebbl => fork0_11 P
    (fun eral => piece12263 P ebab ebaj ebak ebbc ebbl ebcd ebck ebde ebef ebek ebfg ebfm ebgh ebgk ebhi ebij ebik eral eram erbd erbf erbh erbj erbk erdf erdh erfh erfk erhj erhk erhm erjk erjm)
    (fun ebal => cybajihgfedcbl P ebaj ebal ebbc ebbl ebcd ebde ebef ebfg ebgh ebhi ebij))
theorem piece12301 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjm : P.b 9 12) (erai : P.r 0 8) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  fork0_3 P
    (fun erad => cyradbfjkhmi P erad erai erbd erbf erfj erhk erhm erim erjk)
    (fun ebad => fork0_7 P
    (fun erah => cyrahbfjkdmi P erah erai erbf erbh erdk erdm erfj erim erjk)
    (fun ebah => piece12299 P ebab ebad ebah ebaj ebbc ebbi ebcd ebde ebdi ebef ebek ebfg ebfm ebgh ebgk ebhi ebij ebjm erai eram erbd erbf erbh erbj erbm ercm erdf erdh erdj erdk erdm erem erfh erfj erhj erhm erim))
theorem piece12338 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (erai : P.r 0 8) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  fork0_3 P
    (fun erad => cyradfhjkbmi P erad erai erbk erbm erdf erfh erhj erim erjk)
    (fun ebad => fork0_7 P
    (fun erah => cyrahbfjkdmi P erah erai erbf erbh erdk erdm erfj erim erjk)
    (fun ebah => piece12336 P ebab ebad ebah ebaj ebak ebbc ebbi ebcd ebck ebde ebdi ebef ebfg ebfi ebfm ebgh ebgk ebhi ebhm ebij erai eram erbd erbf erbh erbj erbm erdf erdh erdj erdk erdm erfh erfj erhj erim))
theorem piece12374 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erem : P.r 4 12) (erfh : P.r 5 7) (erfk : P.r 5 10) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erim : P.r 8 12) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  fork1_11 P
    (fun erbl => piece12370 P ebab ebaj ebbc ebcd ebck ebde ebdm ebef ebfg ebgh ebgk ebhi ebij ebik eram erbd erbf erbh erbj erbk erbl ercm erdf erdh erem erfh erfk ergm erhk erhm erim erjk erjm)
    (fun ebbl => fork0_11 P
    (fun eral => piece12372 P ebab ebaj ebak ebbc ebbl ebcd ebck ebde ebdm ebef ebfg ebgh ebgk ebhi ebij ebik eral eram erbd erbf erbh erbj erbk erdf erdh erfh erfk erhj erhk erhm erjk erjm)
    (fun ebal => cybajihgfedcbl P ebaj ebal ebbc ebbl ebcd ebde ebef ebfg ebgh ebhi ebij))
theorem piece12412 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjm : P.b 9 12) (erai : P.r 0 8) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  fork0_3 P
    (fun erad => cyradbfjkhmi P erad erai erbd erbf erfj erhk erhm erim erjk)
    (fun ebad => fork0_7 P
    (fun erah => cyrahbdjkfmi P erah erai erbd erbh erdj erfk erfm erim erjk)
    (fun ebah => piece12410 P ebab ebad ebaf ebah ebaj ebbc ebbi ebcd ebde ebdm ebef ebek ebfg ebfi ebgh ebgk ebhi ebij ebjm erai eram erbd erbf erbh erbj erbm ercm erdf erdh erdj erdk erem erfh erfj erfm erhj erhm erim))
theorem piece12450 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (erai : P.r 0 8) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  fork0_3 P
    (fun erad => cyradbhjkfmi P erad erai erbd erbh erfk erfm erhj erim erjk)
    (fun ebad => fork0_7 P
    (fun erah => cyrahbdjkfmi P erah erai erbd erbh erdj erfk erfm erim erjk)
    (fun ebah => piece12448 P ebab ebad ebaf ebah ebaj ebak ebbc ebbi ebcd ebde ebdi ebdm ebef ebek ebfg ebfi ebgh ebgk ebhi ebhm ebij erai eram erbd erbf erbh erbj erbm ercm erdf erdh erdj erdk erfh erfj erfm erhj erim))
theorem piece12521 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erai : P.r 0 8) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergi : P.r 6 8) (ergm : P.r 6 12) (erhj : P.r 7 9) (erim : P.r 8 12) : False :=
  fork0_4 P
    (fun erae => fork0_2 P
    (fun erac => piece12517 P ebab ebad ebaf ebah ebaj ebak ebbc ebcd ebck ebde ebdg ebdi ebdm ebef ebek ebfg ebfi ebfm ebgh ebgj ebgk ebhi ebij ebik erac erae erai erbd erbf erbh erbj erbm ercm erdf erdh erdj erdk erem erfh erfj ergi ergm erhj erim)
    (fun ebac => cybacdmfekghij P ebac ebaj ebcd ebdm ebef ebek ebfm ebgh ebgk ebhi ebij))
    (fun ebae => cybabckihgfmde P ebab ebae ebbc ebck ebde ebdm ebfg ebfm ebgh ebhi ebik)
theorem piece12557 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erem : P.r 4 12) (erfh : P.r 5 7) (erfk : P.r 5 10) (ergm : P.r 6 12) (erhk : P.r 7 10) (erhm : P.r 7 12) (erim : P.r 8 12) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  fork0_11 P
    (fun eral => cyralbdfhkjm P eral eram erbd erbl erdf erfh erhk erjk erjm)
    (fun ebal => fork7_11 P
    (fun erhl => piece12555 P ebab ebaj ebak ebal ebbc ebcd ebck ebde ebef ebfg ebgh ebgk ebhi ebij ebik eram erbd erbf erbh erbj erbl ercm erdf erdh erem erfh erfk ergm erhk erhl erhm erim erjk erjm)
    (fun ebhl => cybajikcdefghl P ebaj ebal ebcd ebck ebde ebef ebfg ebgh ebhl ebij ebik))
theorem piece12605 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjm : P.b 9 12) (erai : P.r 0 8) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhm : P.r 7 12) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  fork0_7 P
    (fun erah => cyrahbdjkfmi P erah erai erbd erbh erdj erfk erfm erim erjk)
    (fun ebah => fork2_8 P
    (fun erci => piece12602 P ebab ebad ebaf ebah ebaj ebbc ebbi ebbm ebcd ebde ebdi ebef ebfg ebfi ebgh ebhi ebij ebjm erai eram erbd erbf erbh erbj erbk erci ercm erdf erdj erdm erem erfh erfj erfm erhj erhm erim)
    (fun ebci => cybahgfedicbmj P ebah ebaj ebbc ebbm ebci ebde ebdi ebef ebfg ebgh ebjm))
theorem piece12641 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (erai : P.r 0 8) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  fork0_7 P
    (fun erah => cyrahbdjkfmi P erah erai erbd erbh erdj erfk erfm erim erjk)
    (fun ebah => fork2_8 P
    (fun erci => piece12638 P ebab ebad ebaf ebah ebaj ebak ebbc ebbi ebbm ebcd ebck ebde ebdi ebef ebfg ebfi ebgh ebgk ebhi ebhm ebij erai eram erbd erbf erbh erbj erbk erci ercm erdf erdh erdj erdm erfh erfj erfm erhj erim)
    (fun ebci => cybahmbcidefgk P ebah ebak ebbc ebbm ebci ebde ebdi ebef ebfg ebgk ebhm))
theorem piece12697 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erai : P.r 0 8) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erci : P.r 2 8) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erhj : P.r 7 9) (erim : P.r 8 12) : False :=
  fork2_5 P
    (fun ercf => cyraicfbhjdm P erai eram erbf erbh ercf erci erdj erdm erhj)
    (fun ebcf => fork2_7 P
    (fun erch => cyraichbfjdm P erai eram erbf erbh erch erci erdj erdm erfj)
    (fun ebch => piece12695 P ebab ebaf ebah ebbc ebbi ebbm ebcd ebcf ebch ebck ebde ebef ebek ebfg ebfi ebfm ebgh ebgk ebhi ebij ebik erai eram erbd erbf erbh erbj erbk erci ercm erdf erdh erdm erem erfh ergm erim))
theorem piece13103 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjm : P.b 9 12) (erac : P.r 0 2) (erae : P.r 0 4) (erag : P.r 0 6) (erai : P.r 0 8) (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erce : P.r 2 4) (ercg : P.r 2 6) (erci : P.r 2 8) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (ereg : P.r 4 6) (erei : P.r 4 8) (erel : P.r 4 11) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergi : P.r 6 8) (ergl : P.r 6 11) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  fork8_11 P
    (fun eril => fork11_12 P
    (fun erlm => piece13099 P ebab ebaj ebak ebbc ebbl ebbm ebcd ebck ebde ebdm ebef ebek ebfg ebfm ebgh ebgk ebhi ebhm ebij ebik ebjm erac erae erag erai eral eram erbd erbf erbh erbj erbk erce ercg erci ercl ercm erdf erdh ereg erei erel erem erfh erfj ergi ergl ergm erhj erhk eril erim erjk erlm)
    (fun eblm => cybablmdckghij P ebab ebaj ebbl ebcd ebck ebdm ebgh ebgk ebhi ebij eblm))
    (fun ebil => cybablihgkcdmj P ebab ebaj ebbl ebcd ebck ebdm ebgh ebgk ebhi ebil ebjm)
theorem piece13226 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjm : P.b 9 12) (erac : P.r 0 2) (erae : P.r 0 4) (erag : P.r 0 6) (erai : P.r 0 8) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erce : P.r 2 4) (ercg : P.r 2 6) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (ereg : P.r 4 6) (erei : P.r 4 8) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergi : P.r 6 8) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  fork5_11 P
    (fun erfl => fork7_11 P
    (fun erhl => piece13223 P ebab ebaj ebak ebal ebbc ebbm ebcd ebck ebde ebdm ebef ebek ebfg ebfm ebgh ebgk ebhi ebhm ebij ebik ebjm erac erae erag erai eram erbd erbf erbh erbj erbk erbl erce ercg erdf erdh erdj erdk erdl ereg erei erfh erfj erfk erfl ergi ergm erhj erhk erhl erim erjk)
    (fun ebhl => cybabcdefgkihl P ebab ebal ebbc ebcd ebde ebef ebfg ebgk ebhi ebhl ebik))
    (fun ebfl => cybabcdekghmfl P ebab ebal ebbc ebcd ebde ebek ebfl ebfm ebgh ebgk ebhm)
theorem piece13493 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfk : P.b 5 10) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdg : P.r 3 6) (erdi : P.r 3 8) (erdk : P.r 3 10) (ereg : P.r 4 6) (erej : P.r 4 9) (erek : P.r 4 10) (ergi : P.r 6 8) (ergj : P.r 6 9) (erik : P.r 8 10) (erjk : P.r 9 10) : False :=
  fork6_12 P
    (fun ergm => piece13448 P ebab ebaj ebak ebbc ebcd ebck ebde ebef ebfg ebfk ebgh ebhi ebhk ebij erbd erbi erbj erbm erdg erdi erdk ereg erej erek ergi ergj ergm erik erjk)
    (fun ebgm => fork8_12 P
    (fun erim => piece13490 P ebab ebaj ebak ebbc ebcd ebck ebde ebef ebfg ebfk ebgh ebgm ebhi ebhk ebij erbd erbe erbg erbi erbj erdg erdi ereg erej erek ergi erik erim erjk)
    (fun ebim => cybabcdefgmihk P ebab ebak ebbc ebcd ebde ebef ebfg ebgm ebhi ebhk ebim))
theorem piece13527 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfk : P.b 5 10) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbj : P.r 1 9) (erdg : P.r 3 6) (erdi : P.r 3 8) (ereg : P.r 4 6) (erej : P.r 4 9) (erek : P.r 4 10) (ergi : P.r 6 8) (erik : P.r 8 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  fork0_12 P
    (fun eram => fork2_12 P
    (fun ercm => piece13525 P ebab ebaj ebak ebbc ebbm ebcd ebck ebde ebef ebfg ebfk ebgh ebhi ebhk ebij eram erbd erbe erbg erbi erbj ercm erdg erdi ereg erej erek ergi erik erim erjk erjm)
    (fun ebcm => cybabmcdefghij P ebab ebaj ebbm ebcd ebcm ebde ebef ebfg ebgh ebhi ebij))
    (fun ebam => cybajihgfedcbm P ebaj ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi ebij)
end WildCycles.Ring.G10
