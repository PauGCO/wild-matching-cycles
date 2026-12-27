import Check10L00P00
import Check10L00P08
import Check10L03P00
import Check10L03P01
import Check10L04P01
import Check10L08P00
import Check10L09P00
import Check10L10P00
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Ring.G10
variable (P : Panel 10)
theorem piece3526 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbj : P.r 1 9) (erdf : P.r 3 5) (erdg : P.r 3 6) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergj : P.r 6 9) (ergk : P.r 6 10) (erik : P.r 8 10) (erjk : P.r 9 10) : False :=
  fork5_12 P
    (fun erfm => fork6_12 P
    (fun ergm => piece3523 P ebab ebaj ebbc ebcd ebck ebde ebdm ebef ebek ebfg ebgh ebhi ebhk ebij erbd erbf erbg erbi erbj erdf erdg erfi erfk erfm ergj ergk ergm erik erjk)
    (fun ebgm => cybabckedmghij P ebab ebaj ebbc ebck ebde ebdm ebek ebgh ebgm ebhi ebij))
    (fun ebfm => cybabcdmfekhij P ebab ebaj ebbc ebcd ebdm ebef ebek ebfm ebhi ebhk ebij)
theorem piece3799 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebci : P.b 2 8) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork6_12 P
    (fun ergm => fork1_11 P
    (fun erbl => piece3749 P ebab ebaj ebak ebbc ebcd ebck ebde ebef ebek ebem ebfg ebgh ebgk ebhi ebij ebim eram erbd erbf erbh erbj erbl erbm ercm erdf erdh erfh erfj erfk ergm erhj erhk erik erjk erjm erkm)
    (fun ebbl => piece52 P ebab ebaj ebak ebbc ebbl ebcd ebci ebde ebef ebek ebfg ebgh ebhi ebij eram erbd erbf erfh erhj erjk erkm))
    (fun ebgm => piece3798 P ebab ebaj ebak ebbc ebcd ebci ebck ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebim eram erbd erbf erbh erbj erbm ercm erdf erdh erdj erdk erdm erfh erfj erfk erhj erhk erik erjk erjm erkm)
theorem piece3860 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork8_11 P
    (fun eril => cyrbdfhjmkil P erbd erbl erdf erfh erhj erik eril erjm erkm)
    (fun ebil => fork3_11 P
    (fun erdl => piece3858 P ebab ebaj ebak ebbc ebcd ebck ebcm ebde ebef ebek ebfg ebgh ebgk ebgm ebhi ebij ebil ebim eram erbd erbf erbh erbj erbk erbl erbm erdf erdh erdj erdk erdl erdm erem erfh erfj erfk erfm erhj erhk erik erjk erkm)
    (fun ebdl => cybabcdlihgfek P ebab ebak ebbc ebcd ebdl ebef ebek ebfg ebgh ebhi ebil))
theorem piece4029 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_8 P
    (fun erbi => cyrbikdfhjlm P erbi erbm erdf erdk erfh erhj erik erjl erlm)
    (fun ebbi => fork3_8 P
    (fun erdi => cyrbfhjlmdik P erbf erbk erdi erdm erfh erhj erik erjl erlm)
    (fun ebdi => piece4027 P ebab ebaj ebak ebal ebbc ebbi ebcd ebck ebcm ebde ebdi ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebil ebim eram erbd erbf erbh erbj erbk erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfl erfm erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece4148 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebci : P.b 2 8) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork1_11 P
    (fun erbl => fork8_11 P
    (fun eril => cyrbdfhjmkil P erbd erbl erdf erfh erhj erik eril erjm erkm)
    (fun ebil => piece4146 P ebab ebaj ebak ebam ebbc ebcd ebck ebde ebef ebek ebfg ebgh ebgk ebgm ebhi ebij ebil ebim erbd erbf erbh erbj erbk erbl erbm ercm erdf erdh erdj erdk erdm erem erfh erfj erfk erfm erhj erhk erik erjk erkm))
    (fun ebbl => piece4102 P ebab ebaj ebak ebbl ebcd ebci ebde ebef ebek ebfg ebgh ebhi ebij erbd erbf ercm erfh erhj erjk erkm)
theorem piece4177 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork3_11 P
    (fun erdl => fork9_11 P
    (fun erjl => piece4175 P ebab ebaj ebak ebam ebbc ebcd ebck ebde ebef ebek ebem ebfg ebgh ebgk ebhi ebij ebil ebim erbd erbf erbh erbj erbk erbl erbm ercm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfm ergm erhj erhk erik erjk erjl erkm)
    (fun ebjl => cybabcdefghilj P ebab ebaj ebbc ebcd ebde ebef ebfg ebgh ebhi ebil ebjl))
    (fun ebdl => cybabcdlihgfek P ebab ebak ebbc ebcd ebdl ebef ebek ebfg ebgh ebhi ebil)
theorem piece4303 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbdfhklmcj P erbd erbj ercj ercm erdf erfh erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbdfjklmch P erbd erbh erch ercm erdf erfj erjk erkl erlm)
    (fun ebch => piece4301 P ebab ebaj ebak ebam ebbc ebcd ebch ebcj ebck ebcl ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebil ebim erbd erbf erbh erbj erbk erbl erbm ercm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfl erfm erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece4376 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork6_8 P
    (fun ergi => cyrbdfhjmgik P erbd erbk erdf erfh ergi ergm erhj erik erjm)
    (fun ebgi => fork1_11 P
    (fun erbl => piece4371 P ebab ebaj ebak ebam ebbc ebcd ebck ebcm ebde ebef ebek ebfg ebgh ebgk ebhi ebij ebim erbd erbf erbh erbj erbk erbl erbm erdf erdh erdj erdk erdm erem erfh erfj erfk erfm ergm erhj erhk erik erjk erjm erkm)
    (fun ebbl => piece4374 P ebab ebaj ebbl ebcd ebck ebde ebef ebek ebfg ebgh ebgi ebgk ebhi ebij erbd erbf erem erfh erhj erjk erkm))
theorem piece4499 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork8_11 P
    (fun eril => cyrbdfhjmkil P erbd erbl erdf erfh erhj erik eril erjm erkm)
    (fun ebil => fork11_12 P
    (fun erlm => piece4496 P ebab ebaj ebak ebam ebbc ebcd ebck ebcm ebde ebef ebek ebel ebfg ebgh ebgk ebgm ebhi ebij ebil ebim erbd erbf erbh erbj erbk erbl erbm erdf erdh erdj erdk erdl erdm erem erfh erfj erfk erfl erfm erhj erhk erik erjk erjl erkm erlm)
    (fun eblm => cybajihgkcdelm P ebaj ebam ebcd ebck ebde ebel ebgh ebgk ebhi ebij eblm))
theorem piece4616 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork10_11 P
    (fun erkl => fork6_9 P
    (fun ergj => cyrbdfhklmgj P erbd erbj erdf erfh ergj ergm erhk erkl erlm)
    (fun ebgj => piece4613 P ebab ebaj ebak ebam ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgj ebgk ebgl ebhi ebij ebil ebim erbd erbf erbh erbj erbk erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfl erfm ergm erhj erhk erik erjk erjl erkl erkm erlm))
    (fun ebkl => cybajimcdefglk P ebaj ebak ebcd ebcm ebde ebef ebfg ebgl ebij ebim ebkl)
theorem piece5136 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_8 P
    (fun erdi => cyrbfhjlmdik P erbf erbk erdi erdm erfh erhj erik erjl erlm)
    (fun ebdi => fork5_8 P
    (fun erfi => cyrbdhjlmfik P erbd erbk erdh erfi erfm erhj erik erjl erlm)
    (fun ebfi => piece5134 P ebab ebaj ebak ebam ebbc ebbi ebcd ebck ebcm ebde ebdi ebef ebek ebem ebfg ebfi ebgh ebgk ebgm ebhi ebij ebil ebim erbd erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfl erfm erhj erhk erhl erik erjk erjl erkl erkm erlm))
theorem piece5212 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebim : P.b 8 12) (ebjl : P.b 9 11) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erjk : P.r 9 10) : False :=
  fork4_9 P
    (fun erej => cyrbdfhkilej P erbd erbj erdf erej erel erfh erhk erik eril)
    (fun ebej => fork6_9 P
    (fun ergj => cyrbdfhkilgj P erbd erbj erdf erfh ergj ergl erhk erik eril)
    (fun ebgj => piece5210 P ebab ebaj ebbc ebbl ebcd ebcj ebcm ebde ebef ebej ebfg ebfl ebgh ebgj ebgm ebhi ebhl ebij ebim ebjl eral erbd erbf erbh erbj erbk ercl erdf erdh erdj erdk erdm erel erfh erfj erfk ergl erhj erik eril erjk))
theorem piece5348 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) : False :=
  fork0_12 P
    (fun eram => fork2_12 P
    (fun ercm => piece5344 P ebab ebaj ebak ebbc ebcd ebck ebde ebef ebek ebfg ebfm ebgh ebgk ebhi ebij eram erbd erbf erbh erbj erbk ercm erdf erdh erdj erdk erdm erfh erfj erhk erik erjk)
    (fun ebcm => cybabcmfekghij P ebab ebaj ebbc ebcm ebef ebek ebfm ebgh ebgk ebhi ebij))
    (fun ebam => cybajihgkcdefm P ebaj ebam ebcd ebck ebde ebef ebfm ebgh ebgk ebhi ebij)
theorem piece5390 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) : False :=
  fork0_12 P
    (fun eram => fork2_12 P
    (fun ercm => piece5388 P ebab ebaj ebak ebbc ebcd ebck ebde ebdm ebef ebek ebfg ebgh ebgk ebhi ebij eram erbd erbf erbh erbj erbk erbm ercm erdf erdh erdj erdk erfh erfj erhk erik erjk)
    (fun ebcm => cybabcmdefghij P ebab ebaj ebbc ebcm ebde ebdm ebef ebfg ebgh ebhi ebij))
    (fun ebam => cybajihgfekcdm P ebaj ebam ebcd ebck ebdm ebef ebek ebfg ebgh ebhi ebij)
theorem piece5451 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbg : P.b 1 6) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbk : P.r 1 10) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erik : P.r 8 10) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  fork2_7 P
    (fun erch => cyrbdfjkimch P erbd erbh erch ercm erdf erfj erik erim erjk)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbfcmikjdh P erbf erbh ercf ercm erdh erdj erik erim erjk)
    (fun ebcf => piece5449 P ebab ebaj ebbc ebbe ebbg ebbm ebcd ebcf ebch ebcj ebck ebde ebdg ebef ebeh ebej ebek ebfg ebgh ebgj ebgk ebhi ebij eram erbd erbf erbh erbk ercm erdf erdh erdj erdk erem erfh erfj ergm erik erim erjk))
theorem piece5570 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjl : P.b 9 11) (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhm : P.r 7 12) (eril : P.r 8 11) (erim : P.r 8 12) (erjm : P.r 9 12) : False :=
  fork4_9 P
    (fun erej => cyralejbdfhm P eral eram erbd erbj erdf erej erel erfh erhm)
    (fun ebej => fork6_9 P
    (fun ergj => cyralgjbdfhm P eral eram erbd erbj erdf erfh ergj ergl erhm)
    (fun ebgj => piece5568 P ebab ebaj ebbc ebcd ebcj ebde ebef ebej ebfg ebgh ebgj ebgk ebhi ebhl ebij ebik ebjl eral eram erbd erbf erbh erbk erbm ercl ercm erdf erdh erdj erdm erel erfh erfj ergl erhj eril erim erjm))
theorem piece5897 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork11_12 P
    (fun erlm => fork10_11 P
    (fun erkl => piece5895 P ebab ebaj ebak ebal ebbc ebcd ebck ebcl ebde ebef ebek ebem ebfg ebgh ebgk ebhi ebij ebik ebim eram erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdl erdm erfh erfj erfl erfm erhj erhk erjk erkl erkm erlm)
    (fun ebkl => cybabcdefghikl P ebab ebal ebbc ebcd ebde ebef ebfg ebgh ebhi ebik ebkl))
    (fun eblm => cybajihgkcdeml P ebaj ebal ebcd ebck ebde ebem ebgh ebgk ebhi ebij eblm)
theorem piece5946 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork1_11 P
    (fun erbl => fork0_11 P
    (fun eral => cyralbdfhjkm P eral eram erbd erbl erdf erfh erhj erjk erkm)
    (fun ebal => piece5935 P ebab ebaj ebak ebal ebbc ebcd ebck ebcm ebde ebef ebek ebfg ebgh ebhi ebij ebik eram erbd erbf erbh erbj erbl erbm erdf erdh erdj erdm erem erfh erfj ergm erhj erhk erjk erkm))
    (fun ebbl => fork0_11 P
    (fun eral => piece5944 P ebab ebaj ebak ebbc ebbl ebcd ebck ebcm ebde ebef ebek ebfg ebgh ebgk ebhi ebij ebik eral eram erbd erbf erdf erdh erem erfh erhj erjk erjm erkm)
    (fun ebal => cybajihgfedcbl P ebaj ebal ebbc ebbl ebcd ebde ebef ebfg ebgh ebhi ebij))
theorem piece5978 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork1_11 P
    (fun erbl => piece5977 P ebab ebaj ebak ebbc ebcd ebck ebcm ebde ebef ebek ebfg ebgh ebgk ebhi ebij ebik eram erbd erbf erbh erbj erbl erbm erdf erdh erdj erdm erem erfh erfj erhj erhk erim erjk erkm)
    (fun ebbl => fork0_11 P
    (fun eral => piece5944 P ebab ebaj ebak ebbc ebbl ebcd ebck ebcm ebde ebef ebek ebfg ebgh ebgk ebhi ebij ebik eral eram erbd erbf erdf erdh erem erfh erhj erjk erjm erkm)
    (fun ebal => cybajihgfedcbl P ebaj ebal ebbc ebbl ebcd ebde ebef ebfg ebgh ebhi ebij))
theorem piece6080 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork11_12 P
    (fun erlm => fork10_11 P
    (fun erkl => piece6078 P ebab ebaj ebak ebal ebbc ebcd ebck ebcm ebde ebef ebek ebfg ebgh ebgk ebgm ebhi ebij ebik ebim eram erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erem erfh erfj erfl erfm erhj erhk erjk erkl erkm erlm)
    (fun ebkl => cybabcdefghikl P ebab ebal ebbc ebcd ebde ebef ebfg ebgh ebhi ebik ebkl))
    (fun eblm => cybajihgfedcml P ebaj ebal ebcd ebcm ebde ebef ebfg ebgh ebhi ebij eblm)
theorem piece6211 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork11_12 P
    (fun erlm => fork10_11 P
    (fun erkl => piece6209 P ebab ebaj ebak ebal ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebhi ebij ebik ebim eram erbd erbf erbh erbj erbm erdf erdh erdj erdl erdm erfh erfj erfl erfm ergm erhj erhk erjk erkl erkm erlm)
    (fun ebkl => cybabcdefghikl P ebab ebal ebbc ebcd ebde ebef ebfg ebgh ebhi ebik ebkl))
    (fun eblm => cybajihgfedcml P ebaj ebal ebcd ebcm ebde ebef ebfg ebgh ebhi ebij eblm)
theorem piece6309 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_8 P
    (fun erbi => cyrbdfhjklmi P erbd erbi erdf erfh erhj erim erjk erkl erlm)
    (fun ebbi => fork3_8 P
    (fun erdi => cyrbdimlkjhf P erbd erbf erdi erfh erhj erim erjk erkl erlm)
    (fun ebdi => piece6307 P ebab ebaj ebal ebbc ebbi ebcd ebck ebcm ebde ebdi ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebik ebil eram erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfl erfm erhj erhk erim erjk erkl erkm erlm))
theorem piece6741 (ebab : P.b 0 1) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyrafbdhjklm P eraf eram erbd erbf erdh erhj erjk erkl erlm)
    (fun ebaf => fork0_3 P
    (fun erad => cyradbfhjklm P erad eram erbd erbf erfh erhj erjk erkl erlm)
    (fun ebad => piece6739 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebik ebim eram erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm erhj erhk erjk erkl erkm erlm))
theorem piece6799 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdl : P.b 3 11) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork7_11 P
    (fun erhl => cyralhkjfdbm P eral eram erbd erbm erdf erfj erhk erhl erjk)
    (fun ebhl => fork9_11 P
    (fun erjl => cyraljkhfdbm P eral eram erbd erbm erdf erfh erhk erjk erjl)
    (fun ebjl => piece6797 P ebab ebaj ebak ebbc ebbl ebcd ebck ebcm ebde ebdl ebef ebfg ebfl ebgh ebhi ebhl ebij ebik ebjl eral eram erbd erbf erbh erbj erbk erbm erdf erdh erdj erdm erfh erfj erfm erhj erhk erhm erjk erjm erkm))
theorem piece6885 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork1_11 P
    (fun erbl => piece6884 P ebab ebaj ebak ebam ebbc ebcd ebck ebde ebef ebek ebfg ebgh ebgk ebhi ebij ebik erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdm erem erfh erfj erhj erhk erim erjk erkm)
    (fun ebbl => fork0_11 P
    (fun eral => piece6846 P ebab ebaj ebak ebam ebbc ebbl ebcd ebck ebde ebef ebek ebfg ebgh ebgk ebhi ebij ebik eral erbd erbf erbh ercm erdf erdh erem erfh erfj erhj erjk erjm erkm)
    (fun ebal => cybajihgfedcbl P ebaj ebal ebbc ebbl ebcd ebde ebef ebfg ebgh ebhi ebij))
theorem piece6996 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork11_12 P
    (fun erlm => fork10_11 P
    (fun erkl => piece6994 P ebab ebaj ebak ebam ebbc ebcd ebck ebcl ebde ebef ebek ebel ebfg ebgh ebgk ebgm ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdl erdm erem erfh erfj erfl erfm erhj erhk erjk erkl erkm erlm)
    (fun ebkl => cybabclkefghij P ebab ebaj ebbc ebcl ebef ebek ebfg ebgh ebhi ebij ebkl))
    (fun eblm => cybajihgfedclm P ebaj ebam ebcd ebcl ebde ebef ebfg ebgh ebhi ebij eblm)
theorem piece7052 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork1_11 P
    (fun erbl => fork2_11 P
    (fun ercl => cyrbdfhjkmcl P erbd erbl ercl ercm erdf erfh erhj erjk erkm)
    (fun ebcl => piece7041 P ebab ebaj ebak ebam ebbc ebcd ebck ebcl ebde ebef ebek ebem ebfg ebgh ebgk ebhi ebij ebik erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdm erfh erfj ergm erhj erhk erim erjk erkm))
    (fun ebbl => fork0_11 P
    (fun eral => piece7050 P ebab ebaj ebak ebam ebbc ebbl ebcd ebck ebde ebef ebek ebfg ebgh ebgk ebhi ebij ebik eral erbd erbf erbh ercm erdf erdh erfh erfj ergm erhj erjk erjm erkm)
    (fun ebal => cybajihgfedcbl P ebaj ebal ebbc ebbl ebcd ebde ebef ebfg ebgh ebhi ebij))
theorem piece7146 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbdfhklmcj P erbd erbj ercj ercm erdf erfh erhk erkl erlm)
    (fun ebcj => fork6_9 P
    (fun ergj => cyrbdfhklmgj P erbd erbj erdf erfh ergj ergm erhk erkl erlm)
    (fun ebgj => piece7144 P ebab ebaj ebak ebam ebbc ebcd ebcj ebck ebcl ebde ebef ebek ebem ebfg ebgh ebgj ebgk ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdl erdm erfh erfj erfl erfm ergm erhj erhk erjk erkl erkm erlm))
theorem piece7257 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbdfhklmcj P erbd erbj ercj ercm erdf erfh erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbdfjklmch P erbd erbh erch ercm erdf erfj erjk erkl erlm)
    (fun ebch => piece7255 P ebab ebaj ebak ebam ebbc ebcd ebch ebcj ebck ebcl ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebik ebil erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdl erdm erfh erfj erfl erfm erhj erhk erim erjk erkl erkm erlm))
theorem piece7694 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_11 P
    (fun eral => fork0_7 P
    (fun erah => cyrahbdfjkml P erah eral erbd erbh erdf erfj erjk erkm erlm)
    (fun ebah => piece7344 P ebab ebah ebaj ebam ebbc ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebek ebem ebfg ebgh ebgk ebhi ebij ebik ebim eral erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdl erdm erfh erfj erfl erfm erhj erhk erjk erkl erkm erlm))
    (fun ebal => piece7693 P ebab ebaj ebak ebal ebam ebbc ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm erhj erhk erjk erkl erkm erlm)
theorem piece7755 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjl : P.b 9 11) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork8_11 P
    (fun eril => fork10_11 P
    (fun erkl => cyrbdfhjklcm P erbd erbm ercl ercm erdf erfh erhj erjk erkl)
    (fun ebkl => piece7753 P ebab ebaj ebak ebbc ebbl ebcd ebck ebde ebef ebfg ebfl ebgh ebhi ebhl ebij ebik ebjl ebkl eral erbd erbf erbh erbj erbk erbm ercl ercm erdf erdh erdj erdk erdm erel erfh erfj erfk ergl erhj erhk erhm eril erjk erjm erkm))
    (fun ebil => cybablihgfedck P ebab ebak ebbl ebcd ebck ebde ebef ebfg ebgh ebhi ebil)
theorem piece7904 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbdfhklmej P erbd erbj erdf erej erem erfh erhk erkl erlm)
    (fun ebej => fork6_9 P
    (fun ergj => cyrbdfhklmgj P erbd erbj erdf erfh ergj ergm erhk erkl erlm)
    (fun ebgj => piece7902 P ebab ebaj ebak ebam ebbc ebcd ebck ebcm ebde ebef ebej ebek ebel ebfg ebgh ebgj ebgk ebgl ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erem erfh erfj erfl erfm ergm erhj erhk erjk erkl erkm erlm))
theorem piece8010 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork5_11 P
    (fun erfl => fork11_12 P
    (fun erlm => piece8008 P ebab ebaj ebak ebam ebbc ebcd ebck ebde ebef ebek ebel ebfg ebgh ebgk ebhi ebij ebik erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erem erfh erfj erfl erfm erhj erhk erim erjk erkm erlm)
    (fun eblm => cybabckihgfelm P ebab ebam ebbc ebck ebef ebel ebfg ebgh ebhi ebik eblm))
    (fun ebfl => cybabcdelfghij P ebab ebaj ebbc ebcd ebde ebel ebfg ebfl ebgh ebhi ebij)
theorem piece8425 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_7 P
    (fun ereh => cyrbdfjklmeh P erbd erbh erdf ereh erem erfj erjk erkl erlm)
    (fun ebeh => fork1_4 P
    (fun erbe => cyrbemdfhjkl P erbe erbl erdf erdm erem erfh erhj erjk erkl)
    (fun ebbe => piece8423 P ebab ebaj ebak ebam ebbc ebbe ebcd ebck ebcm ebde ebef ebeh ebej ebek ebel ebfg ebgh ebgk ebgm ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erem erfh erfj erfk erfl erfm erhj erhk erjk erkl erkm erlm))
theorem piece8487 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erel : P.r 4 11) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork7_11 P
    (fun erhl => cyrbdfjkhlem P erbd erbm erdf erel erem erfj erhk erhl erjk)
    (fun ebhl => fork9_11 P
    (fun erjl => cyrbdfhkjlem P erbd erbm erdf erel erem erfh erhk erjk erjl)
    (fun ebjl => piece8485 P ebab ebaj ebak ebbc ebbl ebcd ebck ebde ebef ebek ebfg ebgh ebhi ebhl ebij ebik ebjl eral erbd erbf erbh erbj erbm ercl erdf erdh erdj erdm erel erem erfh erfj erhj erhk erhm erjk erjm erkm))
theorem piece8586 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork10_11 P
    (fun erkl => fork6_9 P
    (fun ergj => cyrbdfhklmgj P erbd erbj erdf erfh ergj ergm erhk erkl erlm)
    (fun ebgj => piece8584 P ebab ebaj ebak ebam ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgj ebgk ebgl ebhi ebij ebik ebil erbd erbf erbh erbj erbm erdf erdh erdj erdl erdm erfh erfj erfl erfm ergm erhj erhk erim erjk erkl erkm erlm))
    (fun ebkl => cybabcdefglkij P ebab ebaj ebbc ebcd ebde ebef ebfg ebgl ebij ebik ebkl)
theorem piece8986 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_6 P
    (fun erbg => cyrbgmdfhjkl P erbg erbl erdf erdm erfh ergm erhj erjk erkl)
    (fun ebbg => fork3_6 P
    (fun erdg => cyrbfhjkldgm P erbf erbm erdg erdl erfh ergm erhj erjk erkl)
    (fun ebdg => piece8984 P ebab ebaj ebak ebam ebbc ebbg ebcd ebck ebcm ebde ebdg ebef ebek ebem ebfg ebgh ebgj ebgk ebgl ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm ergm erhj erhk erjk erkl erkm erlm))
theorem piece9043 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjl : P.b 9 11) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergl : P.r 6 11) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhm : P.r 7 12) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork8_11 P
    (fun eril => fork10_11 P
    (fun erkl => cyrbdfhjklgm P erbd erbm erdf erfh ergl ergm erhj erjk erkl)
    (fun ebkl => piece9041 P ebab ebaj ebbc ebbl ebcd ebck ebde ebef ebfg ebgh ebgk ebhi ebhl ebij ebik ebjl ebkl eral erbd erbf erbh erbj erbm ercl erdf erdh erdj erdm erel erfh erfj erfk erfm ergl ergm erhj erhm eril erjk erjm erkm))
    (fun ebil => cybablihgfedck P ebab ebak ebbl ebcd ebck ebde ebef ebfg ebgh ebhi ebil)
theorem piece9462 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_8 P
    (fun erdi => cyrbfhjkldim P erbf erbm erdi erdl erfh erhj erim erjk erkl)
    (fun ebdi => fork5_8 P
    (fun erfi => cyrbdhjklfim P erbd erbm erdh erfi erfl erhj erim erjk erkl)
    (fun ebfi => piece9460 P ebab ebaj ebak ebam ebbc ebbi ebcd ebck ebcm ebde ebdi ebef ebek ebem ebfg ebfi ebgh ebgk ebgm ebhi ebij ebik ebil erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm erhj erhk erim erjk erkl erkm erlm))
theorem piece9511 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjl : P.b 9 11) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhm : P.r 7 12) (eril : P.r 8 11) (erim : P.r 8 12) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork4_9 P
    (fun erej => cyrbdfhmilej P erbd erbj erdf erej erel erfh erhm eril erim)
    (fun ebej => fork6_9 P
    (fun ergj => cyrbdfhmilgj P erbd erbj erdf erfh ergj ergl erhm eril erim)
    (fun ebgj => piece9509 P ebab ebaj ebbc ebbl ebcd ebcj ebck ebde ebef ebej ebfg ebfl ebgh ebgj ebgk ebhi ebhl ebij ebik ebjl eral erbd erbf erbh erbj erbm ercl erdf erdh erdj erdk erdm erel erfh erfj erfm ergl erhj eril erim erjk erjm erkm))
theorem piece9945 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erhm : P.r 7 12) (erjk : P.r 9 10) (erjl : P.r 9 11) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork2_11 P
    (fun ercl => fork2_7 P
    (fun erch => cyrblchdfjkm P erbl erbm erch ercl erdf erdh erfj erjk erkm)
    (fun ebch => piece9642 P ebab ebad ebaf ebah ebaj ebak ebbc ebcd ebch ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebhi ebij ebik ebim eral erbd erbf erbh erbj erbl erbm ercl erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erhl erhm erjk erjl erjm erkm))
    (fun ebcl => piece9944 P ebab ebad ebaf ebah ebaj ebak ebbc ebcd ebck ebcl ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebik ebim eral erbd erbf erbh erbj erbm erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm erhj erhk erjk erkm)
theorem piece10264 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbdfjkmlch P erbd erbh erch ercl erdf erfj erjk erkm erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbdhjkmlcf P erbd erbf ercf ercl erdh erhj erjk erkm erlm)
    (fun ebcf => piece10262 P ebab ebaj ebak ebal ebam ebbc ebcd ebcf ebch ebcj ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebhi ebij ebik ebim erbd erbf erbh erbj erbm ercl erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm erhj erhk erjk erkl erkm erlm))
theorem piece11676 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_11 P
    (fun erel => fork4_9 P
    (fun erej => cyrbdfhkmlej P erbd erbj erdf erej erel erfh erhk erkm erlm)
    (fun ebej => piece10501 P ebab ebaj ebak ebal ebam ebbc ebcd ebck ebcl ebcm ebde ebef ebej ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebik ebim erbd erbf erbh erbj erbm erdf erdh erdj erdl erdm erel erfh erfj erfk erfl erfm erhj erhk erjk erkl erkm erlm))
    (fun ebel => fork6_11 P
    (fun ergl => piece10695 P ebab ebaj ebak ebal ebam ebbc ebcd ebck ebcl ebcm ebde ebef ebek ebel ebem ebfg ebgh ebgk ebgm ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm ergl erhj erhk erjk erkl erkm erlm)
    (fun ebgl => piece11674 P ebab ebaj ebak ebal ebam ebbc ebcd ebck ebcl ebcm ebde ebef ebek ebel ebem ebfg ebgh ebgk ebgl ebgm ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm erhj erhk erjk erkl erkm erlm))
theorem piece12077 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdl : P.b 3 11) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erai : P.r 0 8) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erei : P.r 4 8) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (eril : P.r 8 11) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork6_8 P
    (fun ergi => fork0_6 P
    (fun erag => piece12074 P ebab ebaj ebak ebam ebbc ebbl ebcd ebck ebcm ebde ebdl ebef ebek ebfg ebgh ebgk ebgm ebhi ebij ebik ebim erag erai erbd erbf erbh erbj erbk erbm ercl erdf erdh erdj erdk erdm erei erel erfh erfj erfk erfm ergi ergl erhj erhk erhm eril erjk erjm erkm)
    (fun ebag => cybagfedlbckij P ebag ebaj ebbc ebbl ebck ebde ebdl ebef ebfg ebij ebik))
    (fun ebgi => cybabldckefgij P ebab ebaj ebbl ebcd ebck ebdl ebef ebek ebfg ebgi ebij)
theorem piece12142 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjm : P.b 9 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdj : P.r 3 9) (erem : P.r 4 12) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erjk : P.r 9 10) : False :=
  fork6_12 P
    (fun ergm => fork8_12 P
    (fun erim => piece12140 P ebab ebaj ebak ebbc ebcd ebck ebde ebef ebek ebfg ebgh ebgk ebhi ebij ebik ebjm eram erbd erbf erbh erbj erbk ercm erdf erdj erem erfj erfk erfm ergm erhj erhk erhm erim erjk)
    (fun ebim => cybabcdefghimj P ebab ebaj ebbc ebcd ebde ebef ebfg ebgh ebhi ebim ebjm))
    (fun ebgm => cybabcdekihgmj P ebab ebaj ebbc ebcd ebde ebek ebgh ebgm ebhi ebik ebjm)
theorem piece12231 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (ebjm : P.b 9 12) (erai : P.r 0 8) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  fork1_8 P
    (fun erbi => cyraibkjhfdm P erai eram erbi erbk erdf erdm erfh erhj erjk)
    (fun ebbi => fork3_8 P
    (fun erdi => cyraidkjhfbm P erai eram erbf erbm erdi erdk erfh erhj erjk)
    (fun ebdi => piece12229 P ebab ebaj ebbc ebbi ebcd ebde ebdi ebef ebfg ebgh ebhi ebhm ebij ebjm erai eram erbd erbf erbh erbj erbm ercm erdf erdh erdj erdk erdm erem erfh erfj erfk erfm erhj erim erjk))
theorem piece12306 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  fork9_12 P
    (fun erjm => piece12265 P ebab ebaj ebak ebbc ebcd ebck ebde ebef ebek ebfg ebfm ebgh ebgk ebhi ebij ebik eram erbd erbf erbh erbj erbk ercm erdf erdh erem erfh erfk ergm erhj erhk erhm erim erjk erjm)
    (fun ebjm => fork0_8 P
    (fun erai => piece12303 P ebab ebaj ebbc ebcd ebde ebef ebek ebfg ebfm ebgh ebgk ebhi ebij ebjm erai eram erbd erbf erbh erbj erbk erbm ercm erdf erdh erdj erdk erdm erem erfh erfj erhj erhk erhm erim erjk)
    (fun ebai => cybaihgkcdefmj P ebai ebaj ebcd ebck ebde ebef ebfm ebgh ebgk ebhi ebjm))
theorem piece12343 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  fork0_8 P
    (fun erai => fork1_8 P
    (fun erbi => cyraibkjhfdm P erai eram erbi erbk erdf erdm erfh erhj erjk)
    (fun ebbi => piece12340 P ebab ebaj ebak ebbc ebbi ebcd ebck ebde ebef ebfg ebfm ebgh ebgk ebhi ebhm ebij erai eram erbd erbf erbh erbj erbk erbm erdf erdh erdj erdk erdm erfh erfj erfk erhj erim erjk))
    (fun ebai => cybabcdekgfmhi P ebab ebai ebbc ebcd ebde ebek ebfg ebfm ebgk ebhi ebhm)
theorem piece12416 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjm : P.b 9 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  fork0_8 P
    (fun erai => fork1_8 P
    (fun erbi => cyraibkjhdfm P erai eram erbi erbk erdf erdh erfm erhj erjk)
    (fun ebbi => piece12414 P ebab ebaj ebbc ebbi ebcd ebde ebdm ebef ebek ebfg ebgh ebgk ebhi ebij ebjm erai eram erbd erbf erbh erbj erbm ercm erdf erdh erdj erdk erem erfh erfj erfk erfm erhj erhk erhm erim erjk))
    (fun ebai => cybaihgfekcdmj P ebai ebaj ebcd ebck ebdm ebef ebek ebfg ebgh ebhi ebjm)
theorem piece12454 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (erai : P.r 0 8) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  fork1_8 P
    (fun erbi => cyraibkjhdfm P erai eram erbi erbk erdf erdh erfm erhj erjk)
    (fun ebbi => fork3_8 P
    (fun erdi => cyraidkjhfbm P erai eram erbf erbm erdi erdk erfh erhj erjk)
    (fun ebdi => piece12452 P ebab ebaj ebak ebbc ebbi ebcd ebde ebdi ebdm ebef ebek ebfg ebgh ebgk ebhi ebhm ebij erai eram erbd erbf erbh erbj erbk erbm ercm erdf erdh erdj erdk erfh erfj erfk erfm erhj erim erjk))
theorem piece12527 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erai : P.r 0 8) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erhj : P.r 7 9) (erim : P.r 8 12) : False :=
  fork0_6 P
    (fun erag => fork3_6 P
    (fun erdg => cyragdjhfbmi P erag erai erbf erbm erdg erdj erfh erhj erim)
    (fun ebdg => piece12524 P ebab ebad ebaf ebah ebaj ebak ebbc ebcd ebck ebde ebdg ebdi ebdm ebef ebek ebfg ebfi ebfm ebgh ebgk ebhi ebij ebik erag erai erbd erbf erbh erbj erbm ercm erdf erdh erdj erdk erem erfh erfj ergm erhj erim))
    (fun ebag => cybabckefmdihg P ebab ebag ebbc ebck ebdi ebdm ebef ebek ebfm ebgh ebhi)
theorem piece12609 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjm : P.b 9 12) (erai : P.r 0 8) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  fork3_8 P
    (fun erdi => cyraidkjhbfm P erai eram erbf erbh erdi erdk erfm erhj erjk)
    (fun ebdi => fork5_8 P
    (fun erfi => cyraifkjhbdm P erai eram erbd erbh erdm erfi erfk erhj erjk)
    (fun ebfi => piece12607 P ebab ebaj ebbc ebbi ebbm ebcd ebde ebdi ebef ebfg ebfi ebgh ebhi ebij ebjm erai eram erbd erbf erbh erbj erbk ercm erdf erdj erdm erem erfh erfj erfk erfm erhj erhk erhm erim erjk))
theorem piece12645 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (erai : P.r 0 8) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  fork3_8 P
    (fun erdi => cyraidkjhbfm P erai eram erbf erbh erdi erdk erfm erhj erjk)
    (fun ebdi => fork5_8 P
    (fun erfi => cyraifkjhbdm P erai eram erbd erbh erdm erfi erfk erhj erjk)
    (fun ebfi => piece12643 P ebab ebaj ebak ebbc ebbi ebbm ebcd ebck ebde ebdi ebef ebfg ebfi ebgh ebgk ebhi ebhm ebij erai eram erbd erbf erbh erbj erbk ercm erdf erdh erdj erdk erdm erfh erfj erfk erfm erhj erim erjk))
theorem piece12702 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erai : P.r 0 8) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergm : P.r 6 12) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  fork5_8 P
    (fun erfi => cyraifkjhbdm P erai eram erbd erbh erdm erfi erfk erhj erjk)
    (fun ebfi => fork0_5 P
    (fun eraf => cyrafbhjkdmi P eraf erai erbf erbh erdk erdm erhj erim erjk)
    (fun ebaf => piece12700 P ebab ebaf ebaj ebbc ebbi ebbm ebcd ebck ebde ebef ebek ebfg ebfi ebfm ebgh ebgk ebhi ebij ebik erai eram erbd erbf erbh erbj erbk ercm erdf erdh erdj erdk erdm erem erfh erfj ergm erhj erim erjk))
theorem piece13109 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjm : P.b 9 12) (erac : P.r 0 2) (erae : P.r 0 4) (erag : P.r 0 6) (erai : P.r 0 8) (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erce : P.r 2 4) (ercg : P.r 2 6) (erci : P.r 2 8) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (ereg : P.r 4 6) (erei : P.r 4 8) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergi : P.r 6 8) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  fork1_11 P
    (fun erbl => fork4_9 P
    (fun erej => cyracgimejbl P erac eral erbj erbl ercg erej erem ergi erim)
    (fun ebej => piece12880 P ebab ebaj ebak ebbc ebbm ebcd ebde ebef ebej ebek ebfg ebgh ebgk ebhi ebhm ebij ebik ebjm erac erae erag erai eral eram erbd erbf erbh erbj erbl erce ercg erci ercm erdf erdh erdk ereg erei erem erfh erfj erfk ergi ergm erhj erhk erim erjk))
    (fun ebbl => fork2_11 P
    (fun ercl => piece13107 P ebab ebaj ebak ebbc ebbl ebbm ebcd ebck ebde ebdm ebef ebek ebfg ebfm ebgh ebgk ebhi ebhm ebij ebik ebjm erac erae erag erai eral eram erbd erbf erbh erbj erbk erce ercg erci ercl ercm erdf erdh ereg erei erem erfh erfj ergi ergm erhj erhk erim erjk)
    (fun ebcl => cybablcdefghij P ebab ebaj ebbl ebcd ebcl ebde ebef ebfg ebgh ebhi ebij))
theorem piece13543 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfk : P.b 5 10) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbj : P.r 1 9) (erbk : P.r 1 10) (erdk : P.r 3 10) (erej : P.r 4 9) (erek : P.r 4 10) (ergk : P.r 6 10) (erjk : P.r 9 10) : False :=
  fork1_3 P
    (fun erbd => fork3_6 P
    (fun erdg => fork7_10 P
    (fun erhk => fork8_10 P
    (fun erik => fork1_12 P
    (fun erbm => fork1_11 P
    (fun erbl => fork3_12 P
    (fun erdm => fork4_12 P
    (fun erem => fork7_11 P
    (fun erhl => cyrbgdmejkhl P erbg erbl erdg erdm erej erem erhk erhl erjk)
    (fun ebhl => fork8_11 P
    (fun eril => cyrbgdmejkil P erbg erbl erdg erdm erej erem erik eril erjk)
    (fun ebil => cybabcdefghlij P ebab ebaj ebbc ebcd ebde ebef ebfg ebgh ebhl ebij ebil)))
    (fun ebem => fork6_12 P
    (fun ergm => fork8_12 P
    (fun erim => fork3_11 P
    (fun erdl => cyrbejkimgdl P erbe erbl erdg erdl erej ergm erik erim erjk)
    (fun ebdl => fork4_11 P
    (fun erel => cyrbdgmikjel P erbd erbl erdg erej erel ergm erik erim erjk)
    (fun ebel => cybabcdlefghij P ebab ebaj ebbc ebcd ebdl ebef ebel ebfg ebgh ebhi ebij)))
    (fun ebim => cybabcdemihgfk P ebab ebak ebbc ebcd ebde ebem ebfg ebfk ebgh ebhi ebim))
    (fun ebgm => cybabckfemghij P ebab ebaj ebbc ebck ebef ebem ebfk ebgh ebgm ebhi ebij)))
    (fun ebdm => fork4_12 P
    (fun erem => fork9_12 P
    (fun erjm => fork2_12 P
    (fun ercm => fork7_12 P
    (fun erhm => fork3_11 P
    (fun erdl => cyrbejmhkgdl P erbe erbl erdg erdl erej ergk erhk erhm erjm)
    (fun ebdl => fork2_11 P
    (fun ercl => cyrbdgkjemcl P erbd erbl ercl ercm erdg erej erem ergk erjk)
    (fun ebcl => cybabcldefghij P ebab ebaj ebbc ebcl ebde ebdl ebef ebfg ebgh ebhi ebij)))
    (fun ebhm => cybabckfedmhij P ebab ebaj ebbc ebck ebde ebdm ebef ebfk ebhi ebhm ebij))
    (fun ebcm => cybabcmdefghij P ebab ebaj ebbc ebcm ebde ebdm ebef ebfg ebgh ebhi ebij))
    (fun ebjm => cybabcdmjihgfk P ebab ebak ebbc ebcd ebdm ebfg ebfk ebgh ebhi ebij ebjm))
    (fun ebem => cybabcdmefghij P ebab ebaj ebbc ebcd ebdm ebef ebem ebfg ebgh ebhi ebij)))
    (fun ebbl => fork4_11 P
    (fun erel => fork2_11 P
    (fun ercl => fork7_11 P
    (fun erhl => fork3_12 P
    (fun erdm => cyrbjelhkgdm P erbj erbm erdg erdm erej erel ergk erhk erhl)
    (fun ebdm => fork2_12 P
    (fun ercm => cyrbdgkjelcm P erbd erbm ercl ercm erdg erej erel ergk erjk)
    (fun ebcm => cybabcmdefghij P ebab ebaj ebbc ebcm ebde ebdm ebef ebfg ebgh ebhi ebij)))
    (fun ebhl => cybajihlbcdefk P ebaj ebak ebbc ebbl ebcd ebde ebef ebfk ebhi ebhl ebij))
    (fun ebcl => cybablcdefghij P ebab ebaj ebbl ebcd ebcl ebde ebef ebfg ebgh ebhi ebij))
    (fun ebel => cybajihgfelbck P ebaj ebak ebbc ebbl ebck ebef ebel ebfg ebgh ebhi ebij)))
    (fun ebbm => fork3_12 P
    (fun erdm => fork4_12 P
    (fun erem => fork7_12 P
    (fun erhm => fork8_12 P
    (fun erim => fork3_8 P
    (fun erdi => cyrbgdikhmej P erbg erbj erdg erdi erej erem erhk erhm erik)
    (fun ebdi => fork4_7 P
    (fun ereh => cyrbgdmikhej P erbg erbj erdg erdm ereh erej erhk erik erim)
    (fun ebeh => cybabckfghedij P ebab ebaj ebbc ebck ebde ebdi ebeh ebfg ebfk ebgh ebij)))
    (fun ebim => cybabmihgfedck P ebab ebak ebbm ebcd ebck ebde ebef ebfg ebgh ebhi ebim))
    (fun ebhm => cybajihmbcdefk P ebaj ebak ebbc ebbm ebcd ebde ebef ebfk ebhi ebhm ebij))
    (fun ebem => cybajihgfembck P ebaj ebak ebbc ebbm ebck ebef ebem ebfg ebgh ebhi ebij))
    (fun ebdm => cybabmdckfghij P ebab ebaj ebbm ebcd ebck ebdm ebfg ebfk ebgh ebhi ebij)))
    (fun ebik => fork6_9 P
    (fun ergj => fork7_9 P
    (fun erhj => fork1_7 P
    (fun erbh => fork4_7 P
    (fun ereh => piece13428 P ebab ebaj ebak ebbc ebcd ebck ebde ebef ebfg ebfk ebgh ebhi ebij ebik erbd erbe erbg erbh erbj erbk erdg erdk ereh erej erek ergj ergk erhj erhk erjk)
    (fun ebeh => cybabcdehgfkij P ebab ebaj ebbc ebcd ebde ebeh ebfg ebfk ebgh ebij ebik))
    (fun ebbh => cybabhgfedckij P ebab ebaj ebbh ebcd ebck ebde ebef ebfg ebgh ebij ebik))
    (fun ebhj => cybabcdefghjik P ebab ebak ebbc ebcd ebde ebef ebfg ebgh ebhj ebij ebik))
    (fun ebgj => cybabcdefkihgj P ebab ebaj ebbc ebcd ebde ebef ebfk ebgh ebgj ebhi ebik)))
    (fun ebhk => fork8_10 P
    (fun erik => fork6_9 P
    (fun ergj => fork4_6 P
    (fun ereg => fork1_8 P
    (fun erbi => fork6_8 P
    (fun ergi => fork3_8 P
    (fun erdi => fork1_12 P
    (fun erbm => piece13493 P ebab ebaj ebak ebbc ebcd ebck ebde ebef ebfg ebfk ebgh ebhi ebhk ebij erbd erbe erbg erbi erbj erbm erdg erdi erdk ereg erej erek ergi ergj erik erjk)
    (fun ebbm => piece13529 P ebab ebaj ebak ebbc ebbm ebcd ebck ebde ebef ebfg ebfk ebgh ebhi ebhk ebij erbd erbe erbg erbi erbj erdg erdi ereg erej erek ergi erik erjk))
    (fun ebdi => cybabckhgfedij P ebab ebaj ebbc ebck ebde ebdi ebef ebfg ebgh ebhk ebij))
    (fun ebgi => cybabcdefkhgij P ebab ebaj ebbc ebcd ebde ebef ebfk ebgh ebgi ebhk ebij))
    (fun ebbi => cybajibcdefghk P ebaj ebak ebbc ebbi ebcd ebde ebef ebfg ebgh ebhk ebij))
    (fun ebeg => cybabcdegfkhij P ebab ebaj ebbc ebcd ebde ebeg ebfg ebfk ebhi ebhk ebij))
    (fun ebgj => cybabcdefgjihk P ebab ebak ebbc ebcd ebde ebef ebfg ebgj ebhi ebhk ebij))
    (fun ebik => cybabcdefghkij P ebab ebaj ebbc ebcd ebde ebef ebfg ebgh ebhk ebij ebik)))
    (fun ebdg => cybabckfedghij P ebab ebaj ebbc ebck ebde ebdg ebef ebfk ebgh ebhi ebij))
    (fun ebbd => cybajihgfedbck P ebaj ebak ebbc ebbd ebck ebde ebef ebfg ebgh ebhi ebij)
end WildCycles.Ring.G10
