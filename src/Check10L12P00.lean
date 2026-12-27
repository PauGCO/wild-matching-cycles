import Check10L00P00
import Check10L06P00
import Check10L08P00
import Check10L09P00
import Check10L10P00
import Check10L11P00
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Ring.G10
variable (P : Panel 10)
theorem piece3527 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdi : P.r 3 8) (erdj : P.r 3 9) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergj : P.r 6 9) (ergk : P.r 6 10) (erik : P.r 8 10) (erjk : P.r 9 10) : False :=
  fork3_12 P
    (fun erdm => fork1_11 P
    (fun erbl => piece3480 P ebab ebaj ebbc ebcd ebde ebef ebgh ebhi ebij erbl erbm erdi erdj erdm erfi erfk ergj ergk erik erjk)
    (fun ebbl => piece3484 P ebab ebaj ebak ebbc ebbl ebcd ebck ebde ebef ebek ebgh ebhi ebhk ebij erbf erbm erdi erdm ergj erik erjk))
    (fun ebdm => piece3526 P ebab ebaj ebbc ebcd ebck ebde ebdm ebef ebek ebfg ebgh ebhi ebhk ebij erbd erbf erbg erbi erbj erdf erdg erfi erfk ergj ergk erik erjk)
theorem piece3802 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebci : P.b 2 8) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhk : P.r 7 10) (erhm : P.r 7 12) (erik : P.r 8 10) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork4_12 P
    (fun erem => piece3724 P ebab ebaj ebak ebbc ebcd ebci ebck ebde ebef ebek ebfg ebgh ebgk ebhi ebij ebim eram erbd erbf erbh erbj erbm ercm erdf erdh erdj erem erfh erfj erfk erhk erhm erik erjk erjm erkm)
    (fun ebem => fork7_9 P
    (fun erhj => piece3799 P ebab ebaj ebak ebbc ebcd ebci ebck ebde ebef ebek ebem ebfg ebgh ebgk ebhi ebij ebim eram erbd erbf erbh erbj erbm ercm erdf erdh erdj erdk erdm erfh erfj erfk erhj erhk erik erjk erjm erkm)
    (fun ebhj => cybabckgfemihj P ebab ebaj ebbc ebck ebef ebem ebfg ebgk ebhi ebhj ebim))
theorem piece3862 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork6_12 P
    (fun ergm => piece3820 P ebab ebai ebaj ebak ebbc ebcd ebck ebcm ebde ebef ebek ebfg ebgh ebhi ebij ebim eram erbd erbf erbh erbj erbm erdf erdh erem erfh erfj erfk ergm erhj erhk erik erjk erjm erkm)
    (fun ebgm => fork1_11 P
    (fun erbl => piece3860 P ebab ebaj ebak ebbc ebcd ebck ebcm ebde ebef ebek ebfg ebgh ebgk ebgm ebhi ebij ebim eram erbd erbf erbh erbj erbk erbl erbm erdf erdh erdj erdk erdm erem erfh erfj erfk erfm erhj erhk erik erjk erjm erkm)
    (fun ebbl => piece399 P ebab ebai ebaj ebbc ebbl ebcd ebck ebde ebef ebek ebfg ebgh ebhi ebij eram erbd erbf erfh erhj erjk erkm))
theorem piece4031 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkm : P.r 10 12) : False :=
  fork11_12 P
    (fun erlm => fork10_11 P
    (fun erkl => piece4029 P ebab ebaj ebak ebal ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebil ebim eram erbd erbf erbh erbj erbk erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfl erfm erhj erhk erik erjk erjl erkl erkm erlm)
    (fun ebkl => cybabcdemihgkl P ebab ebal ebbc ebcd ebde ebem ebgh ebgk ebhi ebim ebkl))
    (fun eblm => cybajihgfedcml P ebaj ebal ebcd ebcm ebde ebef ebfg ebgh ebhi ebij eblm)
theorem piece4149 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebci : P.b 2 8) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork6_12 P
    (fun ergm => fork1_11 P
    (fun erbl => piece4101 P ebab ebaj ebak ebam ebbc ebcd ebck ebde ebef ebek ebfg ebgh ebhi ebij erbd erbf erbh erbj erbk erbl erbm ercm erdf erdh erem erfh erfj erfk erfm ergm erhj erhk erik erjk erjm erkm)
    (fun ebbl => piece4102 P ebab ebaj ebak ebbl ebcd ebci ebde ebef ebek ebfg ebgh ebhi ebij erbd erbf ercm erfh erhj erjk erkm))
    (fun ebgm => piece4148 P ebab ebaj ebak ebam ebbc ebcd ebci ebck ebde ebef ebek ebfg ebgh ebgk ebgm ebhi ebij ebim erbd erbf erbh erbj erbk erbm ercm erdf erdh erdj erdk erdm erem erfh erfj erfk erfm erhj erhk erik erjk erjm erkm)
theorem piece4179 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebci : P.b 2 8) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork1_11 P
    (fun erbl => fork8_11 P
    (fun eril => cyrbdfhjmkil P erbd erbl erdf erfh erhj erik eril erjm erkm)
    (fun ebil => piece4177 P ebab ebaj ebak ebam ebbc ebcd ebck ebde ebef ebek ebem ebfg ebgh ebgk ebhi ebij ebil ebim erbd erbf erbh erbj erbk erbl erbm ercm erdf erdh erdj erdk erdm erfh erfj erfk erfm ergm erhj erhk erik erjk erkm))
    (fun ebbl => piece4102 P ebab ebaj ebak ebbl ebcd ebci ebde ebef ebek ebfg ebgh ebhi ebij erbd erbf ercm erfh erhj erjk erkm)
theorem piece4305 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkm : P.r 10 12) : False :=
  fork11_12 P
    (fun erlm => fork10_11 P
    (fun erkl => piece4303 P ebab ebaj ebak ebam ebbc ebcd ebck ebcl ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebil ebim erbd erbf erbh erbj erbk erbl erbm ercm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfl erfm erhj erhk erik erjk erjl erkl erkm erlm)
    (fun ebkl => cybabclkefghij P ebab ebaj ebbc ebcl ebef ebek ebfg ebgh ebhi ebij ebkl))
    (fun eblm => cybajihgfedclm P ebaj ebam ebcd ebcl ebde ebef ebfg ebgh ebhi ebij eblm)
theorem piece4501 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork5_11 P
    (fun erfl => fork9_11 P
    (fun erjl => piece4499 P ebab ebaj ebak ebam ebbc ebcd ebck ebcm ebde ebef ebek ebel ebfg ebgh ebgk ebgm ebhi ebij ebim erbd erbf erbh erbj erbk erbl erbm erdf erdh erdj erdk erdl erdm erem erfh erfj erfk erfl erfm erhj erhk erik erjk erjl erjm erkm)
    (fun ebjl => cybabcmihgfelj P ebab ebaj ebbc ebcm ebef ebel ebfg ebgh ebhi ebim ebjl))
    (fun ebfl => cybabcdelfghij P ebab ebaj ebbc ebcd ebde ebel ebfg ebfl ebgh ebhi ebij)
theorem piece4619 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork8_11 P
    (fun eril => cyrbdfhjmkil P erbd erbl erdf erfh erhj erik eril erjm erkm)
    (fun ebil => fork11_12 P
    (fun erlm => piece4616 P ebab ebaj ebak ebam ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebgl ebhi ebij ebil ebim erbd erbf erbh erbj erbk erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfl erfm ergm erhj erhk erik erjk erjl erkm erlm)
    (fun eblm => cybajihglmcdek P ebaj ebak ebcd ebcm ebde ebek ebgh ebgl ebhi ebij eblm))
theorem piece5138 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork10_11 P
    (fun erkl => fork1_8 P
    (fun erbi => cyrbikdfhjlm P erbi erbm erdf erdk erfh erhj erik erjl erlm)
    (fun ebbi => piece5136 P ebab ebaj ebak ebam ebbc ebbi ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebil ebim erbd erbf erbh erbj erbk erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfl erfm erhj erhk erhl erik erjk erjl erkl erkm erlm))
    (fun ebkl => cybabcdefghilk P ebab ebak ebbc ebcd ebde ebef ebfg ebgh ebhi ebil ebkl)
theorem piece5214 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebim : P.b 8 12) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erik : P.r 8 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  fork9_11 P
    (fun erjl => cyrbdfhmjlik P erbd erbk erdf erfh erhm erik eril erjl erjm)
    (fun ebjl => fork2_9 P
    (fun ercj => cyrbdfhkilcj P erbd erbj ercj ercl erdf erfh erhk erik eril)
    (fun ebcj => piece5212 P ebab ebaj ebbc ebbl ebcd ebcj ebcm ebde ebef ebfg ebfl ebgh ebgm ebhi ebhl ebij ebim ebjl eral erbd erbf erbh erbj erbk ercl erdf erdh erdj erdk erdm erel erfh erfj erfk ergl erhj erhk erik eril erjk))
theorem piece5453 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbg : P.b 1 6) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erhk : P.r 7 10) (erik : P.r 8 10) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  fork2_9 P
    (fun ercj => cyrbdfhkimcj P erbd erbj ercj ercm erdf erfh erhk erik erim)
    (fun ebcj => fork4_7 P
    (fun ereh => cyrbdfjkimeh P erbd erbh erdf ereh erem erfj erik erim erjk)
    (fun ebeh => piece5451 P ebab ebaj ebbc ebbe ebbg ebbm ebcd ebcj ebck ebde ebdg ebef ebeh ebej ebek ebfg ebgh ebgj ebgk ebhi ebij eram erbd erbf erbh erbk ercm erdf erdh erdj erdk erem erfh erfj ergm erik erim erjk))
theorem piece5572 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjl : P.b 9 11) (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhm : P.r 7 12) (erim : P.r 8 12) (erjm : P.r 9 12) : False :=
  fork8_11 P
    (fun eril => fork2_9 P
    (fun ercj => cyralcjbdfhm P eral eram erbd erbj ercj ercl erdf erfh erhm)
    (fun ebcj => piece5570 P ebab ebaj ebbc ebcd ebcj ebde ebef ebfg ebgh ebgk ebhi ebhl ebij ebik ebjl eral eram erbd erbf erbh erbj erbk erbm ercl ercm erdf erdh erdj erdm erel erfh erfj ergl erhj erhm eril erim erjm))
    (fun ebil => cybablihgfedck P ebab ebak ebbl ebcd ebck ebde ebef ebfg ebgh ebhi ebil)
theorem piece5900 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork5_11 P
    (fun erfl => fork2_11 P
    (fun ercl => cyrbdfhjkmcl P erbd erbl ercl ercm erdf erfh erhj erjk erkm)
    (fun ebcl => piece5897 P ebab ebaj ebak ebal ebbc ebcd ebck ebcl ebde ebef ebek ebem ebfg ebgh ebgk ebhi ebij ebik ebim eram erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdl erdm erfh erfj erfl erfm erhj erhk erjk erkm))
    (fun ebfl => cybabckghimefl P ebab ebal ebbc ebck ebef ebem ebfl ebgh ebgk ebhi ebim)
theorem piece6082 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork3_11 P
    (fun erdl => fork5_11 P
    (fun erfl => piece6080 P ebab ebaj ebak ebal ebbc ebcd ebck ebcm ebde ebef ebek ebfg ebgh ebgk ebgm ebhi ebij ebik ebim eram erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erem erfh erfj erfl erfm erhj erhk erjk erkm)
    (fun ebfl => cybajihgkcdefl P ebaj ebal ebcd ebck ebde ebef ebfl ebgh ebgk ebhi ebij))
    (fun ebdl => cybajihgfekcdl P ebaj ebal ebcd ebck ebdl ebef ebek ebfg ebgh ebhi ebij)
theorem piece6213 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork3_11 P
    (fun erdl => fork5_11 P
    (fun erfl => piece6211 P ebab ebaj ebak ebal ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebhi ebij ebik ebim eram erbd erbf erbh erbj erbm erdf erdh erdj erdl erdm erfh erfj erfl erfm ergm erhj erhk erjk erkm)
    (fun ebfl => cybabckghimefl P ebab ebal ebbc ebck ebef ebem ebfl ebgh ebgk ebhi ebim))
    (fun ebdl => cybajihgfekcdl P ebaj ebal ebcd ebck ebdl ebef ebek ebfg ebgh ebhi ebij)
theorem piece6311 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork11_12 P
    (fun erlm => fork10_11 P
    (fun erkl => piece6309 P ebab ebaj ebal ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebik ebil eram erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfl erfm erhj erhk erim erjk erkl erkm erlm)
    (fun ebkl => cybabcdefghikl P ebab ebal ebbc ebcd ebde ebef ebfg ebgh ebhi ebik ebkl))
    (fun eblm => cybajihgfedcml P ebaj ebal ebcd ebcm ebde ebef ebfg ebgh ebhi ebij eblm)
theorem piece6743 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork10_11 P
    (fun erkl => fork0_7 P
    (fun erah => cyrahbdfjklm P erah eram erbd erbh erdf erfj erjk erkl erlm)
    (fun ebah => piece6741 P ebab ebah ebaj ebak ebal ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebik ebim eram erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm erhj erhk erjk erkl erkm erlm))
    (fun ebkl => cybabcdefghikl P ebab ebal ebbc ebcd ebde ebef ebfg ebgh ebhi ebik ebkl)
theorem piece6801 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork3_11 P
    (fun erdl => cyraldkjhfbm P eral eram erbf erbm erdk erdl erfh erhj erjk)
    (fun ebdl => fork5_11 P
    (fun erfl => cyralfkjhdbm P eral eram erbd erbm erdh erfk erfl erhj erjk)
    (fun ebfl => piece6799 P ebab ebaj ebak ebbc ebbl ebcd ebck ebcm ebde ebdl ebef ebfg ebfl ebgh ebhi ebij ebik eral eram erbd erbf erbh erbj erbk erbm erdf erdh erdj erdm erfh erfj erfm erhj erhk erhm erjk erjm erkm))
theorem piece6998 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork5_11 P
    (fun erfl => fork4_11 P
    (fun erel => cyrbdfhjkmel P erbd erbl erdf erel erem erfh erhj erjk erkm)
    (fun ebel => piece6996 P ebab ebaj ebak ebam ebbc ebcd ebck ebcl ebde ebef ebek ebel ebfg ebgh ebgk ebgm ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdl erdm erem erfh erfj erfl erfm erhj erhk erjk erkm))
    (fun ebfl => cybabclfekghij P ebab ebaj ebbc ebcl ebef ebek ebfl ebgh ebgk ebhi ebij)
theorem piece7148 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork11_12 P
    (fun erlm => fork10_11 P
    (fun erkl => piece7146 P ebab ebaj ebak ebam ebbc ebcd ebck ebcl ebde ebef ebek ebem ebfg ebgh ebgk ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdl erdm erfh erfj erfl erfm ergm erhj erhk erjk erkl erkm erlm)
    (fun ebkl => cybabclkefghij P ebab ebaj ebbc ebcl ebef ebek ebfg ebgh ebhi ebij ebkl))
    (fun eblm => cybajihgfedclm P ebaj ebam ebcd ebcl ebde ebef ebfg ebgh ebhi ebij eblm)
theorem piece7259 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork11_12 P
    (fun erlm => fork10_11 P
    (fun erkl => piece7257 P ebab ebaj ebak ebam ebbc ebcd ebck ebcl ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebik ebil erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdl erdm erfh erfj erfl erfm erhj erhk erim erjk erkl erkm erlm)
    (fun ebkl => cybabclkefghij P ebab ebaj ebbc ebcl ebef ebek ebfg ebgh ebhi ebij ebkl))
    (fun eblm => cybajihgfedclm P ebaj ebam ebcd ebcl ebde ebef ebfg ebgh ebhi ebij eblm)
theorem piece7696 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbdfjklmch P erbd erbh erch ercm erdf erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbdhjklmcf P erbd erbf ercf ercm erdh erhj erjk erkl erlm)
    (fun ebcf => piece7694 P ebab ebaj ebak ebam ebbc ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm erhj erhk erjk erkl erkm erlm))
theorem piece7757 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjl : P.b 9 11) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork4_11 P
    (fun erel => fork6_11 P
    (fun ergl => piece7755 P ebab ebaj ebak ebbc ebbl ebcd ebck ebde ebef ebfg ebfl ebgh ebhi ebhl ebij ebik ebjl eral erbd erbf erbh erbj erbk erbm ercl ercm erdf erdh erdj erdk erdm erel erfh erfj erfk ergl erhj erhk erhm erjk erjm erkm)
    (fun ebgl => cybabcdefglhij P ebab ebaj ebbc ebcd ebde ebef ebfg ebgl ebhi ebhl ebij))
    (fun ebel => cybabcdelfghij P ebab ebaj ebbc ebcd ebde ebel ebfg ebfl ebgh ebhi ebij)
theorem piece7906 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork11_12 P
    (fun erlm => fork10_11 P
    (fun erkl => piece7904 P ebab ebaj ebak ebam ebbc ebcd ebck ebcm ebde ebef ebek ebel ebfg ebgh ebgk ebgl ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erem erfh erfj erfl erfm ergm erhj erhk erjk erkl erkm erlm)
    (fun ebkl => cybabcdelkghij P ebab ebaj ebbc ebcd ebde ebel ebgh ebgk ebhi ebij ebkl))
    (fun eblm => cybabckihgfelm P ebab ebam ebbc ebck ebef ebel ebfg ebgh ebhi ebik eblm)
theorem piece8012 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork4_11 P
    (fun erel => cyrbdfhjkmel P erbd erbl erdf erel erem erfh erhj erjk erkm)
    (fun ebel => fork3_11 P
    (fun erdl => piece8010 P ebab ebaj ebak ebam ebbc ebcd ebck ebde ebef ebek ebel ebfg ebgh ebgk ebhi ebij ebik erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erem erfh erfj erfm erhj erhk erim erjk erkm)
    (fun ebdl => cybabcdlefghij P ebab ebaj ebbc ebcd ebdl ebef ebel ebfg ebgh ebhi ebij))
theorem piece8427 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork10_11 P
    (fun erkl => fork4_9 P
    (fun erej => cyrbdfhklmej P erbd erbj erdf erej erem erfh erhk erkl erlm)
    (fun ebej => piece8425 P ebab ebaj ebak ebam ebbc ebcd ebck ebcm ebde ebef ebej ebek ebel ebfg ebgh ebgk ebgm ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erem erfh erfj erfk erfl erfm erhj erhk erjk erkl erkm erlm))
    (fun ebkl => cybabcdelkghij P ebab ebaj ebbc ebcd ebde ebel ebgh ebgk ebhi ebij ebkl)
theorem piece8489 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork2_11 P
    (fun ercl => fork4_11 P
    (fun erel => piece8487 P ebab ebaj ebak ebbc ebbl ebcd ebck ebde ebef ebek ebfg ebgh ebhi ebij ebik eral erbd erbf erbh erbj erbm ercl erdf erdh erdj erdm erel erem erfh erfj erhj erhk erhm erjk erjm erkm)
    (fun ebel => cybabledckghij P ebab ebaj ebbl ebcd ebck ebde ebel ebgh ebgk ebhi ebij))
    (fun ebcl => cybablcdefghij P ebab ebaj ebbl ebcd ebcl ebde ebef ebfg ebgh ebhi ebij)
theorem piece8588 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork8_11 P
    (fun eril => cyrbdfhjkmil P erbd erbl erdf erfh erhj eril erim erjk erkm)
    (fun ebil => fork11_12 P
    (fun erlm => piece8586 P ebab ebaj ebak ebam ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebgl ebhi ebij ebik ebil erbd erbf erbh erbj erbm erdf erdh erdj erdl erdm erfh erfj erfl erfm ergm erhj erhk erim erjk erkm erlm)
    (fun eblm => cybabcdekihglm P ebab ebam ebbc ebcd ebde ebek ebgh ebgl ebhi ebik eblm))
theorem piece8988 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork10_11 P
    (fun erkl => fork6_9 P
    (fun ergj => cyrbdfhklmgj P erbd erbj erdf erfh ergj ergm erhk erkl erlm)
    (fun ebgj => piece8986 P ebab ebaj ebak ebam ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgj ebgk ebgl ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm ergm erhj erhk erjk erkl erkm erlm))
    (fun ebkl => cybabcdefglkij P ebab ebaj ebbc ebcd ebde ebef ebfg ebgl ebij ebik ebkl)
theorem piece9045 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergl : P.r 6 11) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork7_11 P
    (fun erhl => cyrbdfjkhlgm P erbd erbm erdf erfj ergl ergm erhk erhl erjk)
    (fun ebhl => fork9_11 P
    (fun erjl => cyrbdfhkjlgm P erbd erbm erdf erfh ergl ergm erhk erjk erjl)
    (fun ebjl => piece9043 P ebab ebaj ebak ebbc ebbl ebcd ebck ebde ebef ebfg ebgh ebgk ebhi ebhl ebij ebik ebjl eral erbd erbf erbh erbj erbm ercl erdf erdh erdj erdm erel erfh erfj erfk erfm ergl ergm erhj erhm erjk erjm erkm))
theorem piece9464 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork10_11 P
    (fun erkl => fork1_8 P
    (fun erbi => cyrbimdfhjkl P erbi erbl erdf erdm erfh erhj erim erjk erkl)
    (fun ebbi => piece9462 P ebab ebaj ebak ebam ebbc ebbi ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebik ebil erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm erhj erhk erim erjk erkl erkm erlm))
    (fun ebkl => cybabcdefghilk P ebab ebak ebbc ebcd ebde ebef ebfg ebgh ebhi ebil ebkl)
theorem piece9513 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (eril : P.r 8 11) (erim : P.r 8 12) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork9_11 P
    (fun erjl => cyrbdfhkjlim P erbd erbm erdf erfh erhk eril erim erjk erjl)
    (fun ebjl => fork2_9 P
    (fun ercj => cyrbdfhmilcj P erbd erbj ercj ercl erdf erfh erhm eril erim)
    (fun ebcj => piece9511 P ebab ebaj ebbc ebbl ebcd ebcj ebck ebde ebef ebfg ebfl ebgh ebgk ebhi ebhl ebij ebik ebjl eral erbd erbf erbh erbj erbm ercl erdf erdh erdj erdk erdm erel erfh erfj erfm ergl erhj erhm eril erim erjk erjm erkm))
theorem piece9947 (ebab : P.b 0 1) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erhm : P.r 7 12) (erjk : P.r 9 10) (erjl : P.r 9 11) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork0_5 P
    (fun eraf => cyrafdhjkmbl P eraf eral erbl erbm erdf erdh erhj erjk erkm)
    (fun ebaf => fork0_3 P
    (fun erad => cyradfhjkmbl P erad eral erbl erbm erdf erfh erhj erjk erkm)
    (fun ebad => piece9945 P ebab ebad ebaf ebah ebaj ebak ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebik ebim eral erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm erhj erhk erhl erhm erjk erjl erjm erkm))
theorem piece11677 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_11 P
    (fun ercl => fork2_9 P
    (fun ercj => cyrbdfhkmlcj P erbd erbj ercj ercl erdf erfh erhk erkm erlm)
    (fun ebcj => piece10264 P ebab ebaj ebak ebal ebam ebbc ebcd ebcj ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebhi ebij ebik ebim erbd erbf erbh erbj erbm ercl erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm erhj erhk erjk erkl erkm erlm))
    (fun ebcl => piece11676 P ebab ebaj ebak ebal ebam ebbc ebcd ebck ebcl ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm erhj erhk erjk erkl erkm erlm)
theorem piece12081 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdl : P.b 3 11) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (eril : P.r 8 11) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork0_8 P
    (fun erai => fork4_8 P
    (fun erei => piece12077 P ebab ebaj ebak ebam ebbc ebbl ebcd ebck ebcm ebde ebdl ebef ebek ebfg ebgh ebgk ebgm ebhi ebij ebik ebim erai erbd erbf erbh erbj erbk erbm ercl erdf erdh erdj erdk erdm erei erel erfh erfj erfk erfm ergl erhj erhk erhm eril erjk erjm erkm)
    (fun ebei => cybabldcmeihgk P ebab ebak ebbl ebcd ebcm ebdl ebei ebem ebgh ebgk ebhi))
    (fun ebai => cybaihgfedlbck P ebai ebak ebbc ebbl ebck ebde ebdl ebef ebfg ebgh ebhi)
theorem piece12144 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjm : P.b 9 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdj : P.r 3 9) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erjk : P.r 9 10) : False :=
  fork2_12 P
    (fun ercm => fork4_12 P
    (fun erem => piece12142 P ebab ebaj ebak ebbc ebcd ebck ebde ebef ebek ebfg ebgh ebgk ebhi ebij ebik ebjm eram erbd erbf erbh erbj erbk ercm erdf erdj erem erfj erfk erfm erhj erhk erhm erjk)
    (fun ebem => cybabckihgfemj P ebab ebaj ebbc ebck ebef ebem ebfg ebgh ebhi ebik ebjm))
    (fun ebcm => cybajmcdefghik P ebaj ebak ebcd ebcm ebde ebef ebfg ebgh ebhi ebik ebjm)
theorem piece12233 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  fork9_12 P
    (fun erjm => piece12182 P ebab ebaj ebak ebbc ebcd ebck ebde ebef ebek ebfg ebgh ebgk ebhi ebhm ebij ebik eram erbd erbf erbh erbj erbk ercm erdf erdh erem erfh erfk erfm ergm erhj erhk erim erjk erjm)
    (fun ebjm => fork0_8 P
    (fun erai => piece12231 P ebab ebaj ebbc ebcd ebde ebef ebfg ebgh ebhi ebhm ebij ebjm erai eram erbd erbf erbh erbj erbk erbm ercm erdf erdh erdj erdk erdm erem erfh erfj erfk erfm erhj erim erjk)
    (fun ebai => cybabcdefghmji P ebab ebai ebbc ebcd ebde ebef ebfg ebgh ebhm ebij ebjm))
theorem piece12345 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) : False :=
  fork8_12 P
    (fun erim => fork7_12 P
    (fun erhm => piece12306 P ebab ebaj ebak ebbc ebcd ebck ebde ebef ebek ebfg ebfm ebgh ebgk ebhi ebij ebik eram erbd erbf erbh erbj erbk erbm ercm erdf erdh erdj erdk erdm erem erfh erfj erfk ergm erhj erhk erhm erim erjk)
    (fun ebhm => piece12343 P ebab ebaj ebak ebbc ebcd ebck ebde ebef ebek ebfg ebfm ebgh ebgk ebhi ebhm ebij eram erbd erbf erbh erbj erbk erbm erdf erdh erdj erdk erdm erfh erfj erfk erhj erim erjk))
    (fun ebim => cybabcdefmihgk P ebab ebak ebbc ebcd ebde ebef ebfm ebgh ebgk ebhi ebim)
theorem piece12457 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  fork7_12 P
    (fun erhm => fork9_12 P
    (fun erjm => piece12374 P ebab ebaj ebak ebbc ebcd ebck ebde ebdm ebef ebfg ebgh ebgk ebhi ebij ebik eram erbd erbf erbh erbj erbk ercm erdf erdh erem erfh erfk ergm erhj erhk erhm erim erjk erjm)
    (fun ebjm => piece12416 P ebab ebaj ebbc ebcd ebck ebde ebdm ebef ebek ebfg ebgh ebgk ebhi ebij ebjm eram erbd erbf erbh erbj erbk erbm ercm erdf erdh erdj erdk erem erfh erfj erfk erfm erhj erhk erhm erim erjk))
    (fun ebhm => fork0_8 P
    (fun erai => piece12454 P ebab ebaj ebak ebbc ebcd ebde ebdm ebef ebek ebfg ebgh ebgk ebhi ebhm ebij erai eram erbd erbf erbh erbj erbk erbm ercm erdf erdh erdj erdk erfh erfj erfk erfm erhj erim erjk)
    (fun ebai => cybabckgfedmhi P ebab ebai ebbc ebck ebde ebdm ebef ebfg ebgk ebhi ebhm))
theorem piece12529 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erai : P.r 0 8) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  fork0_3 P
    (fun erad => cyradfhjkbmi P erad erai erbk erbm erdf erfh erhj erim erjk)
    (fun ebad => fork0_7 P
    (fun erah => cyrahdfjkbmi P erah erai erbk erbm erdf erdh erfj erim erjk)
    (fun ebah => piece12527 P ebab ebad ebaf ebah ebaj ebak ebbc ebcd ebck ebde ebdi ebdm ebef ebek ebfg ebfi ebfm ebgh ebgk ebhi ebij ebik erai erbd erbf erbh erbj erbm ercm erdf erdh erdj erdk erem erfh erfj ergm erhj erim))
theorem piece12611 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjm : P.b 9 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  fork0_8 P
    (fun erai => fork1_8 P
    (fun erbi => cyraibdfjkhm P erai eram erbd erbi erdf erfj erhk erhm erjk)
    (fun ebbi => piece12609 P ebab ebaj ebbc ebbi ebbm ebcd ebde ebef ebfg ebgh ebhi ebij ebjm erai eram erbd erbf erbh erbj erbk ercm erdf erdj erdk erdm erem erfh erfj erfk erfm erhj erhk erhm erim erjk))
    (fun ebai => cybaihgfedcbmj P ebai ebaj ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi ebjm)
theorem piece12648 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  fork0_8 P
    (fun erai => fork1_8 P
    (fun erbi => cyraibkjhfdm P erai eram erbi erbk erdf erdm erfh erhj erjk)
    (fun ebbi => piece12645 P ebab ebaj ebak ebbc ebbi ebbm ebcd ebck ebde ebef ebfg ebgh ebgk ebhi ebhm ebij erai eram erbd erbf erbh erbj erbk ercm erdf erdh erdj erdk erdm erfh erfj erfk erfm erhj erim erjk))
    (fun ebai => cybaihmbcdefgk P ebai ebak ebbc ebbm ebcd ebde ebef ebfg ebgk ebhi ebhm)
theorem piece12704 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergm : P.r 6 12) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  fork0_8 P
    (fun erai => fork1_8 P
    (fun erbi => cyraibkjhfdm P erai eram erbi erbk erdf erdm erfh erhj erjk)
    (fun ebbi => piece12702 P ebab ebaj ebbc ebbi ebbm ebcd ebck ebde ebef ebek ebfg ebfm ebgh ebgk ebhi ebij ebik erai eram erbd erbf erbh erbj erbk ercm erdf erdh erdj erdk erdm erem erfh erfj erfk ergm erhj erim erjk))
    (fun ebai => cybaihgfmbcdek P ebai ebak ebbc ebbm ebcd ebde ebek ebfg ebfm ebgh ebhi)
theorem piece13231 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (ebik : P.b 8 10) (erac : P.r 0 2) (erae : P.r 0 4) (erag : P.r 0 6) (erai : P.r 0 8) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erce : P.r 2 4) (ercg : P.r 2 6) (erci : P.r 2 8) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (ereg : P.r 4 6) (erei : P.r 4 8) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergi : P.r 6 8) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  fork9_12 P
    (fun erjm => fork1_8 P
    (fun erbi => cyracegmjdbi P erac erai erbd erbi erce erdj ereg ergm erjm)
    (fun ebbi => piece12836 P ebab ebaj ebbc ebbi ebbm ebcd ebde ebdm ebef ebek ebfg ebfm ebgh ebgk ebhi ebhm ebij ebik erac erae erag erai eram erbd erbf erbh erbj erbk erce ercg ercm erdf erdh erdj ereg erei erem erfh erfj ergi ergm erhj erim erjm))
    (fun ebjm => fork0_11 P
    (fun eral => piece13109 P ebab ebaj ebak ebbc ebbm ebcd ebck ebde ebdm ebef ebek ebfg ebfm ebgh ebgk ebhi ebhm ebij ebik ebjm erac erae erag erai eral eram erbd erbf erbh erbj erbk erce ercg erci ercm erdf erdh erdk ereg erei erem erfh erfj erfk ergi ergm erhj erhk erim erjk)
    (fun ebal => piece13229 P ebab ebaj ebak ebal ebbc ebbm ebcd ebck ebde ebdm ebef ebek ebfg ebfm ebgh ebgk ebhi ebhm ebij ebik ebjm erac erae erag erai eram erbd erbf erbh erbj erbk erce ercg erdf erdh erdj erdk ereg erei erfh erfj erfk ergi ergm erhj erhk erim erjk))
theorem piece13556 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfk : P.b 5 10) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  fork1_10 P
    (fun erbk => fork3_10 P
    (fun erdk => fork4_10 P
    (fun erek => fork6_10 P
    (fun ergk => fork9_10 P
    (fun erjk => fork1_9 P
    (fun erbj => fork4_9 P
    (fun erej => fork1_4 P
    (fun erbe => fork1_6 P
    (fun erbg => piece13543 P ebab ebaj ebak ebbc ebcd ebck ebde ebef ebfg ebfk ebgh ebhi ebij erbe erbg erbj erbk erdk erej erek ergk erjk)
    (fun ebbg => cybajihgbcdefk P ebaj ebak ebbc ebbg ebcd ebde ebef ebfk ebgh ebhi ebij))
    (fun ebbe => cybabedckfghij P ebab ebaj ebbe ebcd ebck ebde ebfg ebfk ebgh ebhi ebij))
    (fun ebej => cybabcdejihgfk P ebab ebak ebbc ebcd ebde ebej ebfg ebfk ebgh ebhi ebij))
    (fun ebbj => cybabjihgfedck P ebab ebak ebbj ebcd ebck ebde ebef ebfg ebgh ebhi ebij))
    (fun ebjk => cybabcdefghijk P ebab ebak ebbc ebcd ebde ebef ebfg ebgh ebhi ebij ebjk))
    (fun ebgk => cybabcdefkghij P ebab ebaj ebbc ebcd ebde ebef ebfk ebgh ebgk ebhi ebij))
    (fun ebek => cybabcdekfghij P ebab ebaj ebbc ebcd ebde ebek ebfg ebfk ebgh ebhi ebij))
    (fun ebdk => cybabckdefghij P ebab ebaj ebbc ebck ebde ebdk ebef ebfg ebgh ebhi ebij))
    (fun ebbk => cybabkcdefghij P ebab ebaj ebbk ebcd ebck ebde ebef ebfg ebgh ebhi ebij)
end WildCycles.Ring.G10
