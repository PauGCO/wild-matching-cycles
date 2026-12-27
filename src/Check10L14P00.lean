import Check10L00P00
import Check10L02P01
import Check10L04P00
import Check10L05P01
import Check10L09P00
import Check10L11P00
import Check10L12P00
import Check10L13P00
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Ring.G10
variable (P : Panel 10)
theorem piece4036 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork3_11 P
    (fun erdl => fork5_11 P
    (fun erfl => piece4033 P ebab ebaj ebak ebal ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebim eram erbd erbf erbh erbj erbk erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfl erfm erhj erhk erik erjk erjm erkm)
    (fun ebfl => cybajihgkcdefl P ebaj ebal ebcd ebck ebde ebef ebfl ebgh ebgk ebhi ebij))
    (fun ebdl => cybajihgfekcdl P ebaj ebal ebcd ebck ebdl ebef ebek ebfg ebgh ebhi ebij)
theorem piece4311 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork3_11 P
    (fun erdl => fork5_11 P
    (fun erfl => piece4308 P ebab ebaj ebak ebam ebbc ebcd ebck ebcl ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebim erbd erbf erbh erbj erbk erbl erbm ercm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfl erfm erhj erhk erik erjk erjm erkm)
    (fun ebfl => cybabclfekghij P ebab ebaj ebbc ebcl ebef ebek ebfl ebgh ebgk ebhi ebij))
    (fun ebdl => cybabcldefghij P ebab ebaj ebbc ebcl ebde ebdl ebef ebfg ebgh ebhi ebij)
theorem piece4507 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebei : P.b 4 8) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork6_12 P
    (fun ergm => piece4376 P ebab ebaj ebak ebam ebbc ebcd ebck ebcm ebde ebef ebek ebfg ebgh ebgk ebhi ebij ebim erbd erbf erbh erbj erbk erbm erdf erdh erdj erdk erdm erem erfh erfj erfk erfm ergm erhj erhk erik erjk erjm erkm)
    (fun ebgm => fork1_11 P
    (fun erbl => piece4503 P ebab ebaj ebak ebam ebbc ebcd ebck ebcm ebde ebef ebek ebfg ebgh ebgk ebgm ebhi ebij ebim erbd erbf erbh erbj erbk erbl erbm erdf erdh erdj erdk erdm erem erfh erfj erfk erfm erhj erhk erik erjk erjm erkm)
    (fun ebbl => piece4505 P ebab ebaj ebbl ebcd ebck ebde ebef ebei ebfg ebgh ebgk ebhi ebij erbd erbf erem erfh erhj erjk erkm))
theorem piece4625 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork6_11 P
    (fun ergl => cyrbdfhjkmgl P erbd erbl erdf erfh ergl ergm erhj erjk erkm)
    (fun ebgl => fork3_11 P
    (fun erdl => piece4622 P ebab ebaj ebak ebam ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebgl ebhi ebij ebim erbd erbf erbh erbj erbk erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfm ergm erhj erhk erik erjk erjm erkm)
    (fun ebdl => cybabcdlgfemij P ebab ebaj ebbc ebcd ebdl ebef ebem ebfg ebgl ebij ebim))
theorem piece5144 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork5_11 P
    (fun erfl => fork7_11 P
    (fun erhl => piece5140 P ebab ebaj ebak ebam ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebil ebim erbd erbf erbh erbj erbk erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfl erfm erhj erhk erhl erik erjk erkm)
    (fun ebhl => cybabcdefghlij P ebab ebaj ebbc ebcd ebde ebef ebfg ebgh ebhl ebij ebil))
    (fun ebfl => cybabcdeflihgk P ebab ebak ebbc ebcd ebde ebef ebfl ebgh ebgk ebhi ebil)
theorem piece5218 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebim : P.b 8 12) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erik : P.r 8 10) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  fork6_11 P
    (fun ergl => fork8_11 P
    (fun eril => piece5216 P ebab ebaj ebbc ebbl ebcd ebcm ebde ebef ebfg ebgh ebgm ebhi ebij ebim eral erbd erbf erbh erbj erbk ercl erdf erdh erdj erdk erdm erel erfh erfj erfk erfm ergl erhj erhk erhm erik eril erjk erjm)
    (fun ebil => cybablihgfedck P ebab ebak ebbl ebcd ebck ebde ebef ebfg ebgh ebhi ebil))
    (fun ebgl => cybablgfedcmij P ebab ebaj ebbl ebcd ebcm ebde ebef ebfg ebgl ebij ebim)
theorem piece5457 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erhk : P.r 7 10) (erik : P.r 8 10) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  fork1_4 P
    (fun erbe => cyrbemikdhfj P erbe erbj erdh erdk erem erfh erfj erik erim)
    (fun ebbe => fork3_6 P
    (fun erdg => cyrbhfjdgmik P erbh erbk erdg erdj erfh erfj ergm erik erim)
    (fun ebdg => piece5455 P ebab ebaj ebbc ebbe ebbg ebbm ebcd ebck ebde ebdg ebef ebek ebfg ebgh ebgk ebhi ebij eram erbd erbf erbh erbj erbk ercm erdf erdh erdj erdk erem erfh erfj ergm erhk erik erim erjk))
theorem piece5576 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdl : P.b 3 11) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erim : P.r 8 12) (erjm : P.r 9 12) : False :=
  fork9_11 P
    (fun erjl => cyraljbdfkhm P eral eram erbd erbj erdf erfk erhk erhm erjl)
    (fun ebjl => fork2_11 P
    (fun ercl => piece5574 P ebab ebaj ebak ebbc ebbl ebcd ebck ebde ebef ebfg ebfl ebgh ebgk ebhi ebhl ebij ebik ebjl eral eram erbd erbf erbh erbj erbk erbm ercl ercm erdf erdh erdj erdm erfh erfj erhj erhm erim erjm)
    (fun ebcl => cybabcldefghij P ebab ebaj ebbc ebcl ebde ebdl ebef ebfg ebgh ebhi ebij))
theorem piece5904 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork8_12 P
    (fun erim => piece5766 P ebab ebaj ebak ebbc ebcd ebck ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebik eram erbd erbf erbh erbj erbm ercm erdf erdh erdj erdm erfh erfj erhj erhk erim erjk erjm erkm)
    (fun ebim => fork1_11 P
    (fun erbl => piece5902 P ebab ebaj ebak ebbc ebcd ebck ebde ebef ebek ebem ebfg ebgh ebgk ebhi ebij ebik ebim eram erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdm erfh erfj erfm erhj erhk erjk erkm)
    (fun ebbl => piece5696 P ebab ebaj ebak ebbc ebbl ebcd ebck ebde ebef ebek ebem ebfg ebgh ebgk ebhi ebij ebik eram erbd erbf erbh ercm erdf erdh erfh erfj erhj erjk erjm erkm))
theorem piece6086 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork6_12 P
    (fun ergm => piece5946 P ebab ebaj ebak ebbc ebcd ebck ebcm ebde ebef ebek ebfg ebgh ebgk ebhi ebij ebik eram erbd erbf erbh erbj erbm erdf erdh erdj erdm erem erfh erfj ergm erhj erhk erjk erjm erkm)
    (fun ebgm => fork8_12 P
    (fun erim => piece5978 P ebab ebaj ebak ebbc ebcd ebck ebcm ebde ebef ebek ebfg ebgh ebgk ebhi ebij ebik eram erbd erbf erbh erbj erbm erdf erdh erdj erdm erem erfh erfj erhj erhk erim erjk erjm erkm)
    (fun ebim => piece6084 P ebab ebaj ebak ebbc ebcd ebck ebcm ebde ebef ebek ebfg ebgh ebgk ebgm ebhi ebij ebik ebim eram erbd erbf erbh erbj erbm erdf erdh erdj erdm erem erfh erfj erfm erhj erhk erjk erjm erkm))
theorem piece6316 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork0_11 P
    (fun eral => cyralbdfhjkm P eral eram erbd erbl erdf erfh erhj erjk erkm)
    (fun ebal => fork3_11 P
    (fun erdl => piece6314 P ebab ebaj ebal ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebik eram erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfm erhj erhk erim erjk erkm)
    (fun ebdl => cybajihgfekcdl P ebaj ebal ebcd ebck ebdl ebef ebek ebfg ebgh ebhi ebij))
theorem piece6747 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork0_11 P
    (fun eral => cyralbdfhjkm P eral eram erbd erbl erdf erfh erhj erjk erkm)
    (fun ebal => fork3_11 P
    (fun erdl => piece6745 P ebab ebaj ebak ebal ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebik ebim eram erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkm)
    (fun ebdl => cybajihgfekcdl P ebaj ebal ebcd ebck ebdl ebef ebek ebfg ebgh ebhi ebij))
theorem piece7011 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork8_12 P
    (fun erim => piece6885 P ebab ebaj ebak ebam ebbc ebcd ebck ebde ebef ebek ebfg ebgh ebgk ebhi ebij ebik erbd erbf erbh erbj erbm ercm erdf erdh erdj erdm erem erfh erfj erhj erhk erim erjk erjm erkm)
    (fun ebim => fork1_11 P
    (fun erbl => piece7000 P ebab ebaj ebak ebam ebbc ebcd ebck ebde ebef ebek ebfg ebgh ebgk ebgm ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdm erem erfh erfj erfm erhj erhk erjk erkm)
    (fun ebbl => piece7009 P ebab ebaj ebak ebbc ebbl ebcd ebck ebde ebef ebek ebfg ebgh ebgk ebgm ebhi ebij ebik erbd erbf erbh ercm erdf erdh erem erfh erfj erhj erjk erjm erkm))
theorem piece7161 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork1_11 P
    (fun erbl => fork2_11 P
    (fun ercl => cyrbdfhjkmcl P erbd erbl ercl ercm erdf erfh erhj erjk erkm)
    (fun ebcl => piece7150 P ebab ebaj ebak ebam ebbc ebcd ebck ebcl ebde ebef ebek ebem ebfg ebgh ebgk ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdm erfh erfj erfm ergm erhj erhk erjk erkm))
    (fun ebbl => piece7160 P ebab ebaj ebak ebbc ebbl ebcd ebck ebde ebef ebek ebem ebfg ebgh ebgk ebhi ebij ebik erbd erbf erbh ercm erdf erdh erfh erfj ergm erhj erjk erjm erkm)
theorem piece7263 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork2_11 P
    (fun ercl => cyrbdfhjkmcl P erbd erbl ercl ercm erdf erfh erhj erjk erkm)
    (fun ebcl => fork3_11 P
    (fun erdl => piece7261 P ebab ebaj ebak ebam ebbc ebcd ebck ebcl ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebik erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdl erdm erfh erfj erfm erhj erhk erim erjk erkm)
    (fun ebdl => cybabcldefghij P ebab ebaj ebbc ebcl ebde ebdl ebef ebfg ebgh ebhi ebij))
theorem piece7701 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork5_11 P
    (fun erfl => fork11_12 P
    (fun erlm => piece7698 P ebab ebaj ebak ebam ebbc ebcd ebck ebcl ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm erhj erhk erjk erkm erlm)
    (fun eblm => cybabclmefghij P ebab ebaj ebbc ebcl ebef ebem ebfg ebgh ebhi ebij eblm))
    (fun ebfl => cybabclfekghij P ebab ebaj ebbc ebcl ebef ebek ebfl ebgh ebgk ebhi ebij)
theorem piece7761 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork2_11 P
    (fun ercl => fork5_11 P
    (fun erfl => cyrbdhjkflcm P erbd erbm ercl ercm erdh erfk erfl erhj erjk)
    (fun ebfl => piece7759 P ebab ebaj ebak ebbc ebbl ebcd ebck ebde ebef ebfg ebfl ebgh ebhi ebij ebik eral erbd erbf erbh erbj erbk erbm ercl ercm erdf erdh erdj erdk erdm erfh erfj erfk erhj erhk erhm erjk erjm erkm))
    (fun ebcl => cybablcdefghij P ebab ebaj ebbl ebcd ebcl ebde ebef ebfg ebgh ebhi ebij)
theorem piece7910 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork4_11 P
    (fun erel => cyrbdfhjkmel P erbd erbl erdf erel erem erfh erhj erjk erkm)
    (fun ebel => fork3_11 P
    (fun erdl => piece7908 P ebab ebaj ebak ebam ebbc ebcd ebck ebcm ebde ebef ebek ebel ebfg ebgh ebgk ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erem erfh erfj erfm ergm erhj erhk erjk erkm)
    (fun ebdl => cybabcdlefghij P ebab ebaj ebbc ebcd ebdl ebef ebel ebfg ebgh ebhi ebij))
theorem piece8432 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork4_11 P
    (fun erel => cyrbdfhjkmel P erbd erbl erdf erel erem erfh erhj erjk erkm)
    (fun ebel => fork3_11 P
    (fun erdl => piece8430 P ebab ebaj ebak ebam ebbc ebcd ebck ebcm ebde ebef ebek ebel ebfg ebgh ebgk ebgm ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erem erfh erfj erfk erfm erhj erhk erjk erkm)
    (fun ebdl => cybabcdlefghij P ebab ebaj ebbc ebcd ebdl ebef ebel ebfg ebgh ebhi ebij))
theorem piece8600 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork1_11 P
    (fun erbl => fork6_11 P
    (fun ergl => cyrbdfhjkmgl P erbd erbl erdf erfh ergl ergm erhj erjk erkm)
    (fun ebgl => piece8590 P ebab ebaj ebak ebam ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebgl ebhi ebij ebik erbd erbf erbh erbj erbl erbm erdf erdh erdj erdm erfh erfj erfm ergm erhj erhk erim erjk erkm))
    (fun ebbl => fork0_11 P
    (fun eral => piece8598 P ebab ebaj ebak ebbl ebcd ebck ebcm ebde ebef ebek ebfg ebgh ebgk ebhi ebij ebik eral erbd erdf erfh ergm erhj erim erjk erjm erkm)
    (fun ebal => cybajihgfedcbl P ebaj ebal ebbc ebbl ebcd ebde ebef ebfg ebgh ebhi ebij))
theorem piece8992 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork6_11 P
    (fun ergl => cyrbdfhjkmgl P erbd erbl erdf erfh ergl ergm erhj erjk erkm)
    (fun ebgl => fork3_11 P
    (fun erdl => piece8990 P ebab ebaj ebak ebam ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebgl ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfm ergm erhj erhk erjk erkm)
    (fun ebdl => cybajimcdlgfek P ebaj ebak ebcd ebcm ebdl ebef ebek ebfg ebgl ebij ebim))
theorem piece9049 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork0_11 P
    (fun eral => fork2_11 P
    (fun ercl => piece9047 P ebab ebaj ebak ebbc ebbl ebcd ebck ebde ebef ebfg ebgh ebgk ebhi ebij ebik eral erbd erbf erbh erbj erbm ercl erdf erdh erdj erdm erfh erfj erfk erfm ergm erhj erhk erhm erjk erjm erkm)
    (fun ebcl => cybablcdefghij P ebab ebaj ebbl ebcd ebcl ebde ebef ebfg ebgh ebhi ebij))
    (fun ebal => cybajihgfedcbl P ebaj ebal ebbc ebbl ebcd ebde ebef ebfg ebgh ebhi ebij)
theorem piece9468 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork8_11 P
    (fun eril => cyrbdfhjkmil P erbd erbl erdf erfh erhj eril erim erjk erkm)
    (fun ebil => fork3_11 P
    (fun erdl => piece9466 P ebab ebaj ebak ebam ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebik ebil erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erim erjk erkm)
    (fun ebdl => cybabcdlihgfek P ebab ebak ebbc ebcd ebdl ebef ebek ebfg ebgh ebhi ebil))
theorem piece9517 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erim : P.r 8 12) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork6_11 P
    (fun ergl => fork8_11 P
    (fun eril => piece9515 P ebab ebaj ebbc ebbl ebcd ebck ebde ebef ebfg ebgh ebgk ebhi ebij ebik eral erbd erbf erbh erbj erbm ercl erdf erdh erdj erdk erdm erel erfh erfj erfk erfm ergl erhj erhk erhm eril erim erjk erjm erkm)
    (fun ebil => cybablihgfedck P ebab ebak ebbl ebcd ebck ebde ebef ebfg ebgh ebhi ebil))
    (fun ebgl => cybablgfedckij P ebab ebaj ebbl ebcd ebck ebde ebef ebfg ebgl ebij ebik)
theorem piece11680 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erhm : P.r 7 12) (erjk : P.r 9 10) (erjl : P.r 9 11) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork0_11 P
    (fun eral => fork0_7 P
    (fun erah => cyrahdfjkmbl P erah eral erbl erbm erdf erdh erfj erjk erkm)
    (fun ebah => piece9947 P ebab ebah ebaj ebak ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebik ebim eral erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm erhj erhk erhl erhm erjk erjl erjm erkm))
    (fun ebal => piece11679 P ebab ebaj ebak ebal ebam ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm erhj erhk erjk erkm)
theorem piece12085 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork4_11 P
    (fun erel => fork6_11 P
    (fun ergl => piece12083 P ebab ebaj ebak ebam ebbc ebbl ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebik ebim eral erbd erbf erbh erbj erbk erbm ercl erdf erdh erdj erdk erdm erel erfh erfj erfk erfm ergl erhj erhk erhm erjk erjm erkm)
    (fun ebgl => cybablgfedckij P ebab ebaj ebbl ebcd ebck ebde ebef ebfg ebgl ebij ebik))
    (fun ebel => cybabledckghij P ebab ebaj ebbl ebcd ebck ebde ebel ebgh ebgk ebhi ebij)
theorem piece12238 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) : False :=
  fork2_12 P
    (fun ercm => fork4_12 P
    (fun erem => piece12235 P ebab ebaj ebak ebbc ebcd ebck ebde ebef ebek ebfg ebgh ebgk ebhi ebhm ebij ebik eram erbd erbf erbh erbj erbk erbm ercm erdf erdh erdj erdk erdm erem erfh erfj erfk erfm erhj erhk erjk)
    (fun ebem => cybabcdemhgkij P ebab ebaj ebbc ebcd ebde ebem ebgh ebgk ebhm ebij ebik))
    (fun ebcm => cybabcmhgfekij P ebab ebaj ebbc ebcm ebef ebek ebfg ebgh ebhm ebij ebik)
theorem piece12349 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) : False :=
  fork0_12 P
    (fun eram => fork2_12 P
    (fun ercm => piece12347 P ebab ebaj ebak ebbc ebcd ebck ebde ebef ebek ebfg ebfm ebgh ebgk ebhi ebij ebik eram erbd erbf erbh erbj erbk erbm ercm erdf erdh erdj erdk erdm erfh erfj erfk erhj erhk erjk)
    (fun ebcm => cybabcmfekghij P ebab ebaj ebbc ebcm ebef ebek ebfm ebgh ebgk ebhi ebij))
    (fun ebam => cybajihgkcdefm P ebaj ebam ebcd ebck ebde ebef ebfm ebgh ebgk ebhi ebij)
theorem piece12533 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergm : P.r 6 12) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  fork0_8 P
    (fun erai => fork3_8 P
    (fun erdi => cyraidkjhfbm P erai eram erbf erbm erdi erdk erfh erhj erjk)
    (fun ebdi => piece12531 P ebab ebaj ebak ebbc ebcd ebck ebde ebdi ebdm ebef ebek ebfg ebfm ebgh ebgk ebhi ebij ebik erai eram erbd erbf erbh erbj erbk erbm ercm erdf erdh erdj erdk erem erfh erfj erfk ergm erhj erim erjk))
    (fun ebai => cybabckedmfghi P ebab ebai ebbc ebck ebde ebdm ebek ebfg ebfm ebgh ebhi)
theorem piece12705 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  fork5_12 P
    (fun erfm => fork7_12 P
    (fun erhm => piece12612 P ebab ebaj ebak ebbc ebbm ebcd ebck ebde ebef ebfg ebgh ebgk ebhi ebij ebik eram erbd erbf erbh erbj erbk ercm erdf erdh erdj erdk erdm erem erfh erfj erfk erfm ergm erhj erhk erhm erim erjk)
    (fun ebhm => piece12648 P ebab ebaj ebak ebbc ebbm ebcd ebck ebde ebef ebfg ebgh ebgk ebhi ebhm ebij eram erbd erbf erbh erbj erbk ercm erdf erdh erdj erdk erdm erfh erfj erfk erfm erhj erim erjk))
    (fun ebfm => piece12704 P ebab ebaj ebak ebbc ebbm ebcd ebck ebde ebef ebek ebfg ebfm ebgh ebgk ebhi ebij ebik eram erbd erbf erbh erbj erbk ercm erdf erdh erdj erdk erdm erem erfh erfj erfk ergm erhj erim erjk)
theorem piece13233 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erac : P.r 0 2) (erae : P.r 0 4) (erag : P.r 0 6) (erai : P.r 0 8) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erce : P.r 2 4) (ercg : P.r 2 6) (erci : P.r 2 8) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (ereg : P.r 4 6) (erei : P.r 4 8) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergi : P.r 6 8) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  fork5_12 P
    (fun erfm => fork1_8 P
    (fun erbi => cyracegmfdbi P erac erai erbd erbi erce erdf ereg erfm ergm)
    (fun ebbi => piece12743 P ebab ebbc ebbi ebbm ebcd ebde ebdm ebef ebek ebfg ebgh ebgk ebhi ebij ebik erac erae erag erai eram erbd erbf erbh erbj erbk erce ercg ercm erdf ereg erei erem erfm ergi ergm erim))
    (fun ebfm => piece13232 P ebab ebaj ebak ebbc ebbm ebcd ebck ebde ebdm ebef ebek ebfg ebfm ebgh ebgk ebhi ebij ebik erac erae erag erai eram erbd erbf erbh erbj erbk erce ercg erci ercm erdf erdh erdj erdk ereg erei erem erfh erfj erfk ergi ergm erhj erhk erim erjk)
theorem piece15464 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (ebij : P.b 8 9) : False :=
  fork3_10 P
    (fun erdk => fork6_10 P
    (fun ergk => fork8_10 P
    (fun erik => fork9_10 P
    (fun erjk => fork1_9 P
    (fun erbj => fork6_9 P
    (fun ergj => fork1_6 P
    (fun erbg => fork1_8 P
    (fun erbi => fork1_3 P
    (fun erbd => piece15455 P ebab ebaj ebak ebbc ebcd ebck ebde ebef ebfg ebgh ebhi ebhk ebij erbd erbg erbi erbj erdk ergj ergk erik erjk)
    (fun ebbd => cybajihgfedbck P ebaj ebak ebbc ebbd ebck ebde ebef ebfg ebgh ebhi ebij))
    (fun ebbi => cybajibcdefghk P ebaj ebak ebbc ebbi ebcd ebde ebef ebfg ebgh ebhk ebij))
    (fun ebbg => cybabgfedckhij P ebab ebaj ebbg ebcd ebck ebde ebef ebfg ebhi ebhk ebij))
    (fun ebgj => cybabcdefgjihk P ebab ebak ebbc ebcd ebde ebef ebfg ebgj ebhi ebhk ebij))
    (fun ebbj => cybabjihgfedck P ebab ebak ebbj ebcd ebck ebde ebef ebfg ebgh ebhi ebij))
    (fun ebjk => cybabcdefghijk P ebab ebak ebbc ebcd ebde ebef ebfg ebgh ebhi ebij ebjk))
    (fun ebik => cybabcdefghkij P ebab ebaj ebbc ebcd ebde ebef ebfg ebgh ebhk ebij ebik))
    (fun ebgk => cybabcdefgkhij P ebab ebaj ebbc ebcd ebde ebef ebfg ebgk ebhi ebhk ebij))
    (fun ebdk => cybabckdefghij P ebab ebaj ebbc ebck ebde ebdk ebef ebfg ebgh ebhi ebij)
end WildCycles.Ring.G10
