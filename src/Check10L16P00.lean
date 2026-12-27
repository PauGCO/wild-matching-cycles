import Check10L00P00
import Check10L01P00
import Check10L08P00
import Check10L10P00
import Check10L12P00
import Check10L13P00
import Check10L14P00
import Check10L15P00
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Ring.G10
variable (P : Panel 10)
theorem piece4039 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork6_12 P
    (fun ergm => fork1_11 P
    (fun erbl => piece3891 P ebab ebaj ebak ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebhi ebij ebim eram erbd erbf erbh erbj erbk erbl erbm erdf erdh erdj erdk erdm erfh erfj erfk erfm ergm erhj erhk erik erjk erjm erkm)
    (fun ebbl => piece399 P ebab ebai ebaj ebbc ebbl ebcd ebck ebde ebef ebek ebfg ebgh ebhi ebij eram erbd erbf erfh erhj erjk erkm))
    (fun ebgm => piece4038 P ebab ebai ebaj ebak ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebim eram erbd erbf erbh erbj erbk erbm erdf erdh erdj erdk erdm erfh erfj erfk erfm erhj erhk erik erjk erjm erkm)
theorem piece4315 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebci : P.b 2 8) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork4_12 P
    (fun erem => piece4149 P ebab ebaj ebak ebam ebbc ebcd ebci ebck ebde ebef ebek ebfg ebgh ebgk ebhi ebij ebim erbd erbf erbh erbj erbk erbm ercm erdf erdh erdj erdk erdm erem erfh erfj erfk erfm erhj erhk erik erjk erjm erkm)
    (fun ebem => fork6_12 P
    (fun ergm => piece4179 P ebab ebaj ebak ebam ebbc ebcd ebci ebck ebde ebef ebek ebem ebfg ebgh ebgk ebhi ebij ebim erbd erbf erbh erbj erbk erbm ercm erdf erdh erdj erdk erdm erfh erfj erfk erfm ergm erhj erhk erik erjk erjm erkm)
    (fun ebgm => piece4313 P ebab ebaj ebak ebam ebbc ebcd ebci ebck ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebim erbd erbf erbh erbj erbk erbm ercm erdf erdh erdj erdk erdm erfh erfj erfk erfm erhj erhk erik erjk erjm erkm))
theorem piece4631 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgi : P.b 6 8) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhk : P.r 7 10) (erhm : P.r 7 12) (erik : P.r 8 10) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork8_12 P
    (fun erim => fork3_6 P
    (fun erdg => cyrbdgmikjfh P erbd erbh erdg erfh erfj ergm erik erim erjk)
    (fun ebdg => piece4515 P ebab ebaj ebbc ebcd ebck ebde ebdg ebef ebek ebfg ebgh ebgi ebhi ebij erbd erbf erbh erbj erbm erdf erdh erdj erdm erfh erfj ergm erhk erhm erik erim erjk erjm))
    (fun ebim => piece4630 P ebab ebaj ebak ebam ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgi ebgk ebhi ebij ebim erbd erbf erbh erbj erbk erbm erdf erdh erdj erdk erdm erfh erfj erfk erfm ergm erhk erik erjk erjm erkm)
theorem piece5222 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erik : P.r 8 10) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork1_11 P
    (fun erbl => piece5146 P ebab ebaj ebak ebam ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebim erbd erbf erbh erbj erbk erbl erbm erdf erdh erdj erdk erdm erfh erfj erfk erfm erhj erhk erik erjk erjm erkm)
    (fun ebbl => fork0_11 P
    (fun eral => piece5220 P ebab ebaj ebak ebbc ebbl ebcd ebck ebcm ebde ebef ebfg ebgh ebgk ebgm ebhi ebij ebim eral erbd erbf erbh erbj erbk erdf erdh erdj erdk erdm erfh erfj erfk erfm erhj erhk erhm erik erjk erjm)
    (fun ebal => cybajihgfedcbl P ebaj ebal ebbc ebbl ebcd ebde ebef ebfg ebgh ebhi ebij))
theorem piece5462 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) : False :=
  fork4_12 P
    (fun erem => fork6_12 P
    (fun ergm => piece5459 P ebab ebaj ebak ebbc ebbm ebcd ebck ebde ebef ebek ebfg ebgh ebgk ebhi ebij eram erbd erbf erbh erbj erbk ercm erdf erdh erdj erdk erem erfh erfj ergm erhk erik erjk)
    (fun ebgm => cybajihgmbcdek P ebaj ebak ebbc ebbm ebcd ebde ebek ebgh ebgm ebhi ebij))
    (fun ebem => cybabmedckghij P ebab ebaj ebbm ebcd ebck ebde ebem ebgh ebgk ebhi ebij)
theorem piece5580 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erim : P.r 8 12) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  fork0_11 P
    (fun eral => fork3_11 P
    (fun erdl => cyraldbfhkjm P eral eram erbd erbf erdl erfh erhk erjk erjm)
    (fun ebdl => piece5578 P ebab ebaj ebak ebbc ebbl ebcd ebck ebde ebdl ebef ebfg ebgh ebgk ebhi ebij ebik eral eram erbd erbf erbh erbj erbk erbm ercm erdf erdh erdj erdm erfh erfj erfk erhj erhk erhm erim erjk erjm))
    (fun ebal => cybajihgfedcbl P ebaj ebal ebbc ebbl ebcd ebde ebef ebfg ebgh ebhi ebij)
theorem piece6805 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork6_12 P
    (fun ergm => fork8_12 P
    (fun erim => piece6122 P ebab ebaj ebak ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebhi ebij ebik eram erbd erbf erbh erbj erbm erdf erdh erdj erdm erfh erfj ergm erhj erhk erim erjk erjm erkm)
    (fun ebim => piece6215 P ebab ebaj ebak ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebhi ebij ebik ebim eram erbd erbf erbh erbj erbm erdf erdh erdj erdm erfh erfj erfm ergm erhj erhk erjk erjm erkm))
    (fun ebgm => fork8_12 P
    (fun erim => piece6326 P ebab ebaj ebak ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebik eram erbd erbf erbh erbj erbm erdf erdh erdj erdm erfh erfj erfm erhj erhk erim erjk erjm erkm)
    (fun ebim => piece6803 P ebab ebaj ebak ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebik ebim eram erbd erbf erbh erbj erbk erbm erdf erdh erdj erdk erdm erfh erfj erfk erfm erhj erhk erhm erjk erjm erkm))
theorem piece7763 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork1_11 P
    (fun erbl => piece7703 P ebab ebaj ebak ebam ebbc ebcd ebck ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdm erfh erfj erfk erfm erhj erhk erjk erkm)
    (fun ebbl => fork0_11 P
    (fun eral => piece7761 P ebab ebaj ebak ebbc ebbl ebcd ebck ebde ebef ebfg ebgh ebhi ebij ebik eral erbd erbf erbh erbj erbk erbm ercm erdf erdh erdj erdk erdm erfh erfj erfk erhj erhk erhm erjk erjm erkm)
    (fun ebal => cybajihgfedcbl P ebaj ebal ebbc ebbl ebcd ebde ebef ebfg ebgh ebhi ebij))
theorem piece8493 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork6_12 P
    (fun ergm => fork8_12 P
    (fun erim => piece7803 P ebab ebaj ebak ebam ebbc ebcd ebck ebde ebef ebek ebfg ebgh ebgk ebhi ebij ebik erbd erbf erbh erbj erbm erdf erdh erdj erdm erem erfh erfj ergm erhj erhk erim erjk erjm erkm)
    (fun ebim => piece7917 P ebab ebaj ebak ebam ebbc ebcd ebck ebcm ebde ebef ebek ebfg ebgh ebgk ebhi ebij ebik ebim erbd erbf erbh erbj erbm erdf erdh erdj erdm erem erfh erfj erfm ergm erhj erhk erjk erjm erkm))
    (fun ebgm => fork8_12 P
    (fun erim => piece8020 P ebab ebaj ebak ebam ebbc ebcd ebck ebcm ebde ebef ebek ebfg ebgh ebgk ebhi ebij ebik erbd erbf erbh erbj erbm erdf erdh erdj erdm erem erfh erfj erfm erhj erhk erim erjk erjm erkm)
    (fun ebim => piece8491 P ebab ebaj ebak ebam ebbc ebcd ebck ebcm ebde ebef ebek ebfg ebgh ebgk ebgm ebhi ebij ebik ebim erbd erbf erbh erbj erbm erdf erdh erdj erdm erem erfh erfj erfk erfm erhj erhk erhm erjk erjm erkm))
theorem piece9521 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erim : P.r 8 12) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork1_11 P
    (fun erbl => piece9468 P ebab ebaj ebak ebam ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebik erbd erbf erbh erbj erbl erbm erdf erdh erdj erdm erfh erfj erfk erfm erhj erhk erim erjk erkm)
    (fun ebbl => fork0_11 P
    (fun eral => piece9519 P ebab ebaj ebak ebbc ebbl ebcd ebck ebde ebef ebfg ebgh ebgk ebhi ebij ebik eral erbd erbf erbh erbj erbm erdf erdh erdj erdk erdm erfh erfj erfk erfm erhj erhk erhm erim erjk erjm erkm)
    (fun ebal => cybajihgfedcbl P ebaj ebal ebbc ebbl ebcd ebde ebef ebfg ebgh ebhi ebij))
theorem piece11757 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork7_11 P
    (fun erhl => piece11720 P ebab ebaj ebak ebam ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebik ebim erbd erbf erbh erbj erbk erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm erhj erhk erhl erhm erjk erjm erkm)
    (fun ebhl => fork0_11 P
    (fun eral => piece11755 P ebab ebaj ebak ebbc ebcd ebck ebcm ebde ebef ebek ebfg ebgh ebgk ebhi ebhl ebij ebik ebim eral erbd erbf erbh erbj erbk erbl erbm erdf erdh erdj erdl erdm erfh erfk erfl erfm erhj erhk erjk erjm erkm)
    (fun ebal => cybajikcdefghl P ebaj ebal ebcd ebck ebde ebef ebfg ebgh ebhl ebij ebik))
theorem piece12537 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) : False :=
  fork4_12 P
    (fun erem => fork6_12 P
    (fun ergm => piece12535 P ebab ebaj ebak ebbc ebcd ebck ebde ebdm ebef ebek ebfg ebgh ebgk ebhi ebij ebik eram erbd erbf erbh erbj erbk erbm ercm erdf erdh erdj erdk erem erfh erfj erfk ergm erhj erhk erjk)
    (fun ebgm => cybabcdmgfekij P ebab ebaj ebbc ebcd ebdm ebef ebek ebfg ebgm ebij ebik))
    (fun ebem => cybabcdmefghij P ebab ebaj ebbc ebcd ebdm ebef ebem ebfg ebgh ebhi ebij)
theorem piece13240 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erag : P.r 0 6) (erai : P.r 0 8) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercg : P.r 2 6) (erci : P.r 2 8) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erei : P.r 4 8) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergi : P.r 6 8) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  fork4_6 P
    (fun ereg => fork0_4 P
    (fun erae => piece13236 P ebab ebaj ebak ebbc ebbm ebcd ebck ebde ebdm ebef ebek ebfg ebgh ebgk ebhi ebij ebik erae erag erai eram erbd erbf erbh erbj erbk ercg erci ercm erdf erdh erdj erdk ereg erei erem erfh erfj erfk ergi ergm erhj erhk erim erjk)
    (fun ebae => cybaedmbckghij P ebae ebaj ebbc ebbm ebck ebde ebdm ebgh ebgk ebhi ebij))
    (fun ebeg => cybabmdckeghij P ebab ebaj ebbm ebcd ebck ebdm ebeg ebek ebgh ebhi ebij)
end WildCycles.Ring.G10
