import Check10L01P00
import Check10L04P00
import Check10L08P00
import Check10L12P00
import Check10L14P00
import Check10L16P00
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Ring.G10
variable (P : Panel 10)
theorem piece4042 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork7_9 P
    (fun erhj => fork4_12 P
    (fun erem => piece3862 P ebab ebai ebaj ebak ebbc ebcd ebck ebcm ebde ebef ebek ebfg ebgh ebgk ebhi ebij ebim eram erbd erbf erbh erbj erbk erbm erdf erdh erdj erdk erdm erem erfh erfj erfk erfm erhj erhk erik erjk erjm erkm)
    (fun ebem => piece4039 P ebab ebai ebaj ebak ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebhi ebij ebim eram erbd erbf erbh erbj erbk erbm erdf erdh erdj erdk erdm erfh erfj erfk erfm erhj erhk erik erjk erjm erkm))
    (fun ebhj => cybajhimcdefgk P ebaj ebak ebcd ebcm ebde ebef ebfg ebgk ebhi ebhj ebim)
theorem piece4318 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebci : P.b 2 8) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (erhm : P.r 7 12) (erik : P.r 8 10) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork8_12 P
    (fun erim => fork2_5 P
    (fun ercf => cyrbfcmikjdh P erbf erbh ercf ercm erdh erdj erik erim erjk)
    (fun ebcf => piece4084 P ebab ebaj ebak ebam ebbc ebcd ebcf ebci ebde ebef ebek ebfg ebgh ebgk ebhi ebij erbd erbf erbh erbj erbk erbm ercm erdf erdh erdj erdm erfh erfj erhk erhm erik erim erjk erjm))
    (fun ebim => fork7_9 P
    (fun erhj => piece4315 P ebab ebaj ebak ebam ebbc ebcd ebci ebck ebde ebef ebek ebfg ebgh ebgk ebhi ebij ebim erbd erbf erbh erbj erbk erbm ercm erdf erdh erdj erdk erdm erfh erfj erfk erfm erhj erhk erik erjk erjm erkm)
    (fun ebhj => cybabcdefghjim P ebab ebam ebbc ebcd ebde ebef ebfg ebgh ebhj ebij ebim))
theorem piece5224 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (erhm : P.r 7 12) (erik : P.r 8 10) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork8_12 P
    (fun erim => piece4644 P ebab ebaj ebak ebbc ebcd ebck ebde ebef ebek ebfg ebgh ebgk ebhi ebij erbd erbf erbh erbj erbk erbm erdf erdh erdj erdk erfh erfj erhk erhm erik erim erjk erjm)
    (fun ebim => fork7_9 P
    (fun erhj => piece5222 P ebab ebaj ebak ebam ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebim erbd erbf erbh erbj erbk erbm erdf erdh erdj erdk erdm erfh erfj erfk erfm erhj erhk erhm erik erjk erjm erkm)
    (fun ebhj => cybabcdefgmihj P ebab ebaj ebbc ebcd ebde ebef ebfg ebgm ebhi ebhj ebim))
theorem piece5464 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) : False :=
  fork0_12 P
    (fun eram => fork2_12 P
    (fun ercm => piece5462 P ebab ebaj ebak ebbc ebbm ebcd ebck ebde ebef ebek ebfg ebgh ebgk ebhi ebij eram erbd erbf erbh erbj erbk ercm erdf erdh erdj erdk erfh erfj erhk erik erjk)
    (fun ebcm => cybabmcdefghij P ebab ebaj ebbm ebcd ebcm ebde ebef ebfg ebgh ebhi ebij))
    (fun ebam => cybajihgfedcbm P ebaj ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi ebij)
theorem piece5581 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erim : P.r 8 12) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  fork1_11 P
    (fun erbl => fork0_11 P
    (fun eral => cyralbdfhkjm P eral eram erbd erbl erdf erfh erhk erjk erjm)
    (fun ebal => piece5503 P ebab ebaj ebal ebbc ebcd ebck ebde ebef ebfg ebgh ebgk ebhi ebij ebik eram erbd erbf erbh erbj erbl ercm erdf erdh erem erfh erfk ergm erhk erhm erim erjk erjm))
    (fun ebbl => piece5580 P ebab ebaj ebak ebbc ebbl ebcd ebck ebde ebef ebfg ebgh ebgk ebhi ebij ebik eram erbd erbf erbh erbj erbk erbm ercm erdf erdh erdj erdm erfh erfj erfk erhj erhk erhm erim erjk erjm)
theorem piece6807 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  fork10_12 P
    (fun erkm => fork4_12 P
    (fun erem => piece6086 P ebab ebaj ebak ebbc ebcd ebck ebcm ebde ebef ebek ebfg ebgh ebgk ebhi ebij ebik eram erbd erbf erbh erbj erbm erdf erdh erdj erdm erem erfh erfj erfm erhj erhk erjk erjm erkm)
    (fun ebem => piece6805 P ebab ebaj ebak ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebhi ebij ebik eram erbd erbf erbh erbj erbk erbm erdf erdh erdj erdk erdm erfh erfj erfk erfm erhj erhk erhm erjk erjm erkm))
    (fun ebkm => cybabcmkefghij P ebab ebaj ebbc ebcm ebef ebek ebfg ebgh ebhi ebij ebkm)
theorem piece7764 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork8_12 P
    (fun erim => fork1_11 P
    (fun erbl => piece7263 P ebab ebaj ebak ebam ebbc ebcd ebck ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebik erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdm erfh erfj erfm erhj erhk erim erjk erkm)
    (fun ebbl => piece7273 P ebab ebaj ebak ebbc ebbl ebcd ebck ebde ebef ebek ebem ebfg ebgh ebgk ebhi ebij ebik erbd erbf erbh ercm erdf erdh erfh erfj erhj erim erjk erjm erkm))
    (fun ebim => piece7763 P ebab ebaj ebak ebam ebbc ebcd ebck ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebik ebim erbd erbf erbh erbj erbk erbm ercm erdf erdh erdj erdk erdm erfh erfj erfk erfm erhj erhk erhm erjk erjm erkm)
theorem piece11788 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork5_11 P
    (fun erfl => piece11757 P ebab ebaj ebak ebam ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebik ebim erbd erbf erbh erbj erbk erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm erhj erhk erhm erjk erjm erkm)
    (fun ebfl => fork0_11 P
    (fun eral => piece11786 P ebab ebaj ebak ebbc ebcd ebck ebcm ebde ebef ebek ebfg ebfl ebgh ebgk ebgm ebhi ebij ebik eral erbd erbf erbh erbj erbl erbm erdf erdh erdl erdm erfh erfj erfm erhj erhk erhm erjk erjm erkm)
    (fun ebal => cybajihgkcdefl P ebaj ebal ebcd ebck ebde ebef ebfl ebgh ebgk ebhi ebij))
theorem piece12539 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) : False :=
  fork0_12 P
    (fun eram => fork2_12 P
    (fun ercm => piece12537 P ebab ebaj ebak ebbc ebcd ebck ebde ebdm ebef ebek ebfg ebgh ebgk ebhi ebij ebik eram erbd erbf erbh erbj erbk erbm ercm erdf erdh erdj erdk erfh erfj erfk erhj erhk erjk)
    (fun ebcm => cybabcmdefghij P ebab ebaj ebbc ebcm ebde ebdm ebef ebfg ebgh ebhi ebij))
    (fun ebam => cybajihgfekcdm P ebaj ebam ebcd ebck ebdm ebef ebek ebfg ebgh ebhi ebij)
theorem piece13244 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erai : P.r 0 8) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erci : P.r 2 8) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erei : P.r 4 8) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergi : P.r 6 8) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  fork0_6 P
    (fun erag => fork2_6 P
    (fun ercg => piece13240 P ebab ebaj ebak ebbc ebbm ebcd ebck ebde ebdm ebef ebek ebfg ebgh ebgk ebhi ebij ebik erag erai eram erbd erbf erbh erbj erbk ercg erci ercm erdf erdh erdj erdk erei erem erfh erfj erfk ergi ergm erhj erhk erim erjk)
    (fun ebcg => cybabmdefgckij P ebab ebaj ebbm ebcg ebck ebde ebdm ebef ebfg ebij ebik))
    (fun ebag => cybagfedmbckij P ebag ebaj ebbc ebbm ebck ebde ebdm ebef ebfg ebij ebik)
end WildCycles.Ring.G10
