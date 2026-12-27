import Check10L07P00
import Check10L09P00
import Check10L10P00
import Check10L14P00
import Check10L15P00
import Check10L16P00
import Check10L18P00
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Ring.G10
variable (P : Panel 10)
theorem piece4046 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (erhm : P.r 7 12) (erik : P.r 8 10) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  fork8_12 P
    (fun erim => fork0_5 P
    (fun eraf => cyrafbhdjkim P eraf eram erbf erbh erdh erdj erik erim erjk)
    (fun ebaf => piece3679 P ebab ebaf ebai ebaj ebak ebbc ebcd ebck ebde ebef ebek ebfg ebgh ebgk ebhi ebij eram erbd erbf erbh erbj erbk erbm erdf erdh erdj erdk erdm erfh erfj erfk erfm erhk erhm erik erim erjk erjm))
    (fun ebim => fork10_12 P
    (fun erkm => piece4043 P ebab ebai ebaj ebak ebbc ebcd ebck ebde ebef ebek ebfg ebgh ebgk ebhi ebij ebim eram erbd erbf erbh erbj erbk erbm erdf erdh erdj erdk erdm erfh erfj erfk erfm erhk erhm erik erjk erjm erkm)
    (fun ebkm => cybabcdefghimk P ebab ebak ebbc ebcd ebde ebef ebfg ebgh ebhi ebim ebkm))
theorem piece5226 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (erhm : P.r 7 12) (erik : P.r 8 10) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork4_12 P
    (fun erem => fork4_8 P
    (fun erei => cyrbdhfjmeik P erbd erbk erdh erei erem erfh erfj erik erjm)
    (fun ebei => piece4509 P ebab ebaj ebak ebam ebbc ebcd ebck ebcm ebde ebef ebei ebek ebfg ebgh ebgk ebhi ebij erbd erbf erbh erbj erbk erbm erdf erdh erdj erdk erdm erem erfh erfj erfk erfm erhk erhm erik erjk erjm erkm))
    (fun ebem => piece5225 P ebab ebaj ebak ebam ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebhi ebij erbd erbf erbh erbj erbk erbm erdf erdh erdj erdk erdm erfh erfj erfk erfm erhk erhm erik erjk erjm erkm)
theorem piece5672 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  fork6_12 P
    (fun ergm => piece5615 P ebab ebaj ebak ebbc ebcd ebck ebde ebef ebek ebfg ebgh ebgk ebhi ebij ebik eram erbd erbf erbh erbj erbk erbm ercm erdf erdh erdj erdm erem erfh erfj erfk ergm erhj erhk erhm erjk erjm)
    (fun ebgm => fork10_12 P
    (fun erkm => piece5670 P ebab ebaj ebak ebbc ebcd ebck ebde ebef ebek ebfg ebgh ebgk ebgm ebhi ebij ebik eram erbd erbf erbh erbj erbm ercm erdf erdh erdj erdm erem erfh erfj erhj erhk erjk erjm erkm)
    (fun ebkm => cybabcdefgmkij P ebab ebaj ebbc ebcd ebde ebef ebfg ebgm ebij ebik ebkm))
theorem piece7766 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork4_12 P
    (fun erem => fork6_12 P
    (fun ergm => piece6848 P ebab ebaj ebak ebam ebbc ebcd ebck ebde ebef ebek ebfg ebgh ebgk ebhi ebij ebik erbd erbf erbh erbj erbm ercm erdf erdh erdm erem erfh erfj erfm ergm erhj erhk erjk erjm erkm)
    (fun ebgm => piece7011 P ebab ebaj ebak ebam ebbc ebcd ebck ebde ebef ebek ebfg ebgh ebgk ebgm ebhi ebij ebik erbd erbf erbh erbj erbm ercm erdf erdh erdj erdm erem erfh erfj erfm erhj erhk erjk erjm erkm))
    (fun ebem => piece7765 P ebab ebaj ebak ebam ebbc ebcd ebck ebde ebef ebek ebem ebfg ebgh ebgk ebhi ebij ebik erbd erbf erbh erbj erbk erbm ercm erdf erdh erdj erdk erdm erfh erfj erfk erfm erhj erhk erhm erjk erjm erkm)
theorem piece12089 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork8_12 P
    (fun erim => piece9521 P ebab ebaj ebak ebam ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebik erbd erbf erbh erbj erbm erdf erdh erdj erdk erdm erfh erfj erfk erfm erhj erhk erhm erim erjk erjm erkm)
    (fun ebim => fork1_11 P
    (fun erbl => piece11820 P ebab ebaj ebak ebam ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebik ebim erbd erbf erbh erbj erbk erbl erbm erdf erdh erdj erdm erfh erfj erfk erfm erhj erhk erhm erjk erjm erkm)
    (fun ebbl => piece12087 P ebab ebaj ebak ebam ebbc ebbl ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebik ebim erbd erbf erbh erbj erbk erbm erdf erdh erdj erdk erdm erfh erfj erfk erfm erhj erhk erhm erjk erjm erkm))
theorem piece13251 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  fork0_8 P
    (fun erai => fork2_8 P
    (fun erci => piece13247 P ebab ebaj ebak ebbc ebbm ebcd ebck ebde ebdm ebef ebek ebfg ebgh ebgk ebhi ebij ebik erai eram erbd erbf erbh erbj erbk erci ercm erdf erdh erdj erdk erem erfh erfj erfk ergm erhj erhk erim erjk)
    (fun ebci => cybabmdefghick P ebab ebak ebbm ebci ebck ebde ebdm ebef ebfg ebgh ebhi))
    (fun ebai => cybaihgfedmbck P ebai ebak ebbc ebbm ebck ebde ebdm ebef ebfg ebgh ebhi)
end WildCycles.Ring.G10
