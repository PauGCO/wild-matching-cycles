import Check10L08P00
import Check10L11P00
import Check10L12P00
import Check10L14P00
import Check10L16P00
import Check10L17P00
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Ring.G10
variable (P : Panel 10)
theorem piece4043 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (erhm : P.r 7 12) (erik : P.r 8 10) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork2_12 P
    (fun ercm => fork2_8 P
    (fun erci => cyrbdhfjmcik P erbd erbk erci ercm erdh erfh erfj erik erjm)
    (fun ebci => piece3802 P ebab ebaj ebak ebbc ebcd ebci ebck ebde ebef ebek ebfg ebgh ebgk ebhi ebij ebim eram erbd erbf erbh erbj erbm ercm erdf erdh erdj erdk erdm erfh erfj erfk erhk erhm erik erjk erjm erkm))
    (fun ebcm => piece4042 P ebab ebai ebaj ebak ebbc ebcd ebck ebcm ebde ebef ebek ebfg ebgh ebgk ebhi ebij ebim eram erbd erbf erbh erbj erbk erbm erdf erdh erdj erdk erdm erfh erfj erfk erfm erhk erik erjk erjm erkm)
theorem piece5225 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (erhm : P.r 7 12) (erik : P.r 8 10) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork6_12 P
    (fun ergm => fork6_8 P
    (fun ergi => cyrbdhfjmgik P erbd erbk erdh erfh erfj ergi ergm erik erjm)
    (fun ebgi => piece4631 P ebab ebaj ebak ebam ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgi ebgk ebhi ebij erbd erbf erbh erbj erbk erbm erdf erdh erdj erdk erdm erfh erfj erfk erfm ergm erhk erhm erik erjk erjm erkm))
    (fun ebgm => piece5224 P ebab ebaj ebak ebam ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij erbd erbf erbh erbj erbk erbm erdf erdh erdj erdk erdm erfh erfj erfk erfm erhk erhm erik erjk erjm erkm)
theorem piece5615 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  fork8_12 P
    (fun erim => piece5581 P ebab ebaj ebak ebbc ebcd ebck ebde ebef ebfg ebgh ebgk ebhi ebij ebik eram erbd erbf erbh erbj erbk erbm ercm erdf erdh erdj erdm erem erfh erfj erfk ergm erhj erhk erhm erim erjk erjm)
    (fun ebim => fork10_12 P
    (fun erkm => piece5613 P ebab ebaj ebak ebbc ebcd ebck ebde ebef ebek ebfg ebgh ebgk ebhi ebij ebik ebim eram erbd erbf erbh erbj erbm ercm erdf erdh erem erfh erfj ergm erhj erhk erjk erjm erkm)
    (fun ebkm => cybabcdefghimk P ebab ebak ebbc ebcd ebde ebef ebfg ebgh ebhi ebim ebkm))
theorem piece7765 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork6_12 P
    (fun ergm => fork8_12 P
    (fun erim => piece7052 P ebab ebaj ebak ebam ebbc ebcd ebck ebde ebef ebek ebem ebfg ebgh ebgk ebhi ebij ebik erbd erbf erbh erbj erbm ercm erdf erdh erdj erdm erfh erfj ergm erhj erhk erim erjk erjm erkm)
    (fun ebim => piece7161 P ebab ebaj ebak ebam ebbc ebcd ebck ebde ebef ebek ebem ebfg ebgh ebgk ebhi ebij ebik ebim erbd erbf erbh erbj erbm ercm erdf erdh erdj erdm erfh erfj erfm ergm erhj erhk erjk erjm erkm))
    (fun ebgm => piece7764 P ebab ebaj ebak ebam ebbc ebcd ebck ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebik erbd erbf erbh erbj erbk erbm ercm erdf erdh erdj erdk erdm erfh erfj erfk erfm erhj erhk erhm erjk erjm erkm)
theorem piece11820 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork3_11 P
    (fun erdl => piece11788 P ebab ebaj ebak ebam ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebik ebim erbd erbf erbh erbj erbk erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erhm erjk erjm erkm)
    (fun ebdl => fork0_11 P
    (fun eral => piece11818 P ebab ebaj ebak ebam ebbc ebcd ebck ebcm ebde ebdl ebef ebek ebfg ebgh ebgk ebhi ebij ebik ebim eral erbf erbl erbm erdf erdh erdj erdm erfh erfj erhj erhk erjk erkm)
    (fun ebal => cybajihgfekcdl P ebaj ebal ebcd ebck ebdl ebef ebek ebfg ebgh ebhi ebij))
theorem piece13247 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erai : P.r 0 8) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erci : P.r 2 8) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  fork4_8 P
    (fun erei => fork6_8 P
    (fun ergi => piece13244 P ebab ebaj ebak ebbc ebbm ebcd ebck ebde ebdm ebef ebek ebfg ebgh ebgk ebhi ebij ebik erai eram erbd erbf erbh erbj erbk erci ercm erdf erdh erdj erdk erei erem erfh erfj erfk ergi ergm erhj erhk erim erjk)
    (fun ebgi => cybabmdckefgij P ebab ebaj ebbm ebcd ebck ebdm ebef ebek ebfg ebgi ebij))
    (fun ebei => cybabmdckgfeij P ebab ebaj ebbm ebcd ebck ebdm ebef ebei ebfg ebgk ebij)
end WildCycles.Ring.G10
