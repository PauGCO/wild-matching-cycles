import Check10L01P07
import Check10L02P01
import Check10L03P00
import Check10L06P00
import Check10L09P00
import Check10L10P00
import Check10L12P00
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Ring.G10
variable (P : Panel 10)
theorem piece4033 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork9_11 P
    (fun erjl => fork8_11 P
    (fun eril => cyrbdfhjmkil P erbd erbl erdf erfh erhj erik eril erjm erkm)
    (fun ebil => piece4031 P ebab ebaj ebak ebal ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebil ebim eram erbd erbf erbh erbj erbk erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfl erfm erhj erhk erik erjk erjl erkm))
    (fun ebjl => cybabcdefghijl P ebab ebal ebbc ebcd ebde ebef ebfg ebgh ebhi ebij ebjl)
theorem piece4308 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork9_11 P
    (fun erjl => fork8_11 P
    (fun eril => cyrbdfhjmkil P erbd erbl erdf erfh erhj erik eril erjm erkm)
    (fun ebil => piece4305 P ebab ebaj ebak ebam ebbc ebcd ebck ebcl ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebil ebim erbd erbf erbh erbj erbk erbl erbm ercm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfl erfm erhj erhk erik erjk erjl erkm))
    (fun ebjl => cybajlcdemihgk P ebaj ebak ebcd ebcl ebde ebem ebgh ebgk ebhi ebim ebjl)
theorem piece4503 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork4_11 P
    (fun erel => cyrbdfhjkmel P erbd erbl erdf erel erem erfh erhj erjk erkm)
    (fun ebel => fork3_11 P
    (fun erdl => piece4501 P ebab ebaj ebak ebam ebbc ebcd ebck ebcm ebde ebef ebek ebel ebfg ebgh ebgk ebgm ebhi ebij ebim erbd erbf erbh erbj erbk erbl erbm erdf erdh erdj erdk erdl erdm erem erfh erfj erfk erfm erhj erhk erik erjk erjm erkm)
    (fun ebdl => cybabcdlefghij P ebab ebaj ebbc ebcd ebdl ebef ebel ebfg ebgh ebhi ebij))
theorem piece4622 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork5_11 P
    (fun erfl => fork9_11 P
    (fun erjl => piece4619 P ebab ebaj ebak ebam ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebgl ebhi ebij ebim erbd erbf erbh erbj erbk erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfl erfm ergm erhj erhk erik erjk erjl erjm erkm)
    (fun ebjl => cybabcdemihglj P ebab ebaj ebbc ebcd ebde ebem ebgh ebgl ebhi ebim ebjl))
    (fun ebfl => cybabcdeflghij P ebab ebaj ebbc ebcd ebde ebef ebfl ebgh ebgl ebhi ebij)
theorem piece5140 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork9_11 P
    (fun erjl => fork11_12 P
    (fun erlm => piece5138 P ebab ebaj ebak ebam ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebil ebim erbd erbf erbh erbj erbk erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfl erfm erhj erhk erhl erik erjk erjl erkm erlm)
    (fun eblm => cybabcdefghilm P ebab ebam ebbc ebcd ebde ebef ebfg ebgh ebhi ebil eblm))
    (fun ebjl => cybabcdefghilj P ebab ebaj ebbc ebcd ebde ebef ebfg ebgh ebhi ebil ebjl)
theorem piece5216 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebim : P.b 8 12) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erik : P.r 8 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  fork5_11 P
    (fun erfl => cyrbdhjmflik P erbd erbk erdh erfl erfm erhj erik eril erjm)
    (fun ebfl => fork7_11 P
    (fun erhl => cyrbdfjmhlik P erbd erbk erdf erfj erhl erhm erik eril erjm)
    (fun ebhl => piece5214 P ebab ebaj ebbc ebbl ebcd ebcm ebde ebef ebfg ebfl ebgh ebgm ebhi ebhl ebij ebim eral erbd erbf erbh erbj erbk ercl erdf erdh erdj erdk erdm erel erfh erfj erfk ergl erhj erhk erhm erik eril erjk erjm))
theorem piece5455 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbg : P.b 1 6) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erhk : P.r 7 10) (erik : P.r 8 10) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  fork6_9 P
    (fun ergj => cyrbdfhkimgj P erbd erbj erdf erfh ergj ergm erhk erik erim)
    (fun ebgj => fork4_9 P
    (fun erej => cyrbdfhkimej P erbd erbj erdf erej erem erfh erhk erik erim)
    (fun ebej => piece5453 P ebab ebaj ebbc ebbe ebbg ebbm ebcd ebck ebde ebdg ebef ebej ebek ebfg ebgh ebgj ebgk ebhi ebij eram erbd erbf erbh erbj erbk ercm erdf erdh erdj erdk erem erfh erfj ergm erhk erik erim erjk))
theorem piece5574 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjl : P.b 9 11) (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhm : P.r 7 12) (erim : P.r 8 12) (erjm : P.r 9 12) : False :=
  fork4_11 P
    (fun erel => fork6_11 P
    (fun ergl => piece5572 P ebab ebaj ebak ebbc ebbl ebcd ebck ebde ebef ebfg ebgh ebgk ebhi ebhl ebij ebik ebjl eral eram erbd erbf erbh erbj erbk erbm ercl ercm erdf erdh erdj erdm erel erfh erfj ergl erhj erhm erim erjm)
    (fun ebgl => cybabcdefglhij P ebab ebaj ebbc ebcd ebde ebef ebfg ebgl ebhi ebhl ebij))
    (fun ebel => cybabcdelfghij P ebab ebaj ebbc ebcd ebde ebel ebfg ebfl ebgh ebhi ebij)
theorem piece5902 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork0_11 P
    (fun eral => cyralbdfhjkm P eral eram erbd erbl erdf erfh erhj erjk erkm)
    (fun ebal => fork3_11 P
    (fun erdl => piece5900 P ebab ebaj ebak ebal ebbc ebcd ebck ebde ebef ebek ebem ebfg ebgh ebgk ebhi ebij ebik ebim eram erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdl erdm erfh erfj erfm erhj erhk erjk erkm)
    (fun ebdl => cybajihgfekcdl P ebaj ebal ebcd ebck ebdl ebef ebek ebfg ebgh ebhi ebij))
theorem piece6084 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork1_11 P
    (fun erbl => fork0_11 P
    (fun eral => cyralbdfhjkm P eral eram erbd erbl erdf erfh erhj erjk erkm)
    (fun ebal => piece6082 P ebab ebaj ebak ebal ebbc ebcd ebck ebcm ebde ebef ebek ebfg ebgh ebgk ebgm ebhi ebij ebik ebim eram erbd erbf erbh erbj erbl erbm erdf erdh erdj erdm erem erfh erfj erfm erhj erhk erjk erkm))
    (fun ebbl => fork0_11 P
    (fun eral => piece5944 P ebab ebaj ebak ebbc ebbl ebcd ebck ebcm ebde ebef ebek ebfg ebgh ebgk ebhi ebij ebik eral eram erbd erbf erdf erdh erem erfh erhj erjk erjm erkm)
    (fun ebal => cybajihgfedcbl P ebaj ebal ebbc ebbl ebcd ebde ebef ebfg ebgh ebhi ebij))
theorem piece6215 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork1_11 P
    (fun erbl => fork0_11 P
    (fun eral => cyralbdfhjkm P eral eram erbd erbl erdf erfh erhj erjk erkm)
    (fun ebal => piece6213 P ebab ebaj ebak ebal ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebhi ebij ebik ebim eram erbd erbf erbh erbj erbm erdf erdh erdj erdm erfh erfj erfm ergm erhj erhk erjk erkm))
    (fun ebbl => fork0_11 P
    (fun eral => piece6120 P ebab ebaj ebak ebbc ebbl ebcd ebck ebcm ebde ebef ebek ebfg ebgh ebgk ebhi ebij ebik eral eram erbd erbf erdf erdh erfh ergm erhj erjk erjm erkm)
    (fun ebal => cybajihgfedcbl P ebaj ebal ebbc ebbl ebcd ebde ebef ebfg ebgh ebhi ebij))
theorem piece6314 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork5_11 P
    (fun erfl => fork8_11 P
    (fun eril => cyrbdfhjkmil P erbd erbl erdf erfh erhj eril erim erjk erkm)
    (fun ebil => piece6311 P ebab ebaj ebal ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebik ebil eram erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfl erfm erhj erhk erim erjk erkm))
    (fun ebfl => cybabckihgmefl P ebab ebal ebbc ebck ebef ebem ebfl ebgh ebgm ebhi ebik)
theorem piece6745 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork5_11 P
    (fun erfl => fork11_12 P
    (fun erlm => piece6743 P ebab ebaj ebak ebal ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebik ebim eram erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm erhj erhk erjk erkm erlm)
    (fun eblm => cybabcdekihgml P ebab ebal ebbc ebcd ebde ebek ebgh ebgm ebhi ebik eblm))
    (fun ebfl => cybabckghimefl P ebab ebal ebbc ebck ebef ebem ebfl ebgh ebgk ebhi ebim)
theorem piece7000 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork2_11 P
    (fun ercl => cyrbdfhjkmcl P erbd erbl ercl ercm erdf erfh erhj erjk erkm)
    (fun ebcl => fork3_11 P
    (fun erdl => piece6998 P ebab ebaj ebak ebam ebbc ebcd ebck ebcl ebde ebef ebek ebfg ebgh ebgk ebgm ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdl erdm erem erfh erfj erfm erhj erhk erjk erkm)
    (fun ebdl => cybabcldefghij P ebab ebaj ebbc ebcl ebde ebdl ebef ebfg ebgh ebhi ebij))
theorem piece7150 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork3_11 P
    (fun erdl => fork5_11 P
    (fun erfl => piece7148 P ebab ebaj ebak ebam ebbc ebcd ebck ebcl ebde ebef ebek ebem ebfg ebgh ebgk ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdl erdm erfh erfj erfl erfm ergm erhj erhk erjk erkm)
    (fun ebfl => cybabclfekghij P ebab ebaj ebbc ebcl ebef ebek ebfl ebgh ebgk ebhi ebij))
    (fun ebdl => cybabcldefghij P ebab ebaj ebbc ebcl ebde ebdl ebef ebfg ebgh ebhi ebij)
theorem piece7261 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork5_11 P
    (fun erfl => fork8_11 P
    (fun eril => cyrbdfhjkmil P erbd erbl erdf erfh erhj eril erim erjk erkm)
    (fun ebil => piece7259 P ebab ebaj ebak ebam ebbc ebcd ebck ebcl ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebik ebil erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdl erdm erfh erfj erfl erfm erhj erhk erim erjk erkm))
    (fun ebfl => cybabclfekghij P ebab ebaj ebbc ebcl ebef ebek ebfl ebgh ebgk ebhi ebij)
theorem piece7698 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork10_11 P
    (fun erkl => fork2_9 P
    (fun ercj => cyrbdfhklmcj P erbd erbj ercj ercm erdf erfh erhk erkl erlm)
    (fun ebcj => piece7696 P ebab ebaj ebak ebam ebbc ebcd ebcj ebck ebcl ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm erhj erhk erjk erkl erkm erlm))
    (fun ebkl => cybabclkefghij P ebab ebaj ebbc ebcl ebef ebek ebfg ebgh ebhi ebij ebkl)
theorem piece7759 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork7_11 P
    (fun erhl => cyrbdfjkhlcm P erbd erbm ercl ercm erdf erfj erhk erhl erjk)
    (fun ebhl => fork9_11 P
    (fun erjl => cyrbdfhkjlcm P erbd erbm ercl ercm erdf erfh erhk erjk erjl)
    (fun ebjl => piece7757 P ebab ebaj ebak ebbc ebbl ebcd ebck ebde ebef ebfg ebfl ebgh ebhi ebhl ebij ebik ebjl eral erbd erbf erbh erbj erbk erbm ercl ercm erdf erdh erdj erdk erdm erfh erfj erfk erhj erhk erhm erjk erjm erkm))
theorem piece7908 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork5_11 P
    (fun erfl => fork6_11 P
    (fun ergl => cyrbdfhjkmgl P erbd erbl erdf erfh ergl ergm erhj erjk erkm)
    (fun ebgl => piece7906 P ebab ebaj ebak ebam ebbc ebcd ebck ebcm ebde ebef ebek ebel ebfg ebgh ebgk ebgl ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erem erfh erfj erfl erfm ergm erhj erhk erjk erkm))
    (fun ebfl => cybabcdelfghij P ebab ebaj ebbc ebcd ebde ebel ebfg ebfl ebgh ebhi ebij)
theorem piece8020 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork1_11 P
    (fun erbl => piece8012 P ebab ebaj ebak ebam ebbc ebcd ebck ebde ebef ebek ebfg ebgh ebgk ebhi ebij ebik erbd erbf erbh erbj erbl erbm erdf erdh erdj erdm erem erfh erfj erfm erhj erhk erim erjk erkm)
    (fun ebbl => fork0_11 P
    (fun eral => piece8018 P ebab ebaj ebak ebbl ebcd ebck ebcm ebde ebef ebek ebfg ebgh ebgk ebhi ebij ebik eral erbd erdf erem erfh erhj erim erjk erjm erkm)
    (fun ebal => cybajihgfedcbl P ebaj ebal ebbc ebbl ebcd ebde ebef ebfg ebgh ebhi ebij))
theorem piece8430 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork5_11 P
    (fun erfl => fork11_12 P
    (fun erlm => piece8427 P ebab ebaj ebak ebam ebbc ebcd ebck ebcm ebde ebef ebek ebel ebfg ebgh ebgk ebgm ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erem erfh erfj erfk erfl erfm erhj erhk erjk erkm erlm)
    (fun eblm => cybabcdelmghij P ebab ebaj ebbc ebcd ebde ebel ebgh ebgm ebhi ebij eblm))
    (fun ebfl => cybabcdelfghij P ebab ebaj ebbc ebcd ebde ebel ebfg ebfl ebgh ebhi ebij)
theorem piece8590 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork3_11 P
    (fun erdl => fork5_11 P
    (fun erfl => piece8588 P ebab ebaj ebak ebam ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebgl ebhi ebij ebik erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfl erfm ergm erhj erhk erim erjk erkm)
    (fun ebfl => cybabcdeflghij P ebab ebaj ebbc ebcd ebde ebef ebfl ebgh ebgl ebhi ebij))
    (fun ebdl => cybabcdlgfekij P ebab ebaj ebbc ebcd ebdl ebef ebek ebfg ebgl ebij ebik)
theorem piece8990 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork5_11 P
    (fun erfl => fork11_12 P
    (fun erlm => piece8988 P ebab ebaj ebak ebam ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebgl ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm ergm erhj erhk erjk erkm erlm)
    (fun eblm => cybajikcdefglm P ebaj ebam ebcd ebck ebde ebef ebfg ebgl ebij ebik eblm))
    (fun ebfl => cybabcdeflghij P ebab ebaj ebbc ebcd ebde ebef ebfl ebgh ebgl ebhi ebij)
theorem piece9047 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork4_11 P
    (fun erel => fork6_11 P
    (fun ergl => piece9045 P ebab ebaj ebak ebbc ebbl ebcd ebck ebde ebef ebfg ebgh ebgk ebhi ebij ebik eral erbd erbf erbh erbj erbm ercl erdf erdh erdj erdm erel erfh erfj erfk erfm ergl ergm erhj erhk erhm erjk erjm erkm)
    (fun ebgl => cybablgfedckij P ebab ebaj ebbl ebcd ebck ebde ebef ebfg ebgl ebij ebik))
    (fun ebel => cybabledckghij P ebab ebaj ebbl ebcd ebck ebde ebel ebgh ebgk ebhi ebij)
theorem piece9466 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork5_11 P
    (fun erfl => fork11_12 P
    (fun erlm => piece9464 P ebab ebaj ebak ebam ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebik ebil erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm erhj erhk erim erjk erkm erlm)
    (fun eblm => cybabcdefghilm P ebab ebam ebbc ebcd ebde ebef ebfg ebgh ebhi ebil eblm))
    (fun ebfl => cybabcdeflihgk P ebab ebak ebbc ebcd ebde ebef ebfl ebgh ebgk ebhi ebil)
theorem piece9515 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (eril : P.r 8 11) (erim : P.r 8 12) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork5_11 P
    (fun erfl => cyrbdhjkflim P erbd erbm erdh erfk erfl erhj eril erim erjk)
    (fun ebfl => fork7_11 P
    (fun erhl => cyrbdfjkhlim P erbd erbm erdf erfj erhk erhl eril erim erjk)
    (fun ebhl => piece9513 P ebab ebaj ebbc ebbl ebcd ebck ebde ebef ebfg ebfl ebgh ebgk ebhi ebhl ebij ebik eral erbd erbf erbh erbj erbm ercl erdf erdh erdj erdk erdm erel erfh erfj erfm ergl erhj erhk erhm eril erim erjk erjm erkm))
theorem piece11679 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork11_12 P
    (fun erlm => fork10_11 P
    (fun erkl => piece11677 P ebab ebaj ebak ebal ebam ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfk erfl erfm erhj erhk erjk erkl erkm erlm)
    (fun ebkl => cybabcdefghikl P ebab ebal ebbc ebcd ebde ebef ebfg ebgh ebhi ebik ebkl))
    (fun eblm => cybabcdekihgml P ebab ebal ebbc ebcd ebde ebek ebgh ebgm ebhi ebik eblm)
theorem piece12083 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork8_11 P
    (fun eril => fork3_11 P
    (fun erdl => piece11838 P ebab ebaj ebak ebam ebcd ebck ebcm ebef ebfg ebgh ebgk ebhi ebij ebik ebim eral erbf erbh erbj erbm ercl erdf erdl erdm erel erfh erfj ergl erhj erhk eril erjk erkm)
    (fun ebdl => piece12081 P ebab ebaj ebak ebam ebbc ebbl ebcd ebck ebcm ebde ebdl ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebik ebim erbd erbf erbh erbj erbk erbm ercl erdf erdh erdj erdk erdm erel erfh erfj erfk erfm ergl erhj erhk erhm eril erjk erjm erkm))
    (fun ebil => cybablihgfedck P ebab ebak ebbl ebcd ebck ebde ebef ebfg ebgh ebhi ebil)
theorem piece12235 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) : False :=
  fork6_12 P
    (fun ergm => fork8_12 P
    (fun erim => piece12233 P ebab ebaj ebak ebbc ebcd ebck ebde ebef ebek ebfg ebgh ebgk ebhi ebhm ebij ebik eram erbd erbf erbh erbj erbk erbm ercm erdf erdh erdj erdk erdm erem erfh erfj erfk erfm ergm erhj erhk erim erjk)
    (fun ebim => cybabcdefghmij P ebab ebaj ebbc ebcd ebde ebef ebfg ebgh ebhm ebij ebim))
    (fun ebgm => cybabcdefgmhij P ebab ebaj ebbc ebcd ebde ebef ebfg ebgm ebhi ebhm ebij)
theorem piece12347 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) : False :=
  fork4_12 P
    (fun erem => fork6_12 P
    (fun ergm => piece12345 P ebab ebaj ebak ebbc ebcd ebck ebde ebef ebek ebfg ebfm ebgh ebgk ebhi ebij ebik eram erbd erbf erbh erbj erbk erbm ercm erdf erdh erdj erdk erdm erem erfh erfj erfk ergm erhj erhk erjk)
    (fun ebgm => cybabcdefmghij P ebab ebaj ebbc ebcd ebde ebef ebfm ebgh ebgm ebhi ebij))
    (fun ebem => cybabcdemfghij P ebab ebaj ebbc ebcd ebde ebem ebfg ebfm ebgh ebhi ebij)
theorem piece12531 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erai : P.r 0 8) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergm : P.r 6 12) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  fork5_8 P
    (fun erfi => cyraifkjhdbm P erai eram erbd erbm erdh erfi erfk erhj erjk)
    (fun ebfi => fork0_5 P
    (fun eraf => cyrafdhjkbmi P eraf erai erbk erbm erdf erdh erhj erim erjk)
    (fun ebaf => piece12529 P ebab ebaf ebaj ebak ebbc ebcd ebck ebde ebdi ebdm ebef ebek ebfg ebfi ebfm ebgh ebgk ebhi ebij ebik erai erbd erbf erbh erbj erbk erbm ercm erdf erdh erdj erdk erem erfh erfj ergm erhj erim erjk))
theorem piece12612 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  fork9_12 P
    (fun erjm => fork1_11 P
    (fun erbl => piece12557 P ebab ebaj ebak ebbc ebcd ebck ebde ebef ebfg ebgh ebgk ebhi ebij ebik eram erbd erbf erbh erbj erbl ercm erdf erdh erem erfh erfk ergm erhk erhm erim erjk erjm)
    (fun ebbl => piece12561 P ebab ebaj ebak ebbc ebbl ebbm ebcd ebck ebde ebef ebfg ebgh ebgk ebhi ebij ebik eram erbd erbf erbh erbj erbk erdf erdh erfh erfk erhj erhk erhm erjk erjm))
    (fun ebjm => piece12611 P ebab ebaj ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi ebij ebjm eram erbd erbf erbh erbj erbk ercm erdf erdj erdk erdm erem erfh erfj erfk erfm erhj erhk erhm erim erjk)
theorem piece13232 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erac : P.r 0 2) (erae : P.r 0 4) (erag : P.r 0 6) (erai : P.r 0 8) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erce : P.r 2 4) (ercg : P.r 2 6) (erci : P.r 2 8) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (ereg : P.r 4 6) (erei : P.r 4 8) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergi : P.r 6 8) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  fork7_12 P
    (fun erhm => fork1_8 P
    (fun erbi => cyracegmhdbi P erac erai erbd erbi erce erdh ereg ergm erhm)
    (fun ebbi => piece12789 P ebab ebbc ebbi ebbm ebcd ebde ebdm ebef ebek ebfg ebfm ebgh ebgk ebhi ebij ebik erac erae erag erai eram erbd erbf erbh erbj erbk erce ercg erci ercm erdf erdh ereg erei erfh ergi ergm erhm erim))
    (fun ebhm => piece13231 P ebab ebaj ebak ebbc ebbm ebcd ebck ebde ebdm ebef ebek ebfg ebfm ebgh ebgk ebhi ebhm ebij ebik erac erae erag erai eram erbd erbf erbh erbj erbk erce ercg erci ercm erdf erdh erdj erdk ereg erei erem erfh erfj erfk ergi ergm erhj erhk erim erjk)
theorem piece15455 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbj : P.r 1 9) (erdk : P.r 3 10) (ergj : P.r 6 9) (ergk : P.r 6 10) (erik : P.r 8 10) (erjk : P.r 9 10) : False :=
  fork3_8 P
    (fun erdi => fork4_10 P
    (fun erek => fork5_10 P
    (fun erfk => fork1_12 P
    (fun erbm => fork1_11 P
    (fun erbl => fork3_12 P
    (fun erdm => fork6_12 P
    (fun ergm => fork4_11 P
    (fun erel => cyrbidmgjkel P erbi erbl erdi erdm erek erel ergj ergm erjk)
    (fun ebel => fork5_11 P
    (fun erfl => cyrbidmgjkfl P erbi erbl erdi erdm erfk erfl ergj ergm erjk)
    (fun ebfl => cybabcdelfghij P ebab ebaj ebbc ebcd ebde ebel ebfg ebfl ebgh ebhi ebij)))
    (fun ebgm => fork8_12 P
    (fun erim => fork5_12 P
    (fun erfm => fork3_11 P
    (fun erdl => cyrbgjkfmidl P erbg erbl erdi erdl erfk erfm ergj erim erjk)
    (fun ebdl => fork9_11 P
    (fun erjl => cyrbdimfkgjl P erbd erbl erdi erfk erfm ergj ergk erim erjl)
    (fun ebjl => cybabckhgfedlj P ebab ebaj ebbc ebck ebde ebdl ebef ebfg ebgh ebhk ebjl)))
    (fun ebfm => cybabcdefmghij P ebab ebaj ebbc ebcd ebde ebef ebfm ebgh ebgm ebhi ebij))
    (fun ebim => cybabcdefgmihk P ebab ebak ebbc ebcd ebde ebef ebfg ebgm ebhi ebhk ebim)))
    (fun ebdm => fork9_12 P
    (fun erjm => fork2_12 P
    (fun ercm => fork4_12 P
    (fun erem => fork3_11 P
    (fun erdl => cyrbgjmekidl P erbg erbl erdi erdl erek erem ergj erik erjm)
    (fun ebdl => fork2_11 P
    (fun ercl => cyrbdikgjmcl P erbd erbl ercl ercm erdi ergj ergk erik erjm)
    (fun ebcl => cybabcldefghij P ebab ebaj ebbc ebcl ebde ebdl ebef ebfg ebgh ebhi ebij)))
    (fun ebem => cybabcdmefghij P ebab ebaj ebbc ebcd ebdm ebef ebem ebfg ebgh ebhi ebij))
    (fun ebcm => cybabcmdefghij P ebab ebaj ebbc ebcm ebde ebdm ebef ebfg ebgh ebhi ebij))
    (fun ebjm => cybabckhgfedmj P ebab ebaj ebbc ebck ebde ebdm ebef ebfg ebgh ebhk ebjm)))
    (fun ebbl => fork9_11 P
    (fun erjl => fork2_11 P
    (fun ercl => fork4_11 P
    (fun erel => fork8_12 P
    (fun erim => cyrbgjlekdim P erbg erbm erdi erdk erek erel ergj erim erjl)
    (fun ebim => fork2_12 P
    (fun ercm => cyrbdikgjlcm P erbd erbm ercl ercm erdi ergj ergk erik erjl)
    (fun ebcm => cybajimcdefghk P ebaj ebak ebcd ebcm ebde ebef ebfg ebgh ebhk ebij ebim)))
    (fun ebel => cybajihgfelbck P ebaj ebak ebbc ebbl ebck ebef ebel ebfg ebgh ebhi ebij))
    (fun ebcl => cybablcdefghij P ebab ebaj ebbl ebcd ebcl ebde ebef ebfg ebgh ebhi ebij))
    (fun ebjl => cybajlbcdefghk P ebaj ebak ebbc ebbl ebcd ebde ebef ebfg ebgh ebhk ebjl)))
    (fun ebbm => fork8_12 P
    (fun erim => fork9_12 P
    (fun erjm => fork4_12 P
    (fun erem => fork5_12 P
    (fun erfm => fork4_9 P
    (fun erej => cyrbdimfkejg P erbd erbg erdi erej erek erfk erfm ergj erim)
    (fun ebej => fork5_8 P
    (fun erfi => cyrbdifkemjg P erbd erbg erdi erek erem erfi erfk ergj erjm)
    (fun ebfi => cybabcdejifghk P ebab ebak ebbc ebcd ebde ebej ebfg ebfi ebgh ebhk ebij)))
    (fun ebfm => cybabmfedckhij P ebab ebaj ebbm ebcd ebck ebde ebef ebfm ebhi ebhk ebij))
    (fun ebem => cybajihgfembck P ebaj ebak ebbc ebbm ebck ebef ebem ebfg ebgh ebhi ebij))
    (fun ebjm => cybajmbcdefghk P ebaj ebak ebbc ebbm ebcd ebde ebef ebfg ebgh ebhk ebjm))
    (fun ebim => cybabmihgfedck P ebab ebak ebbm ebcd ebck ebde ebef ebfg ebgh ebhi ebim)))
    (fun ebfk => fork6_8 P
    (fun ergi => fork3_6 P
    (fun erdg => fork4_6 P
    (fun ereg => fork1_4 P
    (fun erbe => fork4_9 P
    (fun erej => fork1_12 P
    (fun erbm => piece13493 P ebab ebaj ebak ebbc ebcd ebck ebde ebef ebfg ebfk ebgh ebhi ebhk ebij erbd erbe erbg erbi erbj erbm erdg erdi erdk ereg erej erek ergi ergj erik erjk)
    (fun ebbm => piece13529 P ebab ebaj ebak ebbc ebbm ebcd ebck ebde ebef ebfg ebfk ebgh ebhi ebhk ebij erbd erbe erbg erbi erbj erdg erdi ereg erej erek ergi erik erjk))
    (fun ebej => cybabcdejihgfk P ebab ebak ebbc ebcd ebde ebej ebfg ebfk ebgh ebhi ebij))
    (fun ebbe => cybabedckfghij P ebab ebaj ebbe ebcd ebck ebde ebfg ebfk ebgh ebhi ebij))
    (fun ebeg => cybabcdegfkhij P ebab ebaj ebbc ebcd ebde ebeg ebfg ebfk ebhi ebhk ebij))
    (fun ebdg => cybabckfedghij P ebab ebaj ebbc ebck ebde ebdg ebef ebfk ebgh ebhi ebij))
    (fun ebgi => cybabcdefkhgij P ebab ebaj ebbc ebcd ebde ebef ebfk ebgh ebgi ebhk ebij)))
    (fun ebek => fork5_10 P
    (fun erfk => fork3_9 P
    (fun erdj => fork3_6 P
    (fun erdg => fork1_5 P
    (fun erbf => fork3_5 P
    (fun erdf => fork5_8 P
    (fun erfi => fork1_12 P
    (fun erbm => piece3527 P ebab ebaj ebak ebbc ebcd ebck ebde ebef ebek ebfg ebgh ebhi ebhk ebij erbd erbf erbg erbi erbj erbm erdf erdg erdi erdj erfi erfk ergj ergk erik erjk)
    (fun ebbm => piece3561 P ebab ebaj ebak ebbc ebbm ebcd ebck ebde ebef ebfg ebgh ebhi ebhk ebij erbd erbf erbg erbi erbj erdf erdg erfi erfk ergj ergk erik erjk))
    (fun ebfi => cybabcdekhgfij P ebab ebaj ebbc ebcd ebde ebek ebfg ebfi ebgh ebhk ebij))
    (fun ebdf => cybabckedfghij P ebab ebaj ebbc ebck ebde ebdf ebek ebfg ebgh ebhi ebij))
    (fun ebbf => cybajihgfbcdek P ebaj ebak ebbc ebbf ebcd ebde ebek ebfg ebgh ebhi ebij))
    (fun ebdg => cybabcdgfekhij P ebab ebaj ebbc ebcd ebdg ebef ebek ebfg ebhi ebhk ebij))
    (fun ebdj => cybabcdjihgfek P ebab ebak ebbc ebcd ebdj ebef ebek ebfg ebgh ebhi ebij))
    (fun ebfk => cybabcdekfghij P ebab ebaj ebbc ebcd ebde ebek ebfg ebfk ebgh ebhi ebij)))
    (fun ebdi => cybabckhgfedij P ebab ebaj ebbc ebck ebde ebdi ebef ebfg ebgh ebhk ebij)
end WildCycles.Ring.G10
