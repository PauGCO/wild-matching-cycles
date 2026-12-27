import Check10L00P00
import Check10L01P00
import Check10L01P01
import Check10L01P03
import Check10L02P00
import Check10L02P01
import Check10L03P00
import Check10L03P01
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Ring.G10
variable (P : Panel 10)
theorem piece1232 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergk : P.r 6 10) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  fork0_12 P
    (fun eram => fork2_12 P
    (fun ercm => fork4_12 P
    (fun erem => fork6_12 P
    (fun ergm => fork7_12 P
    (fun erhm => fork1_11 P
    (fun erbl => piece4 P ebab ebaj ebbc ebcd ebde ebef ebfg ebhi ebij erbf erbl erdf erdj ergk ergm erhk erhm erjm)
    (fun ebbl => piece9 P ebaj ebak ebbc ebbl ebcd ebde ebef ebek ebfg ebgh ebhi ebij eram erbf erbk erdf erdj ergk erjm))
    (fun ebhm => fork8_12 P
    (fun erim => fork1_11 P
    (fun erbl => fork6_11 P
    (fun ergl => cyrbfdjmikgl P erbf erbl erdf erdj ergk ergl erik erim erjm)
    (fun ebgl => fork7_11 P
    (fun erhl => cyrbfdjmgkhl P erbf erbl erdf erdj ergk ergm erhk erhl erjm)
    (fun ebhl => cybabcdefglhij P ebab ebaj ebbc ebcd ebde ebef ebfg ebgl ebhi ebhl ebij)))
    (fun ebbl => piece9 P ebaj ebak ebbc ebbl ebcd ebde ebef ebek ebfg ebgh ebhi ebij eram erbf erbk erdf erdj ergk erjm))
    (fun ebim => cybabcdefghmij P ebab ebaj ebbc ebcd ebde ebef ebfg ebgh ebhm ebij ebim)))
    (fun ebgm => fork7_12 P
    (fun erhm => fork10_12 P
    (fun erkm => fork8_12 P
    (fun erim => fork1_11 P
    (fun erbl => fork0_11 P
    (fun eral => cyralbfdjkhm P eral eram erbf erbl erdf erdj erhk erhm erjk)
    (fun ebal => fork3_11 P
    (fun erdl => fork9_11 P
    (fun erjl => star1 P
    (fun erab _ => cyrabfdljkhm P erab eram erbf erdf erdl erhk erhm erjk erjl)
    (fun erbc _ => cyrbcmhkjldf P erbc erbf ercm erdf erdl erhk erhm erjk erjl)
    (fun _ ebbd => cybabdckefghij P ebab ebaj ebbd ebcd ebck ebef ebek ebfg ebgh ebhi ebij)
    (fun erbe _ => cyrbemhkjldf P erbe erbf erdf erdl erem erhk erhm erjk erjl)
    (fun _ ebbf => cybajihgfbcdek P ebaj ebak ebbc ebbf ebcd ebde ebek ebfg ebgh ebhi ebij)
    (fun erbg _ => cyrbfdljmhkg P erbf erbg erdf erdl ergk erhk erhm erjl erjm)
    (fun erbh _ => cyrbfdljmikh P erbf erbh erdf erdl erhk erik erim erjl erjm)
    (fun erbi _ => cyrbfdljmhki P erbf erbi erdf erdl erhk erhm erik erjl erjm)
    (fun _ ebbj => cybabjihgfedck P ebab ebak ebbj ebcd ebck ebde ebef ebfg ebgh ebhi ebij)
    (fun _ ebbk => cybabkcdefghij P ebab ebaj ebbk ebcd ebck ebde ebef ebfg ebgh ebhi ebij)
    (fun _ ebbl => cybajihgfedcbl P ebaj ebal ebbc ebbl ebcd ebde ebef ebfg ebgh ebhi ebij)
    (fun _ ebbm => cybajihgmbcdek P ebaj ebak ebbc ebbm ebcd ebde ebek ebgh ebgm ebhi ebij))
    (fun ebjl => cybabcdefghijl P ebab ebal ebbc ebcd ebde ebef ebfg ebgh ebhi ebij ebjl))
    (fun ebdl => cybajihgfekcdl P ebaj ebal ebcd ebck ebdl ebef ebek ebfg ebgh ebhi ebij)))
    (fun ebbl => piece9 P ebaj ebak ebbc ebbl ebcd ebde ebef ebek ebfg ebgh ebhi ebij eram erbf erbk erdf erdj ergk erjm))
    (fun ebim => fork7_9 P
    (fun erhj => fork5_7 P
    (fun erfh => fork2_8 P
    (fun erci => cyrbdfhjmcik P erbd erbk erci ercm erdf erfh erhj erik erjm)
    (fun ebci => fork1_11 P
    (fun erbl => fork6_11 P
    (fun ergl => cyrbdfhjmkgl P erbd erbl erdf erfh ergk ergl erhj erjm erkm)
    (fun ebgl => fork3_11 P
    (fun erdl => star1 P
    (fun erab _ => cyrabldfhjkm P erab eram erbl erdf erdl erfh erhj erjk erkm)
    (fun erbc _ => cyrbcmkjhfdl P erbc erbl ercm erdf erdl erfh erhj erjk erkm)
    (fun _ ebbd => cybabdckefghij P ebab ebaj ebbd ebcd ebck ebef ebek ebfg ebgh ebhi ebij)
    (fun erbe _ => cyrbemkjhfdl P erbe erbl erdf erdl erem erfh erhj erjk erkm)
    (fun _ ebbf => cybajihgfbcdek P ebaj ebak ebbc ebbf ebcd ebde ebek ebfg ebgh ebhi ebij)
    (fun erbg _ => cyrbgkmjhfdl P erbg erbl erdf erdl erfh ergk erhj erjm erkm)
    (fun _ ebbh => cybabhimgfedck P ebab ebak ebbh ebcd ebck ebde ebef ebfg ebgm ebhi ebim)
    (fun erbi _ => cyrbikmjhfdl P erbi erbl erdf erdl erfh erhj erik erjm erkm)
    (fun _ ebbj => cybabjihgfedck P ebab ebak ebbj ebcd ebck ebde ebef ebfg ebgh ebhi ebij)
    (fun _ ebbk => cybabkcdefghij P ebab ebaj ebbk ebcd ebck ebde ebef ebfg ebgh ebhi ebij)
    (fun _ ebbl => cybajihglbcdek P ebaj ebak ebbc ebbl ebcd ebde ebek ebgh ebgl ebhi ebij)
    (fun _ ebbm => cybabmihgfedck P ebab ebak ebbm ebcd ebck ebde ebef ebfg ebgh ebhi ebim))
    (fun ebdl => cybabckedlghij P ebab ebaj ebbc ebck ebde ebdl ebek ebgh ebgl ebhi ebij)))
    (fun ebbl => piece52 P ebab ebaj ebak ebbc ebbl ebcd ebci ebde ebef ebek ebfg ebgh ebhi ebij eram erbd erbf erfh erhj erjk erkm)))
    (fun ebfh => cybabcdefhgmij P ebab ebaj ebbc ebcd ebde ebef ebfh ebgh ebgm ebij ebim))
    (fun ebhj => cybabcdefgmihj P ebab ebaj ebbc ebcd ebde ebef ebfg ebgm ebhi ebhj ebim)))
    (fun ebkm => cybabcdekmghij P ebab ebaj ebbc ebcd ebde ebek ebgh ebgm ebhi ebij ebkm))
    (fun ebhm => cybabcdefgmhij P ebab ebaj ebbc ebcd ebde ebef ebfg ebgm ebhi ebhm ebij)))
    (fun ebem => fork10_12 P
    (fun erkm => piece259 P ebab ebaj ebak ebbc ebcd ebck ebde ebef ebek ebem ebfg ebgh ebhi ebij eram erbd erbf erbj erbk erbm ercm erdf erdj erdk erfk ergk erhk erik erjk erjm erkm)
    (fun ebkm => cybabckmefghij P ebab ebaj ebbc ebck ebef ebem ebfg ebgh ebhi ebij ebkm)))
    (fun ebcm => fork10_12 P
    (fun erkm => fork4_12 P
    (fun erem => piece413 P ebab ebaj ebak ebbc ebcd ebck ebcm ebde ebef ebek ebfg ebgh ebhi ebij eram erbd erbf erbj erbk erbm erdf erdj erdm erem erfk ergk erhk erik erjk erjm erkm)
    (fun ebem => piece558 P ebab ebaj ebak ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebhi ebij eram erbd erbf erbj erbm erdf erdj erdm erfk erfm ergk erhk erik erjk erjm erkm))
    (fun ebkm => cybabcmkefghij P ebab ebaj ebbc ebcm ebef ebek ebfg ebgh ebhi ebij ebkm)))
    (fun ebam => fork10_12 P
    (fun erkm => fork2_12 P
    (fun ercm => fork4_12 P
    (fun erem => piece709 P ebab ebaj ebak ebam ebbc ebcd ebck ebde ebef ebek ebfg ebgh ebhi ebij erbd erbf erbj erbk erbm ercm erdf erdj erem erfk ergk erhk erik erjk erjm erkm)
    (fun ebem => piece844 P ebab ebaj ebak ebam ebbc ebcd ebck ebde ebef ebek ebem ebfg ebgh ebhi ebij erbd erbf erbj erbm ercm erdf erdj erdm erfk erfm ergk erhk erik erjk erjm erkm))
    (fun ebcm => fork4_12 P
    (fun erem => piece960 P ebab ebaj ebak ebam ebbc ebcd ebck ebcm ebde ebef ebek ebfg ebgh ebhi ebij erbd erbf erbj erbk erbm erdf erdj erdm erem erfk erfm ergk erhk erik erjk erjm erkm)
    (fun ebem => fork6_12 P
    (fun ergm => fork7_12 P
    (fun erhm => fork1_11 P
    (fun erbl => piece4 P ebab ebaj ebbc ebcd ebde ebef ebfg ebhi ebij erbf erbl erdf erdj ergk ergm erhk erhm erjm)
    (fun ebbl => fork6_11 P
    (fun ergl => fork8_11 P
    (fun eril => cyrbfdjkilgm P erbf erbm erdf erdj ergl ergm erik eril erjk)
    (fun ebil => cybablihgfedck P ebab ebak ebbl ebcd ebck ebde ebef ebfg ebgh ebhi ebil))
    (fun ebgl => cybajihglbcdek P ebaj ebak ebbc ebbl ebcd ebde ebek ebgh ebgl ebhi ebij)))
    (fun ebhm => fork8_12 P
    (fun erim => fork1_8 P
    (fun erbi => fork3_8 P
    (fun erdi => fork5_8 P
    (fun erfi => fork1_7 P
    (fun erbh => cyrbfidjmgkh P erbf erbh erdi erdj erfi ergk ergm erhk erjm)
    (fun ebbh => fork3_7 P
    (fun erdh => cyrbifdhkgmj P erbi erbj erdf erdh erfi ergk ergm erhk erjm)
    (fun ebdh => fork7_9 P
    (fun erhj => cyrbdfimgkhj P erbd erbj erdf erfi ergk ergm erhj erhk erim)
    (fun ebhj => fork1_6 P
    (fun erbg => fork3_6 P
    (fun erdg => fork6_9 P
    (fun ergj => fork6_8 P
    (fun ergi => fork1_11 P
    (fun erbl => fork3_11 P
    (fun erdl => cyrbfigjkmdl P erbf erbl erdl erdm erfi ergi ergj erjk erkm)
    (fun ebdl => star11 P
    (fun _ ebal => cybajihgfekcdl P ebaj ebal ebcd ebck ebdl ebef ebek ebfg ebgh ebhi ebij)
    (fun _ ebbl => cybakcdlbhgfem P ebak ebam ebbh ebbl ebcd ebck ebdl ebef ebem ebfg ebgh)
    (fun _ ebcl => cybabcldefghij P ebab ebaj ebbc ebcl ebde ebdl ebef ebfg ebgh ebhi ebij)
    (fun erdl _ => cyrbfigjkmdl P erbf erbl erdl erdm erfi ergi ergj erjk erkm)
    (fun _ ebel => cybabcdlefghij P ebab ebaj ebbc ebcd ebdl ebef ebel ebfg ebgh ebhi ebij)
    (fun erfl _ => cyrbgikmjdfl P erbg erbl erdf erdj erfl ergi erik erjm erkm)
    (fun ergl _ => cyrbfikmjdgl P erbf erbl erdg erdj erfi ergl erik erjm erkm)
    (fun erhl _ => cyrbdfigjkhl P erbd erbl erdf erfi ergi ergj erhk erhl erjk)
    (fun eril _ => cyrbfkmjgdil P erbf erbl erdg erdi erfk ergj eril erjm erkm)
    (fun erjl _ => cyrbfigkmdjl P erbf erbl erdj erdm erfi ergi ergk erjl erkm)
    (fun erkl _ => cyrbdfigjmkl P erbd erbl erdf erfi ergi ergj erjm erkl erkm)
    (fun erlm _ => cyrbdfigjkml P erbd erbl erdf erfi ergi ergj erjk erkm erlm)))
    (fun ebbl => fork3_11 P
    (fun erdl => star11 P
    (fun _ ebal => cybajihgfedcbl P ebaj ebal ebbc ebbl ebcd ebde ebef ebfg ebgh ebhi ebij)
    (fun erbl _ => cyrbldfigjkm P erbl erbm erdf erdl erfi ergi ergj erjk erkm)
    (fun _ ebcl => cybablcdefghij P ebab ebaj ebbl ebcd ebcl ebde ebef ebfg ebgh ebhi ebij)
    (fun _ ebdl => cybabldckefghj P ebab ebaj ebbl ebcd ebck ebdl ebef ebek ebfg ebgh ebhj)
    (fun _ ebel => cybajihgfelbck P ebaj ebak ebbc ebbl ebck ebef ebel ebfg ebgh ebhi ebij)
    (fun erfl _ => cyrbfldgikmj P erbf erbj erdg erdl erfl ergi erik erjm erkm)
    (fun ergl _ => cyrbgldfikmj P erbg erbj erdf erdl erfi ergl erik erjm erkm)
    (fun erhl _ => cyrbdlhkjgif P erbd erbf erdl erfi ergi ergj erhk erhl erjk)
    (fun eril _ => cyrbgjmkfdli P erbg erbi erdf erdl erfk ergj eril erjm erkm)
    (fun erjl _ => cyrbjldfigkm P erbj erbm erdf erdl erfi ergi ergk erjl erkm)
    (fun erkl _ => cyrbdlkmjgif P erbd erbf erdl erfi ergi ergj erjm erkl erkm)
    (fun erlm _ => cyrbdlmkjgif P erbd erbf erdl erfi ergi ergj erjk erkm erlm))
    (fun ebdl => cybabldckefghj P ebab ebaj ebbl ebcd ebck ebdl ebef ebek ebfg ebgh ebhj)))
    (fun ebgi => cybabcdhmefgij P ebab ebaj ebbc ebcd ebdh ebef ebem ebfg ebgi ebhm ebij))
    (fun ebgj => cybabhijgfedck P ebab ebak ebbh ebcd ebck ebde ebef ebfg ebgj ebhi ebij))
    (fun ebdg => cybajihbcdgfek P ebaj ebak ebbc ebbh ebcd ebdg ebef ebek ebfg ebhi ebij))
    (fun ebbg => cybajihbgfedck P ebaj ebak ebbg ebbh ebcd ebck ebde ebef ebfg ebhi ebij)))))
    (fun ebfi => cybabcdemhgfij P ebab ebaj ebbc ebcd ebde ebem ebfg ebfi ebgh ebhm ebij))
    (fun ebdi => cybajidcmhgfek P ebaj ebak ebcd ebcm ebdi ebef ebek ebfg ebgh ebhm ebij))
    (fun ebbi => cybajibcmhgfek P ebaj ebak ebbc ebbi ebcm ebef ebek ebfg ebgh ebhm ebij))
    (fun ebim => cybabcdefghmij P ebab ebaj ebbc ebcd ebde ebef ebfg ebgh ebhm ebij ebim)))
    (fun ebgm => fork7_12 P
    (fun erhm => fork5_9 P
    (fun erfj => fork1_7 P
    (fun erbh => fork3_7 P
    (fun erdh => fork5_7 P
    (fun erfh => piece1221 P ebab ebaj ebak ebam ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgm ebhi ebij erbd erbf erbh erbj erbm erdf erdh erdj erdm erfh erfj ergk erhk erhm erik erjk erjm erkm)
    (fun ebfh => cybabcdemgfhij P ebab ebaj ebbc ebcd ebde ebem ebfg ebfh ebgm ebhi ebij))
    (fun ebdh => cybajihdcmgfek P ebaj ebak ebcd ebcm ebdh ebef ebek ebfg ebgm ebhi ebij))
    (fun ebbh => cybajihbcmgfek P ebaj ebak ebbc ebbh ebcm ebef ebek ebfg ebgm ebhi ebij))
    (fun ebfj => cybabcdefjihgm P ebab ebam ebbc ebcd ebde ebef ebfj ebgh ebgm ebhi ebij))
    (fun ebhm => cybabcdefgmhij P ebab ebaj ebbc ebcd ebde ebef ebfg ebgm ebhi ebhm ebij)))))
    (fun ebkm => cybajihgfedckm P ebaj ebam ebcd ebck ebde ebef ebfg ebgh ebhi ebij ebkm))
theorem piece3212 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergk : P.r 6 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork6_12 P
    (fun ergm => fork8_12 P
    (fun erim => fork1_8 P
    (fun erbi => cyrbdfjhkgmi P erbd erbi erdf erfj ergk ergm erhj erhk erim)
    (fun ebbi => fork3_8 P
    (fun erdi => cyrbdimgkhjf P erbd erbf erdi erfj ergk ergm erhj erhk erim)
    (fun ebdi => fork6_8 P
    (fun ergi => cyrbdfjhkgim P erbd erbm erdf erfj ergi ergk erhj erhk erim)
    (fun ebgi => fork1_11 P
    (fun erbl => fork3_11 P
    (fun erdl => cyrbfjhkgmdl P erbf erbl erdl erdm erfj ergk ergm erhj erhk)
    (fun ebdl => star11 P
    (fun _ ebal => cybakefghibcdl P ebak ebal ebbc ebbi ebcd ebdl ebef ebek ebfg ebgh ebhi)
    (fun _ ebbl => cybabldckefgij P ebab ebaj ebbl ebcd ebck ebdl ebef ebek ebfg ebgi ebij)
    (fun _ ebcl => cybabihgfedlck P ebab ebak ebbi ebck ebcl ebde ebdl ebef ebfg ebgh ebhi)
    (fun erdl _ => cyrbfjhkgmdl P erbf erbl erdl erdm erfj ergk ergm erhj erhk)
    (fun _ ebel => cybabcdlefghij P ebab ebaj ebbc ebcd ebdl ebef ebel ebfg ebgh ebhi ebij)
    (fun erfl _ => cyrbhjkgmdfl P erbh erbl erdf erdm erfl ergk ergm erhj erjk)
    (fun ergl _ => cyrbdfjhmkgl P erbd erbl erdf erfj ergk ergl erhj erhm erkm)
    (fun erhl _ => cyrbfjkgmdhl P erbf erbl erdh erdm erfj ergk ergm erhl erjk)
    (fun eril _ => cyrbdfjhkmil P erbd erbl erdf erfj erhj erhk eril erim erkm)
    (fun erjl _ => cyrbdfkgmhjl P erbd erbl erdf erfk ergk ergm erhj erhm erjl)
    (fun erkl _ => cyrbdfjhmgkl P erbd erbl erdf erfj ergk ergm erhj erhm erkl)
    (fun erlm _ => cyrbdfjhkgml P erbd erbl erdf erfj ergk ergm erhj erhk erlm)))
    (fun ebbl => fork3_11 P
    (fun erdl => star11 P
    (fun _ ebal => cybajihgfedcbl P ebaj ebal ebbc ebbl ebcd ebde ebef ebfg ebgh ebhi ebij)
    (fun erbl _ => cyrbldfjhkgm P erbl erbm erdf erdl erfj ergk ergm erhj erhk)
    (fun _ ebcl => cybablcdefghij P ebab ebaj ebbl ebcd ebcl ebde ebef ebfg ebgh ebhi ebij)
    (fun _ ebdl => cybabldckefgij P ebab ebaj ebbl ebcd ebck ebdl ebef ebek ebfg ebgi ebij)
    (fun _ ebel => cybablefghidck P ebab ebak ebbl ebcd ebck ebdi ebef ebel ebfg ebgh ebhi)
    (fun erfl _ => cyrbfldhjkgm P erbf erbm erdh erdl erfl ergk ergm erhj erjk)
    (fun ergl _ => cyrbdlgkmhjf P erbd erbf erdl erfj ergk ergl erhj erhm erkm)
    (fun erhl _ => cyrbhldfjkgm P erbh erbm erdf erdl erfj ergk ergm erhl erjk)
    (fun eril _ => cyrbdlimkhjf P erbd erbf erdl erfj erhj erhk eril erim erkm)
    (fun erjl _ => cyrbdljhmgkf P erbd erbf erdl erfk ergk ergm erhj erhm erjl)
    (fun erkl _ => cyrbdlkgmhjf P erbd erbf erdl erfj ergk ergm erhj erhm erkl)
    (fun erlm _ => cyrbdlmgkhjf P erbd erbf erdl erfj ergk ergm erhj erhk erlm))
    (fun ebdl => cybabldckefgij P ebab ebaj ebbl ebcd ebck ebdl ebef ebek ebfg ebgi ebij))))))
    (fun ebim => fork1_11 P
    (fun erbl => fork3_11 P
    (fun erdl => cyrbfjhkgmdl P erbf erbl erdl erdm erfj ergk ergm erhj erhk)
    (fun ebdl => fork6_11 P
    (fun ergl => cyrbdfjhmkgl P erbd erbl erdf erfj ergk ergl erhj erhm erkm)
    (fun ebgl => cybabcdlgfekij P ebab ebaj ebbc ebcd ebdl ebef ebek ebfg ebgl ebij ebik)))
    (fun ebbl => fork6_11 P
    (fun ergl => star11 P
    (fun _ ebal => cybajihgfedcbl P ebaj ebal ebbc ebbl ebcd ebde ebef ebfg ebgh ebhi ebij)
    (fun erbl _ => cyrblgkdfjhm P erbl erbm erdf erdk erfj ergk ergl erhj erhm)
    (fun _ ebcl => cybablcdefghij P ebab ebaj ebbl ebcd ebcl ebde ebef ebfg ebgh ebhi ebij)
    (fun erdl _ => cyrbfjhmdlgk P erbf erbk erdl erdm erfj ergk ergl erhj erhm)
    (fun _ ebel => cybablefghimck P ebab ebak ebbl ebck ebcm ebef ebel ebfg ebgh ebhi ebim)
    (fun erfl _ => cyrbflgkdhjm P erbf erbm erdh erdk erfl ergk ergl erhj erjm)
    (fun _ ebgl => cybablgfedckij P ebab ebaj ebbl ebcd ebck ebde ebef ebfg ebgl ebij ebik)
    (fun erhl _ => cyrbhlgkdfjm P erbh erbm erdf erdk erfj ergk ergl erhl erjm)
    (fun _ ebil => cybablihgfedck P ebab ebak ebbl ebcd ebck ebde ebef ebfg ebgh ebhi ebil)
    (fun erjl _ => cyrbdfmhjlgk P erbd erbk erdf erfm ergk ergl erhj erhm erjl)
    (fun erkl _ => cyrbdfjhklgm P erbd erbm erdf erfj ergl ergm erhj erhk erkl)
    (fun erlm _ => cyrbdfjhmlgk P erbd erbk erdf erfj ergk ergl erhj erhm erlm))
    (fun ebgl => cybablgfedckij P ebab ebaj ebbl ebcd ebck ebde ebef ebfg ebgl ebij ebik))))
    (fun ebgm => fork5_7 P
    (fun erfh => fork8_12 P
    (fun erim => fork6_8 P
    (fun ergi => cyrbdfhjkgim P erbd erbm erdf erfh ergi ergk erhj erim erjk)
    (fun ebgi => fork1_11 P
    (fun erbl => fork6_11 P
    (fun ergl => cyrbdfhjmkgl P erbd erbl erdf erfh ergk ergl erhj erjm erkm)
    (fun ebgl => fork3_11 P
    (fun erdl => fork5_11 P
    (fun erfl => fork7_11 P
    (fun erhl => fork9_11 P
    (fun erjl => fork8_11 P
    (fun eril => cyrbdfhjkmil P erbd erbl erdf erfh erhj eril erim erjk erkm)
    (fun ebil => fork11_12 P
    (fun erlm => fork10_11 P
    (fun erkl => fork6_9 P
    (fun ergj => cyrbdfhlmkgj P erbd erbj erdf erfh ergj ergk erhl erkm erlm)
    (fun ebgj => fork1_6 P
    (fun erbg => cyrbgkdfhjlm P erbg erbm erdf erdk erfh ergk erhj erjl erlm)
    (fun ebbg => fork3_6 P
    (fun erdg => cyrbfhjlmdgk P erbf erbk erdg erdm erfh ergk erhj erjl erlm)
    (fun ebdg => fork3_8 P
    (fun erdi => cyrbfhjkldim P erbf erbm erdi erdl erfh erhj erim erjk erkl)
    (fun ebdi => piece2618 P ebab ebaj ebak ebam ebbc ebbg ebcd ebck ebcm ebde ebdg ebdi ebef ebek ebem ebfg ebgh ebgj ebgl ebgm ebhi ebij ebik ebil erbd erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfl erfm ergk erhj erhk erim erjk erjl erkl erkm erlm)))))
    (fun ebkl => cybabcdefglkij P ebab ebaj ebbc ebcd ebde ebef ebfg ebgl ebij ebik ebkl))
    (fun eblm => cybabcdekihglm P ebab ebam ebbc ebcd ebde ebek ebgh ebgl ebhi ebik eblm)))
    (fun ebjl => cybabcdekihglj P ebab ebaj ebbc ebcd ebde ebek ebgh ebgl ebhi ebik ebjl))
    (fun ebhl => cybabcdefglhij P ebab ebaj ebbc ebcd ebde ebef ebfg ebgl ebhi ebhl ebij))
    (fun ebfl => cybabcdeflghij P ebab ebaj ebbc ebcd ebde ebef ebfl ebgh ebgl ebhi ebij))
    (fun ebdl => cybabcdlgfekij P ebab ebaj ebbc ebcd ebdl ebef ebek ebfg ebgl ebij ebik)))
    (fun ebbl => fork3_11 P
    (fun erdl => fork6_11 P
    (fun ergl => cyrbdlgkmjhf P erbd erbf erdl erfh ergk ergl erhj erjm erkm)
    (fun ebgl => cybablgfedckij P ebab ebaj ebbl ebcd ebck ebde ebef ebfg ebgl ebij ebik))
    (fun ebdl => cybabldckefgij P ebab ebaj ebbl ebcd ebck ebdl ebef ebek ebfg ebgi ebij))))
    (fun ebim => piece3209 P ebab ebaj ebak ebam ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgm ebhi ebij ebik ebim erbd erbf erbh erbj erbk erbm erdf erdh erdj erdk erdm erfh erfj erfk erfm ergk erhj erhk erhm erjk erjm erkm))
    (fun ebfh => cybajikcdefhgm P ebaj ebam ebcd ebck ebde ebef ebfh ebgh ebgm ebij ebik))
theorem piece3507 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbh : P.b 1 7) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebei : P.b 4 8) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (ebij : P.b 8 9) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbj : P.r 1 9) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdg : P.r 3 6) (erem : P.r 4 12) (erfi : P.r 5 8) (erfj : P.r 5 9) (ergj : P.r 6 9) (ergk : P.r 6 10) (erhm : P.r 7 12) (erik : P.r 8 10) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork6_8 P
    (fun ergi => fork7_9 P
    (fun erhj => cyrbdfigkmhj P erbd erbj erdf erfi ergi ergk erhj erhm erkm)
    (fun ebhj => piece3504 P ebab ebad ebbc ebcd ebck ebde ebdm ebef ebei ebfg ebgh ebhi ebhj ebhk ebij eram erbd erbf erbg erbi erbj ercm erdf erdg erem erfi erfj ergi ergj ergk erhm erik erjk erjm erkm))
    (fun ebgi => cybabhkcdefgij P ebab ebaj ebbh ebcd ebck ebde ebef ebfg ebgi ebhk ebij)
theorem piece3545 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeg : P.b 4 6) (ebei : P.b 4 8) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (ebij : P.b 8 9) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbj : P.r 1 9) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdg : P.r 3 6) (erem : P.r 4 12) (erfi : P.r 5 8) (erfj : P.r 5 9) (ergi : P.r 6 8) (ergj : P.r 6 9) (ergk : P.r 6 10) (erhm : P.r 7 12) (erik : P.r 8 10) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  fork10_12 P
    (fun erkm => fork7_9 P
    (fun erhj => cyrbdfigkmhj P erbd erbj erdf erfi ergi ergk erhj erhm erkm)
    (fun ebhj => piece3542 P ebab ebbc ebbe ebbm ebcd ebck ebef ebeg ebei ebfg ebgh ebhi ebhj ebhk ebij eram erbd erbf erbg erbi erbj ercm erdf erdg erem erfi erfj ergi ergj ergk erhm erik erjk erjm erkm))
    (fun ebkm => cybabmkcdeghij P ebab ebaj ebbm ebcd ebck ebde ebeg ebgh ebhi ebij ebkm)
theorem piece3638 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebci : P.b 2 8) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (erhm : P.r 7 12) (erik : P.r 8 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  fork4_12 P
    (fun erem => fork4_7 P
    (fun ereh => cyrbdfjkimeh P erbd erbh erdf ereh erem erfj erik erim erjk)
    (fun ebeh => piece3614 P ebab ebad ebaf ebaj ebbc ebcd ebcj ebck ebde ebef ebeh ebfg ebgh ebgk ebhi ebij eram erbd erbf erbh erbj erbk erbm ercm erdf erdh erdj erdk erdm erem erfh erfj erfk erfm erhk erhm erik erim erjk erjm))
    (fun ebem => piece3637 P ebab ebad ebaf ebah ebai ebaj ebak ebcd ebcf ebci ebcj ebck ebde ebef ebek ebem ebfg ebgh ebgk ebhi ebij eram erbd erbf erbh erbj erbm ercm erdf erdh erdj erfh erfj erhk erhm erik erim erjk erjm)
theorem piece3676 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erik : P.r 8 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  fork4_12 P
    (fun erem => fork1_4 P
    (fun erbe => cyrbdhfjkime P erbd erbe erdh erem erfh erfj erik erim erjk)
    (fun ebbe => piece3652 P ebab ebad ebaf ebbc ebbe ebcd ebck ebde ebek ebfg ebgh ebhi ebij eram erbd erbf erbh erbj erbk erbm erdf erdh erdj erdm erem erfh erfj erhk erhm erik erim erjk erjm))
    (fun ebem => piece3675 P ebab ebad ebaf ebah ebai ebaj ebbc ebcd ebck ebcm ebde ebef ebek ebem ebfg ebgh ebgk ebhi ebij eram erbd erbf erbh erbj erbk erbm erdf erdh erdj erdm erfh erfj erhk erhm erik erim erjk erjm)
theorem piece3713 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_5 P
    (fun ercf => cyrbdhjklmcf P erbd erbf ercf ercm erdh erhj erjk erkl erlm)
    (fun ebcf => fork0_3 P
    (fun erad => cyradbfhjklm P erad eram erbd erbf erfh erhj erjk erkl erlm)
    (fun ebad => piece3711 P ebab ebad ebaf ebbc ebcd ebcf ebck ebcl ebde ebef ebfg ebgh ebgm ebhi ebij ebil ebim eram erbd erbf erbh erbj erbl erbm ercm erdf erem erfh erfj erfk erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece3740 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_3 P
    (fun erad => cyradbfhjklm P erad eram erbd erbf erfh erhj erjk erkl erlm)
    (fun ebad => fork0_5 P
    (fun eraf => cyrafbdhjklm P eraf eram erbd erbf erdh erhj erjk erkl erlm)
    (fun ebaf => piece3738 P ebab ebad ebaf ebaj ebak ebal ebbc ebcd ebck ebcl ebde ebef ebek ebem ebfg ebgh ebgj ebgk ebhi ebij ebil eram erbd erbf erbh erbj erbl erbm ercm erdf erdh erfh erfj erfk ergm erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece3785 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbdfjklmch P erbd erbh erch ercm erdf erfj erjk erkl erlm)
    (fun ebch => fork2_9 P
    (fun ercj => cyrbdfhklmcj P erbd erbj ercj ercm erdf erfh erhk erkl erlm)
    (fun ebcj => piece3783 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij ebil ebim eram erbd erbf erbh erbl erbm ercm erdf erdh erdj erdk erdl erdm erfh erfk erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece3811 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_4 P
    (fun erbe => cyrbdfhjklme P erbd erbe erdf erem erfh erhj erjk erkl erlm)
    (fun ebbe => fork4_9 P
    (fun erej => cyrbdfhklmej P erbd erbj erdf erej erem erfh erhk erkl erlm)
    (fun ebej => piece3809 P ebab ebaj ebak ebal ebbc ebbe ebcd ebck ebcm ebde ebef ebej ebek ebfg ebgh ebgj ebhi ebij ebil eram erbd erbf erbh erbl erbm erdf erdh erem erfh erfj erfk ergm erhj erik erjk erjl erkl erkm erlm))
theorem piece3846 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star1 P
    (fun erab _ => cyrabdfhjklm P erab eram erbd erdf erfh erhj erjk erkl erlm)
    (fun erbc ebbc => piece3829 P ebab ebad ebaf ebaj ebak ebal ebbc ebbe ebcd ebck ebcm ebde ebef ebeh ebfg ebgh ebgm ebhi ebij ebil ebim eram erbc erbd erbf erbh erbl erbm erdf erdh erdj erdk erdl erdm erem erfh erfj erfk erhj erhk erik erjk erjl erkl erkm erlm)
    (fun _ ebbd => cybabdckejihgf P ebab ebaf ebbd ebcd ebck ebej ebek ebfg ebgh ebhi ebij)
    (fun erbe _ => cyrbdfhjklme P erbd erbe erdf erem erfh erhj erjk erkl erlm)
    (fun _ ebbf => cybabfejihgkcd P ebab ebad ebbf ebcd ebck ebef ebej ebgh ebgk ebhi ebij)
    (fun erbg _ => fork6_11 P
    (fun ergl => cyrbgldfhjkm P erbg erbm erdf erdl erfh ergl erhj erjk erkm)
    (fun ebgl => piece3842 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebck ebcm ebde ebef ebeh ebej ebek ebel ebfg ebgh ebgl ebhi ebij ebil eram erbd erbf erbg erbh erbl erbm erdf erdh erdj erdk erdl erdm erem erfh erfk erhj erhk erik erjk erjl erkl erkm erlm))
    (fun _ ebbh => cybabhejifgkcd P ebab ebad ebbh ebcd ebck ebeh ebej ebfg ebfi ebgk ebij)
    (fun erbi _ => cyrbdfhjlmki P erbd erbi erdf erfh erhj erik erjl erkm erlm)
    (fun _ ebbj => cybajbcdefghil P ebaj ebal ebbc ebbj ebcd ebde ebef ebfg ebgh ebhi ebil)
    (fun _ ebbk => cybabkcdejihgf P ebab ebaf ebbk ebcd ebck ebde ebej ebfg ebgh ebhi ebij)
    (fun _ ebbl => cybajihgfedcbl P ebaj ebal ebbc ebbl ebcd ebde ebef ebfg ebgh ebhi ebij)
    (fun _ ebbm => cybabmcdejihgf P ebab ebaf ebbm ebcd ebcm ebde ebej ebfg ebgh ebhi ebij)
theorem piece3878 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyrafbdhjklm P eraf eram erbd erbf erdh erhj erjk erkl erlm)
    (fun ebaf => fork0_7 P
    (fun erah => cyrahbdfjklm P erah eram erbd erbh erdf erfj erjk erkl erlm)
    (fun ebah => piece3876 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbg ebcd ebck ebcm ebde ebdg ebdi ebef ebek ebem ebfg ebfi ebgh ebgj ebgk ebhi ebij ebil ebim eram erbd erbf erbh erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk ergm erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece3908 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbdfjkmlch P erbd erbh erch ercl erdf erfj erjk erkm erlm)
    (fun ebch => fork2_9 P
    (fun ercj => cyrbdfhkmlcj P erbd erbj ercj ercl erdf erfh erhk erkm erlm)
    (fun ebcj => piece3906 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebcd ebcf ebch ebcj ebck ebcm ebde ebdi ebef ebek ebem ebfg ebfi ebgh ebgk ebgm ebhi ebij ebil ebim eram erbd erbf erbh erbl erbm ercl erdf erdh erdj erdk erdl erdm erfh erfk erfl erfm erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece3926 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_4 P
    (fun erbe => cyrbeldfhjkm P erbe erbm erdf erdl erel erfh erhj erjk erkm)
    (fun ebbe => fork4_9 P
    (fun erej => cyrbdfhkmlej P erbd erbj erdf erej erel erfh erhk erkm erlm)
    (fun ebej => piece3924 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebck ebcl ebcm ebde ebef ebeh ebej ebek ebfg ebfi ebgh ebgk ebgm ebhi ebij ebil ebim eram erbd erbf erbh erbl erbm erdf erdh erdj erdk erdl erdm erel erfh erfj erfk erfl erfm erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece3947 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_6 P
    (fun erbg => cyrbgldfhjkm P erbg erbm erdf erdl erfh ergl erhj erjk erkm)
    (fun ebbg => fork6_9 P
    (fun ergj => cyrbdfhkmlgj P erbd erbj erdf erfh ergj ergl erhk erkm erlm)
    (fun ebgj => piece3945 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbg ebcd ebck ebcl ebcm ebde ebdg ebef ebek ebel ebem ebfg ebgh ebgj ebgk ebhi ebij ebil ebim eram erbd erbf erbh erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfl erfm ergl erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece3987 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (eram : P.r 0 12) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbchdfjkml P erbc erbl erch erdf erdh erfj erjk erkm erlm)
    (fun ebch => fork2_9 P
    (fun ercj => cyrbcjdfhkml P erbc erbl ercj erdf erdj erfh erhk erkm erlm)
    (fun ebcj => piece3985 P ebab ebad ebaf ebah ebaj ebak ebbc ebbi ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgk ebgl ebhi ebij ebil ebim eram erbc erbd erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfm erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece4000 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_7 P
    (fun ereh => cyrbehdfjkml P erbe erbl erdf erdh ereh erfj erjk erkm erlm)
    (fun ebeh => fork4_9 P
    (fun erej => cyrbejdfhkml P erbe erbl erdf erdj erej erfh erhk erkm erlm)
    (fun ebej => piece3998 P ebab ebad ebaf ebah ebaj ebak ebbc ebbe ebcd ebck ebcl ebcm ebde ebdi ebef ebeh ebej ebek ebel ebfg ebfi ebgh ebgk ebgl ebhi ebij ebil eram erbd erbe erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfm erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece4018 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_6 P
    (fun erdg => cyrbfhjkmldg P erbf erbg erdg erdl erfh erhj erjk erkm erlm)
    (fun ebdg => fork6_9 P
    (fun ergj => cyrbgjdfhkml P erbg erbl erdf erdj erfh ergj erhk erkm erlm)
    (fun ebgj => piece4016 P ebab ebad ebaf ebah ebaj ebak ebbc ebbg ebcd ebck ebcl ebcm ebde ebdg ebef ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebhi ebij ebil ebim eram erbd erbf erbg erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfm erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece4084 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebci : P.b 2 8) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erik : P.r 8 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  fork2_9 P
    (fun ercj => cyrbdfhkimcj P erbd erbj ercj ercm erdf erfh erhk erik erim)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbdfjkimch P erbd erbh erch ercm erdf erfj erik erim erjk)
    (fun ebch => piece4082 P ebab ebaj ebak ebam ebbc ebcd ebcf ebch ebci ebcj ebde ebef ebek ebfg ebgh ebgk ebhi ebij erbd erbf erbh erbj erbk erbm ercm erdf erdh erdj erdm erfh erfj erhk erhm erik erim erjk erjm))
theorem piece4093 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbdfhklmgj P erbd erbj erdf erfh ergj ergm erhk erkl erlm)
    (fun ebgj => fork1_4 P
    (fun erbe => cyrbdfhjklme P erbd erbe erdf erem erfh erhj erjk erkl erlm)
    (fun ebbe => piece4091 P ebab ebaj ebak ebam ebbc ebbe ebcd ebck ebcl ebde ebdg ebef ebel ebfg ebfi ebgh ebgj ebhi ebij ebil erbd erbf erbh erbj erbl erbm ercm erdf erdh erem erfh erfj erfk ergm erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece4134 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_7 P
    (fun ereh => cyrbdfjklmeh P erbd erbh erdf ereh erem erfj erjk erkl erlm)
    (fun ebeh => fork1_4 P
    (fun erbe => cyrbdfhjklme P erbd erbe erdf erem erfh erhj erjk erkl erlm)
    (fun ebbe => piece4132 P ebab ebaj ebak ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebdi ebef ebeh ebej ebek ebel ebfg ebfi ebgh ebgk ebgm ebhi ebij ebil ebim erbd erbf erbh erbl erbm ercm erdf erdh erdj erdk erdl erdm erem erfh erfk erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece4163 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star1 P
    (fun erab ebab => piece4157 P ebab ebaj ebak ebam ebbc ebbg ebcd ebcf ebdg ebdi ebef ebek ebem ebfg ebfi ebgh ebgk ebhi ebij ebim erab erbd erbf erbh erbl erbm ercm erdf erdh erdk erdl erdm erfh erfj erfk ergm erhj erik erjk erjl erkl erkm erlm)
    (fun erbc _ => cyrbcmlkjhfd P erbc erbd ercm erdf erfh erhj erjk erkl erlm)
    (fun _ ebbd => cybabdefglihcj P ebab ebaj ebbd ebch ebcj ebde ebef ebfg ebgl ebhi ebil)
    (fun erbe ebbe => fork4_11 P
    (fun erel => cyrbeldfhjkm P erbe erbm erdf erdl erel erfh erhj erjk erkm)
    (fun ebel => piece4161 P ebab ebaj ebak ebam ebbc ebbe ebcd ebcf ebch ebde ebdg ebef ebel ebfg ebfi ebgh ebgj ebhi ebij ebil erbd erbe erbf erbh erbl erbm ercm erdf erdh erdj erdk erdl erdm erfh erfj erfk ergm erhj erhk erik erjk erjl erkl erkm erlm))
    (fun _ ebbf => cybabfedglihcj P ebab ebaj ebbf ebch ebcj ebde ebdg ebef ebgl ebhi ebil)
    (fun erbg _ => cyrbdfhjklmg P erbd erbg erdf erfh ergm erhj erjk erkl erlm)
    (fun _ ebbh => cybabhclifedgj P ebab ebaj ebbh ebch ebcl ebde ebdg ebef ebfi ebgj ebil)
    (fun erbi _ => cyrbdfhjlmki P erbd erbi erdf erfh erhj erik erjl erkm erlm)
    (fun _ ebbj => cybabjghifedck P ebab ebak ebbj ebcd ebck ebde ebef ebfi ebgh ebgj ebhi)
    (fun _ ebbk => cybabkedghifcj P ebab ebaj ebbk ebcf ebcj ebde ebdg ebek ebfi ebgh ebhi)
    (fun _ ebbl => cybablchifedgj P ebab ebaj ebbl ebch ebcl ebde ebdg ebef ebfi ebgj ebhi)
    (fun _ ebbm => cybajghifedcbm P ebaj ebam ebbc ebbm ebcd ebde ebef ebfi ebgh ebgj ebhi)
theorem piece4192 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyrahbdfjkml P erah eral erbd erbh erdf erfj erjk erkm erlm)
    (fun ebah => fork0_3 P
    (fun erad => cyradbfhjkml P erad eral erbd erbf erfh erhj erjk erkm erlm)
    (fun ebad => piece4190 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebcd ebcf ebch ebcj ebck ebcl ebde ebdi ebef ebek ebem ebfg ebfi ebgh ebgk ebgm ebhi ebij ebil ebim eral erbd erbf erbh erbl erbm ercm erdf erdh erdj erdk erdl erdm erfh erfk erfl erfm erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece4209 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_7 P
    (fun ereh => cyrbdfjkmleh P erbd erbh erdf ereh erel erfj erjk erkm erlm)
    (fun ebeh => fork1_4 P
    (fun erbe => cyrbeldfhjkm P erbe erbm erdf erdl erel erfh erhj erjk erkm)
    (fun ebbe => piece4207 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebdi ebef ebeh ebej ebek ebem ebfg ebfi ebgh ebgk ebgm ebhi ebij ebil ebim erbd erbf erbh erbl erbm ercm erdf erdh erdj erdk erdl erdm erel erfh erfk erfl erfm erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece4224 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_6 P
    (fun erbg => cyrbgldfhjkm P erbg erbm erdf erdl erfh ergl erhj erjk erkm)
    (fun ebbg => fork3_6 P
    (fun erdg => cyrbfhjkmdgl P erbf erbl erdg erdm erfh ergl erhj erjk erkm)
    (fun ebdg => piece4222 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebef ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebgm ebhi ebij ebil ebim erbd erbf erbh erbl erbm ercm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfl erfm ergl erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece4259 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyrablmkjfdh P erab erah erbl erdf erdh erfj erjk erkm erlm)
    (fun ebah => fork0_3 P
    (fun erad => cyrablmkjhfd P erab erad erbl erdf erfh erhj erjk erkm erlm)
    (fun ebad => piece4257 P ebab ebad ebaf ebah ebaj ebak ebal ebam ebbc ebbi ebcd ebcf ebch ebcj ebck ebcl ebde ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgk ebgl ebhi ebij ebil ebim erab erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfm erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece4273 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbejdfhkml P erbe erbl erdf erdj erej erfh erhk erkm erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbehdfjkml P erbe erbl erdf erdh ereh erfj erjk erkm erlm)
    (fun ebeh => piece4271 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcl ebde ebdi ebef ebeh ebej ebek ebel ebfg ebfi ebgh ebgk ebgl ebhi ebij ebil erbd erbe erbf erbh erbj erbl erbm ercm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfm erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece4290 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbgjdfhkml P erbg erbl erdf erdj erfh ergj erhk erkm erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfhjkmldg P erbf erbg erdg erdl erfh erhj erjk erkm erlm)
    (fun ebdg => piece4288 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebgl ebhi ebij ebil ebim erbd erbf erbg erbh erbj erbl erbm ercm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfm erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece4343 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebei : P.b 4 8) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erik : P.r 8 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  fork1_4 P
    (fun erbe => cyrbdhfjkime P erbd erbe erdh erem erfh erfj erik erim erjk)
    (fun ebbe => fork4_9 P
    (fun erej => cyrbdfhkimej P erbd erbj erdf erej erem erfh erhk erik erim)
    (fun ebej => piece4341 P ebab ebaj ebak ebam ebbc ebbe ebcd ebck ebde ebef ebei ebej ebek ebfg ebgh ebgk ebhi ebij erbd erbf erbh erbj erbm erdf erdh erdj erdm erem erfh erfj erhk erhm erik erim erjk erjm))
theorem piece4358 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star1 P
    (fun erab _ => piece4351 P ebaj ebak ebam ebbc ebbe ebcd ebck ebde ebdg ebef ebeh ebej ebek ebel ebfg ebgh ebgj ebhi ebij ebil erab erbd erbf erbh erbl erbm erdf erdh erdk erdl erdm erem erfh erfj erfk ergm erhj erik erjk erjl erkl erkm erlm)
    (fun erbc _ => piece4357 P ebab ebaj ebak ebam ebbe ebcd ebde ebdg ebef ebeh ebej ebel ebfg ebfi ebgh ebgj ebhi ebij ebil erbc erbd erbf erbh erbl erbm erdf erdh erdj erdk erdl erdm erem erfh erfj erfk ergm erhj erhk erik erjk erjl erkl erkm erlm)
    (fun _ ebbd => cybajghifebdck P ebaj ebak ebbd ebbe ebcd ebck ebef ebfi ebgh ebgj ebhi)
    (fun erbe _ => cyrbdfhjklme P erbd erbe erdf erem erfh erhj erjk erkl erlm)
    (fun _ ebbf => cybabfehimcdgj P ebab ebaj ebbf ebcd ebcm ebdg ebef ebeh ebgj ebhi ebim)
    (fun erbg _ => cyrbdfhjklmg P erbd erbg erdf erfh ergm erhj erjk erkl erlm)
    (fun _ ebbh => cybabhefimcdgj P ebab ebaj ebbh ebcd ebcm ebdg ebef ebeh ebfi ebgj ebim)
    (fun erbi _ => cyrbdfhjlmki P erbd erbi erdf erfh erhj erik erjl erkm erlm)
    (fun _ ebbj => cybajbefihgdck P ebaj ebak ebbe ebbj ebcd ebck ebdg ebef ebfi ebgh ebhi)
    (fun _ ebbk => cybajehifgdcbk P ebaj ebak ebbc ebbk ebcd ebdg ebeh ebej ebfg ebfi ebhi)
    (fun _ ebbl => cybablefimcdgj P ebab ebaj ebbl ebcd ebcm ebdg ebef ebel ebfi ebgj ebim)
    (fun _ ebbm => cybajehifgdcbm P ebaj ebam ebbc ebbm ebcd ebdg ebeh ebej ebfg ebfi ebhi)
theorem piece4392 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star1 P
    (fun erab _ => cyrabdfhjkml P erab eral erbd erdf erfh erhj erjk erkm erlm)
    (fun erbc ebbc => piece4382 P ebab ebad ebaf ebaj ebak ebam ebbc ebbe ebcd ebck ebcm ebde ebef ebeh ebej ebfg ebgh ebgm ebhi ebij ebil ebim eral erbc erbd erbf erbh erbl erbm erdf erdh erdj erdk erdl erdm erem erfh erfj erfk erfl erfm erhj erhk erik erjk erjl erkl erkm erlm)
    (fun _ ebbd => cybabdckejihgf P ebab ebaf ebbd ebcd ebck ebej ebek ebfg ebgh ebhi ebij)
    (fun erbe _ => cyrbdfhjklme P erbd erbe erdf erem erfh erhj erjk erkl erlm)
    (fun _ ebbf => cybabfejihgkcd P ebab ebad ebbf ebcd ebck ebef ebej ebgh ebgk ebhi ebij)
    (fun erbg _ => fork6_11 P
    (fun ergl => cyrbdfhjkmlg P erbd erbg erdf erfh ergl erhj erjk erkm erlm)
    (fun ebgl => piece4389 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbe ebcd ebck ebcm ebde ebef ebeh ebej ebek ebel ebfg ebfi ebgh ebgk ebgl ebhi ebij ebil eral erbd erbf erbg erbh erbl erbm erdf erdh erdj erdk erdl erdm erem erfh erfk erfl erfm erhj erhk erik erjk erjl erkl erkm erlm))
    (fun _ ebbh => cybabhejifgkcd P ebab ebad ebbh ebcd ebck ebeh ebej ebfg ebfi ebgk ebij)
    (fun erbi _ => cyrbdfhjlmki P erbd erbi erdf erfh erhj erik erjl erkm erlm)
    (fun _ ebbj => cybajbcdefghim P ebaj ebam ebbc ebbj ebcd ebde ebef ebfg ebgh ebhi ebim)
    (fun _ ebbk => cybabkcdejihgf P ebab ebaf ebbk ebcd ebck ebde ebej ebfg ebgh ebhi ebij)
    (fun _ ebbl => cybabledckgfih P ebab ebah ebbl ebcd ebck ebde ebel ebfg ebfi ebgk ebhi)
    (fun _ ebbm => cybabmcdejihgf P ebab ebaf ebbm ebcd ebcm ebde ebej ebfg ebgh ebhi ebij)
theorem piece4412 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbdfjkmlch P erbd erbh erch ercl erdf erfj erjk erkm erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbdhjkmlcf P erbd erbf ercf ercl erdh erhj erjk erkm erlm)
    (fun ebcf => piece4410 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebdi ebef ebeh ebej ebek ebfg ebfi ebgh ebgk ebgm ebhi ebij ebil ebim erbd erbf erbh erbl erbm ercl erdf erdh erdj erdk erdl erdm erem erfh erfk erfl erfm erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece4428 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbdfhkmlgj P erbd erbj erdf erfh ergj ergl erhk erkm erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfhjkmdgl P erbf erbl erdg erdm erfh ergl erhj erjk erkm)
    (fun ebdg => piece4426 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebil erbd erbf erbh erbl erbm erdf erdh erdj erdk erdl erdm erem erfh erfj erfk erfl erfm ergl erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece4446 (ebab : P.b 0 1) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyrablmkjhdf P erab eraf erbl erdf erdh erhj erjk erkm erlm)
    (fun ebaf => fork0_3 P
    (fun erad => cyrablmkjhfd P erab erad erbl erdf erfh erhj erjk erkm erlm)
    (fun ebad => piece4444 P ebab ebad ebaf ebah ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebdi ebef ebeh ebej ebek ebfg ebfi ebgh ebgk ebgl ebhi ebij ebil erab erbd erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erem erfh erfj erfk erfm erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece4467 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbchdfjkml P erbc erbl erch erdf erdh erfj erjk erkm erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbcfdhjkml P erbc erbl ercf erdf erdh erhj erjk erkm erlm)
    (fun ebcf => piece4465 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebdi ebef ebeh ebej ebfg ebfi ebgh ebgk ebgl ebhi ebij ebil erbc erbd erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erem erfh erfj erfk erfm erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece4482 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbgjdfhkml P erbg erbl erdf erdj erfh ergj erhk erkm erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfhjkmldg P erbf erbg erdg erdl erfh erhj erjk erkm erlm)
    (fun ebdg => piece4480 P ebab ebaj ebak ebal ebam ebbc ebbe ebbg ebcd ebck ebcl ebcm ebde ebdg ebdi ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebgl ebhi ebij ebil erbd erbf erbg erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erem erfh erfj erfk erfm erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece4533 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star1 P
    (fun erab _ => cyrabdfhjkml P erab eral erbd erdf erfh erhj erjk erkm erlm)
    (fun erbc _ => piece4526 P ebab ebad ebaf ebah ebaj ebak ebam ebbg ebcd ebck ebdg ebdi ebef ebek ebem ebfg ebfi ebgh ebgk ebhi ebij ebim eral erbc erbd erbf erbh erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfl erfm ergm erhj erhk erik erjk erjl erkl erkm erlm)
    (fun _ ebbd => cybabdckefgjih P ebab ebah ebbd ebcd ebck ebef ebek ebfg ebgj ebhi ebij)
    (fun erbe ebbe => fork4_11 P
    (fun erel => cyrbdfhjkmle P erbd erbe erdf erel erfh erhj erjk erkm erlm)
    (fun ebel => piece4531 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbe ebcd ebck ebcm ebde ebdg ebek ebel ebfg ebfi ebgh ebgj ebgk ebhi ebij ebil eral erbd erbe erbf erbh erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfl erfm ergm erhj erhk erik erjk erjl erkl erkm erlm))
    (fun _ ebbf => cybabfedckgjih P ebab ebah ebbf ebcd ebck ebde ebef ebgj ebgk ebhi ebij)
    (fun erbg _ => cyrbdfhjklmg P erbd erbg erdf erfh ergm erhj erjk erkl erlm)
    (fun _ ebbh => cybahbcdefgjim P ebah ebam ebbc ebbh ebcd ebde ebef ebfg ebgj ebij ebim)
    (fun erbi _ => cyrbdfhjlmki P erbd erbi erdf erfh erhj erik erjl erkm erlm)
    (fun _ ebbj => cybajbcdefghim P ebaj ebam ebbc ebbj ebcd ebde ebef ebfg ebgh ebhi ebim)
    (fun _ ebbk => cybabkcdefgjih P ebab ebah ebbk ebcd ebck ebde ebef ebfg ebgj ebhi ebij)
    (fun _ ebbl => cybablgdckefih P ebab ebah ebbl ebcd ebck ebdg ebef ebek ebfi ebgl ebhi)
    (fun _ ebbm => cybabmcdefgjih P ebab ebah ebbm ebcd ebcm ebde ebef ebfg ebgj ebhi ebij)
theorem piece4549 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_5 P
    (fun ercf => cyrbdhjkmlcf P erbd erbf ercf ercl erdh erhj erjk erkm erlm)
    (fun ebcf => fork2_7 P
    (fun erch => cyrbdfjkmlch P erbd erbh erch ercl erdf erfj erjk erkm erlm)
    (fun ebch => piece4547 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebcm ebde ebdg ebdi ebef ebek ebem ebfg ebfi ebgh ebgj ebgk ebgl ebhi ebij ebil ebim erbd erbf erbh erbl erbm ercl erdf erdh erdj erdk erdl erdm erfh erfj erfk erfl erfm ergm erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece4564 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbdfhkmlej P erbd erbj erdf erej erel erfh erhk erkm erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbdfjkmleh P erbd erbh erdf ereh erel erfj erjk erkm erlm)
    (fun ebeh => piece4562 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebil erbd erbf erbh erbl erbm erdf erdh erdj erdk erdl erdm erel erfh erfj erfk erfl erfm ergm erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece4579 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyrablmkjhdf P erab eraf erbl erdf erdh erhj erjk erkm erlm)
    (fun ebaf => fork0_7 P
    (fun erah => cyrablmkjfdh P erab erah erbl erdf erdh erfj erjk erkm erlm)
    (fun ebah => piece4577 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbg ebcd ebck ebcl ebcm ebde ebdg ebef ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebhi ebij ebil ebim erab erbd erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfm ergm erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece4592 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_5 P
    (fun ercf => cyrbcfdhjkml P erbc erbl ercf erdf erdh erhj erjk erkm erlm)
    (fun ebcf => fork2_7 P
    (fun erch => cyrbchdfjkml P erbc erbl erch erdf erdh erfj erjk erkm erlm)
    (fun ebch => piece4590 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebhi ebij ebil ebim erbc erbd erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfm ergm erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece4604 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbejdfhkml P erbe erbl erdf erdj erej erfh erhk erkm erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbehdfjkml P erbe erbl erdf erdh ereh erfj erjk erkm erlm)
    (fun ebeh => piece4602 P ebab ebaj ebak ebal ebam ebbc ebbe ebbg ebcd ebck ebcl ebcm ebde ebdg ebdi ebef ebeh ebej ebek ebel ebfg ebfi ebgh ebgj ebgl ebhi ebij ebil erbd erbe erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfm ergm erhj erik erjk erjl erkl erkm erlm))
theorem piece4660 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbdfjkmlch P erbd erbh erch ercl erdf erfj erjk erkm erlm)
    (fun ebch => fork2_9 P
    (fun ercj => cyrbdfhkmlcj P erbd erbj ercj ercl erdf erfh erhk erkm erlm)
    (fun ebcj => piece4658 P ebab ebad ebaf ebah ebaj ebak ebbc ebcd ebcf ebch ebcj ebck ebcm ebde ebdi ebef ebek ebem ebfg ebfi ebgh ebgk ebgm ebhi ebij ebil ebim eral erbd erbf erbh erbl erbm ercl erdf erdh erdj erdk erdl erdm erfh erfk erhj erhk erik erjk erjl erkm erlm))
theorem piece4676 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_4 P
    (fun erbe => cyrbdfhjkmle P erbd erbe erdf erel erfh erhj erjk erkm erlm)
    (fun ebbe => fork4_9 P
    (fun erej => cyrbdfhkmlej P erbd erbj erdf erej erel erfh erhk erkm erlm)
    (fun ebej => piece4674 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebef ebeh ebej ebek ebfg ebfi ebgh ebgk ebgm ebhi ebij ebil ebim eral erbd erbf erbh erbl erbm erdf erdh erdj erdk erdl erdm erel erfh erfj erfk erhj erhk erik erjk erjl erkm erlm))
theorem piece4691 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_6 P
    (fun erbg => cyrbdfhjkmlg P erbd erbg erdf erfh ergl erhj erjk erkm erlm)
    (fun ebbg => fork6_9 P
    (fun ergj => cyrbdfhkmlgj P erbd erbj erdf erfh ergj ergl erhk erkm erlm)
    (fun ebgj => piece4689 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbg ebcd ebck ebcl ebcm ebde ebdg ebef ebek ebel ebem ebfg ebgh ebgj ebgk ebhi ebij ebil ebim eral erbd erbf erbh erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk ergl erhj erhk erik erjk erjl erkm erlm))
theorem piece4703 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (eral : P.r 0 11) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbchdfjkml P erbc erbl erch erdf erdh erfj erjk erkm erlm)
    (fun ebch => fork2_9 P
    (fun ercj => cyrbcjdfhkml P erbc erbl ercj erdf erdj erfh erhk erkm erlm)
    (fun ebcj => piece4701 P ebab ebad ebaf ebah ebaj ebak ebbc ebbi ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgk ebgl ebhi ebij ebil ebim eral erbc erbd erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfl erfm erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece4714 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (eral : P.r 0 11) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_7 P
    (fun ereh => cyrbehdfjkml P erbe erbl erdf erdh ereh erfj erjk erkm erlm)
    (fun ebeh => fork4_9 P
    (fun erej => cyrbejdfhkml P erbe erbl erdf erdj erej erfh erhk erkm erlm)
    (fun ebej => piece4712 P ebab ebad ebaf ebah ebaj ebak ebbc ebbe ebcd ebck ebcl ebcm ebde ebdi ebef ebeh ebej ebek ebel ebfg ebfi ebgh ebgk ebgl ebhi ebij ebil eral erbd erbe erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfl erfm erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece4728 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_6 P
    (fun erdg => cyrbfhjkmldg P erbf erbg erdg erdl erfh erhj erjk erkm erlm)
    (fun ebdg => fork6_9 P
    (fun ergj => cyrbgjdfhkml P erbg erbl erdf erdj erfh ergj erhk erkm erlm)
    (fun ebgj => piece4726 P ebab ebad ebaf ebah ebaj ebak ebbc ebbg ebcd ebck ebcl ebcm ebde ebdg ebef ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebhi ebij ebil ebim eral erbd erbf erbg erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfl erfm erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece4750 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_7 P
    (fun ereh => cyrbdfjkmleh P erbd erbh erdf ereh erel erfj erjk erkm erlm)
    (fun ebeh => fork1_4 P
    (fun erbe => cyrbdfhjkmle P erbd erbe erdf erel erfh erhj erjk erkm erlm)
    (fun ebbe => piece4748 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebdi ebef ebeh ebej ebek ebem ebfg ebfi ebgh ebgk ebgm ebhi ebij ebil ebim erbd erbf erbh erbl erbm ercl erdf erdh erdj erdk erdl erdm erel erfh erfk erhj erhk erik erjk erjl erkm erlm))
theorem piece4764 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_6 P
    (fun erbg => cyrbdfhjkmlg P erbd erbg erdf erfh ergl erhj erjk erkm erlm)
    (fun ebbg => fork3_6 P
    (fun erdg => cyrbdglmkjhf P erbd erbf erdg erfh ergl erhj erjk erkm erlm)
    (fun ebdg => piece4762 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebcm ebde ebdg ebef ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebgm ebhi ebij ebil ebim erbd erbf erbh erbl erbm ercl erdf erdh erdj erdk erdl erdm erfh erfj erfk ergl erhj erhk erik erjk erjl erkm erlm))
theorem piece4784 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyrablmkjfdh P erab erah erbl erdf erdh erfj erjk erkm erlm)
    (fun ebah => fork0_3 P
    (fun erad => cyrablmkjhfd P erab erad erbl erdf erfh erhj erjk erkm erlm)
    (fun ebad => piece4782 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbi ebcd ebcf ebch ebcj ebck ebcm ebde ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgk ebgl ebhi ebij ebil ebim erab erbd erbf erbh erbj erbl erbm ercl erdf erdh erdj erdk erdl erdm erfh erfj erfk erfl erfm erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece4795 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbejdfhkml P erbe erbl erdf erdj erej erfh erhk erkm erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbehdfjkml P erbe erbl erdf erdh ereh erfj erjk erkm erlm)
    (fun ebeh => piece4793 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcm ebde ebdi ebef ebeh ebej ebek ebel ebfg ebfi ebgh ebgk ebgl ebhi ebij ebil erbd erbe erbf erbh erbj erbl erbm ercl erdf erdh erdj erdk erdl erdm erfh erfj erfk erfl erfm erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece4807 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbgjdfhkml P erbg erbl erdf erdj erfh ergj erhk erkm erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfhjkmldg P erbf erbg erdg erdl erfh erhj erjk erkm erlm)
    (fun ebdg => piece4805 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebcm ebde ebdg ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebgl ebhi ebij ebil ebim erbd erbf erbg erbh erbj erbl erbm ercl erdf erdh erdj erdk erdl erdm erfh erfj erfk erfl erfm erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece4828 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbdfhkmlgj P erbd erbj erdf erfh ergj ergl erhk erkm erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbdglmkjhf P erbd erbf erdg erfh ergl erhj erjk erkm erlm)
    (fun ebdg => piece4826 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebil erbd erbf erbh erbl erbm erdf erdh erdj erdk erdl erdm erel erfh erfj erfk ergl erhj erhk erik erjk erjl erkm erlm))
theorem piece4839 (ebab : P.b 0 1) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyrablmkjhdf P erab eraf erbl erdf erdh erhj erjk erkm erlm)
    (fun ebaf => fork0_3 P
    (fun erad => cyrablmkjhfd P erab erad erbl erdf erfh erhj erjk erkm erlm)
    (fun ebad => piece4837 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebck ebcl ebcm ebde ebdi ebef ebeh ebej ebek ebfg ebfi ebgh ebgk ebgl ebhi ebij ebil erab erbd erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erel erfh erfj erfk erfl erfm erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece4851 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbchdfjkml P erbc erbl erch erdf erdh erfj erjk erkm erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbcfdhjkml P erbc erbl ercf erdf erdh erhj erjk erkm erlm)
    (fun ebcf => piece4849 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdi ebef ebeh ebej ebfg ebfi ebgh ebgk ebgl ebhi ebij ebil erbc erbd erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erel erfh erfj erfk erfl erfm erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece4865 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbgjdfhkml P erbg erbl erdf erdj erfh ergj erhk erkm erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfhjkmldg P erbf erbg erdg erdl erfh erhj erjk erkm erlm)
    (fun ebdg => piece4863 P ebab ebaj ebak ebal ebam ebbc ebbe ebbg ebcd ebck ebcl ebcm ebde ebdg ebdi ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebgl ebgm ebhi ebij ebil erbd erbf erbg erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erel erfh erfj erfk erfl erfm erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece4886 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyrablmkjhdf P erab eraf erbl erdf erdh erhj erjk erkm erlm)
    (fun ebaf => fork0_7 P
    (fun erah => cyrablmkjfdh P erab erah erbl erdf erdh erfj erjk erkm erlm)
    (fun ebah => piece4884 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbg ebcd ebck ebcl ebcm ebde ebdg ebef ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebhi ebij ebil ebim erab erbd erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfl erfm ergl erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece4899 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_5 P
    (fun ercf => cyrbcfdhjkml P erbc erbl ercf erdf erdh erhj erjk erkm erlm)
    (fun ebcf => fork2_7 P
    (fun erch => cyrbchdfjkml P erbc erbl erch erdf erdh erfj erjk erkm erlm)
    (fun ebch => piece4897 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebhi ebij ebil ebim erbc erbd erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfl erfm ergl erhj erhk erik erjk erjl erkl erkm erlm))
theorem piece4911 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbejdfhkml P erbe erbl erdf erdj erej erfh erhk erkm erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbehdfjkml P erbe erbl erdf erdh ereh erfj erjk erkm erlm)
    (fun ebeh => piece4909 P ebab ebaj ebak ebal ebam ebbc ebbe ebbg ebcd ebck ebcl ebcm ebde ebdg ebdi ebef ebeh ebej ebek ebel ebfg ebfi ebgh ebgj ebgm ebhi ebij ebil erbd erbe erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfl erfm ergl erhj erik erjk erjl erkl erkm erlm))
theorem piece4945 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbhcdfjkml P erbh erbl ercd erch erdf erfj erjk erkm erlm)
    (fun ebch => fork2_9 P
    (fun ercj => cyrbjcdfhkml P erbj erbl ercd ercj erdf erfh erhk erkm erlm)
    (fun ebcj => piece4943 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbi ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdi ebef ebek ebel ebfg ebfi ebgh ebgk ebgl ebhi ebij ebil erab erbf erbh erbj erbl erbm ercd erdf erdh erdj erdk erdl erdm erfh erfj erfk erfm erhj erhk erhl erik erjk erjl erkl erkm erlm))
theorem piece4963 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_7 P
    (fun ereh => cyrbhedfjkml P erbh erbl erde erdf ereh erfj erjk erkm erlm)
    (fun ebeh => fork4_9 P
    (fun erej => cyrbjedfhkml P erbj erbl erde erdf erej erfh erhk erkm erlm)
    (fun ebej => piece4961 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebck ebcl ebcm ebde ebdi ebef ebeh ebej ebek ebel ebfg ebfi ebgh ebgk ebgl ebhi ebij ebil erab erbf erbh erbj erbl erde erdf erdh erdj erdk erdl erdm erfh erfj erfk erfm erhj erhk erhl erik erjk erjl erkl erkm erlm))
theorem piece4981 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_6 P
    (fun erbg => cyrbgdfhjklm P erbg erbm erdf erdg erfh erhj erjk erkl erlm)
    (fun ebbg => fork6_9 P
    (fun ergj => cyrbjgdfhkml P erbj erbl erdf erdg erfh ergj erhk erkm erlm)
    (fun ebgj => piece4979 P ebab ebad ebaf ebah ebaj ebal ebbc ebbg ebcd ebck ebcl ebcm ebde ebdg ebef ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebhi ebij ebil ebim erab erbf erbh erbj erbl erbm erdf erdg erdh erdj erdk erdl erdm erfh erfj erfk erfm erhj erhk erhl erik erjk erjl erkl erkm erlm))
theorem piece4997 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erad : P.r 0 3) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyradhjkmlbf P erad eraf erbf erbl erdh erhj erjk erkm erlm)
    (fun ebaf => fork0_7 P
    (fun erah => cyradfjkmlbh P erad erah erbh erbl erdf erfj erjk erkm erlm)
    (fun ebah => piece4995 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbi ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdi ebef ebek ebel ebfg ebfi ebgh ebgk ebgl ebhi ebij ebil erad erbc erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfm erhj erhk erhl erik erjk erjl erkl erkm erlm))
theorem piece5017 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbjedfhkml P erbj erbl erde erdf erej erfh erhk erkm erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhedfjkml P erbh erbl erde erdf ereh erfj erjk erkm erlm)
    (fun ebeh => piece5015 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdi ebef ebeh ebej ebek ebel ebem ebfg ebfi ebgh ebgk ebgl ebhi ebij ebil erbc erbf erbh erbj erbl erbm erde erdf erdh erdj erdk erdl erdm erfh erfj erfk erfm erhj erhk erhl erik erjk erjl erkl erkm erlm))
theorem piece5034 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_6 P
    (fun erbg => cyrbgdfhjklm P erbg erbm erdf erdg erfh erhj erjk erkl erlm)
    (fun ebbg => fork6_9 P
    (fun ergj => cyrbjgdfhkml P erbj erbl erdf erdg erfh ergj erhk erkm erlm)
    (fun ebgj => piece5032 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgj ebhi ebij ebil ebim erbc erbf erbh erbj erbl erbm erdf erdg erdh erdj erdk erdl erdm erfh erfj erfk erfm erhj erhk erhl erik erjk erjl erkl erkm erlm))
theorem piece5052 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erad : P.r 0 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyradfjkmlbh P erad erah erbh erbl erdf erfj erjk erkm erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyradhjkmlbf P erad eraf erbf erbl erdh erhj erjk erkm erlm)
    (fun ebaf => piece5050 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebck ebcl ebcm ebde ebdi ebef ebeh ebej ebek ebel ebfg ebfi ebgh ebgk ebgl ebhi ebij ebil erad erbe erbf erbh erbj erbl erdf erdh erdj erdk erdl erdm erfh erfj erfk erfm erhj erhk erhl erik erjk erjl erkl erkm erlm))
theorem piece5064 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbhcdfjkml P erbh erbl ercd erch erdf erfj erjk erkm erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbfcdhjkml P erbf erbl ercd ercf erdh erhj erjk erkm erlm)
    (fun ebcf => piece5062 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdi ebef ebeh ebej ebek ebel ebem ebfg ebfi ebgh ebgk ebgl ebhi ebij ebil erbe erbf erbh erbj erbl erbm ercd erdf erdh erdj erdk erdl erdm erfh erfj erfk erfm erhj erhk erhl erik erjk erjl erkl erkm erlm))
theorem piece5098 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erad : P.r 0 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyradhjkmlbf P erad eraf erbf erbl erdh erhj erjk erkm erlm)
    (fun ebaf => fork0_7 P
    (fun erah => cyradfjkmlbh P erad erah erbh erbl erdf erfj erjk erkm erlm)
    (fun ebah => piece5096 P ebab ebad ebaf ebah ebaj ebal ebbc ebbg ebcd ebck ebcl ebcm ebde ebdg ebef ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebhi ebij ebil ebim erad erbf erbg erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfm erhj erhk erhl erik erjk erjl erkl erkm erlm))
theorem piece5110 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_5 P
    (fun ercf => cyrbfcdhjkml P erbf erbl ercd ercf erdh erhj erjk erkm erlm)
    (fun ebcf => fork2_7 P
    (fun erch => cyrbhcdfjkml P erbh erbl ercd erch erdf erfj erjk erkm erlm)
    (fun ebch => piece5108 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgj ebhi ebij ebil ebim erbf erbg erbh erbj erbl erbm ercd erdf erdh erdj erdk erdl erdm erfh erfj erfk erfm erhj erhk erhl erik erjk erjl erkl erkm erlm))
theorem piece5122 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbjedfhkml P erbj erbl erde erdf erej erfh erhk erkm erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhedfjkml P erbh erbl erde erdf ereh erfj erjk erkm erlm)
    (fun ebeh => piece5120 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebdi ebef ebeh ebej ebel ebem ebfg ebfi ebgh ebgj ebgk ebgl ebhi ebij ebil erbf erbg erbh erbj erbl erbm erde erdf erdh erdj erdk erdl erdm erfh erfj erfk erfm erhj erhk erhl erik erjk erjl erkl erkm erlm))
theorem piece5195 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebim : P.b 8 12) (ebjl : P.b 9 11) (erag : P.r 0 6) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbk : P.r 1 10) (ercg : P.r 2 6) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (ereg : P.r 4 6) (erfh : P.r 5 7) (erfk : P.r 5 10) (erhj : P.r 7 9) (erik : P.r 8 10) (erjk : P.r 9 10) : False :=
  fork0_4 P
    (fun erae => fork2_4 P
    (fun erce => piece5191 P ebab ebad ebaf ebah ebaj ebbc ebbe ebbl ebcd ebcf ebch ebcj ebcm ebde ebdg ebef ebeh ebej ebfg ebfl ebgh ebgj ebgm ebhi ebhl ebij ebim ebjl erae erag eral erbd erbf erbk erce ercg erdf erdh erdj erdk erdm ereg erfh erfk erhj erik erjk)
    (fun ebce => cybabecjihlfgd P ebab ebad ebbe ebce ebcj ebdg ebfg ebfl ebhi ebhl ebij))
    (fun ebae => cybaebcdgflhij P ebae ebaj ebbc ebbe ebcd ebdg ebfg ebfl ebhi ebhl ebij)
theorem piece5262 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjm : P.b 9 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erhk : P.r 7 10) (erhm : P.r 7 12) (erik : P.r 8 10) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  fork2_7 P
    (fun erch => cyrbdfjkimch P erbd erbh erch ercm erdf erfj erik erim erjk)
    (fun ebch => fork2_9 P
    (fun ercj => cyrbdfhkimcj P erbd erbj ercj ercm erdf erfh erhk erik erim)
    (fun ebcj => piece5260 P ebab ebad ebaf ebah ebak ebbc ebcd ebcf ebch ebcj ebck ebde ebef ebek ebfg ebgh ebgk ebhi ebij ebjm eram erbd erbf erbh erbj erbk ercm erdf erdh erdj erem erfh erfj ergm erhk erhm erik erim erjk))
theorem piece5296 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhk : P.r 7 10) (erik : P.r 8 10) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  fork2_7 P
    (fun erch => cyrbdfjkimch P erbd erbh erch ercm erdf erfj erik erim erjk)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbfcmikjdh P erbf erbh ercf ercm erdh erdj erik erim erjk)
    (fun ebcf => piece5294 P ebab ebad ebaf ebaj ebbc ebbe ebbg ebcd ebcf ebch ebck ebde ebdg ebef ebeh ebek ebfg ebgh ebgj ebgk ebhi ebhm ebij eram erbd erbf erbh erbj erbk ercm erdf erdh erdj erem erfh erfj erfm ergm erhk erik erim erjk))
theorem piece5331 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbk : P.r 1 10) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erik : P.r 8 10) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  fork2_7 P
    (fun erch => cyrbdfjkimch P erbd erbh erch ercm erdf erfj erik erim erjk)
    (fun ebch => fork4_7 P
    (fun ereh => cyrbdfjkimeh P erbd erbh erdf ereh erem erfj erik erim erjk)
    (fun ebeh => piece5329 P ebab ebad ebaf ebaj ebbc ebbe ebbg ebcd ebcf ebch ebcj ebck ebde ebdg ebef ebeh ebej ebek ebfg ebfm ebgh ebgj ebgk ebhi ebij eram erbd erbf erbh erbk ercm erdh erdj erdm erem erfh erfj ergm erik erim erjk))
theorem piece5376 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erik : P.r 8 10) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  fork0_5 P
    (fun eraf => cyrafbhdjkim P eraf eram erbf erbh erdh erdj erik erim erjk)
    (fun ebaf => fork2_5 P
    (fun ercf => cyrbfcmikjdh P erbf erbh ercf ercm erdh erdj erik erim erjk)
    (fun ebcf => piece5374 P ebab ebad ebaf ebaj ebbc ebbe ebbg ebcd ebcf ebch ebcj ebck ebde ebdg ebdm ebef ebeh ebej ebek ebfg ebgh ebgj ebgk ebhi ebij eram erbd erbf erbj erbk erbm ercm erdh erdk erem erfh erfj ergm erik erim erjk))
theorem piece5433 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbg : P.b 1 6) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (erac : P.r 0 2) (erae : P.r 0 4) (erai : P.r 0 8) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbk : P.r 1 10) (erce : P.r 2 4) (ercg : P.r 2 6) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (ereg : P.r 4 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erik : P.r 8 10) (erjk : P.r 9 10) : False :=
  fork9_12 P
    (fun erjm => cyraikbdfhjm P erai eram erbd erbk erdf erfh erhj erik erjm)
    (fun ebjm => fork5_12 P
    (fun erfm => cyraikbdhjfm P erai eram erbd erbk erdh erfj erfm erhj erik)
    (fun ebfm => piece5431 P ebab ebad ebaf ebah ebbc ebbe ebbg ebbm ebcd ebcf ebch ebcj ebde ebdg ebdm ebef ebeh ebej ebek ebfg ebfm ebgh ebgj ebgk ebhi ebhm ebij ebjm erac erae eram erbd erbf erbk erce ercg ercm erdf erdh erdj erdk ereg erfh erhj erik erjk))
theorem piece5494 (ebab : P.b 0 1) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erem : P.r 4 12) (erfh : P.r 5 7) (erfk : P.r 5 10) (ergm : P.r 6 12) (erhk : P.r 7 10) (erim : P.r 8 12) (erjl : P.r 9 11) (erjm : P.r 9 12) (erkl : P.r 10 11) : False :=
  fork4_7 P
    (fun ereh => cyrbdfkljmeh P erbd erbh erdf ereh erem erfk erjl erjm erkl)
    (fun ebeh => fork2_5 P
    (fun ercf => cyrbdhkljmcf P erbd erbf ercf ercm erdh erhk erjl erjm erkl)
    (fun ebcf => piece5492 P ebab ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebeh ebej ebfg ebgh ebgj ebgk ebhi ebij ebik eram erbd erbf ercm erdf erdh erem erfh ergm erhk erim erjl erjm erkl))
theorem piece5555 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbg : P.b 1 6) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjl : P.b 9 11) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbk : P.r 1 10) (erbm : P.r 1 12) (erci : P.r 2 8) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erhj : P.r 7 9) (erim : P.r 8 12) (erjm : P.r 9 12) : False :=
  fork6_8 P
    (fun ergi => fork2_6 P
    (fun ercg => piece5551 P ebab ebad ebaf ebaj ebbc ebbe ebbg ebcd ebcf ebch ebcj ebde ebdg ebdi ebef ebeh ebej ebfg ebfi ebgh ebgj ebgk ebhi ebhl ebij ebik ebjl eral erbd erbf erbk erbm ercg erci ercm erdf erdh erdj erdm erfh ergi erhj erim erjm)
    (fun ebcg => cybabgcjlhifed P ebab ebad ebbg ebcg ebcj ebde ebef ebfi ebhi ebhl ebjl))
    (fun ebgi => cybabigjlhefcd P ebab ebad ebbi ebcd ebcf ebef ebeh ebgi ebgj ebhl ebjl)
theorem piece5592 (ebab : P.b 0 1) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbdfjklmch P erbd erbh erch ercm erdf erfj erjk erkl erlm)
    (fun ebch => fork4_7 P
    (fun ereh => cyrbdfjklmeh P erbd erbh erdf ereh erem erfj erjk erkl erlm)
    (fun ebeh => piece5590 P ebab ebbc ebcd ebch ebcj ebck ebcl ebde ebef ebeh ebfg ebgh ebgj ebhi ebij ebik ebim eram erbd erbf erbm ercm erdf erdh erem erfh ergm erhj erjk erkl erlm))
theorem piece5611 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork3_11 P
    (fun erdl => cyraldbfhjkm P eral eram erbd erbf erdl erfh erhj erjk erkm)
    (fun ebdl => fork5_11 P
    (fun erfl => cyralfbdhjkm P eral eram erbd erbf erdh erfl erhj erjk erkm)
    (fun ebfl => piece5609 P ebab ebaj ebak ebbc ebbl ebcd ebck ebde ebdl ebef ebek ebfg ebfl ebgh ebgk ebhi ebij ebik ebim eral eram erbd erbh erbj ercm erdf erfh erfj erhj erhk erjk erjm erkm))
theorem piece5649 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork1_4 P
    (fun erbe => cyrbdfhjklme P erbd erbe erdf erem erfh erhj erjk erkl erlm)
    (fun ebbe => fork0_3 P
    (fun erad => cyradbfhjklm P erad eram erbd erbf erfh erhj erjk erkl erlm)
    (fun ebad => piece5647 P ebab ebad ebaf ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebeh ebfg ebgh ebgk ebgm ebhi ebij ebik eram erbd erbf erbh erbm ercm erdf erdh erdj erdm erem erfh erhj erhk erjk erkl erlm))
theorem piece5669 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork0_11 P
    (fun eral => fork3_11 P
    (fun erdl => cyraldbfhjkm P eral eram erbd erbf erdl erfh erhj erjk erkm)
    (fun ebdl => piece5667 P ebab ebaj ebak ebbc ebbl ebcd ebck ebde ebdl ebef ebek ebfg ebgh ebgk ebgm ebhi ebij ebik eral eram erbd erbf erbh ercm erdf erdh erfh erfj erhj erjk erjm erkm))
    (fun ebal => cybajihgfedcbl P ebaj ebal ebbc ebbl ebcd ebde ebef ebfg ebgh ebhi ebij)
theorem piece5680 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbdfhklmgj P erbd erbj erdf erfh ergj ergm erhk erkl erlm)
    (fun ebgj => fork2_7 P
    (fun erch => cyrbdfjklmch P erbd erbh erch ercm erdf erfj erjk erkl erlm)
    (fun ebch => piece5678 P ebab ebaj ebak ebal ebbc ebcd ebch ebcj ebck ebcl ebde ebef ebek ebem ebfg ebgh ebgj ebgk ebhi ebij ebik eram erbd erbf erbh erbm ercm erdf erdh erfh erfj ergm erhj erim erjk erkl erlm))
theorem piece5696 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork0_11 P
    (fun eral => fork3_11 P
    (fun erdl => cyraldbfhjkm P eral eram erbd erbf erdl erfh erhj erjk erkm)
    (fun ebdl => piece5694 P ebab ebaj ebak ebbc ebbl ebcd ebck ebde ebdl ebef ebek ebem ebfg ebgh ebgk ebhi ebij ebik eral eram erbd erbf erbh ercm erdf erdh erfh erfj erhj erjk erjm erkm))
    (fun ebal => cybajihgfedcbl P ebaj ebal ebbc ebbl ebcd ebde ebef ebfg ebgh ebhi ebij)
theorem piece5713 (ebab : P.b 0 1) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyrafbdhjklm P eraf eram erbd erbf erdh erhj erjk erkl erlm)
    (fun ebaf => fork0_3 P
    (fun erad => cyradbfhjklm P erad eram erbd erbf erfh erhj erjk erkl erlm)
    (fun ebad => piece5711 P ebab ebad ebaf ebah ebaj ebal ebbc ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebek ebem ebfg ebgh ebgj ebgk ebhi ebij ebik ebim eram erbd erbf erbh erbm ercm erdf erdh erdj erdm erfh ergm erhj erhk erjk erkl erlm))
theorem piece5755 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyrafbdhjklm P eraf eram erbd erbf erdh erhj erjk erkl erlm)
    (fun ebaf => fork0_7 P
    (fun erah => cyrahbdfjklm P erah eram erbd erbh erdf erfj erjk erkl erlm)
    (fun ebah => piece5753 P ebab ebaf ebah ebaj ebal ebbc ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebek ebem ebfg ebfi ebgh ebgk ebgm ebhi ebij ebik eram erbd erbf erbh erbm ercm erdf erdh erdj erdm erfh erhj erhk erim erjk erkl erlm))
theorem piece5781 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfl : P.r 5 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbdfhkmlej P erbd erbj erdf erej erel erfh erhk erkm erlm)
    (fun ebej => fork1_4 P
    (fun erbe => cyrbeldfhjkm P erbe erbm erdf erdl erel erfh erhj erjk erkm)
    (fun ebbe => piece5779 P ebab ebad ebaf ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebef ebeh ebej ebem ebfg ebgh ebgk ebhi ebij ebik eram erbd erbf erbh erbm ercm erdf erdh erdj erdl erdm erel erfh erfl erhj erhk erjk erkl erkm erlm))
theorem piece5793 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_6 P
    (fun erdg => cyrbfhjkmdgl P erbf erbl erdg erdm erfh ergl erhj erjk erkm)
    (fun ebdg => fork1_6 P
    (fun erbg => cyrbgldfhjkm P erbg erbm erdf erdl erfh ergl erhj erjk erkm)
    (fun ebbg => piece5791 P ebab ebad ebaf ebah ebaj ebal ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebef ebek ebel ebem ebfg ebgh ebgj ebgk ebhi ebij ebik eram erbd erbf erbh erbm ercm erdf erdh erdj erdl erdm erfh erfj erfl ergl erhj erhk erjk erkl erkm erlm))
theorem piece5865 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbgjdfhklm P erbg erbm erdf erdj erfh ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfhjklmdg P erbf erbg erdg erdm erfh erhj erjk erkl erlm)
    (fun ebdg => piece5863 P ebab ebad ebaf ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebef ebek ebel ebem ebfg ebgh ebgj ebgk ebhi ebij ebik ebil eram erbd erbf erbg erbh erbj erbm ercm erdf erdh erdj erdm erfh erfj erfm erhj erhk erjk erkl erlm))
theorem piece5884 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork5_8 P
    (fun erfi => cyrbdhjklmfi P erbd erbi erdh erfi erfm erhj erjk erkl erlm)
    (fun ebfi => fork3_8 P
    (fun erdi => cyrbfhjklmdi P erbf erbi erdi erdm erfh erhj erjk erkl erlm)
    (fun ebdi => piece5882 P ebab ebad ebaf ebah ebaj ebbc ebbi ebcd ebcf ebch ebcj ebck ebcl ebde ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik ebil eram erbd erbf erbh erbi erbj erbm ercm erdf erdh erdj erdm erfh erfj erfm erhj erhk erjk erkl erlm))
theorem piece5923 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star1 P
    (fun erab _ => cyrabdfhjklm P erab eram erbd erdf erfh erhj erjk erkl erlm)
    (fun erbc ebbc => piece5919 P ebab ebad ebaf ebbc ebbe ebcd ebck ebcm ebde ebdg ebef ebeh ebfg ebgh ebgj ebhi ebij ebik eram erbc erbd erbf erbh erbm erdf erdh erdj erdl erdm erem erfh erfj ergm erhj erhk erjk erkl erkm erlm)
    (fun _ ebbd => cybabdckejihgf P ebab ebaf ebbd ebcd ebck ebej ebek ebfg ebgh ebhi ebij)
    (fun erbe _ => cyrbdfhjklme P erbd erbe erdf erem erfh erhj erjk erkl erlm)
    (fun _ ebbf => cybafbcdehgjik P ebaf ebak ebbc ebbf ebcd ebde ebeh ebgh ebgj ebij ebik)
    (fun erbg _ => cyrbdfhjklmg P erbd erbg erdf erfh ergm erhj erjk erkl erlm)
    (fun _ ebbh => cybabhefgjikcd P ebab ebad ebbh ebcd ebck ebef ebeh ebfg ebgj ebij ebik)
    (fun erbi _ => piece5922 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebck ebcm ebde ebdg ebef ebeh ebej ebek ebel ebfg ebgh ebgj ebhi ebij ebik eram erbd erbf erbh erbi erbm erdf erdh erdm erem erfh ergm erhj erjk erkl erlm)
    (fun _ ebbj => cybabjefghikcd P ebab ebad ebbj ebcd ebck ebef ebej ebfg ebgh ebhi ebik)
    (fun _ ebbk => cybabkcdejihgf P ebab ebaf ebbk ebcd ebck ebde ebej ebfg ebgh ebhi ebij)
    (fun _ ebbl => cybajihgfedcbl P ebaj ebal ebbc ebbl ebcd ebde ebef ebfg ebgh ebhi ebij)
    (fun _ ebbm => cybabmcdejihgf P ebab ebaf ebbm ebcd ebcm ebde ebej ebfg ebgh ebhi ebij)
theorem piece5965 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star1 P
    (fun erab _ => cyrabdfhjklm P erab eram erbd erdf erfh erhj erjk erkl erlm)
    (fun erbc ebbc => piece5952 P ebab ebad ebaf ebaj ebal ebbc ebbe ebcd ebck ebcm ebde ebef ebeh ebfg ebgh ebgk ebhi ebij ebik eram erbc erbd erbf erbh erbm erdf erdh erdj erdl erdm erem erfh erfj erhj erhk erim erjk erkl erkm erlm)
    (fun _ ebbd => cybabdckejihgf P ebab ebaf ebbd ebcd ebck ebej ebek ebfg ebgh ebhi ebij)
    (fun erbe _ => cyrbdfhjklme P erbd erbe erdf erem erfh erhj erjk erkl erlm)
    (fun _ ebbf => cybabfejihgkcd P ebab ebad ebbf ebcd ebck ebef ebej ebgh ebgk ebhi ebij)
    (fun erbg _ => piece5964 P ebab ebad ebaf ebah ebaj ebal ebbc ebbe ebcd ebck ebcm ebde ebef ebeh ebej ebek ebel ebfg ebgh ebgk ebhi ebij ebik eram erbd erbf erbg erbh erbm erdf erdh erdj erdm erem erfh erhj erhk erim erjk erkl erlm)
    (fun _ ebbh => cybabhejifgkcd P ebab ebad ebbh ebcd ebck ebeh ebej ebfg ebfi ebgk ebij)
    (fun erbi _ => cyrbdfhjklmi P erbd erbi erdf erfh erhj erim erjk erkl erlm)
    (fun _ ebbj => cybajbcdefghik P ebaj ebak ebbc ebbj ebcd ebde ebef ebfg ebgh ebhi ebik)
    (fun _ ebbk => cybabkcdejihgf P ebab ebaf ebbk ebcd ebck ebde ebej ebfg ebgh ebhi ebij)
    (fun _ ebbl => cybajihgfedcbl P ebaj ebal ebbc ebbl ebcd ebde ebef ebfg ebgh ebhi ebij)
    (fun _ ebbm => cybabmcdejihgf P ebab ebaf ebbm ebcd ebcm ebde ebej ebfg ebgh ebhi ebij)
theorem piece5991 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfl : P.r 5 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbdfhkmlcj P erbd erbj ercj ercl erdf erfh erhk erkm erlm)
    (fun ebcj => fork2_5 P
    (fun ercf => cyrbdhjkmlcf P erbd erbf ercf ercl erdh erhj erjk erkm erlm)
    (fun ebcf => piece5989 P ebab ebad ebaf ebaj ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebef ebeh ebej ebek ebfg ebgh ebgk ebhi ebij ebik eram erbd erbf erbh erbm ercl erdf erdh erdj erdl erdm erem erfh erfl erhj erhk erjk erkl erkm erlm))
theorem piece6005 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbdfhkmlgj P erbd erbj erdf erfh ergj ergl erhk erkm erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfhjkmdgl P erbf erbl erdg erdm erfh ergl erhj erjk erkm)
    (fun ebdg => piece6003 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebgh ebgj ebgk ebgm ebhi ebij ebik ebim eram erbd erbf erbh erbm erdf erdh erdj erdl erdm erem erfh erfj erfl ergl erhj erhk erjk erkl erkm erlm))
theorem piece6055 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbgjdfhklm P erbg erbm erdf erdj erfh ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfhjklmdg P erbf erbg erdg erdm erfh erhj erjk erkl erlm)
    (fun ebdg => piece6053 P ebab ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebgh ebgj ebgk ebgl ebhi ebij ebik ebil eram erbd erbf erbg erbh erbj erbm erdf erdh erdj erdm erem erfh erfj erfm erhj erhk erjk erkl erlm))
theorem piece6067 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork3_8 P
    (fun erdi => cyrbfhjklmdi P erbf erbi erdi erdm erfh erhj erjk erkl erlm)
    (fun ebdi => fork5_8 P
    (fun erfi => cyrbdhjklmfi P erbd erbi erdh erfi erfm erhj erjk erkl erlm)
    (fun ebfi => piece6065 P ebab ebad ebaf ebah ebaj ebak ebbc ebbe ebcd ebck ebcl ebcm ebde ebdi ebef ebeh ebej ebek ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik eram erbd erbf erbh erbi erbj erbm erdf erdh erdj erdm erem erfh erfj erfm erhj erhk erjk erkl erlm))
theorem piece6101 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyrafbdhjklm P eraf eram erbd erbf erdh erhj erjk erkl erlm)
    (fun ebaf => fork0_7 P
    (fun erah => cyrahbdfjklm P erah eram erbd erbh erdf erfj erjk erkl erlm)
    (fun ebah => piece6099 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbg ebcd ebck ebcm ebde ebdg ebdi ebef ebek ebem ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik eram erbd erbf erbh erbm erdf erdh erdj erdl erdm erfh erfj ergm erhj erhk erim erjk erkl erkm erlm))
theorem piece6136 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbdfjkmlch P erbd erbh erch ercl erdf erfj erjk erkm erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbdhjkmlcf P erbd erbf ercf ercl erdh erhj erjk erkm erlm)
    (fun ebcf => piece6134 P ebab ebad ebaf ebah ebaj ebal ebbc ebbg ebcd ebcf ebch ebcj ebck ebcm ebde ebdg ebef ebek ebem ebfg ebgh ebgj ebgk ebhi ebij ebik ebim eram erbd erbf erbh erbm ercl erdf erdh erdj erdl erdm erfh erfj erfl ergm erhj erhk erjk erkl erkm erlm))
theorem piece6151 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_7 P
    (fun ereh => cyrbdfjkmleh P erbd erbh erdf ereh erel erfj erjk erkm erlm)
    (fun ebeh => fork1_4 P
    (fun erbe => cyrbeldfhjkm P erbe erbm erdf erdl erel erfh erhj erjk erkm)
    (fun ebbe => piece6149 P ebab ebad ebaf ebah ebaj ebal ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebem ebfg ebgh ebgj ebgk ebhi ebij ebik ebim eram erbd erbf erbh erbm erdf erdh erdj erdl erdm erel erfh erfj erfl ergm erhj erhk erjk erkl erkm erlm))
theorem piece6173 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eram : P.r 0 12) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbchdfjklm P erbc erbm erch erdf erdh erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbcfdhjklm P erbc erbm ercf erdf erdh erhj erjk erkl erlm)
    (fun ebcf => piece6171 P ebab ebad ebaf ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebel ebfg ebgh ebgj ebgk ebhi ebij ebik ebil eram erbc erbd erbf erbh erbj erbm erdf erdh erdj erdm erfh erfj erfm ergm erhj erjk erkl erlm))
theorem piece6187 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbejdfhklm P erbe erbm erdf erdj erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbehdfjklm P erbe erbm erdf erdh ereh erfj erjk erkl erlm)
    (fun ebeh => piece6185 P ebab ebad ebaf ebah ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebeh ebej ebek ebel ebfg ebgh ebgj ebgk ebhi ebij ebik ebil eram erbd erbe erbf erbh erbj erbm erdf erdh erdj erdm erfh erfj erfm ergm erhj erhk erjk erkl erlm))
theorem piece6239 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_4 P
    (fun erbe => cyrbeldfhjkm P erbe erbm erdf erdl erel erfh erhj erjk erkm)
    (fun ebbe => fork4_9 P
    (fun erej => cyrbdfhkmlej P erbd erbj erdf erej erel erfh erhk erkm erlm)
    (fun ebej => piece6237 P ebab ebad ebaf ebah ebaj ebal ebbc ebbe ebcd ebck ebcl ebcm ebde ebef ebeh ebej ebek ebfg ebfi ebgh ebgk ebhi ebij ebik eram erbd erbf erbh erbm erdf erdh erdj erdl erdm erel erfh erfj erfl erhj erhk erim erjk erkl erkm erlm))
theorem piece6254 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_6 P
    (fun erbg => cyrbgldfhjkm P erbg erbm erdf erdl erfh ergl erhj erjk erkm)
    (fun ebbg => fork6_9 P
    (fun ergj => cyrbdfhkmlgj P erbd erbj erdf erfh ergj ergl erhk erkm erlm)
    (fun ebgj => piece6252 P ebab ebad ebaf ebah ebaj ebal ebbc ebbg ebcd ebck ebcl ebcm ebde ebdg ebef ebek ebel ebfg ebgh ebgj ebgk ebhi ebij ebik ebil eram erbd erbf erbh erbm erdf erdh erdj erdl erdm erfh erfj erfl ergl erhj erhk erim erjk erkl erkm erlm))
theorem piece6268 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eram : P.r 0 12) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbchdfjklm P erbc erbm erch erdf erdh erfj erjk erkl erlm)
    (fun ebch => fork2_9 P
    (fun ercj => cyrbcjdfhklm P erbc erbm ercj erdf erdj erfh erhk erkl erlm)
    (fun ebcj => piece6266 P ebab ebad ebaf ebah ebaj ebbc ebbi ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdi ebef ebek ebel ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik ebil eram erbc erbd erbf erbh erbj erbm erdf erdh erdj erdm erfh erfj erfm erhj erhk erim erjk erkl erlm))
theorem piece6280 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork4_7 P
    (fun ereh => cyrbehdfjklm P erbe erbm erdf erdh ereh erfj erjk erkl erlm)
    (fun ebeh => fork4_9 P
    (fun erej => cyrbejdfhklm P erbe erbm erdf erdj erej erfh erhk erkl erlm)
    (fun ebej => piece6278 P ebab ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebdi ebef ebeh ebej ebek ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik eram erbd erbe erbf erbh erbj erbm erdf erdh erdj erdm erfh erfj erfm erhj erhk erim erjk erkl erlm))
theorem piece6296 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork3_6 P
    (fun erdg => cyrbfhjklmdg P erbf erbg erdg erdm erfh erhj erjk erkl erlm)
    (fun ebdg => fork6_9 P
    (fun ergj => cyrbgjdfhklm P erbg erbm erdf erdj erfh ergj erhk erkl erlm)
    (fun ebgj => piece6294 P ebab ebad ebaf ebah ebaj ebbc ebbg ebcd ebck ebcl ebcm ebde ebdg ebef ebek ebel ebfg ebfi ebgh ebgj ebgk ebgl ebhi ebij ebik ebil eram erbd erbf erbg erbh erbj erbm erdf erdh erdj erdm erfh erfj erfm erhj erhk erim erjk erkl erlm))
theorem piece6342 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbdfhkmlej P erbd erbj erdf erej erel erfh erhk erkm erlm)
    (fun ebej => fork1_4 P
    (fun erbe => cyrbdfhjkmle P erbd erbe erdf erel erfh erhj erjk erkm erlm)
    (fun ebbe => piece6340 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebef ebeh ebej ebek ebfg ebgh ebgk ebhi ebij ebik eram erbd erbf erbh erbl erbm ercl erdf erdh erdj erdl erdm erel erfh erfm erhj erhk erjk erkl erkm erlm))
theorem piece6359 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_6 P
    (fun erdg => cyrbdglmkjhf P erbd erbf erdg erfh ergl erhj erjk erkm erlm)
    (fun ebdg => fork1_6 P
    (fun erbg => cyrbdfhjkmlg P erbd erbg erdf erfh ergl erhj erjk erkm erlm)
    (fun ebbg => piece6357 P ebab ebad ebaf ebah ebaj ebal ebbc ebbg ebcd ebcf ebch ebcj ebck ebcm ebde ebdg ebef ebek ebel ebfg ebgh ebgj ebgk ebhi ebij ebik eram erbd erbf erbh erbl erbm ercl erdf erdh erdj erdl erdm erfh erfj erfm ergl erhj erhk erjk erkl erkm erlm))
theorem piece6393 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbgjdfhklm P erbg erbm erdf erdj erfh ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfhjklmdg P erbf erbg erdg erdm erfh erhj erjk erkl erlm)
    (fun ebdg => piece6391 P ebab ebad ebaf ebah ebaj ebal ebbc ebbg ebcd ebcf ebch ebcj ebck ebcm ebde ebdg ebef ebek ebel ebfg ebgh ebgj ebgk ebhi ebij ebik ebil eram erbd erbf erbg erbh erbj erbl erbm ercl erdf erdh erdj erdl erdm erfh erfj erfl erfm erhj erhk erjk erkl erkm erlm))
theorem piece6406 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork5_8 P
    (fun erfi => cyrbdhjklmfi P erbd erbi erdh erfi erfm erhj erjk erkl erlm)
    (fun ebfi => fork3_8 P
    (fun erdi => cyrbfhjklmdi P erbf erbi erdi erdm erfh erhj erjk erkl erlm)
    (fun ebdi => piece6404 P ebab ebad ebaf ebah ebaj ebal ebbc ebbi ebcd ebcf ebch ebcj ebck ebcm ebde ebdi ebef ebek ebel ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik ebil eram erbd erbf erbh erbi erbj erbl erbm ercl erdf erdh erdj erdl erdm erfh erfj erfl erfm erhj erhk erjk erkl erkm erlm))
theorem piece6429 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbdfhkmlgj P erbd erbj erdf erfh ergj ergl erhk erkm erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbdglmkjhf P erbd erbf erdg erfh ergl erhj erjk erkm erlm)
    (fun ebdg => piece6427 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebck ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebgh ebgj ebgk ebgm ebhi ebij ebik ebim eram erbd erbf erbh erbl erbm erdf erdh erdj erdl erdm erel erfh erfj erfm ergl erhj erhk erjk erkl erkm erlm))
theorem piece6462 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbgjdfhklm P erbg erbm erdf erdj erfh ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfhjklmdg P erbf erbg erdg erdm erfh erhj erjk erkl erlm)
    (fun ebdg => piece6460 P ebab ebad ebaf ebah ebaj ebal ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebgh ebgj ebgk ebgl ebhi ebij ebik ebil eram erbd erbf erbg erbh erbj erbl erbm erdf erdh erdj erdl erdm erel erfh erfj erfl erfm erhj erhk erjk erkl erkm erlm))
theorem piece6473 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_8 P
    (fun erdi => cyrbfhjklmdi P erbf erbi erdi erdm erfh erhj erjk erkl erlm)
    (fun ebdi => fork5_8 P
    (fun erfi => cyrbdhjklmfi P erbd erbi erdh erfi erfm erhj erjk erkl erlm)
    (fun ebfi => piece6471 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebck ebcl ebcm ebde ebdi ebef ebeh ebej ebek ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik eram erbd erbf erbh erbi erbj erbl erbm erdf erdh erdj erdl erdm erel erfh erfj erfl erfm erhj erhk erjk erkl erkm erlm))
theorem piece6500 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eram : P.r 0 12) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbchdfjklm P erbc erbm erch erdf erdh erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbcfdhjklm P erbc erbm ercf erdf erdh erhj erjk erkl erlm)
    (fun ebcf => piece6498 P ebab ebad ebaf ebah ebaj ebal ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebel ebfg ebgh ebgj ebgk ebhi ebij ebik ebil eram erbc erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfl erfm ergl erhj erhk erjk erkl erkm erlm))
theorem piece6512 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbejdfhklm P erbe erbm erdf erdj erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbehdfjklm P erbe erbm erdf erdh ereh erfj erjk erkl erlm)
    (fun ebeh => piece6510 P ebab ebad ebaf ebah ebal ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebeh ebej ebek ebel ebfg ebgh ebgj ebgk ebhi ebij ebik ebil eram erbd erbe erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfl erfm ergl erhj erhk erjk erkl erkm erlm))
theorem piece6541 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eram : P.r 0 12) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbchdfjklm P erbc erbm erch erdf erdh erfj erjk erkl erlm)
    (fun ebch => fork2_9 P
    (fun ercj => cyrbcjdfhklm P erbc erbm ercj erdf erdj erfh erhk erkl erlm)
    (fun ebcj => piece6539 P ebab ebad ebaf ebah ebaj ebal ebbc ebbi ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik ebim eram erbc erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfl erfm erhj erhk eril erjk erkl erkm erlm))
theorem piece6552 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_7 P
    (fun ereh => cyrbehdfjklm P erbe erbm erdf erdh ereh erfj erjk erkl erlm)
    (fun ebeh => fork4_9 P
    (fun erej => cyrbejdfhklm P erbe erbm erdf erdj erej erfh erhk erkl erlm)
    (fun ebej => piece6550 P ebab ebad ebaf ebah ebaj ebal ebbc ebbe ebcd ebck ebcl ebcm ebde ebdi ebef ebeh ebej ebek ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik eram erbd erbe erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfl erfm erhj erhk eril erjk erkl erkm erlm))
theorem piece6565 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_6 P
    (fun erdg => cyrbfhjklmdg P erbf erbg erdg erdm erfh erhj erjk erkl erlm)
    (fun ebdg => fork6_9 P
    (fun ergj => cyrbgjdfhklm P erbg erbm erdf erdj erfh ergj erhk erkl erlm)
    (fun ebgj => piece6563 P ebab ebad ebaf ebah ebaj ebal ebbc ebbg ebcd ebck ebcl ebcm ebde ebdg ebef ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebgl ebhi ebij ebik ebim eram erbd erbf erbg erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfl erfm erhj erhk eril erjk erkl erkm erlm))
theorem piece6590 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eram : P.r 0 12) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbjedfhklm P erbj erbm erde erdf erej erfh erhk erkl erlm)
    (fun ebej => fork1_4 P
    (fun erbe => cyrbedfhjklm P erbe erbm erde erdf erfh erhj erjk erkl erlm)
    (fun ebbe => piece6588 P ebab ebad ebaf ebah ebaj ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebef ebeh ebej ebek ebfg ebgh ebgk ebgl ebhi ebij ebik ebil eram erbc erbf erbh erbj erbm erde erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erlm))
theorem piece6616 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eram : P.r 0 12) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork5_8 P
    (fun erfi => cyrbdifhjklm P erbd erbm erdi erfh erfi erhj erjk erkl erlm)
    (fun ebfi => fork1_8 P
    (fun erbi => cyrbidfhjklm P erbi erbm erdf erdi erfh erhj erjk erkl erlm)
    (fun ebbi => piece6614 P ebab ebad ebaf ebah ebaj ebbc ebbi ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdi ebef ebek ebel ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik ebil eram erbc erbf erbh erbj erbm erdf erdh erdi erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erlm))
theorem piece6634 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eram : P.r 0 12) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbjcdfhklm P erbj erbm ercd ercj erdf erfh erhk erkl erlm)
    (fun ebcj => fork2_5 P
    (fun ercf => cyrbfcdhjklm P erbf erbm ercd ercf erdh erhj erjk erkl erlm)
    (fun ebcf => piece6632 P ebab ebad ebaf ebah ebaj ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebef ebeh ebej ebek ebfg ebgh ebgk ebgl ebhi ebij ebik ebil eram erbe erbf erbh erbj erbm ercd erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erlm))
theorem piece6675 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eram : P.r 0 12) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbjedfhklm P erbj erbm erde erdf erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhedfjklm P erbh erbm erde erdf ereh erfj erjk erkl erlm)
    (fun ebeh => piece6673 P ebab ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebgh ebgj ebgk ebhi ebij ebik ebil eram erbf erbg erbh erbj erbm erde erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erlm))
theorem piece6705 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eram : P.r 0 12) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbhcdfjklm P erbh erbm ercd erch erdf erfj erjk erkl erlm)
    (fun ebch => fork2_9 P
    (fun ercj => cyrbjcdfhklm P erbj erbm ercd ercj erdf erfh erhk erkl erlm)
    (fun ebcj => piece6703 P ebab ebad ebaf ebah ebaj ebbc ebbi ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdi ebef ebek ebel ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik ebil eram erbf erbh erbi erbj erbm ercd erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erlm))
theorem piece6716 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork4_7 P
    (fun ereh => cyrbhedfjklm P erbh erbm erde erdf ereh erfj erjk erkl erlm)
    (fun ebeh => fork4_9 P
    (fun erej => cyrbjedfhklm P erbj erbm erde erdf erej erfh erhk erkl erlm)
    (fun ebej => piece6714 P ebab ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebdi ebef ebeh ebej ebek ebel ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik eram erbf erbh erbi erbj erbm erde erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erlm))
theorem piece6729 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eram : P.r 0 12) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork1_6 P
    (fun erbg => cyrbgdfhjklm P erbg erbm erdf erdg erfh erhj erjk erkl erlm)
    (fun ebbg => fork6_9 P
    (fun ergj => cyrbjgdfhklm P erbj erbm erdf erdg erfh ergj erhk erkl erlm)
    (fun ebgj => piece6727 P ebab ebad ebaf ebah ebaj ebbc ebbg ebcd ebck ebcl ebcm ebde ebdg ebef ebek ebel ebfg ebfi ebgh ebgj ebgk ebgl ebhi ebij ebik ebil eram erbf erbh erbi erbj erbm erdf erdg erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erlm))
theorem piece6785 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjl : P.b 9 11) (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbk : P.r 1 10) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (eril : P.r 8 11) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork3_8 P
    (fun erdi => cyralidjhfbm P eral eram erbf erbm erdi erdj erfh erhj eril)
    (fun ebdi => fork3_6 P
    (fun erdg => cyralgdjhfbm P eral eram erbf erbm erdg erdj erfh ergl erhj)
    (fun ebdg => piece6783 P ebab ebaj ebak ebbc ebbe ebbl ebcd ebcf ebch ebcj ebck ebcm ebde ebdg ebdi ebef ebeh ebej ebfg ebfi ebfl ebgh ebgj ebhi ebhl ebij ebik ebjl eral eram erbd erbf erbk erdf erdh erdm erfh erfj erfm erhj erhk erhm erjk erjm erkm))
theorem piece6824 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork1_4 P
    (fun erbe => cyrbdfhjklme P erbd erbe erdf erem erfh erhj erjk erkl erlm)
    (fun ebbe => fork3_6 P
    (fun erdg => cyrbdgmlkjhf P erbd erbf erdg erfh ergm erhj erjk erkl erlm)
    (fun ebdg => piece6822 P ebab ebaj ebak ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebef ebeh ebej ebek ebel ebfg ebgh ebgj ebhi ebij ebik erbd erbf erbh erbm ercm erdf erdh erdm erem erfh erfm ergm erhj erjk erkl erlm))
theorem piece6872 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork5_8 P
    (fun erfi => cyrbdhjklmif P erbd erbf erdh erfi erhj erim erjk erkl erlm)
    (fun ebfi => fork3_8 P
    (fun erdi => cyrbdimlkjhf P erbd erbf erdi erfh erhj erim erjk erkl erlm)
    (fun ebdi => piece6870 P ebab ebaj ebak ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebdi ebef ebeh ebej ebek ebel ebfg ebfi ebgh ebgk ebhi ebij ebik erbd erbf erbh erbm ercm erdf erdh erdj erdl erdm erem erfh erhj erhk erim erjk erkl erkm erlm))
theorem piece6897 (ebab : P.b 0 1) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfl : P.r 5 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyrafbdhjkml P eraf eral erbd erbf erdh erhj erjk erkm erlm)
    (fun ebaf => fork0_3 P
    (fun erad => cyradbfhjkml P erad eral erbd erbf erfh erhj erjk erkm erlm)
    (fun ebad => piece6895 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebeh ebej ebek ebfg ebgh ebgk ebgm ebhi ebij ebik eral erbd erbf erbh erbm ercm erdf erdh erdj erdl erdm erem erfh erfl erhj erhk erjk erkl erkm erlm))
theorem piece6912 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbdfhkmlgj P erbd erbj erdf erfh ergj ergl erhk erkm erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfhjkmdgl P erbf erbl erdg erdm erfh ergl erhj erjk erkm)
    (fun ebdg => piece6910 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebef ebeh ebej ebek ebfg ebgh ebgj ebgk ebgm ebhi ebij ebik ebim erbd erbf erbh erbm ercm erdf erdh erdl erdm erem erfh erfl erfm ergl erhj erjk erkl erkm erlm))
theorem piece6924 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork5_8 P
    (fun erfi => cyrbdhjkmfil P erbd erbl erdh erfi erfm erhj eril erjk erkm)
    (fun ebfi => fork3_8 P
    (fun erdi => cyrbfhjkmdil P erbf erbl erdi erdm erfh erhj eril erjk erkm)
    (fun ebdi => piece6922 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebdi ebef ebeh ebej ebek ebel ebfg ebfi ebgh ebgk ebhi ebij ebik erbd erbf erbh erbm ercm erdf erdh erdj erdl erdm erem erfh erfl erhj erhk eril erjk erkl erkm erlm))
theorem piece6967 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbgjdfhklm P erbg erbm erdf erdj erfh ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfhjklmdg P erbf erbg erdg erdm erfh erhj erjk erkl erlm)
    (fun ebdg => piece6965 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebef ebeh ebej ebek ebfg ebgh ebgj ebgk ebgl ebhi ebij ebik ebil erbd erbf erbg erbh erbj erbm ercm erdf erdh erdj erdm erem erfh erfj erfm erhj erjk erkl erlm))
theorem piece6980 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork5_8 P
    (fun erfi => cyrbdhjklmfi P erbd erbi erdh erfi erfm erhj erjk erkl erlm)
    (fun ebfi => fork3_8 P
    (fun erdi => cyrbfhjklmdi P erbf erbi erdi erdm erfh erhj erjk erkl erlm)
    (fun ebdi => piece6978 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebck ebcl ebde ebdi ebef ebeh ebej ebek ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik ebil erbd erbf erbh erbi erbj erbm ercm erdf erdh erdj erdm erem erfh erfj erfm erhj erhk erjk erkl erlm))
theorem piece7009 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork0_11 P
    (fun eral => fork2_11 P
    (fun ercl => piece7007 P ebab ebaj ebak ebbc ebbl ebcd ebck ebde ebef ebek ebfg ebgh ebgk ebgm ebhi ebij ebik eral erbd erbf erbh ercl ercm erdf erdh erem erfh erfj erhj erjk erjm erkm)
    (fun ebcl => cybablcdefghij P ebab ebaj ebbl ebcd ebcl ebde ebef ebfg ebgh ebhi ebij))
    (fun ebal => cybajihgfedcbl P ebaj ebal ebbc ebbl ebcd ebde ebef ebfg ebgh ebhi ebij)
theorem piece7029 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star1 P
    (fun erab ebab => piece7020 P ebab ebaj ebam ebbc ebbg ebcd ebcf ebck ebdg ebdi ebef ebek ebem ebfg ebfi ebgh ebgk ebhi ebij ebik erab erbd erbf erbh erbm ercm erdf erdh erdl erdm erfh erfj ergm erhj erim erjk erkl erkm erlm)
    (fun erbc _ => cyrbcmlkjhfd P erbc erbd ercm erdf erfh erhj erjk erkl erlm)
    (fun _ ebbd => cybabdefgkihcj P ebab ebaj ebbd ebch ebcj ebde ebef ebfg ebgk ebhi ebik)
    (fun erbe ebbe => fork4_11 P
    (fun erel => cyrbeldfhjkm P erbe erbm erdf erdl erel erfh erhj erjk erkm)
    (fun ebel => piece7025 P ebab ebaj ebak ebam ebbc ebbe ebcd ebcf ebch ebde ebdg ebef ebek ebel ebfg ebfi ebgh ebgj ebhi ebij ebik erbd erbe erbf erbh erbm ercm erdf erdh erdj erdm erfh erfj ergm erhj erhk erim erjk erkl erlm))
    (fun _ ebbf => cybabfedgkihcj P ebab ebaj ebbf ebch ebcj ebde ebdg ebef ebgk ebhi ebik)
    (fun erbg _ => cyrbdfhjklmg P erbd erbg erdf erfh ergm erhj erjk erkl erlm)
    (fun _ ebbh => cybabhckifedgj P ebab ebaj ebbh ebch ebck ebde ebdg ebef ebfi ebgj ebik)
    (fun erbi _ => cyrbdfhjklmi P erbd erbi erdf erfh erhj erim erjk erkl erlm)
    (fun _ ebbj => cybabjchifgdek P ebab ebak ebbj ebch ebcj ebde ebdg ebek ebfg ebfi ebhi)
    (fun _ ebbk => cybabkedghifcj P ebab ebaj ebbk ebcf ebcj ebde ebdg ebek ebfi ebgh ebhi)
    (fun _ ebbl => cybablchifedgj P ebab ebaj ebbl ebch ebcl ebde ebdg ebef ebfi ebgj ebhi)
    (fun _ ebbm => cybajghifedcbm P ebaj ebam ebbc ebbm ebcd ebde ebef ebfi ebgh ebgj ebhi)
theorem piece7065 (ebab : P.b 0 1) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyrafbdhjkml P eraf eral erbd erbf erdh erhj erjk erkm erlm)
    (fun ebaf => fork0_3 P
    (fun erad => cyradbfhjkml P erad eral erbd erbf erfh erhj erjk erkm erlm)
    (fun ebad => piece7063 P ebab ebad ebaf ebah ebaj ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebef ebek ebem ebfg ebgh ebgj ebgk ebhi ebij ebik ebim eral erbd erbf erbh erbm ercm erdf erdh erdj erdl erdm erfh erfj erfl ergm erhj erhk erjk erkl erkm erlm))
theorem piece7080 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_7 P
    (fun ereh => cyrbdfjkmleh P erbd erbh erdf ereh erel erfj erjk erkm erlm)
    (fun ebeh => fork1_4 P
    (fun erbe => cyrbeldfhjkm P erbe erbm erdf erdl erel erfh erhj erjk erkm)
    (fun ebbe => piece7078 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebef ebeh ebej ebek ebem ebfg ebgh ebgj ebgk ebhi ebij ebik ebim erbd erbf erbh erbm ercm erdf erdh erdl erdm erel erfh erfl erfm ergm erhj erjk erkl erkm erlm))
theorem piece7108 (ebab : P.b 0 1) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyrabmlkjhdf P erab eraf erbm erdf erdh erhj erjk erkl erlm)
    (fun ebaf => fork0_3 P
    (fun erad => cyrabmlkjhfd P erab erad erbm erdf erfh erhj erjk erkl erlm)
    (fun ebad => piece7106 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebef ebek ebel ebfg ebgh ebgj ebgk ebhi ebij ebik ebil erab erbd erbf erbh erbj erbm ercm erdf erdh erdj erdm erfh erfj erfm ergm erhj erhk erjk erkl erlm))
theorem piece7120 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbejdfhklm P erbe erbm erdf erdj erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbehdfjklm P erbe erbm erdf erdh ereh erfj erjk erkl erlm)
    (fun ebeh => piece7118 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebef ebeh ebej ebek ebel ebfg ebgh ebgj ebgk ebhi ebij ebik ebil erbd erbe erbf erbh erbj erbm ercm erdf erdh erdj erdm erfh erfj erfm ergm erhj erjk erkl erlm))
theorem piece7132 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork3_8 P
    (fun erdi => cyrbfhjklmdi P erbf erbi erdi erdm erfh erhj erjk erkl erlm)
    (fun ebdi => fork5_8 P
    (fun erfi => cyrbdhjklmfi P erbd erbi erdh erfi erfm erhj erjk erkl erlm)
    (fun ebfi => piece7130 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebdi ebef ebek ebel ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik ebil erbd erbf erbh erbi erbj erbm ercm erdf erdh erdj erdm erfh erfj erfm ergm erhj erhk erjk erkl erlm))
theorem piece7160 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork0_11 P
    (fun eral => fork2_11 P
    (fun ercl => piece7158 P ebab ebaj ebak ebbc ebbl ebcd ebck ebde ebef ebek ebem ebfg ebgh ebgk ebhi ebij ebik eral erbd erbf erbh ercl ercm erdf erdh erfh erfj ergm erhj erjk erjm erkm)
    (fun ebcl => cybablcdefghij P ebab ebaj ebbl ebcd ebcl ebde ebef ebfg ebgh ebhi ebij))
    (fun ebal => cybajihgfedcbl P ebaj ebal ebbc ebbl ebcd ebde ebef ebfg ebgh ebhi ebij)
theorem piece7189 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_7 P
    (fun ereh => cyrbdfjkmleh P erbd erbh erdf ereh erel erfj erjk erkm erlm)
    (fun ebeh => fork1_4 P
    (fun erbe => cyrbeldfhjkm P erbe erbm erdf erdl erel erfh erhj erjk erkm)
    (fun ebbe => piece7187 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdi ebef ebeh ebej ebek ebfg ebfi ebgh ebgk ebhi ebij ebik erbd erbf erbh erbm ercm erdf erdh erdj erdl erdm erel erfh erfl erhj erhk erim erjk erkl erkm erlm))
theorem piece7203 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_6 P
    (fun erbg => cyrbgldfhjkm P erbg erbm erdf erdl erfh ergl erhj erjk erkm)
    (fun ebbg => fork3_6 P
    (fun erdg => cyrbfhjkmdgl P erbf erbl erdg erdm erfh ergl erhj erjk erkm)
    (fun ebdg => piece7201 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebde ebdg ebef ebek ebel ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik ebil erbd erbf erbh erbm ercm erdf erdh erdj erdl erdm erfh erfj erfl ergl erhj erhk erim erjk erkl erkm erlm))
theorem piece7221 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyrabmlkjfdh P erab erah erbm erdf erdh erfj erjk erkl erlm)
    (fun ebah => fork0_3 P
    (fun erad => cyrabmlkjhfd P erab erad erbm erdf erfh erhj erjk erkl erlm)
    (fun ebad => piece7219 P ebab ebad ebaf ebah ebaj ebak ebal ebam ebbc ebbi ebcd ebcf ebch ebcj ebck ebcl ebde ebdi ebef ebek ebel ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik ebil erab erbd erbf erbh erbj erbm ercm erdf erdh erdj erdm erfh erfj erfm erhj erhk erim erjk erkl erlm))
theorem piece7232 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbejdfhklm P erbe erbm erdf erdj erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbehdfjklm P erbe erbm erdf erdh ereh erfj erjk erkl erlm)
    (fun ebeh => piece7230 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebck ebcl ebde ebdi ebef ebeh ebej ebek ebel ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik erbd erbe erbf erbh erbj erbm ercm erdf erdh erdj erdm erfh erfj erfm erhj erhk erim erjk erkl erlm))
theorem piece7245 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbgjdfhklm P erbg erbm erdf erdj erfh ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfhjklmdg P erbf erbg erdg erdm erfh erhj erjk erkl erlm)
    (fun ebdg => piece7243 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebdi ebef ebek ebel ebfg ebfi ebgh ebgj ebgk ebgl ebhi ebij ebik ebil erbd erbf erbg erbh erbj erbm ercm erdf erdh erdj erdm erfh erfj erfm erhj erhk erim erjk erkl erlm))
theorem piece7273 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork0_11 P
    (fun eral => fork2_11 P
    (fun ercl => piece7271 P ebab ebaj ebak ebbc ebbl ebcd ebck ebde ebef ebek ebem ebfg ebgh ebgk ebhi ebij ebik eral erbd erbf erbh ercl ercm erdf erdh erfh erfj erhj erim erjk erjm erkm)
    (fun ebcl => cybablcdefghij P ebab ebaj ebbl ebcd ebcl ebde ebef ebfg ebgh ebhi ebij))
    (fun ebal => cybajihgfedcbl P ebaj ebal ebbc ebbl ebcd ebde ebef ebfg ebgh ebhi ebij)
theorem piece7285 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbdfhkmlej P erbd erbj erdf erej erel erfh erhk erkm erlm)
    (fun ebej => fork1_4 P
    (fun erbe => cyrbdfhjkmle P erbd erbe erdf erel erfh erhj erjk erkm erlm)
    (fun ebbe => piece7283 P ebab ebad ebaf ebaj ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebeh ebej ebek ebem ebfg ebgh ebgk ebhi ebij ebik eral erbd erbf erbh erbl erbm ercm erdf erdh erdj erdl erdm erel erfh erfm erhj erhk erjk erkl erkm erlm))
theorem piece7296 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_6 P
    (fun erdg => cyrbdglmkjhf P erbd erbf erdg erfh ergl erhj erjk erkm erlm)
    (fun ebdg => fork1_6 P
    (fun erbg => cyrbdfhjkmlg P erbd erbg erdf erfh ergl erhj erjk erkm erlm)
    (fun ebbg => piece7294 P ebab ebad ebaf ebah ebaj ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebef ebek ebel ebem ebfg ebgh ebgj ebgk ebhi ebij ebik eral erbd erbf erbh erbl erbm ercm erdf erdh erdj erdl erdm erfh erfj erfm ergl erhj erhk erjk erkl erkm erlm))
theorem piece7326 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbgjdfhklm P erbg erbm erdf erdj erfh ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfhjklmdg P erbf erbg erdg erdm erfh erhj erjk erkl erlm)
    (fun ebdg => piece7324 P ebab ebad ebaf ebah ebaj ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebef ebek ebel ebem ebfg ebgh ebgj ebgk ebhi ebij ebik ebil eral erbd erbf erbg erbh erbj erbl erbm ercm erdf erdh erdj erdl erdm erfh erfj erfl erfm erhj erhk erjk erkl erkm erlm))
theorem piece7338 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork5_8 P
    (fun erfi => cyrbdhjklmfi P erbd erbi erdh erfi erfm erhj erjk erkl erlm)
    (fun ebfi => fork3_8 P
    (fun erdi => cyrbfhjklmdi P erbf erbi erdi erdm erfh erhj erjk erkl erlm)
    (fun ebdi => piece7336 P ebab ebad ebaf ebah ebaj ebam ebbc ebbi ebcd ebcf ebch ebcj ebck ebcl ebde ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik ebil eral erbd erbf erbh erbi erbj erbl erbm ercm erdf erdh erdj erdl erdm erfh erfj erfl erfm erhj erhk erjk erkl erkm erlm))
theorem piece7363 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbdfhkmlgj P erbd erbj erdf erfh ergj ergl erhk erkm erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbdglmkjhf P erbd erbf erdg erfh ergl erhj erjk erkm erlm)
    (fun ebdg => piece7361 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebef ebeh ebej ebek ebem ebfg ebgh ebgj ebgk ebgm ebhi ebij ebik ebim erbd erbf erbh erbl erbm ercm erdf erdh erdl erdm erel erfh erfm ergl erhj erjk erkl erkm erlm))
theorem piece7376 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork5_8 P
    (fun erfi => cyrbdhjkmlif P erbd erbf erdh erfi erhj eril erjk erkm erlm)
    (fun ebfi => fork3_8 P
    (fun erdi => cyrbdilmkjhf P erbd erbf erdi erfh erhj eril erjk erkm erlm)
    (fun ebdi => piece7374 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdi ebef ebeh ebej ebek ebem ebfg ebfi ebgh ebgk ebhi ebij ebik erbd erbf erbh erbl erbm ercm erdf erdh erdj erdl erdm erel erfh erfm erhj erhk eril erjk erkl erkm erlm))
theorem piece7396 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbgjdfhklm P erbg erbm erdf erdj erfh ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfhjklmdg P erbf erbg erdg erdm erfh erhj erjk erkl erlm)
    (fun ebdg => piece7394 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebef ebeh ebej ebek ebem ebfg ebgh ebgj ebgk ebgl ebhi ebij ebik ebil erbd erbf erbg erbh erbj erbl erbm ercm erdf erdh erdj erdl erdm erel erfh erfj erfl erfm erhj erjk erkl erkm erlm))
theorem piece7407 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork5_8 P
    (fun erfi => cyrbdhjklmfi P erbd erbi erdh erfi erfm erhj erjk erkl erlm)
    (fun ebfi => fork3_8 P
    (fun erdi => cyrbfhjklmdi P erbf erbi erdi erdm erfh erhj erjk erkl erlm)
    (fun ebdi => piece7405 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdi ebef ebeh ebej ebek ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik ebil erbd erbf erbh erbi erbj erbl erbm ercm erdf erdh erdj erdl erdm erel erfh erfj erfl erfm erhj erhk erjk erkl erkm erlm))
theorem piece7440 (ebab : P.b 0 1) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyrabmlkjhdf P erab eraf erbm erdf erdh erhj erjk erkl erlm)
    (fun ebaf => fork0_3 P
    (fun erad => cyrabmlkjhfd P erab erad erbm erdf erfh erhj erjk erkl erlm)
    (fun ebad => piece7438 P ebab ebad ebaf ebah ebaj ebak ebal ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebef ebek ebel ebem ebfg ebgh ebgj ebgk ebhi ebij ebik ebil erab erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdl erdm erfh erfj erfl erfm ergl erhj erhk erjk erkl erkm erlm))
theorem piece7451 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbejdfhklm P erbe erbm erdf erdj erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbehdfjklm P erbe erbm erdf erdh ereh erfj erjk erkl erlm)
    (fun ebeh => piece7449 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebef ebeh ebej ebek ebel ebem ebfg ebgh ebgj ebgk ebhi ebij ebik ebil erbd erbe erbf erbh erbj erbl erbm ercm erdf erdh erdj erdl erdm erfh erfj erfl erfm ergl erhj erjk erkl erkm erlm))
theorem piece7463 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_8 P
    (fun erdi => cyrbfhjklmdi P erbf erbi erdi erdm erfh erhj erjk erkl erlm)
    (fun ebdi => fork5_8 P
    (fun erfi => cyrbdhjklmfi P erbd erbi erdh erfi erfm erhj erjk erkl erlm)
    (fun ebfi => piece7461 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik ebil erbd erbf erbh erbi erbj erbl erbm ercm erdf erdh erdj erdl erdm erfh erfj erfl erfm ergl erhj erhk erjk erkl erkm erlm))
theorem piece7480 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyrabmlkjfdh P erab erah erbm erdf erdh erfj erjk erkl erlm)
    (fun ebah => fork0_3 P
    (fun erad => cyrabmlkjhfd P erab erad erbm erdf erfh erhj erjk erkl erlm)
    (fun ebad => piece7478 P ebab ebad ebaf ebah ebaj ebak ebal ebam ebbc ebbi ebcd ebcf ebch ebcj ebck ebcl ebde ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik ebim erab erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdl erdm erfh erfj erfl erfm erhj erhk eril erjk erkl erkm erlm))
theorem piece7491 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbejdfhklm P erbe erbm erdf erdj erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbehdfjklm P erbe erbm erdf erdh ereh erfj erjk erkl erlm)
    (fun ebeh => piece7489 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebck ebde ebdi ebef ebeh ebej ebek ebel ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik erbd erbe erbf erbh erbj erbl erbm ercm erdf erdh erdj erdl erdm erfh erfj erfl erfm erhj erhk eril erjk erkl erkm erlm))
theorem piece7503 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbgjdfhklm P erbg erbm erdf erdj erfh ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfhjklmdg P erbf erbg erdg erdm erfh erhj erjk erkl erlm)
    (fun ebdg => piece7501 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebgl ebhi ebij ebik ebim erbd erbf erbg erbh erbj erbl erbm ercm erdf erdh erdj erdl erdm erfh erfj erfl erfm erhj erhk eril erjk erkl erkm erlm))
theorem piece7536 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbjedfhklm P erbj erbm erde erdf erej erfh erhk erkl erlm)
    (fun ebej => fork1_4 P
    (fun erbe => cyrbedfhjklm P erbe erbm erde erdf erfh erhj erjk erkl erlm)
    (fun ebbe => piece7534 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebeh ebej ebek ebel ebem ebfg ebgh ebgk ebgl ebhi ebij ebik ebil erab erbf erbh erbj erbm ercm erde erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erlm))
theorem piece7569 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork5_8 P
    (fun erfi => cyrbdifhjklm P erbd erbm erdi erfh erfi erhj erjk erkl erlm)
    (fun ebfi => fork1_8 P
    (fun erbi => cyrbidfhjklm P erbi erbm erdf erdi erfh erhj erjk erkl erlm)
    (fun ebbi => piece7567 P ebab ebad ebaf ebah ebaj ebak ebal ebam ebbc ebbi ebcd ebcf ebch ebcj ebck ebcl ebde ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik erab erbf erbh erbj erbm ercm erdf erdh erdi erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erlm))
theorem piece7587 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erad : P.r 0 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebaf => piece7585 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebeh ebej ebek ebel ebem ebfg ebgh ebgk ebgl ebhi ebij ebik ebil erad erbe erbf erbh erbj erbm ercm erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erlm))
theorem piece7631 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork1_4 P
    (fun erbe => cyrbedfhjklm P erbe erbm erde erdf erfh erhj erjk erkl erlm)
    (fun ebbe => fork4_7 P
    (fun ereh => cyrbhedfjklm P erbh erbm erde erdf ereh erfj erjk erkl erlm)
    (fun ebeh => piece7629 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebef ebeh ebej ebek ebel ebfg ebgh ebgj ebgk ebhi ebij ebik ebil erbf erbg erbh erbj erbm ercm erde erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erlm))
theorem piece7659 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebaf => fork0_7 P
    (fun erah => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebah => piece7657 P ebab ebad ebaf ebah ebaj ebak ebal ebam ebbc ebbi ebcd ebcf ebch ebcj ebck ebcl ebde ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik erad erbf erbh erbi erbj erbm ercm erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erlm))
theorem piece7670 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbjedfhklm P erbj erbm erde erdf erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhedfjklm P erbh erbm erde erdf ereh erfj erjk erkl erlm)
    (fun ebeh => piece7668 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebdi ebef ebeh ebej ebek ebel ebem ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik erbf erbh erbi erbj erbm ercm erde erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erlm))
theorem piece7683 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork1_6 P
    (fun erbg => cyrbgdfhjklm P erbg erbm erdf erdg erfh erhj erjk erkl erlm)
    (fun ebbg => fork6_9 P
    (fun ergj => cyrbjgdfhklm P erbj erbm erdf erdg erfh ergj erhk erkl erlm)
    (fun ebgj => piece7681 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebdi ebef ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik ebil erbf erbh erbi erbj erbm ercm erdf erdg erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erlm))
theorem piece7739 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjl : P.b 9 11) (ebkl : P.b 10 11) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erdm : P.r 3 12) (ereg : P.r 4 6) (erei : P.r 4 8) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork0_8 P
    (fun erai => fork0_7 P
    (fun erah => cyrahbmclgei P erah erai erbh erbm ercl ercm ereg erei ergl)
    (fun ebah => piece7736 P ebab ebad ebah ebaj ebak ebbc ebbe ebbl ebcd ebck ebde ebdg ebef ebeh ebej ebfg ebfi ebgh ebgj ebhi ebhl ebij ebik ebjl ebkl erai eral erbd erbf erbk erbm ercl ercm erdf erdh erdk erdm ereg erei erfh erfj erfk erhj erhk eril erjk erjm erkm))
    (fun ebai => cybabcdejlhgfi P ebab ebai ebbc ebcd ebde ebej ebfg ebfi ebgh ebhl ebjl)
theorem piece7782 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star1 P
    (fun erab _ => piece7772 P ebaj ebak ebam ebbc ebbe ebcd ebck ebde ebdg ebef ebeh ebej ebek ebel ebfg ebgh ebgj ebhi ebij ebik erab erbd erbf erbh erbm erdf erdh erdl erdm erem erfh erfj ergm erhj erim erjk erkl erkm erlm)
    (fun erbc _ => fork2_9 P
    (fun ercj => cyrbcjdfhklm P erbc erbm ercj erdf erdj erfh erhk erkl erlm)
    (fun ebcj => piece7776 P ebab ebaj ebak ebam ebbe ebcd ebcj ebck ebde ebdg ebef ebeh ebej ebel ebfg ebfi ebgh ebgj ebhi ebij ebik erbc erbd erbf erbh erbm erdf erdh erdm erem erfh erfj ergm erhj erim erjk erkl erlm))
    (fun _ ebbd => cybabdckghifej P ebab ebaj ebbd ebcd ebck ebef ebej ebfi ebgh ebgk ebhi)
    (fun erbe _ => cyrbdfhjklme P erbd erbe erdf erem erfh erhj erjk erkl erlm)
    (fun _ ebbf => cybabfehikcdgj P ebab ebaj ebbf ebcd ebck ebdg ebef ebeh ebgj ebhi ebik)
    (fun erbg _ => cyrbdfhjklmg P erbd erbg erdf erfh ergm erhj erjk erkl erlm)
    (fun _ ebbh => cybabhefikcdgj P ebab ebaj ebbh ebcd ebck ebdg ebef ebeh ebfi ebgj ebik)
    (fun erbi _ => cyrbdfhjklmi P erbd erbi erdf erfh erhj erim erjk erkl erlm)
    (fun _ ebbj => cybajbcdefihgk P ebaj ebak ebbc ebbj ebcd ebde ebef ebfi ebgh ebgk ebhi)
    (fun _ ebbk => cybabkcdghifej P ebab ebaj ebbk ebcd ebck ebdg ebef ebej ebfi ebgh ebhi)
    (fun _ ebbl => cybablefikcdgj P ebab ebaj ebbl ebcd ebck ebdg ebef ebel ebfi ebgj ebik)
    (fun _ ebbm => cybajehifgdcbm P ebaj ebam ebbc ebbm ebcd ebdg ebeh ebej ebfg ebfi ebhi)
theorem piece7819 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star1 P
    (fun erab _ => cyrabdfhjkml P erab eral erbd erdf erfh erhj erjk erkm erlm)
    (fun erbc ebbc => piece7809 P ebab ebad ebaf ebam ebbc ebbe ebcd ebck ebde ebdg ebef ebeh ebfg ebgh ebgj ebhi ebij ebik eral erbc erbd erbf erbh erbm erdf erdh erdj erdl erdm erem erfh erfj erfl ergm erhj erhk erjk erkl erkm erlm)
    (fun _ ebbd => cybabdckefgjih P ebab ebah ebbd ebcd ebck ebef ebek ebfg ebgj ebhi ebij)
    (fun erbe _ => cyrbdfhjklme P erbd erbe erdf erem erfh erhj erjk erkl erlm)
    (fun _ ebbf => cybafbcdehgjik P ebaf ebak ebbc ebbf ebcd ebde ebeh ebgh ebgj ebij ebik)
    (fun erbg _ => cyrbdfhjklmg P erbd erbg erdf erfh ergm erhj erjk erkl erlm)
    (fun _ ebbh => cybabhedckgjim P ebab ebam ebbh ebcd ebck ebde ebeh ebgj ebgk ebij ebim)
    (fun erbi _ => fork5_8 P
    (fun erfi => cyrbdhjklmfi P erbd erbi erdh erfi erfm erhj erjk erkl erlm)
    (fun ebfi => piece7815 P ebad ebaf ebah ebaj ebak ebam ebbc ebbe ebcd ebck ebde ebdg ebef ebeh ebej ebek ebel ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik eral erbd erbf erbh erbi erbm erdf erdh erdl erdm erem erfh erfl ergm erhj erjk erkl erkm erlm))
    (fun _ ebbj => cybabjedckghim P ebab ebam ebbj ebcd ebck ebde ebej ebgh ebgk ebhi ebim)
    (fun _ ebbk => cybabkcdefgjih P ebab ebah ebbk ebcd ebck ebde ebef ebfg ebgj ebhi ebij)
    (fun _ ebbl => cybabledckghij P ebab ebaj ebbl ebcd ebck ebde ebel ebgh ebgk ebhi ebij)
    (fun _ ebbm => cybahijgfedcbm P ebah ebam ebbc ebbm ebcd ebde ebef ebfg ebgj ebhi ebij)
theorem piece7835 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbdfjkmlch P erbd erbh erch ercl erdf erfj erjk erkm erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbdhjkmlcf P erbd erbf ercf ercl erdh erhj erjk erkm erlm)
    (fun ebcf => piece7833 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebgh ebgj ebgk ebhi ebij ebik ebim erbd erbf erbh erbm ercl erdf erdh erdl erdm erem erfh erfl erfm ergm erhj erjk erkl erkm erlm))
theorem piece7863 (ebab : P.b 0 1) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_3 P
    (fun erad => cyrabmlkjhfd P erab erad erbm erdf erfh erhj erjk erkl erlm)
    (fun ebad => fork0_5 P
    (fun eraf => cyrabmlkjhdf P erab eraf erbm erdf erdh erhj erjk erkl erlm)
    (fun ebaf => piece7861 P ebab ebad ebaf ebah ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcl ebde ebdg ebef ebeh ebej ebek ebfg ebgh ebgj ebgk ebhi ebij ebik ebil erab erbd erbf erbh erbj erbm erdf erdh erdj erdm erem erfh erfj erfm ergm erhj erhk erjk erkl erlm))
theorem piece7876 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbchdfjklm P erbc erbm erch erdf erdh erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbcfdhjklm P erbc erbm ercf erdf erdh erhj erjk erkl erlm)
    (fun ebcf => piece7874 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebef ebeh ebej ebfg ebgh ebgj ebgk ebhi ebij ebik ebil erbc erbd erbf erbh erbj erbm erdf erdh erdj erdm erem erfh erfj erfm ergm erhj erjk erkl erlm))
theorem piece7891 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork3_8 P
    (fun erdi => cyrbfhjklmdi P erbf erbi erdi erdm erfh erhj erjk erkl erlm)
    (fun ebdi => fork5_8 P
    (fun erfi => cyrbdhjklmfi P erbd erbi erdh erfi erfm erhj erjk erkl erlm)
    (fun ebfi => piece7889 P ebab ebaj ebak ebal ebam ebbc ebbe ebbg ebcd ebck ebcl ebde ebdg ebdi ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebgk ebgl ebhi ebij ebik erbd erbf erbh erbi erbj erbm erdf erdh erdj erdm erem erfh erfj erfm ergm erhj erhk erjk erkl erlm))
theorem piece7929 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star1 P
    (fun erab _ => cyrabdfhjkml P erab eral erbd erdf erfh erhj erjk erkm erlm)
    (fun erbc ebbc => piece7924 P ebab ebad ebaf ebaj ebam ebbc ebbe ebcd ebck ebde ebef ebeh ebfg ebgh ebgk ebhi ebij ebik eral erbc erbd erbf erbh erbm erdf erdh erdj erdl erdm erem erfh erfj erfl erhj erhk erim erjk erkl erkm erlm)
    (fun _ ebbd => cybabdckefghij P ebab ebaj ebbd ebcd ebck ebef ebek ebfg ebgh ebhi ebij)
    (fun erbe _ => cyrbdfhjklme P erbd erbe erdf erem erfh erhj erjk erkl erlm)
    (fun _ ebbf => cybabfedckghij P ebab ebaj ebbf ebcd ebck ebde ebef ebgh ebgk ebhi ebij)
    (fun erbg _ => piece7928 P ebad ebaf ebah ebaj ebam ebbc ebbe ebcd ebck ebde ebef ebeh ebej ebek ebel ebfg ebfi ebgh ebgk ebhi ebij ebik eral erbd erbf erbg erbh erbm erdf erdh erdj erdl erdm erem erfh erfl erhj erhk erim erjk erkl erkm erlm)
    (fun _ ebbh => cybabhedckgfij P ebab ebaj ebbh ebcd ebck ebde ebeh ebfg ebfi ebgk ebij)
    (fun erbi _ => cyrbdfhjklmi P erbd erbi erdf erfh erhj erim erjk erkl erlm)
    (fun _ ebbj => cybajbcdefghik P ebaj ebak ebbc ebbj ebcd ebde ebef ebfg ebgh ebhi ebik)
    (fun _ ebbk => cybabkcdefghij P ebab ebaj ebbk ebcd ebck ebde ebef ebfg ebgh ebhi ebij)
    (fun _ ebbl => cybabledckgfih P ebab ebah ebbl ebcd ebck ebde ebel ebfg ebfi ebgk ebhi)
    (fun _ ebbm => cybajihgfedcbm P ebaj ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi ebij)
theorem piece7943 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbdfjkmlch P erbd erbh erch ercl erdf erfj erjk erkm erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbdhjkmlcf P erbd erbf ercf ercl erdh erhj erjk erkm erlm)
    (fun ebcf => piece7941 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdi ebef ebeh ebej ebek ebfg ebfi ebgh ebgk ebhi ebij ebik erbd erbf erbh erbm ercl erdf erdh erdj erdl erdm erem erfh erfl erhj erhk erim erjk erkl erkm erlm))
theorem piece7957 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbdfhkmlgj P erbd erbj erdf erfh ergj ergl erhk erkm erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfhjkmdgl P erbf erbl erdg erdm erfh ergl erhj erjk erkm)
    (fun ebdg => piece7955 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcl ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik erbd erbf erbh erbm erdf erdh erdj erdl erdm erem erfh erfj erfl ergl erhj erhk erim erjk erkl erkm erlm))
theorem piece7968 (ebab : P.b 0 1) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyrabmlkjhdf P erab eraf erbm erdf erdh erhj erjk erkl erlm)
    (fun ebaf => fork0_3 P
    (fun erad => cyrabmlkjhfd P erab erad erbm erdf erfh erhj erjk erkl erlm)
    (fun ebad => piece7966 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbe ebcd ebck ebcl ebde ebdi ebef ebeh ebej ebek ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik erab erbd erbf erbh erbj erbm erdf erdh erdj erdm erem erfh erfj erfm erhj erhk erim erjk erkl erlm))
theorem piece7985 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbchdfjklm P erbc erbm erch erdf erdh erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbcfdhjklm P erbc erbm ercf erdf erdh erhj erjk erkl erlm)
    (fun ebcf => piece7983 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebdi ebef ebeh ebej ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik erbc erbd erbf erbh erbj erbm erdf erdh erdj erdm erem erfh erfj erfm erhj erhk erim erjk erkl erlm))
theorem piece7998 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbgjdfhklm P erbg erbm erdf erdj erfh ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfhjklmdg P erbf erbg erdg erdm erfh erhj erjk erkl erlm)
    (fun ebdg => piece7996 P ebab ebaj ebak ebal ebam ebbc ebbe ebbg ebcd ebck ebcl ebde ebdg ebdi ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebgk ebgl ebhi ebij ebik erbd erbf erbg erbh erbj erbm erdf erdh erdj erdm erem erfh erfj erfm erhj erhk erim erjk erkl erlm))
theorem piece8034 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbdfhkmlcj P erbd erbj ercj ercl erdf erfh erhk erkm erlm)
    (fun ebcj => fork2_5 P
    (fun ercf => cyrbdhjkmlcf P erbd erbf ercf ercl erdh erhj erjk erkm erlm)
    (fun ebcf => piece8032 P ebab ebad ebaf ebaj ebak ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebef ebeh ebej ebel ebfg ebgh ebgk ebhi ebij ebik eral erbd erbf erbh erbl erbm ercl erdf erdh erdj erdl erdm erem erfh erfm erhj erhk erjk erkl erkm erlm))
theorem piece8046 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbdfhkmlgj P erbd erbj erdf erfh ergj ergl erhk erkm erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbdglmkjhf P erbd erbf erdg erfh ergl erhj erjk erkm erlm)
    (fun ebdg => piece8044 P ebab ebad ebaf ebah ebaj ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebgh ebgj ebgk ebgm ebhi ebij ebik ebim eral erbd erbf erbh erbl erbm erdf erdh erdj erdl erdm erem erfh erfj erfm ergl erhj erhk erjk erkl erkm erlm))
theorem piece8079 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbgjdfhklm P erbg erbm erdf erdj erfh ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfhjklmdg P erbf erbg erdg erdm erfh erhj erjk erkl erlm)
    (fun ebdg => piece8077 P ebab ebad ebaf ebah ebaj ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebgh ebgj ebgk ebgl ebhi ebij ebik ebil eral erbd erbf erbg erbh erbj erbl erbm erdf erdh erdj erdl erdm erem erfh erfj erfl erfm erhj erhk erjk erkl erkm erlm))
theorem piece8090 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_8 P
    (fun erdi => cyrbfhjklmdi P erbf erbi erdi erdm erfh erhj erjk erkl erlm)
    (fun ebdi => fork5_8 P
    (fun erfi => cyrbdhjklmfi P erbd erbi erdh erfi erfm erhj erjk erkl erlm)
    (fun ebfi => piece8088 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebdi ebef ebeh ebej ebek ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik eral erbd erbf erbh erbi erbj erbl erbm erdf erdh erdj erdl erdm erem erfh erfj erfl erfm erhj erhk erjk erkl erkm erlm))
theorem piece8107 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbdfhkmlgj P erbd erbj erdf erfh ergj ergl erhk erkm erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbdglmkjhf P erbd erbf erdg erfh ergl erhj erjk erkm erlm)
    (fun ebdg => piece8105 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebgh ebgj ebgk ebgm ebhi ebij ebik ebim erbd erbf erbh erbl erbm ercl erdf erdh erdl erdm erem erfh erfm ergl erhj erjk erkl erkm erlm))
theorem piece8119 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork5_8 P
    (fun erfi => cyrbdhjkmlif P erbd erbf erdh erfi erhj eril erjk erkm erlm)
    (fun ebfi => fork3_8 P
    (fun erdi => cyrbdilmkjhf P erbd erbf erdi erfh erhj eril erjk erkm erlm)
    (fun ebdi => piece8117 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebdi ebef ebeh ebej ebek ebfg ebfi ebgh ebgk ebgm ebhi ebij ebik erbd erbf erbh erbl erbm ercl erdf erdh erdj erdl erdm erem erfh erfm erhj erhk eril erjk erkl erkm erlm))
theorem piece8142 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbgjdfhklm P erbg erbm erdf erdj erfh ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfhjklmdg P erbf erbg erdg erdm erfh erhj erjk erkl erlm)
    (fun ebdg => piece8140 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebdg ebef ebeh ebej ebek ebel ebfg ebgh ebgj ebgk ebgl ebhi ebij ebik ebil erbd erbf erbg erbh erbj erbl erbm ercl erdf erdh erdj erdl erdm erem erfh erfj erfl erfm erhj erjk erkl erkm erlm))
theorem piece8152 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork5_8 P
    (fun erfi => cyrbdhjklmfi P erbd erbi erdh erfi erfm erhj erjk erkl erlm)
    (fun ebfi => fork3_8 P
    (fun erdi => cyrbfhjklmdi P erbf erbi erdi erdm erfh erhj erjk erkl erlm)
    (fun ebdi => piece8150 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdi ebef ebeh ebej ebek ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik ebil erbd erbf erbh erbi erbj erbl erbm ercl erdf erdh erdj erdl erdm erem erfh erfj erfl erfm erhj erhk erjk erkl erkm erlm))
theorem piece8184 (ebab : P.b 0 1) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_3 P
    (fun erad => cyrabmlkjhfd P erab erad erbm erdf erfh erhj erjk erkl erlm)
    (fun ebad => fork0_5 P
    (fun eraf => cyrabmlkjhdf P erab eraf erbm erdf erdh erhj erjk erkl erlm)
    (fun ebaf => piece8182 P ebab ebad ebaf ebah ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebgh ebgj ebgk ebhi ebij ebik ebil erab erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erem erfh erfj erfl erfm ergl erhj erhk erjk erkl erkm erlm))
theorem piece8195 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbchdfjklm P erbc erbm erch erdf erdh erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbcfdhjklm P erbc erbm ercf erdf erdh erhj erjk erkl erlm)
    (fun ebcf => piece8193 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebfg ebgh ebgj ebgk ebhi ebij ebik ebil erbc erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erem erfh erfj erfl erfm ergl erhj erjk erkl erkm erlm))
theorem piece8209 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_8 P
    (fun erdi => cyrbfhjklmdi P erbf erbi erdi erdm erfh erhj erjk erkl erlm)
    (fun ebdi => fork5_8 P
    (fun erfi => cyrbdhjklmfi P erbd erbi erdh erfi erfm erhj erjk erkl erlm)
    (fun ebfi => piece8207 P ebab ebaj ebak ebal ebam ebbc ebbe ebbg ebcd ebck ebcl ebcm ebde ebdg ebdi ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik erbd erbf erbh erbi erbj erbl erbm erdf erdh erdj erdl erdm erem erfh erfj erfl erfm ergl erhj erhk erjk erkl erkm erlm))
theorem piece8225 (ebab : P.b 0 1) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyrabmlkjhdf P erab eraf erbm erdf erdh erhj erjk erkl erlm)
    (fun ebaf => fork0_3 P
    (fun erad => cyrabmlkjhfd P erab erad erbm erdf erfh erhj erjk erkl erlm)
    (fun ebad => piece8223 P ebab ebad ebaf ebah ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebdi ebef ebeh ebej ebek ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik erab erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erem erfh erfj erfl erfm erhj erhk eril erjk erkl erkm erlm))
theorem piece8236 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbchdfjklm P erbc erbm erch erdf erdh erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbcfdhjklm P erbc erbm ercf erdf erdh erhj erjk erkl erlm)
    (fun ebcf => piece8234 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebdi ebef ebeh ebej ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik erbc erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erem erfh erfj erfl erfm erhj erhk eril erjk erkl erkm erlm))
theorem piece8249 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbgjdfhklm P erbg erbm erdf erdj erfh ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfhjklmdg P erbf erbg erdg erdm erfh erhj erjk erkl erlm)
    (fun ebdg => piece8247 P ebab ebaj ebak ebal ebam ebbc ebbe ebbg ebcd ebck ebcl ebcm ebde ebdg ebdi ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik erbd erbf erbg erbh erbj erbl erbm erdf erdh erdj erdl erdm erem erfh erfj erfl erfm erhj erhk eril erjk erkl erkm erlm))
theorem piece8263 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbjcdfhklm P erbj erbm ercd ercj erdf erfh erhk erkl erlm)
    (fun ebcj => fork2_5 P
    (fun ercf => cyrbfcdhjklm P erbf erbm ercd ercf erdh erhj erjk erkl erlm)
    (fun ebcf => piece8261 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebef ebeh ebej ebfg ebgh ebgk ebgl ebhi ebij ebik ebil erab erbf erbh erbj erbm ercd erdf erdh erdj erdl erdm erem erfh erfj erfk erfm erhj erhk erjk erkl erlm))
theorem piece8303 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erad : P.r 0 3) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebaf => piece8301 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebef ebeh ebej ebfg ebgh ebgk ebgl ebhi ebij ebik ebil erad erbc erbf erbh erbj erbm erdf erdh erdj erdl erdm erem erfh erfj erfk erfm erhj erhk erjk erkl erlm))
theorem piece8349 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erad : P.r 0 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebaf => piece8347 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebfg ebgh ebgj ebgk ebhi ebij ebik ebil erad erbf erbg erbh erbj erbm erdf erdh erdj erdl erdm erem erfh erfj erfk erfm erhj erhk erjk erkl erlm))
theorem piece8359 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbhcdfjklm P erbh erbm ercd erch erdf erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbfcdhjklm P erbf erbm ercd ercf erdh erhj erjk erkl erlm)
    (fun ebcf => piece8357 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebef ebeh ebej ebek ebel ebfg ebgh ebgj ebgk ebgl ebhi ebij ebik ebil erbf erbg erbh erbj erbm ercd erdf erdh erdj erdl erdm erem erfh erfj erfk erfm erhj erhk erjk erkl erlm))
theorem piece8388 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erad : P.r 0 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebaf => piece8386 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebdi ebef ebeh ebej ebek ebfg ebfi ebgh ebgk ebgl ebhi ebij ebik ebil erad erbf erbh erbi erbj erbm erdf erdh erdj erdl erdm erem erfh erfj erfk erfm erhj erhk erjk erkl erlm))
end WildCycles.Ring.G10
