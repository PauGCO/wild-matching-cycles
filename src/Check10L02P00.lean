import Check10L00P00
import Check10L01P00
import Check10L01P01
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Ring.G10
variable (P : Panel 10)
theorem piece413 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfk : P.r 5 10) (ergk : P.r 6 10) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork6_12 P
    (fun ergm => fork7_12 P
    (fun erhm => fork1_11 P
    (fun erbl => piece4 P ebab ebaj ebbc ebcd ebde ebef ebfg ebhi ebij erbf erbl erdf erdj ergk ergm erhk erhm erjm)
    (fun ebbl => piece9 P ebaj ebak ebbc ebbl ebcd ebde ebef ebek ebfg ebgh ebhi ebij eram erbf erbk erdf erdj ergk erjm))
    (fun ebhm => fork8_12 P
    (fun erim => fork1_8 P
    (fun erbi => fork3_8 P
    (fun erdi => fork5_8 P
    (fun erfi => fork1_7 P
    (fun erbh => cyrbfidjmgkh P erbf erbh erdi erdj erfi ergk ergm erhk erjm)
    (fun ebbh => fork3_7 P
    (fun erdh => cyrbifdhkgmj P erbi erbj erdf erdh erfi ergk ergm erhk erjm)
    (fun ebdh => fork5_7 P
    (fun erfh => cyrbfhkgmjdi P erbf erbi erdi erdj erfh ergk ergm erhk erjm)
    (fun ebfh => fork7_9 P
    (fun erhj => cyrbdfimgkhj P erbd erbj erdf erfi ergk ergm erhj erhk erim)
    (fun ebhj => fork1_6 P
    (fun erbg => fork3_6 P
    (fun erdg => fork1_4 P
    (fun erbe => cyrbemjkgdif P erbe erbf erdg erdi erem erfi ergk erjk erjm)
    (fun ebbe => fork0_3 P
    (fun erad => cyradfibgkjm P erad eram erbg erbi erdf erfi ergk erjk erjm)
    (fun ebad => fork6_9 P
    (fun ergj => fork6_8 P
    (fun ergi => fork4_9 P
    (fun erej => cyrbdfigkmej P erbd erbj erdf erej erem erfi ergi ergk erkm)
    (fun ebej => fork4_8 P
    (fun erei => cyrbdfkgjmei P erbd erbi erdf erei erem erfk ergj ergk erjm)
    (fun ebei => fork5_9 P
    (fun erfj => fork4_6 P
    (fun ereg => cyrbdfikjmeg P erbd erbg erdf ereg erem erfi erik erjk erjm)
    (fun ebeg => fork0_8 P
    (fun erai => cyraibdfjgkm P erai eram erbd erbi erdf erfj ergj ergk erkm)
    (fun ebai => fork0_5 P
    (fun eraf => cyrafbdgikjm P eraf eram erbd erbf erdg ergi erik erjk erjm)
    (fun ebaf => star1 P
    (fun erab _ => cyrabdfigjkm P erab eram erbd erdf erfi ergi ergj erjk erkm)
    (fun erbc ebbc => fork2_9 P
    (fun ercj => cyrbcjdfigkm P erbc erbm ercj erdf erdj erfi ergi ergk erkm)
    (fun ebcj => fork2_8 P
    (fun erci => cyrbcidfjgkm P erbc erbm erci erdf erdi erfj ergj ergk erkm)
    (fun ebci => fork2_6 P
    (fun ercg => cyrbcgdfikmj P erbc erbj ercg erdf erdg erfi erik erjm erkm)
    (fun ebcg => fork2_5 P
    (fun ercf => cyrbcfdgikmj P erbc erbj ercf erdf erdg ergi erik erjm erkm)
    (fun ebcf => star3 P
    (fun erad _ => cyradbfigjkm P erad eram erbd erbf erfi ergi ergj erjk erkm)
    (fun _ ebbd => cybadbcmhjiegf P ebad ebaf ebbc ebbd ebcm ebeg ebei ebfg ebhj ebhm ebij)
    (fun ercd _ => cyrbcdfigjkm P erbc erbm ercd erdf erfi ergi ergj erjk erkm)
    (fun erde _ => cyrbdemkjgif P erbd erbf erde erem erfi ergi ergj erjk erkm)
    (fun _ ebdf => cybabeijhmcgfd P ebab ebad ebbe ebcg ebcm ebdf ebei ebfg ebhj ebhm ebij)
    (fun _ ebdg => cybabeijhmcfgd P ebab ebad ebbe ebcf ebcm ebdg ebei ebfg ebhj ebhm ebij)
    (fun erdh _ => cyrbdhkfigjm P erbd erbm erdh erfi erfk ergi ergj erhk erjm)
    (fun _ ebdi => cybabefghmcjid P ebab ebad ebbe ebcj ebcm ebdi ebef ebfg ebgh ebhm ebij)
    (fun _ ebdj => cybabefghmcijd P ebab ebad ebbe ebci ebcm ebdj ebef ebfg ebgh ebhm ebij)
    (fun _ ebdk => cybabefghjicdk P ebab ebak ebbe ebcd ebci ebdk ebef ebfg ebgh ebhj ebij)
    (fun erdl ebdl => fork11_12 P
    (fun erlm => cyrbdlmkjgif P erbd erbf erdl erfi ergi ergj erjk erkm erlm)
    (fun eblm => cybabeihgfcmld P ebab ebad ebbe ebcf ebcm ebdl ebei ebfg ebgh ebhi eblm))
    (fun _ ebdm => cybabefghijcmd P ebab ebad ebbe ebcj ebcm ebdm ebef ebfg ebgh ebhi ebij))))))
    (fun _ ebbd => cybabdckeijhgf P ebab ebaf ebbd ebcd ebck ebei ebek ebfg ebgh ebhj ebij)
    (fun erbe _ => cyrbdfigjkme P erbd erbe erdf erem erfi ergi ergj erjk erkm)
    (fun _ ebbf => cybabfgejihmcd P ebab ebad ebbf ebcd ebcm ebeg ebej ebfg ebhi ebhm ebij)
    (fun _ ebbg => cybabgfejihmcd P ebab ebad ebbg ebcd ebcm ebef ebej ebfg ebhi ebhm ebij)
    (fun erbh _ => cyrbdfigjmkh P erbd erbh erdf erfi ergi ergj erhk erjm erkm)
    (fun _ ebbi => cybabijegfhmcd P ebab ebad ebbi ebcd ebcm ebeg ebej ebfg ebfh ebhm ebij)
    (fun _ ebbj => cybabjiegfhmcd P ebab ebad ebbj ebcd ebcm ebeg ebei ebfg ebfh ebhm ebij)
    (fun _ ebbk => cybaijhgfedcbk P ebai ebak ebbc ebbk ebcd ebde ebef ebfg ebgh ebhj ebij)
    (fun erbl ebbl => fork11_12 P
    (fun erlm => cyrbdfigjkml P erbd erbl erdf erfi ergi ergj erjk erkm erlm)
    (fun eblm => cybadcmlbeihgf P ebad ebaf ebbe ebbl ebcd ebcm ebei ebfg ebgh ebhi eblm))
    (fun _ ebbm => cybabmcdejihgf P ebab ebaf ebbm ebcd ebcm ebde ebej ebfg ebgh ebhi ebij)))))
    (fun ebfj => cybabeijfghmcd P ebab ebad ebbe ebcd ebcm ebei ebfg ebfj ebgh ebhm ebij))))
    (fun ebgi => cybabcmhdefgij P ebab ebaj ebbc ebcm ebde ebdh ebef ebfg ebgi ebhm ebij))
    (fun ebgj => cybabhijgfekcd P ebab ebad ebbh ebcd ebck ebef ebek ebfg ebgj ebhi ebij))))
    (fun ebdg => cybajihbcdgfek P ebaj ebak ebbc ebbh ebcd ebdg ebef ebek ebfg ebhi ebij))
    (fun ebbg => cybajihbgfedck P ebaj ebak ebbg ebbh ebcd ebck ebde ebef ebfg ebhi ebij))))))
    (fun ebfi => cybajifghmcdek P ebaj ebak ebcd ebcm ebde ebek ebfg ebfi ebgh ebhm ebij))
    (fun ebdi => cybabcmhgfedij P ebab ebaj ebbc ebcm ebde ebdi ebef ebfg ebgh ebhm ebij))
    (fun ebbi => cybajibcmhgfek P ebaj ebak ebbc ebbi ebcm ebef ebek ebfg ebgh ebhm ebij))
    (fun ebim => cybabcdefghmij P ebab ebaj ebbc ebcd ebde ebef ebfg ebgh ebhm ebij ebim)))
    (fun ebgm => fork7_12 P
    (fun erhm => fork5_9 P
    (fun erfj => fork1_7 P
    (fun erbh => fork3_7 P
    (fun erdh => fork5_7 P
    (fun erfh => fork0_8 P
    (fun erai => cyraikbdhfjm P erai eram erbd erbk erdh erfh erfj erik erjm)
    (fun ebai => piece402 P ebab ebai ebaj ebak ebbc ebcd ebck ebcm ebde ebef ebek ebfg ebgh ebgm ebhi ebij eram erbd erbf erbh erbj erbk erbm erdf erdh erdj erdm erem erfh erfj ergk erhk erhm erik erjk erjm erkm))
    (fun ebfh => cybajihfgmcdek P ebaj ebak ebcd ebcm ebde ebek ebfg ebfh ebgm ebhi ebij))
    (fun ebdh => cybabcmgfedhij P ebab ebaj ebbc ebcm ebde ebdh ebef ebfg ebgm ebhi ebij))
    (fun ebbh => cybajihbcmgfek P ebaj ebak ebbc ebbh ebcm ebef ebek ebfg ebgm ebhi ebij))
    (fun ebfj => cybabcmghijfek P ebab ebak ebbc ebcm ebef ebek ebfj ebgh ebgm ebhi ebij))
    (fun ebhm => cybabcdefgmhij P ebab ebaj ebbc ebcd ebde ebef ebfg ebgm ebhi ebhm ebij))
theorem piece1190 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgl : P.b 6 11) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (ergk : P.r 6 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork5_8 P
    (fun erfi => cyrbdhjlmkif P erbd erbf erdh erfi erhj erik erjl erkm erlm)
    (fun ebfi => fork0_11 P
    (fun eral => fork0_3 P
    (fun erad => cyradbfhjkml P erad eral erbd erbf erfh erhj erjk erkm erlm)
    (fun ebad => fork0_5 P
    (fun eraf => cyrafbdhjkml P eraf eral erbd erbf erdh erhj erjk erkm erlm)
    (fun ebaf => fork0_7 P
    (fun erah => cyrahbdfjkml P erah eral erbd erbh erdf erfj erjk erkm erlm)
    (fun ebah => star1 P
    (fun erab _ => cyrabdfhjkml P erab eral erbd erdf erfh erhj erjk erkm erlm)
    (fun erbc _ => fork2_11 P
    (fun ercl => cyrbclmkjhfd P erbc erbd ercl erdf erfh erhj erjk erkm erlm)
    (fun ebcl => fork2_5 P
    (fun ercf => cyrbcfdhjkml P erbc erbl ercf erdf erdh erhj erjk erkm erlm)
    (fun ebcf => fork2_9 P
    (fun ercj => cyrbcjdfhkml P erbc erbl ercj erdf erdj erfh erhk erkm erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbchdfjkml P erbc erbl erch erdf erdh erfj erjk erkm erlm)
    (fun ebch => star3 P
    (fun erad _ => cyradbmkjhfl P erad eral erbd erbm erfh erfl erhj erjk erkm)
    (fun _ ebbd => cybabdcjihgmef P ebab ebaf ebbd ebcd ebcj ebef ebem ebgh ebgm ebhi ebij)
    (fun ercd _ => cyrbcdfhjkml P erbc erbl ercd erdf erfh erhj erjk erkm erlm)
    (fun erde ebde => star5 P
    (fun eraf _ => cyrafbhjkmdl P eraf eral erbf erbh erdl erdm erhj erjk erkm)
    (fun _ ebbf => cybabfcjihgmed P ebab ebad ebbf ebcf ebcj ebde ebem ebgh ebgm ebhi ebij)
    (fun ercf _ => cyrbcfdlmkjh P erbc erbh ercf erdf erdl erhj erjk erkm erlm)
    (fun _ ebdf => cybabghimekcdf P ebab ebaf ebbg ebcd ebck ebdf ebek ebem ebgh ebhi ebim)
    (fun eref _ => cyrbfedhjkml P erbf erbl erde erdh eref erhj erjk erkm erlm)
    (fun erfg _ => cyrbdhjlmkgf P erbd erbf erdh erfg ergk erhj erjl erkm erlm)
    (fun _ ebfh => cybabgdemijcfh P ebab ebah ebbg ebcf ebcj ebde ebdg ebem ebfh ebij ebim)
    (fun erfi _ => cyrbdhjlmkif P erbd erbf erdh erfi erhj erik erjl erkm erlm)
    (fun _ ebfj => cybabgdemihcfj P ebab ebaj ebbg ebcf ebch ebde ebdg ebem ebfj ebhi ebim)
    (fun _ ebfk => cybabgdemihcfk P ebab ebak ebbg ebcf ebch ebde ebdg ebem ebfk ebhi ebim)
    (fun _ ebfl => cybabgdemihclf P ebab ebaf ebbg ebch ebcl ebde ebdg ebem ebfl ebhi ebim)
    (fun _ ebfm => cybabghidekcmf P ebab ebaf ebbg ebck ebcm ebde ebdi ebek ebfm ebgh ebhi))
    (fun _ ebdf => cybabghimekcfd P ebab ebad ebbg ebcf ebck ebdf ebek ebem ebgh ebhi ebim)
    (fun erdg _ => cyrbdgkmljhf P erbd erbf erdg erfh ergk erhj erjl erkm erlm)
    (fun _ ebdh => cybabgfemijcdh P ebab ebah ebbg ebcd ebcj ebdh ebef ebem ebfg ebij ebim)
    (fun erdi _ => cyrbdikmljhf P erbd erbf erdi erfh erhj erik erjl erkm erlm)
    (fun _ ebdj => cybabgfemihcdj P ebab ebaj ebbg ebcd ebch ebdj ebef ebem ebfg ebhi ebim)
    (fun _ ebdk => cybabgfemihcdk P ebab ebak ebbg ebcd ebch ebdk ebef ebem ebfg ebhi ebim)
    (fun _ ebdl => cybabgfemihcld P ebab ebad ebbg ebch ebcl ebdl ebef ebem ebfg ebhi ebim)
    (fun _ ebdm => cybabghifekcmd P ebab ebad ebbg ebck ebcm ebdm ebef ebek ebfi ebgh ebhi))))))
    (fun _ ebbd => cybabdckefgjih P ebab ebah ebbd ebcd ebck ebef ebek ebfg ebgj ebhi ebij)
    (fun erbe ebbe => fork4_11 P
    (fun erel => cyrbdfhjkmle P erbd erbe erdf erel erfh erhj erjk erkm erlm)
    (fun ebel => fork4_9 P
    (fun erej => cyrbejdfhkml P erbe erbl erdf erdj erej erfh erhk erkm erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbehdfjkml P erbe erbl erdf erdh ereh erfj erjk erkm erlm)
    (fun ebeh => star3 P
    (fun erad _ => cyradbmkjhfl P erad eral erbd erbm erfh erfl erhj erjk erkm)
    (fun _ ebbd => cybadbckejihgf P ebad ebaf ebbc ebbd ebck ebej ebek ebfg ebgh ebhi ebij)
    (fun ercd ebcd => star5 P
    (fun eraf _ => cyrafbhjkmdl P eraf eral erbf erbh erdl erdm erhj erjk erkm)
    (fun _ ebbf => cybafbcdelijgh P ebaf ebah ebbc ebbf ebcd ebde ebel ebgh ebgj ebij ebil)
    (fun ercf _ => cyrbfcdhjkml P erbf erbl ercd ercf erdh erhj erjk erkm erlm)
    (fun _ ebdf => cybafdcbelijgh P ebaf ebah ebbc ebbe ebcd ebdf ebel ebgh ebgj ebij ebil)
    (fun eref _ => cyrbefdlmkjh P erbe erbh erdf erdl eref erhj erjk erkm erlm)
    (fun erfg _ => cyrbdhjlmkgf P erbd erbf erdh erfg ergk erhj erjl erkm erlm)
    (fun _ ebfh => cybabcdgjilehf P ebab ebaf ebbc ebcd ebdg ebeh ebel ebfh ebgj ebij ebil)
    (fun erfi _ => cyrbdhjlmkif P erbd erbf erdh erfi erhj erik erjl erkm erlm)
    (fun _ ebfj => cybabcdghilejf P ebab ebaf ebbc ebcd ebdg ebej ebel ebfj ebgh ebhi ebil)
    (fun _ ebfk => cybabcdghijefk P ebab ebak ebbc ebcd ebdg ebef ebej ebfk ebgh ebhi ebij)
    (fun _ ebfl => cybabcdghijelf P ebab ebaf ebbc ebcd ebdg ebej ebel ebfl ebgh ebhi ebij)
    (fun _ ebfm => cybadghijebcmf P ebad ebaf ebbc ebbe ebcm ebdg ebej ebfm ebgh ebhi ebij))
    (fun erde _ => cyrbedfhjkml P erbe erbl erde erdf erfh erhj erjk erkm erlm)
    (fun _ ebdf => cybafdcbelijgh P ebaf ebah ebbc ebbe ebcd ebdf ebel ebgh ebgj ebij ebil)
    (fun erdg _ => cyrbdgkmljhf P erbd erbf erdg erfh ergk erhj erjl erkm erlm)
    (fun _ ebdh => cybafgjilebcdh P ebaf ebah ebbc ebbe ebcd ebdh ebel ebfg ebgj ebij ebil)
    (fun erdi _ => cyrbdikmljhf P erbd erbf erdi erfh erhj erik erjl erkm erlm)
    (fun _ ebdj => cybafghilebcdj P ebaf ebaj ebbc ebbe ebcd ebdj ebel ebfg ebgh ebhi ebil)
    (fun _ ebdk => cybafghijebcdk P ebaf ebak ebbc ebbe ebcd ebdk ebej ebfg ebgh ebhi ebij)
    (fun _ ebdl => cybabcmgfiheld P ebab ebad ebbc ebcm ebdl ebeh ebel ebfg ebfi ebgm ebhi)
    (fun _ ebdm => cybadmcbejihgf P ebad ebaf ebbc ebbe ebcm ebdm ebej ebfg ebgh ebhi ebij)))))
    (fun _ ebbf => cybabfedcmghij P ebab ebaj ebbf ebcd ebcm ebde ebef ebgh ebgm ebhi ebij)
    (fun erbg _ => cyrbdfhjlmkg P erbd erbg erdf erfh ergk erhj erjl erkm erlm)
    (fun _ ebbh => cybahbcdefgjim P ebah ebam ebbc ebbh ebcd ebde ebef ebfg ebgj ebij ebim)
    (fun erbi _ => cyrbdfhjlmki P erbd erbi erdf erfh erhj erik erjl erkm erlm)
    (fun _ ebbj => cybajbcdefghim P ebaj ebam ebbc ebbj ebcd ebde ebef ebfg ebgh ebhi ebim)
    (fun _ ebbk => cybajihgfedcbk P ebaj ebak ebbc ebbk ebcd ebde ebef ebfg ebgh ebhi ebij)
    (fun _ ebbl => cybablgdckefih P ebab ebah ebbl ebcd ebck ebdg ebef ebek ebfi ebgl ebhi)
    (fun _ ebbm => cybabmcdefghij P ebab ebaj ebbm ebcd ebcm ebde ebef ebfg ebgh ebhi ebij)))))
    (fun ebal => piece1188 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebck ebcm ebde ebdg ebdi ebef ebek ebem ebfg ebfi ebgh ebgj ebgl ebgm ebhi ebij ebil ebim erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erfh erfj erfl ergk erhj erhk erik erjk erjl erkm erlm))
theorem piece1959 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergk : P.r 6 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbdfhlmkgj P erbd erbj erdf erfh ergj ergk erhl erkm erlm)
    (fun ebgj => fork1_6 P
    (fun erbg => cyrbgkdfhjlm P erbg erbm erdf erdk erfh ergk erhj erjl erlm)
    (fun ebbg => fork3_6 P
    (fun erdg => cyrbfhjlmdgk P erbf erbk erdg erdm erfh ergk erhj erjl erlm)
    (fun ebdg => fork0_3 P
    (fun erad => cyradbfhjklm P erad eram erbd erbf erfh erhj erjk erkl erlm)
    (fun ebad => fork0_7 P
    (fun erah => cyrahbdfjklm P erah eram erbd erbh erdf erfj erjk erkl erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyrafbdhjklm P eraf eram erbd erbf erdh erhj erjk erkl erlm)
    (fun ebaf => fork2_11 P
    (fun ercl => fork2_9 P
    (fun ercj => cyrbdfhkmlcj P erbd erbj ercj ercl erdf erfh erhk erkm erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbdfjkmlch P erbd erbh erch ercl erdf erfj erjk erkm erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbdhjkmlcf P erbd erbf ercf ercl erdh erhj erjk erkm erlm)
    (fun ebcf => star1 P
    (fun erab _ => cyrabdfhjklm P erab eram erbd erdf erfh erhj erjk erkl erlm)
    (fun erbc _ => cyrbclmkjhfd P erbc erbd ercl erdf erfh erhj erjk erkm erlm)
    (fun _ ebbd => cybabdcjghikef P ebab ebaf ebbd ebcd ebcj ebef ebek ebgh ebgj ebhi ebik)
    (fun erbe ebbe => fork4_9 P
    (fun erej => cyrbejdfhkml P erbe erbl erdf erdj erej erfh erhk erkm erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbehdfjkml P erbe erbl erdf erdh ereh erfj erjk erkm erlm)
    (fun ebeh => star3 P
    (fun erad _ => cyradblkjhfm P erad eram erbd erbl erfh erfm erhj erjk erkl)
    (fun _ ebbd => cybadbchgjikef P ebad ebaf ebbc ebbd ebch ebef ebek ebgh ebgj ebij ebik)
    (fun ercd _ => cyrbdclfhjkm P erbd erbm ercd ercl erfh erfl erhj erjk erkm)
    (fun erde _ => cyrbedfhjkml P erbe erbl erde erdf erfh erhj erjk erkm erlm)
    (fun _ ebdf => cybabekijghcfd P ebab ebad ebbe ebcf ebch ebdf ebek ebgh ebgj ebij ebik)
    (fun erdg _ => cyrbdgkfhjlm P erbd erbm erdg erfh erfk ergk erhj erjl erlm)
    (fun _ ebdh => cybabekijgfchd P ebab ebad ebbe ebcf ebch ebdh ebek ebfg ebgj ebij ebik)
    (fun erdi _ => star5 P
    (fun eraf _ => cyrafbhjkldm P eraf eram erbf erbh erdl erdm erhj erjk erkl)
    (fun _ ebbf => cybadekijghcbf P ebad ebaf ebbc ebbf ebch ebde ebek ebgh ebgj ebij ebik)
    (fun ercf _ => cyrbfcldmkjh P erbf erbh ercf ercl erdl erdm erhj erjk erkm)
    (fun _ ebdf => cybabekijghcdf P ebab ebaf ebbe ebcd ebch ebdf ebek ebgh ebgj ebij ebik)
    (fun eref _ => cyrbefdlmkjh P erbe erbh erdf erdl eref erhj erjk erkm erlm)
    (fun erfg _ => cyrbfgkdmljh P erbf erbh erdk erdm erfg ergk erhj erjl erlm)
    (fun _ ebfh => cybabekijgdchf P ebab ebaf ebbe ebcd ebch ebdg ebek ebfh ebgj ebij ebik)
    (fun erfi _ => cyrbfidhjkml P erbf erbl erdh erdi erfi erhj erjk erkm erlm)
    (fun _ ebfj => cybabekihgdcjf P ebab ebaf ebbe ebcd ebcj ebdg ebek ebfj ebgh ebhi ebik)
    (fun _ ebfk => cybabehijgdckf P ebab ebaf ebbe ebcd ebck ebdg ebeh ebfk ebgj ebhi ebij)
    (fun _ ebfl => cybabejihgdcfl P ebab ebal ebbe ebcd ebcf ebdg ebej ebfl ebgh ebhi ebij)
    (fun _ ebfm => cybadghijebcmf P ebad ebaf ebbc ebbe ebcm ebdg ebej ebfm ebgh ebhi ebij))
    (fun _ ebdj => cybabekihgfcjd P ebab ebad ebbe ebcf ebcj ebdj ebek ebfg ebgh ebhi ebik)
    (fun _ ebdk => cybabehijgfckd P ebab ebad ebbe ebcf ebck ebdk ebeh ebfg ebgj ebhi ebij)
    (fun _ ebdl => cybabejihgfcdl P ebab ebal ebbe ebcd ebcf ebdl ebej ebfg ebgh ebhi ebij)
    (fun _ ebdm => cybadmcbejihgf P ebad ebaf ebbc ebbe ebcm ebdm ebej ebfg ebgh ebhi ebij))))
    (fun _ ebbf => cybabfcjghiked P ebab ebad ebbf ebcf ebcj ebde ebek ebgh ebgj ebhi ebik)
    (fun erbg _ => cyrbdfhjlmkg P erbd erbg erdf erfh ergk erhj erjl erkm erlm)
    (fun _ ebbh => cybabhckijgfed P ebab ebad ebbh ebch ebck ebde ebef ebfg ebgj ebij ebik)
    (fun erbi _ => star3 P
    (fun erad _ => cyradblkjhfm P erad eram erbd erbl erfh erfm erhj erjk erkl)
    (fun _ ebbd => cybabdcfekijgh P ebab ebah ebbd ebcd ebcf ebef ebek ebgh ebgj ebij ebik)
    (fun ercd _ => cyrbdclfhjkm P erbd erbm ercd ercl erfh erfl erhj erjk erkm)
    (fun erde ebde => star5 P
    (fun eraf _ => cyrafbhjkldm P eraf eram erbf erbh erdl erdm erhj erjk erkl)
    (fun _ ebbf => cybabfcdekijgh P ebab ebah ebbf ebcd ebcf ebde ebek ebgh ebgj ebij ebik)
    (fun ercf _ => cyrbfcldmkjh P erbf erbh ercf ercl erdl erdm erhj erjk erkm)
    (fun _ ebdf => cybabghimekcdf P ebab ebaf ebbg ebcd ebck ebdf ebek ebem ebgh ebhi ebim)
    (fun eref _ => cyrbfedhjkml P erbf erbl erde erdh eref erhj erjk erkm erlm)
    (fun erfg _ => cyrbfgkdmljh P erbf erbh erdk erdm erfg ergk erhj erjl erlm)
    (fun _ ebfh => cybahfcbgdekij P ebah ebaj ebbc ebbg ebcf ebde ebdg ebek ebfh ebij ebik)
    (fun erfi _ => cyrbhjkmldfi P erbh erbi erdf erdl erfi erhj erjk erkm erlm)
    (fun _ ebfj => cybahikedgbcfj P ebah ebaj ebbc ebbg ebcf ebde ebdg ebek ebfj ebhi ebik)
    (fun _ ebfk => cybademihgbcfk P ebad ebak ebbc ebbg ebcf ebde ebem ebfk ebgh ebhi ebim)
    (fun _ ebfl => cybabgdekihcfl P ebab ebal ebbg ebcf ebch ebde ebdg ebek ebfl ebhi ebik)
    (fun _ ebfm => cybafmcbgdekih P ebaf ebah ebbc ebbg ebcm ebde ebdg ebek ebfm ebhi ebik))
    (fun _ ebdf => cybabghimekcfd P ebab ebad ebbg ebcf ebck ebdf ebek ebem ebgh ebhi ebim)
    (fun erdg _ => cyrbdgkfhjlm P erbd erbm erdg erfh erfk ergk erhj erjl erlm)
    (fun _ ebdh => cybahdcbgfekij P ebah ebaj ebbc ebbg ebcd ebdh ebef ebek ebfg ebij ebik)
    (fun erdi _ => cyrbidfhjkml P erbi erbl erdf erdi erfh erhj erjk erkm erlm)
    (fun _ ebdj => cybahikefgbcdj P ebah ebaj ebbc ebbg ebcd ebdj ebef ebek ebfg ebhi ebik)
    (fun _ ebdk => cybafemihgbcdk P ebaf ebak ebbc ebbg ebcd ebdk ebef ebem ebgh ebhi ebim)
    (fun _ ebdl => cybabgfekihcdl P ebab ebal ebbg ebcd ebch ebdl ebef ebek ebfg ebhi ebik)
    (fun _ ebdm => cybadmcbgfekih P ebad ebah ebbc ebbg ebcm ebdm ebef ebek ebfg ebhi ebik))
    (fun _ ebbj => cybabjckihgfed P ebab ebad ebbj ebcj ebck ebde ebef ebfg ebgh ebhi ebik)
    (fun _ ebbk => cybabkchijgfed P ebab ebad ebbk ebch ebck ebde ebef ebfg ebgj ebhi ebij)
    (fun _ ebbl => cybadefghijcbl P ebad ebal ebbc ebbl ebcj ebde ebef ebfg ebgh ebhi ebij)
    (fun _ ebbm => cybabmcdefghij P ebab ebaj ebbm ebcd ebcm ebde ebef ebfg ebgh ebhi ebij)))))
    (fun ebcl => piece1952 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbg ebcd ebck ebcl ebcm ebde ebdg ebef ebek ebem ebfg ebgh ebgj ebhi ebij ebik ebim eram erbd erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfl erfm ergk erhj erhk erjk erjl erkl erkm erlm)))))))
theorem piece2283 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergk : P.r 6 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbdfhklmcj P erbd erbj ercj ercm erdf erfh erhk erkl erlm)
    (fun ebcj => fork6_9 P
    (fun ergj => cyrbdfhlmkgj P erbd erbj erdf erfh ergj ergk erhl erkm erlm)
    (fun ebgj => fork2_7 P
    (fun erch => cyrbdfjklmch P erbd erbh erch ercm erdf erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbdhjklmcf P erbd erbf ercf ercm erdh erhj erjk erkl erlm)
    (fun ebcf => fork1_6 P
    (fun erbg => cyrbgkdfhjlm P erbg erbm erdf erdk erfh ergk erhj erjl erlm)
    (fun ebbg => fork3_6 P
    (fun erdg => cyrbfhjlmdgk P erbf erbk erdg erdm erfh ergk erhj erjl erlm)
    (fun ebdg => fork0_11 P
    (fun eral => fork0_7 P
    (fun erah => cyrahbdfjkml P erah eral erbd erbh erdf erfj erjk erkm erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyrafbdhjkml P eraf eral erbd erbf erdh erhj erjk erkm erlm)
    (fun ebaf => fork0_3 P
    (fun erad => cyradbfhjkml P erad eral erbd erbf erfh erhj erjk erkm erlm)
    (fun ebad => star1 P
    (fun erab _ => cyrabdfhjkml P erab eral erbd erdf erfh erhj erjk erkm erlm)
    (fun erbc _ => cyrbcmlkjhfd P erbc erbd ercm erdf erfh erhj erjk erkl erlm)
    (fun _ ebbd => cybabdcjghikef P ebab ebaf ebbd ebcd ebcj ebef ebek ebgh ebgj ebhi ebik)
    (fun erbe ebbe => fork4_9 P
    (fun erej => cyrbejdfhkml P erbe erbl erdf erdj erej erfh erhk erkm erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbehdfjkml P erbe erbl erdf erdh ereh erfj erjk erkm erlm)
    (fun ebeh => star3 P
    (fun erad _ => cyradbmkjhfl P erad eral erbd erbm erfh erfl erhj erjk erkm)
    (fun _ ebbd => cybadbchgjikef P ebad ebaf ebbc ebbd ebch ebef ebek ebgh ebgj ebij ebik)
    (fun ercd _ => cyrbdcmfhjkl P erbd erbl ercd ercm erfh erfm erhj erjk erkl)
    (fun erde _ => cyrbedfhjkml P erbe erbl erde erdf erfh erhj erjk erkm erlm)
    (fun _ ebdf => cybabekijghcfd P ebab ebad ebbe ebcf ebch ebdf ebek ebgh ebgj ebij ebik)
    (fun erdg _ => cyrbdgkfhjlm P erbd erbm erdg erfh erfk ergk erhj erjl erlm)
    (fun _ ebdh => cybabekijgfchd P ebab ebad ebbe ebcf ebch ebdh ebek ebfg ebgj ebij ebik)
    (fun erdi _ => star5 P
    (fun eraf _ => cyrafbhjkmdl P eraf eral erbf erbh erdl erdm erhj erjk erkm)
    (fun _ ebbf => cybadekijghcbf P ebad ebaf ebbc ebbf ebch ebde ebek ebgh ebgj ebij ebik)
    (fun ercf _ => cyrbfcmdlkjh P erbf erbh ercf ercm erdl erdm erhj erjk erkl)
    (fun _ ebdf => cybabekijghcdf P ebab ebaf ebbe ebcd ebch ebdf ebek ebgh ebgj ebij ebik)
    (fun eref _ => cyrbefdlmkjh P erbe erbh erdf erdl eref erhj erjk erkm erlm)
    (fun erfg _ => cyrbfgkdmljh P erbf erbh erdk erdm erfg ergk erhj erjl erlm)
    (fun _ ebfh => cybabekijgdchf P ebab ebaf ebbe ebcd ebch ebdg ebek ebfh ebgj ebij ebik)
    (fun erfi _ => cyrbfidhjkml P erbf erbl erdh erdi erfi erhj erjk erkm erlm)
    (fun _ ebfj => cybabekihgdcjf P ebab ebaf ebbe ebcd ebcj ebdg ebek ebfj ebgh ebhi ebik)
    (fun _ ebfk => cybabehijgdckf P ebab ebaf ebbe ebcd ebck ebdg ebeh ebfk ebgj ebhi ebij)
    (fun _ ebfl => cybadghijebclf P ebad ebaf ebbc ebbe ebcl ebdg ebej ebfl ebgh ebhi ebij)
    (fun _ ebfm => cybabcdghijemf P ebab ebaf ebbc ebcd ebdg ebej ebem ebfm ebgh ebhi ebij))
    (fun _ ebdj => cybabekihgfcjd P ebab ebad ebbe ebcf ebcj ebdj ebek ebfg ebgh ebhi ebik)
    (fun _ ebdk => cybabehijgfckd P ebab ebad ebbe ebcf ebck ebdk ebeh ebfg ebgj ebhi ebij)
    (fun _ ebdl => cybadlcbejihgf P ebad ebaf ebbc ebbe ebcl ebdl ebej ebfg ebgh ebhi ebij)
    (fun _ ebdm => cybabcfghijemd P ebab ebad ebbc ebcf ebdm ebej ebem ebfg ebgh ebhi ebij))))
    (fun _ ebbf => cybabfcjghiked P ebab ebad ebbf ebcf ebcj ebde ebek ebgh ebgj ebhi ebik)
    (fun erbg _ => cyrbdfhjlmkg P erbd erbg erdf erfh ergk erhj erjl erkm erlm)
    (fun _ ebbh => cybabhckijgfed P ebab ebad ebbh ebch ebck ebde ebef ebfg ebgj ebij ebik)
    (fun erbi _ => star3 P
    (fun erad _ => cyradbmkjhfl P erad eral erbd erbm erfh erfl erhj erjk erkm)
    (fun _ ebbd => cybabdcfekijgh P ebab ebah ebbd ebcd ebcf ebef ebek ebgh ebgj ebij ebik)
    (fun ercd _ => cyrbdcmfhjkl P erbd erbl ercd ercm erfh erfm erhj erjk erkl)
    (fun erde ebde => star5 P
    (fun eraf _ => cyrafbhjkmdl P eraf eral erbf erbh erdl erdm erhj erjk erkm)
    (fun _ ebbf => cybabfcdekijgh P ebab ebah ebbf ebcd ebcf ebde ebek ebgh ebgj ebij ebik)
    (fun ercf _ => cyrbfcmdlkjh P erbf erbh ercf ercm erdl erdm erhj erjk erkl)
    (fun _ ebdf => cybabghimekcdf P ebab ebaf ebbg ebcd ebck ebdf ebek ebem ebgh ebhi ebim)
    (fun eref _ => cyrbfedhjkml P erbf erbl erde erdh eref erhj erjk erkm erlm)
    (fun erfg _ => cyrbfgkdmljh P erbf erbh erdk erdm erfg ergk erhj erjl erlm)
    (fun _ ebfh => cybahfcbgdekij P ebah ebaj ebbc ebbg ebcf ebde ebdg ebek ebfh ebij ebik)
    (fun erfi _ => cyrbhjkmldfi P erbh erbi erdf erdl erfi erhj erjk erkm erlm)
    (fun _ ebfj => cybahikedgbcfj P ebah ebaj ebbc ebbg ebcf ebde ebdg ebek ebfj ebhi ebik)
    (fun _ ebfk => cybademihgbcfk P ebad ebak ebbc ebbg ebcf ebde ebem ebfk ebgh ebhi ebim)
    (fun _ ebfl => cybaflcbgdekih P ebaf ebah ebbc ebbg ebcl ebde ebdg ebek ebfl ebhi ebik)
    (fun _ ebfm => cybabgdekihcfm P ebab ebam ebbg ebcf ebch ebde ebdg ebek ebfm ebhi ebik))
    (fun _ ebdf => cybabghimekcfd P ebab ebad ebbg ebcf ebck ebdf ebek ebem ebgh ebhi ebim)
    (fun erdg _ => cyrbdgkfhjlm P erbd erbm erdg erfh erfk ergk erhj erjl erlm)
    (fun _ ebdh => cybahdcbgfekij P ebah ebaj ebbc ebbg ebcd ebdh ebef ebek ebfg ebij ebik)
    (fun erdi _ => cyrbidfhjkml P erbi erbl erdf erdi erfh erhj erjk erkm erlm)
    (fun _ ebdj => cybahikefgbcdj P ebah ebaj ebbc ebbg ebcd ebdj ebef ebek ebfg ebhi ebik)
    (fun _ ebdk => cybafemihgbcdk P ebaf ebak ebbc ebbg ebcd ebdk ebef ebem ebgh ebhi ebim)
    (fun _ ebdl => cybadlcbgfekih P ebad ebah ebbc ebbg ebcl ebdl ebef ebek ebfg ebhi ebik)
    (fun _ ebdm => cybabgfekihcdm P ebab ebam ebbg ebcd ebch ebdm ebef ebek ebfg ebhi ebik))
    (fun _ ebbj => cybabjckihgfed P ebab ebad ebbj ebcj ebck ebde ebef ebfg ebgh ebhi ebik)
    (fun _ ebbk => cybabkchijgfed P ebab ebad ebbk ebch ebck ebde ebef ebfg ebgj ebhi ebij)
    (fun _ ebbl => cybablcdefghij P ebab ebaj ebbl ebcd ebcl ebde ebef ebfg ebgh ebhi ebij)
    (fun _ ebbm => cybabmedcjihgf P ebab ebaf ebbm ebcd ebcj ebde ebem ebfg ebgh ebhi ebij)))))
    (fun ebal => piece2276 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebef ebek ebem ebfg ebgh ebgj ebgl ebgm ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfl erfm ergk erhj erhk erjk erjl erkl erkm erlm)))))))
theorem piece2481 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgl : P.b 6 11) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergk : P.r 6 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_7 P
    (fun ereh => cyrbdfjklmeh P erbd erbh erdf ereh erem erfj erjk erkl erlm)
    (fun ebeh => fork1_4 P
    (fun erbe => cyrbemdfhjkl P erbe erbl erdf erdm erem erfh erhj erjk erkl)
    (fun ebbe => fork1_6 P
    (fun erbg => cyrbgkdfhjlm P erbg erbm erdf erdk erfh ergk erhj erjl erlm)
    (fun ebbg => fork3_6 P
    (fun erdg => cyrbfhjlmdgk P erbf erbk erdg erdm erfh ergk erhj erjl erlm)
    (fun ebdg => fork0_11 P
    (fun eral => fork0_7 P
    (fun erah => cyrahbdfjkml P erah eral erbd erbh erdf erfj erjk erkm erlm)
    (fun ebah => fork0_3 P
    (fun erad => cyradbfhjkml P erad eral erbd erbf erfh erhj erjk erkm erlm)
    (fun ebad => fork0_5 P
    (fun eraf => cyrafbdhjkml P eraf eral erbd erbf erdh erhj erjk erkm erlm)
    (fun ebaf => star1 P
    (fun erab _ => cyrabdfhjkml P erab eral erbd erdf erfh erhj erjk erkm erlm)
    (fun erbc ebbc => fork2_11 P
    (fun ercl => cyrbclmkjhfd P erbc erbd ercl erdf erfh erhj erjk erkm erlm)
    (fun ebcl => fork2_9 P
    (fun ercj => cyrbcjdfhkml P erbc erbl ercj erdf erdj erfh erhk erkm erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbchdfjkml P erbc erbl erch erdf erdh erfj erjk erkm erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbcfdhjkml P erbc erbl ercf erdf erdh erhj erjk erkm erlm)
    (fun ebcf => star3 P
    (fun erad _ => cyradbmkjhfl P erad eral erbd erbm erfh erfl erhj erjk erkm)
    (fun _ ebbd => cybadbckijghef P ebad ebaf ebbc ebbd ebck ebef ebeh ebgh ebgj ebij ebik)
    (fun ercd _ => cyrbcdfhjkml P erbc erbl ercd erdf erfh erhj erjk erkm erlm)
    (fun erde _ => cyrbdemfhjkl P erbd erbl erde erem erfh erfm erhj erjk erkl)
    (fun _ ebdf => cybabehgjikcfd P ebab ebad ebbe ebcf ebck ebdf ebeh ebgh ebgj ebij ebik)
    (fun erdg _ => cyrbdgkfhjlm P erbd erbm erdg erfh erfk ergk erhj erjl erlm)
    (fun _ ebdh => cybabefgjikchd P ebab ebad ebbe ebch ebck ebdh ebef ebfg ebgj ebij ebik)
    (fun erdi _ => star5 P
    (fun eraf _ => cyrafbhjkmdl P eraf eral erbf erbh erdl erdm erhj erjk erkm)
    (fun _ ebbf => cybadehgjikcbf P ebad ebaf ebbc ebbf ebck ebde ebeh ebgh ebgj ebij ebik)
    (fun ercf _ => cyrbcfdlmkjh P erbc erbh ercf erdf erdl erhj erjk erkm erlm)
    (fun _ ebdf => cybabehgjikcdf P ebab ebaf ebbe ebcd ebck ebdf ebeh ebgh ebgj ebij ebik)
    (fun eref _ => cyrbfemdlkjh P erbf erbh erdl erdm eref erem erhj erjk erkl)
    (fun erfg _ => cyrbfgkdmljh P erbf erbh erdk erdm erfg ergk erhj erjl erlm)
    (fun _ ebfh => cybabedgjikchf P ebab ebaf ebbe ebch ebck ebde ebdg ebfh ebgj ebij ebik)
    (fun erfi _ => cyrbfidhjkml P erbf erbl erdh erdi erfi erhj erjk erkm erlm)
    (fun _ ebfj => cybabedghikcjf P ebab ebaf ebbe ebcj ebck ebde ebdg ebfj ebgh ebhi ebik)
    (fun _ ebfk => cybabedghijckf P ebab ebaf ebbe ebcj ebck ebde ebdg ebfk ebgh ebhi ebij)
    (fun _ ebfl => cybabedghijclf P ebab ebaf ebbe ebcj ebcl ebde ebdg ebfl ebgh ebhi ebij)
    (fun _ ebfm => cybabedghijcmf P ebab ebaf ebbe ebcj ebcm ebde ebdg ebfm ebgh ebhi ebij))
    (fun _ ebdj => cybabefghikcjd P ebab ebad ebbe ebcj ebck ebdj ebef ebfg ebgh ebhi ebik)
    (fun _ ebdk => cybabefghijckd P ebab ebad ebbe ebcj ebck ebdk ebef ebfg ebgh ebhi ebij)
    (fun _ ebdl => cybabefghijcld P ebab ebad ebbe ebcj ebcl ebdl ebef ebfg ebgh ebhi ebij)
    (fun _ ebdm => cybabefghijcmd P ebab ebad ebbe ebcj ebcm ebdm ebef ebfg ebgh ebhi ebij))))))
    (fun _ ebbd => cybabdckehijgf P ebab ebaf ebbd ebcd ebck ebeh ebek ebfg ebgj ebhi ebij)
    (fun erbe _ => cyrbdfhjklme P erbd erbe erdf erem erfh erhj erjk erkl erlm)
    (fun _ ebbf => cybafbcdehgjik P ebaf ebak ebbc ebbf ebcd ebde ebeh ebgh ebgj ebij ebik)
    (fun erbg _ => cyrbdfhjlmkg P erbd erbg erdf erfh ergk erhj erjl erkm erlm)
    (fun _ ebbh => cybabhefgjikcd P ebab ebad ebbh ebcd ebck ebef ebeh ebfg ebgj ebij ebik)
    (fun erbi _ => star3 P
    (fun erad _ => cyradbmkjhfl P erad eral erbd erbm erfh erfl erhj erjk erkm)
    (fun _ ebbd => cybadbckehijgf P ebad ebaf ebbc ebbd ebck ebeh ebek ebfg ebgj ebhi ebij)
    (fun ercd ebcd => star5 P
    (fun eraf _ => cyrafbhjkmdl P eraf eral erbf erbh erdl erdm erhj erjk erkm)
    (fun _ ebbf => cybafbcdekijgh P ebaf ebah ebbc ebbf ebcd ebde ebek ebgh ebgj ebij ebik)
    (fun ercf _ => cyrbfcdhjkml P erbf erbl ercd ercf erdh erhj erjk erkm erlm)
    (fun _ ebdf => cybafdcbekijgh P ebaf ebah ebbc ebbe ebcd ebdf ebek ebgh ebgj ebij ebik)
    (fun eref _ => cyrbfemdlkjh P erbf erbh erdl erdm eref erem erhj erjk erkl)
    (fun erfg _ => cyrbfgkdmljh P erbf erbh erdk erdm erfg ergk erhj erjl erlm)
    (fun _ ebfh => cybabcdgjikehf P ebab ebaf ebbc ebcd ebdg ebeh ebek ebfh ebgj ebij ebik)
    (fun erfi _ => cyrbhjkmldfi P erbh erbi erdf erdl erfi erhj erjk erkm erlm)
    (fun _ ebfj => cybabcdghikejf P ebab ebaf ebbc ebcd ebdg ebej ebek ebfj ebgh ebhi ebik)
    (fun _ ebfk => cybadgjihebckf P ebad ebaf ebbc ebbe ebck ebdg ebeh ebfk ebgj ebhi ebij)
    (fun _ ebfl => cybaflebcdghij P ebaf ebaj ebbc ebbe ebcd ebdg ebel ebfl ebgh ebhi ebij)
    (fun _ ebfm => cybadghijebcmf P ebad ebaf ebbc ebbe ebcm ebdg ebej ebfm ebgh ebhi ebij))
    (fun erde _ => cyrbdemfhjkl P erbd erbl erde erem erfh erfm erhj erjk erkl)
    (fun _ ebdf => cybafdcbehgjik P ebaf ebak ebbc ebbe ebcd ebdf ebeh ebgh ebgj ebij ebik)
    (fun erdg _ => cyrbdgkfhjlm P erbd erbm erdg erfh erfk ergk erhj erjl erlm)
    (fun _ ebdh => cybahdcbefgjik P ebah ebak ebbc ebbe ebcd ebdh ebef ebfg ebgj ebij ebik)
    (fun erdi _ => cyrbidfhjkml P erbi erbl erdf erdi erfh erhj erjk erkm erlm)
    (fun _ ebdj => cybajdcbefghik P ebaj ebak ebbc ebbe ebcd ebdj ebef ebfg ebgh ebhi ebik)
    (fun _ ebdk => cybahijgfebcdk P ebah ebak ebbc ebbe ebcd ebdk ebef ebfg ebgj ebhi ebij)
    (fun _ ebdl => cybadlebckihgf P ebad ebaf ebbc ebbe ebck ebdl ebel ebfg ebgh ebhi ebik)
    (fun _ ebdm => cybafghijebcdm P ebaf ebam ebbc ebbe ebcd ebdm ebej ebfg ebgh ebhi ebij))
    (fun _ ebbj => cybabjefghikcd P ebab ebad ebbj ebcd ebck ebef ebej ebfg ebgh ebhi ebik)
    (fun _ ebbk => cybabkcdehijgf P ebab ebaf ebbk ebcd ebck ebde ebeh ebfg ebgj ebhi ebij)
    (fun _ ebbl => cybabledckihgf P ebab ebaf ebbl ebcd ebck ebde ebel ebfg ebgh ebhi ebik)
    (fun _ ebbm => cybabmcdejihgf P ebab ebaf ebbm ebcd ebcm ebde ebej ebfg ebgh ebhi ebij)))))
    (fun ebal => piece2476 P ebab ebaj ebak ebal ebam ebbc ebbe ebbg ebcd ebck ebcm ebde ebdg ebef ebeh ebej ebek ebel ebfg ebgh ebgj ebgl ebgm ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erem erfh erfj erfk erfl erfm ergk erhj erhk erjk erjl erkl erkm erlm)))))
theorem piece2618 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgl : P.b 6 11) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergk : P.r 6 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork5_8 P
    (fun erfi => cyrbdhjklfim P erbd erbm erdh erfi erfl erhj erim erjk erkl)
    (fun ebfi => fork0_11 P
    (fun eral => fork0_3 P
    (fun erad => cyradbfhjkml P erad eral erbd erbf erfh erhj erjk erkm erlm)
    (fun ebad => fork0_5 P
    (fun eraf => cyrafbdhjkml P eraf eral erbd erbf erdh erhj erjk erkm erlm)
    (fun ebaf => fork0_7 P
    (fun erah => cyrahbdfjkml P erah eral erbd erbh erdf erfj erjk erkm erlm)
    (fun ebah => star1 P
    (fun erab _ => cyrabdfhjkml P erab eral erbd erdf erfh erhj erjk erkm erlm)
    (fun erbc _ => fork2_11 P
    (fun ercl => cyrbclmkjhfd P erbc erbd ercl erdf erfh erhj erjk erkm erlm)
    (fun ebcl => fork2_5 P
    (fun ercf => cyrbcfdhjkml P erbc erbl ercf erdf erdh erhj erjk erkm erlm)
    (fun ebcf => fork2_9 P
    (fun ercj => cyrbcjdfhkml P erbc erbl ercj erdf erdj erfh erhk erkm erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbchdfjkml P erbc erbl erch erdf erdh erfj erjk erkm erlm)
    (fun ebch => star3 P
    (fun erad _ => cyradbmkjhfl P erad eral erbd erbm erfh erfl erhj erjk erkm)
    (fun _ ebbd => cybabdcjghikef P ebab ebaf ebbd ebcd ebcj ebef ebek ebgh ebgj ebhi ebik)
    (fun ercd _ => cyrbcdfhjkml P erbc erbl ercd erdf erfh erhj erjk erkm erlm)
    (fun erde ebde => star5 P
    (fun eraf _ => cyrafbhjkmdl P eraf eral erbf erbh erdl erdm erhj erjk erkm)
    (fun _ ebbf => cybabfcjghiked P ebab ebad ebbf ebcf ebcj ebde ebek ebgh ebgj ebhi ebik)
    (fun ercf _ => cyrbcfdlmkjh P erbc erbh ercf erdf erdl erhj erjk erkm erlm)
    (fun _ ebdf => cybabghikemcdf P ebab ebaf ebbg ebcd ebcm ebdf ebek ebem ebgh ebhi ebik)
    (fun eref _ => cyrbfedhjkml P erbf erbl erde erdh eref erhj erjk erkm erlm)
    (fun erfg _ => cyrbfgkdmljh P erbf erbh erdk erdm erfg ergk erhj erjl erlm)
    (fun _ ebfh => cybabgdekijcfh P ebab ebah ebbg ebcf ebcj ebde ebdg ebek ebfh ebij ebik)
    (fun erfi _ => cyrbfimdlkjh P erbf erbh erdl erdm erfi erhj erim erjk erkl)
    (fun _ ebfj => cybabgdekihcfj P ebab ebaj ebbg ebcf ebch ebde ebdg ebek ebfj ebhi ebik)
    (fun _ ebfk => cybabgmedihcfk P ebab ebak ebbg ebcf ebch ebde ebdi ebem ebfk ebgm ebhi)
    (fun _ ebfl => cybabgdekihclf P ebab ebaf ebbg ebch ebcl ebde ebdg ebek ebfl ebhi ebik)
    (fun _ ebfm => cybabgdekihcfm P ebab ebam ebbg ebcf ebch ebde ebdg ebek ebfm ebhi ebik))
    (fun _ ebdf => cybabghikemcfd P ebab ebad ebbg ebcf ebcm ebdf ebek ebem ebgh ebhi ebik)
    (fun erdg _ => cyrbdgkfhjlm P erbd erbm erdg erfh erfk ergk erhj erjl erlm)
    (fun _ ebdh => cybabgfekijcdh P ebab ebah ebbg ebcd ebcj ebdh ebef ebek ebfg ebij ebik)
    (fun erdi _ => cyrbdimfhjkl P erbd erbl erdi erfh erfm erhj erim erjk erkl)
    (fun _ ebdj => cybabgfekihcdj P ebab ebaj ebbg ebcd ebch ebdj ebef ebek ebfg ebhi ebik)
    (fun _ ebdk => cybabgmefihcdk P ebab ebak ebbg ebcd ebch ebdk ebef ebem ebfi ebgm ebhi)
    (fun _ ebdl => cybabgfekihcld P ebab ebad ebbg ebch ebcl ebdl ebef ebek ebfg ebhi ebik)
    (fun _ ebdm => cybabgfekihcdm P ebab ebam ebbg ebcd ebch ebdm ebef ebek ebfg ebhi ebik))))))
    (fun _ ebbd => cybabdckefgjih P ebab ebah ebbd ebcd ebck ebef ebek ebfg ebgj ebhi ebij)
    (fun erbe ebbe => fork4_11 P
    (fun erel => cyrbdfhjkmle P erbd erbe erdf erel erfh erhj erjk erkm erlm)
    (fun ebel => fork4_9 P
    (fun erej => cyrbejdfhkml P erbe erbl erdf erdj erej erfh erhk erkm erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbehdfjkml P erbe erbl erdf erdh ereh erfj erjk erkm erlm)
    (fun ebeh => star3 P
    (fun erad _ => cyradbmkjhfl P erad eral erbd erbm erfh erfl erhj erjk erkm)
    (fun _ ebbd => cybadbckejihgf P ebad ebaf ebbc ebbd ebck ebej ebek ebfg ebgh ebhi ebij)
    (fun ercd ebcd => star5 P
    (fun eraf _ => cyrafbhjkmdl P eraf eral erbf erbh erdl erdm erhj erjk erkm)
    (fun _ ebbf => cybafbcdekijgh P ebaf ebah ebbc ebbf ebcd ebde ebek ebgh ebgj ebij ebik)
    (fun ercf _ => cyrbfcdhjkml P erbf erbl ercd ercf erdh erhj erjk erkm erlm)
    (fun _ ebdf => cybafdcbekijgh P ebaf ebah ebbc ebbe ebcd ebdf ebek ebgh ebgj ebij ebik)
    (fun eref _ => cyrbefdlmkjh P erbe erbh erdf erdl eref erhj erjk erkm erlm)
    (fun erfg _ => cyrbfgkdmljh P erbf erbh erdk erdm erfg ergk erhj erjl erlm)
    (fun _ ebfh => cybabcdgjikehf P ebab ebaf ebbc ebcd ebdg ebeh ebek ebfh ebgj ebij ebik)
    (fun erfi _ => cyrbfimdlkjh P erbf erbh erdl erdm erfi erhj erim erjk erkl)
    (fun _ ebfj => cybabcdghikejf P ebab ebaf ebbc ebcd ebdg ebej ebek ebfj ebgh ebhi ebik)
    (fun _ ebfk => cybadghijebckf P ebad ebaf ebbc ebbe ebck ebdg ebej ebfk ebgh ebhi ebij)
    (fun _ ebfl => cybabcdghijelf P ebab ebaf ebbc ebcd ebdg ebej ebel ebfl ebgh ebhi ebij)
    (fun _ ebfm => cybadghijebcmf P ebad ebaf ebbc ebbe ebcm ebdg ebej ebfm ebgh ebhi ebij))
    (fun erde _ => cyrbedfhjkml P erbe erbl erde erdf erfh erhj erjk erkm erlm)
    (fun _ ebdf => cybafdcbekijgh P ebaf ebah ebbc ebbe ebcd ebdf ebek ebgh ebgj ebij ebik)
    (fun erdg _ => cyrbdgkfhjlm P erbd erbm erdg erfh erfk ergk erhj erjl erlm)
    (fun _ ebdh => cybafgjikebcdh P ebaf ebah ebbc ebbe ebcd ebdh ebek ebfg ebgj ebij ebik)
    (fun erdi _ => cyrbdimfhjkl P erbd erbl erdi erfh erfm erhj erim erjk erkl)
    (fun _ ebdj => cybafghikebcdj P ebaf ebaj ebbc ebbe ebcd ebdj ebek ebfg ebgh ebhi ebik)
    (fun _ ebdk => cybafgjihebcdk P ebaf ebak ebbc ebbe ebcd ebdk ebeh ebfg ebgj ebhi ebij)
    (fun _ ebdl => cybabckifgheld P ebab ebad ebbc ebck ebdl ebeh ebel ebfg ebfi ebgh ebik)
    (fun _ ebdm => cybafghijebcdm P ebaf ebam ebbc ebbe ebcd ebdm ebej ebfg ebgh ebhi ebij)))))
    (fun _ ebbf => cybabfedckijgh P ebab ebah ebbf ebcd ebck ebde ebef ebgh ebgj ebij ebik)
    (fun erbg _ => cyrbdfhjlmkg P erbd erbg erdf erfh ergk erhj erjl erkm erlm)
    (fun _ ebbh => cybahbcdefgjik P ebah ebak ebbc ebbh ebcd ebde ebef ebfg ebgj ebij ebik)
    (fun erbi _ => cyrbdfhjklmi P erbd erbi erdf erfh erhj erim erjk erkl erlm)
    (fun _ ebbj => cybajbcdefghik P ebaj ebak ebbc ebbj ebcd ebde ebef ebfg ebgh ebhi ebik)
    (fun _ ebbk => cybabkcdefgjih P ebab ebah ebbk ebcd ebck ebde ebef ebfg ebgj ebhi ebij)
    (fun _ ebbl => cybablgdckefih P ebab ebah ebbl ebcd ebck ebdg ebef ebek ebfi ebgl ebhi)
    (fun _ ebbm => cybabmcdefgjih P ebab ebah ebbm ebcd ebcm ebde ebef ebfg ebgj ebhi ebij)))))
    (fun ebal => piece2616 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebck ebcm ebde ebdg ebdi ebef ebek ebem ebfg ebfi ebgh ebgj ebgl ebhi ebij ebik ebil erbd erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfl erfm ergk erhj erhk erim erjk erjl erkl erkm erlm))
theorem piece3130 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgl : P.b 6 11) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergk : P.r 6 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_11 P
    (fun eral => fork0_3 P
    (fun erad => cyradbfhjkml P erad eral erbd erbf erfh erhj erjk erkm erlm)
    (fun ebad => fork0_7 P
    (fun erah => cyrahbdfjkml P erah eral erbd erbh erdf erfj erjk erkm erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyrafbdhjkml P eraf eral erbd erbf erdh erhj erjk erkm erlm)
    (fun ebaf => fork2_11 P
    (fun ercl => fork2_9 P
    (fun ercj => cyrbdfhkmlcj P erbd erbj ercj ercl erdf erfh erhk erkm erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbdfjkmlch P erbd erbh erch ercl erdf erfj erjk erkm erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbdhjkmlcf P erbd erbf ercf ercl erdh erhj erjk erkm erlm)
    (fun ebcf => star1 P
    (fun erab _ => cyrabdfhjkml P erab eral erbd erdf erfh erhj erjk erkm erlm)
    (fun erbc _ => cyrbclmkjhfd P erbc erbd ercl erdf erfh erhj erjk erkm erlm)
    (fun _ ebbd => cybabdcjghikef P ebab ebaf ebbd ebcd ebcj ebef ebek ebgh ebgj ebhi ebik)
    (fun erbe ebbe => fork4_11 P
    (fun erel => cyrbdfhjkmle P erbd erbe erdf erel erfh erhj erjk erkm erlm)
    (fun ebel => fork4_9 P
    (fun erej => cyrbejdfhkml P erbe erbl erdf erdj erej erfh erhk erkm erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbehdfjkml P erbe erbl erdf erdh ereh erfj erjk erkm erlm)
    (fun ebeh => star3 P
    (fun erad _ => cyradbfhjkml P erad eral erbd erbf erfh erhj erjk erkm erlm)
    (fun _ ebbd => cybadbchgjikef P ebad ebaf ebbc ebbd ebch ebef ebek ebgh ebgj ebij ebik)
    (fun ercd _ => cyrbdclmkjhf P erbd erbf ercd ercl erfh erhj erjk erkm erlm)
    (fun erde _ => cyrbedfhjkml P erbe erbl erde erdf erfh erhj erjk erkm erlm)
    (fun _ ebdf => cybabekijghcfd P ebab ebad ebbe ebcf ebch ebdf ebek ebgh ebgj ebij ebik)
    (fun erdg _ => cyrbdgkfhjlm P erbd erbm erdg erfh erfk ergk erhj erjl erlm)
    (fun _ ebdh => cybabekijgfchd P ebab ebad ebbe ebcf ebch ebdh ebek ebfg ebgj ebij ebik)
    (fun erdi _ => star5 P
    (fun eraf _ => cyrafbdhjkml P eraf eral erbd erbf erdh erhj erjk erkm erlm)
    (fun _ ebbf => cybadekijghcbf P ebad ebaf ebbc ebbf ebch ebde ebek ebgh ebgj ebij ebik)
    (fun ercf _ => cyrbdhjkmlcf P erbd erbf ercf ercl erdh erhj erjk erkm erlm)
    (fun _ ebdf => cybabekijghcdf P ebab ebaf ebbe ebcd ebch ebdf ebek ebgh ebgj ebij ebik)
    (fun eref _ => cyrbefdlmkjh P erbe erbh erdf erdl eref erhj erjk erkm erlm)
    (fun erfg _ => cyrbfgkdmljh P erbf erbh erdk erdm erfg ergk erhj erjl erlm)
    (fun _ ebfh => cybabekijgdchf P ebab ebaf ebbe ebcd ebch ebdg ebek ebfh ebgj ebij ebik)
    (fun erfi _ => cyrbfidhjkml P erbf erbl erdh erdi erfi erhj erjk erkm erlm)
    (fun _ ebfj => cybabekihgdcjf P ebab ebaf ebbe ebcd ebcj ebdg ebek ebfj ebgh ebhi ebik)
    (fun _ ebfk => cybabehijgdckf P ebab ebaf ebbe ebcd ebck ebdg ebeh ebfk ebgj ebhi ebij)
    (fun _ ebfl => cybabcdghijelf P ebab ebaf ebbc ebcd ebdg ebej ebel ebfl ebgh ebhi ebij)
    (fun _ ebfm => cybabejihgdcmf P ebab ebaf ebbe ebcd ebcm ebdg ebej ebfm ebgh ebhi ebij))
    (fun _ ebdj => cybabekihgfcjd P ebab ebad ebbe ebcf ebcj ebdj ebek ebfg ebgh ebhi ebik)
    (fun _ ebdk => cybabehijgfckd P ebab ebad ebbe ebcf ebck ebdk ebeh ebfg ebgj ebhi ebij)
    (fun _ ebdl => cybabcfghijeld P ebab ebad ebbc ebcf ebdl ebej ebel ebfg ebgh ebhi ebij)
    (fun _ ebdm => cybabejihgfcmd P ebab ebad ebbe ebcf ebcm ebdm ebej ebfg ebgh ebhi ebij)))))
    (fun _ ebbf => cybabfcjghiked P ebab ebad ebbf ebcf ebcj ebde ebek ebgh ebgj ebhi ebik)
    (fun erbg _ => cyrbdfhjlmkg P erbd erbg erdf erfh ergk erhj erjl erkm erlm)
    (fun _ ebbh => cybabhckijgfed P ebab ebad ebbh ebch ebck ebde ebef ebfg ebgj ebij ebik)
    (fun erbi _ => star3 P
    (fun erad _ => cyradbfhjkml P erad eral erbd erbf erfh erhj erjk erkm erlm)
    (fun _ ebbd => cybabdcfekijgh P ebab ebah ebbd ebcd ebcf ebef ebek ebgh ebgj ebij ebik)
    (fun ercd _ => cyrbdclmkjhf P erbd erbf ercd ercl erfh erhj erjk erkm erlm)
    (fun erde ebde => star5 P
    (fun eraf _ => cyrafbdhjkml P eraf eral erbd erbf erdh erhj erjk erkm erlm)
    (fun _ ebbf => cybabfcdekijgh P ebab ebah ebbf ebcd ebcf ebde ebek ebgh ebgj ebij ebik)
    (fun ercf _ => cyrbdhjkmlcf P erbd erbf ercf ercl erdh erhj erjk erkm erlm)
    (fun _ ebdf => cybabghimekcdf P ebab ebaf ebbg ebcd ebck ebdf ebek ebem ebgh ebhi ebim)
    (fun eref _ => cyrbfedhjkml P erbf erbl erde erdh eref erhj erjk erkm erlm)
    (fun erfg _ => cyrbfgkdmljh P erbf erbh erdk erdm erfg ergk erhj erjl erlm)
    (fun _ ebfh => cybahfcbgdekij P ebah ebaj ebbc ebbg ebcf ebde ebdg ebek ebfh ebij ebik)
    (fun erfi _ => cyrbhjkmldfi P erbh erbi erdf erdl erfi erhj erjk erkm erlm)
    (fun _ ebfj => cybahikedgbcfj P ebah ebaj ebbc ebbg ebcf ebde ebdg ebek ebfj ebhi ebik)
    (fun _ ebfk => cybademihgbcfk P ebad ebak ebbc ebbg ebcf ebde ebem ebfk ebgh ebhi ebim)
    (fun _ ebfl => cybabchikedglf P ebab ebaf ebbc ebch ebde ebdg ebek ebfl ebgl ebhi ebik)
    (fun _ ebfm => cybabgdekihcmf P ebab ebaf ebbg ebch ebcm ebde ebdg ebek ebfm ebhi ebik))
    (fun _ ebdf => cybabghimekcfd P ebab ebad ebbg ebcf ebck ebdf ebek ebem ebgh ebhi ebim)
    (fun erdg _ => cyrbdgkfhjlm P erbd erbm erdg erfh erfk ergk erhj erjl erlm)
    (fun _ ebdh => cybahdcbgfekij P ebah ebaj ebbc ebbg ebcd ebdh ebef ebek ebfg ebij ebik)
    (fun erdi _ => cyrbidfhjkml P erbi erbl erdf erdi erfh erhj erjk erkm erlm)
    (fun _ ebdj => cybahikefgbcdj P ebah ebaj ebbc ebbg ebcd ebdj ebef ebek ebfg ebhi ebik)
    (fun _ ebdk => cybafemihgbcdk P ebaf ebak ebbc ebbg ebcd ebdk ebef ebem ebgh ebhi ebim)
    (fun _ ebdl => cybabchikefgld P ebab ebad ebbc ebch ebdl ebef ebek ebfg ebgl ebhi ebik)
    (fun _ ebdm => cybabgfekihcmd P ebab ebad ebbg ebch ebcm ebdm ebef ebek ebfg ebhi ebik))
    (fun _ ebbj => cybabjckihgfed P ebab ebad ebbj ebcj ebck ebde ebef ebfg ebgh ebhi ebik)
    (fun _ ebbk => cybabkchijgfed P ebab ebad ebbk ebch ebck ebde ebef ebfg ebgj ebhi ebij)
    (fun _ ebbl => cybablgfekihcd P ebab ebad ebbl ebcd ebch ebef ebek ebfg ebgl ebhi ebik)
    (fun _ ebbm => cybabmcjihgfed P ebab ebad ebbm ebcj ebcm ebde ebef ebfg ebgh ebhi ebij)))))
    (fun ebcl => piece2722 P ebab ebad ebaf ebah ebaj ebak ebbc ebbg ebcd ebck ebcl ebcm ebde ebdg ebef ebek ebem ebfg ebgh ebgj ebgm ebhi ebij ebik ebim eral erbd erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfl erfm ergk erhj erhk erjk erjl erkl erkm erlm)))))
    (fun ebal => fork2_11 P
    (fun ercl => fork2_9 P
    (fun ercj => cyrbdfhkmlcj P erbd erbj ercj ercl erdf erfh erhk erkm erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbdfjkmlch P erbd erbh erch ercl erdf erfj erjk erkm erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbdhjkmlcf P erbd erbf ercf ercl erdh erhj erjk erkm erlm)
    (fun ebcf => piece2795 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebcm ebde ebdg ebef ebek ebem ebfg ebgh ebgj ebgl ebgm ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm ercl erdf erdh erdj erdk erdl erdm erfh erfj erfk erfl erfm ergk erhj erhk erjk erjl erkl erkm erlm))))
    (fun ebcl => piece3128 P ebab ebaj ebak ebal ebam ebbc ebbg ebcd ebck ebcl ebcm ebde ebdg ebef ebek ebem ebfg ebgh ebgj ebgl ebgm ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erfh erfj erfk erfl erfm ergk erhj erhk erhl erjk erjl erkl erkm erlm))
theorem piece3502 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebeg : P.b 4 6) (ebei : P.b 4 8) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhj : P.b 7 9) (ebhk : P.b 7 10) (ebij : P.b 8 9) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdg : P.r 3 6) (erem : P.r 4 12) (erfi : P.r 5 8) (erfj : P.r 5 9) (ergi : P.r 6 8) (ergj : P.r 6 9) (ergk : P.r 6 10) (erhm : P.r 7 12) (erik : P.r 8 10) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork2_8 P
    (fun erci => cyrbdfjgkmci P erbd erbi erci ercm erdf erfj ergj ergk erkm)
    (fun ebci => fork2_6 P
    (fun ercg => cyrbdfikjmcg P erbd erbg ercg ercm erdf erfi erik erjk erjm)
    (fun ebcg => piece3500 P ebab ebad ebbc ebcd ebcg ebci ebcj ebck ebde ebdm ebef ebeg ebei ebfg ebgh ebhi ebhj ebhk ebij eram erbd erbf ercm erdf erdg erem erfi ergi ergj erhm erik erjk erjm erkm))
theorem piece3540 (ebab : P.b 0 1) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebci : P.b 2 8) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebef : P.b 4 5) (ebeg : P.b 4 6) (ebei : P.b 4 8) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhj : P.b 7 9) (ebhk : P.b 7 10) (ebij : P.b 8 9) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdg : P.r 3 6) (erem : P.r 4 12) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erhm : P.r 7 12) (erik : P.r 8 10) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork2_6 P
    (fun ercg => cyrbdfikjmcg P erbd erbg ercg ercm erdf erfi erik erjk erjm)
    (fun ebcg => fork2_5 P
    (fun ercf => cyrbdgikjmcf P erbd erbf ercf ercm erdg ergi erik erjk erjm)
    (fun ebcf => piece3538 P ebab ebbc ebbe ebbm ebcd ebcf ebcg ebci ebcj ebck ebef ebeg ebei ebfg ebgh ebhi ebhj ebhk ebij eram erbd erbf ercm erdg erem erfi ergi ergj erhm erik erjk erjm erkm))
theorem piece3612 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebei : P.b 4 8) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (erhm : P.r 7 12) (erik : P.r 8 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  fork6_12 P
    (fun ergm => fork6_8 P
    (fun ergi => cyrbdhfjmgik P erbd erbk erdh erfh erfj ergi ergm erik erjm)
    (fun ebgi => piece3591 P ebab ebad ebaf ebbc ebcd ebcj ebef ebeh ebgh ebgi ebij eram erbd erbf erbh erbj erbk erbm ercm erdf erdh erdj erdk erdm erem erfh erfj ergm erhk erhm erik erim erjk erjm))
    (fun ebgm => fork10_12 P
    (fun erkm => piece3609 P ebab ebad ebaf ebaj ebbc ebbe ebcd ebcj ebck ebde ebei ebfg ebgh ebgk ebhi ebij eram erbd erbf erbh erbj erbm ercm erdf erdh erdj erdm erem erfj erfk erfm erhk erhm erik erim erjk erjm erkm)
    (fun ebkm => cybabehijckmgf P ebab ebaf ebbe ebcj ebck ebeh ebfg ebgm ebhi ebij ebkm))
theorem piece3637 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebci : P.b 2 8) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erik : P.r 8 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  fork6_12 P
    (fun ergm => fork1_6 P
    (fun erbg => cyrbdhfjkimg P erbd erbg erdh erfh erfj ergm erik erim erjk)
    (fun ebbg => piece3624 P ebab ebad ebaf ebbg ebcd ebcf ebci ebcj ebck ebde ebef ebek ebgh ebhi ebij eram erbd erbf erbh erbj erbm ercm erdf erdh erdj erfh erfj ergm erhk erhm erik erim erjk erjm))
    (fun ebgm => piece3636 P ebad ebaf ebah ebai ebaj ebak ebcd ebcf ebci ebcj ebck ebde ebef ebek ebem ebfg ebgh ebgk ebgm ebhi ebij eram erbd erbf erbh erbj erbm ercm erdf erdh erdj erfh erfj erhk erhm erik erim erjk erjm)
theorem piece3652 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erik : P.r 8 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  fork4_9 P
    (fun erej => cyrbdfhkimej P erbd erbj erdf erej erem erfh erhk erik erim)
    (fun ebej => fork4_8 P
    (fun erei => cyrbdhfjmeik P erbd erbk erdh erei erem erfh erfj erik erjm)
    (fun ebei => piece3650 P ebab ebad ebaf ebbc ebbe ebcd ebck ebde ebei ebej ebek ebfg ebgh ebhi ebij eram erbd erbf erbh erbj erbm erdf erdh erdj erdm erem erfh erfj erhk erhm erik erim erjk erjm))
theorem piece3663 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebah : P.b 0 7) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erhk : P.r 7 10) (erhm : P.r 7 12) (erik : P.r 8 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  fork6_9 P
    (fun ergj => cyrbdfhkimgj P erbd erbj erdf erfh ergj ergm erhk erik erim)
    (fun ebgj => fork6_8 P
    (fun ergi => cyrbdhfjmgik P erbd erbk erdh erfh erfj ergi ergm erik erjm)
    (fun ebgi => piece3661 P ebab ebad ebah ebai ebbc ebbg ebcd ebck ebde ebef ebek ebfg ebgh ebgi ebgj ebgk ebhi ebij eram erbd erbf erbh erbj erbm erdf erdh erdj erdm erfh erfj ergm erhk erhm erik erim erjk erjm))
theorem piece3709 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhj : P.r 7 9) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_7 P
    (fun ereh => cyrbdfjklmeh P erbd erbh erdf ereh erem erfj erjk erkl erlm)
    (fun ebeh => fork1_4 P
    (fun erbe => cyrbdfhjklme P erbd erbe erdf erem erfh erhj erjk erkl erlm)
    (fun ebbe => piece3707 P ebab ebad ebaf ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebeh ebfg ebgh ebgm ebhi ebij ebil ebim eram erbd erbf erbl erbm ercm erdf erem erfh erfk erhj erik erjk erjl erkl erkm erlm))
theorem piece3736 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbdfhklmcj P erbd erbj ercj ercm erdf erfh erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbdfjklmch P erbd erbh erch ercm erdf erfj erjk erkl erlm)
    (fun ebch => piece3734 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebek ebem ebfg ebgh ebgj ebgk ebhi ebij ebil eram erbd erbf erbl erbm ercm erdf erfh erfk ergm erhj erik erjk erjl erkl erkm erlm))
theorem piece3767 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_11 P
    (fun erel => cyrbeldfhjkm P erbe erbm erdf erdl erel erfh erhj erjk erkm)
    (fun ebel => fork4_9 P
    (fun erej => cyrbejdfhkml P erbe erbl erdf erdj erej erfh erhk erkm erlm)
    (fun ebej => piece3765 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebej ebel ebem ebfg ebgh ebgm ebhi ebij ebil ebim eram erbd erbe erbf erbh erbl erbm ercm erdf erdh erdk erdl erdm erfh erfk erhj erik erjk erjl erkl erkm erlm))
theorem piece3807 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergm : P.r 6 12) (erhj : P.r 7 9) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyrahbdfjklm P erah eram erbd erbh erdf erfj erjk erkl erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyrafbdhjklm P eraf eram erbd erbf erdh erhj erjk erkl erlm)
    (fun ebaf => piece3805 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebck ebcm ebde ebef ebeh ebej ebek ebfg ebgh ebgj ebhi ebij ebil eram erbd erbf erbl erbm erdf erem erfh erfk ergm erhj erik erjk erjl erkl erkm erlm))
theorem piece3827 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (eram : P.r 0 12) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_5 P
    (fun ercf => cyrbcfdhjkml P erbc erbl ercf erdf erdh erhj erjk erkm erlm)
    (fun ebcf => fork2_9 P
    (fun ercj => cyrbcjdfhkml P erbc erbl ercj erdf erdj erfh erhk erkm erlm)
    (fun ebcj => piece3825 P ebab ebad ebaf ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebef ebeh ebfg ebgh ebgm ebhi ebij ebil ebim eram erbc erbd erbf erbh erbl erbm erdf erdh erdk erdl erdm erem erfh erfk erhj erik erjk erjl erkl erkm erlm))
theorem piece3842 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_6 P
    (fun erdg => cyrbfhjkmldg P erbf erbg erdg erdl erfh erhj erjk erkm erlm)
    (fun ebdg => fork6_9 P
    (fun ergj => cyrbgjdfhkml P erbg erbl erdf erdj erfh ergj erhk erkm erlm)
    (fun ebgj => piece3840 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebck ebcm ebde ebdg ebef ebeh ebej ebek ebel ebfg ebgh ebgj ebgl ebhi ebij ebil eram erbd erbf erbg erbh erbl erbm erdf erdh erdk erdl erdm erem erfh erfk erhj erik erjk erjl erkl erkm erlm))
theorem piece3868 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebim : P.b 8 12) (eram : P.r 0 12) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbcjdfhkml P erbc erbl ercj erdf erdj erfh erhk erkm erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbchdfjkml P erbc erbl erch erdf erdh erfj erjk erkm erlm)
    (fun ebch => piece3866 P ebab ebad ebaf ebah ebaj ebak ebal ebbg ebcd ebcf ebch ebcj ebck ebcm ebdg ebdi ebef ebek ebem ebfg ebfi ebgh ebgk ebhi ebij ebim eram erbc erbd erbf erbh erbl erbm erdf erdh erdk erdl erdm erfh erfk ergm erhj erik erjk erjl erkl erkm erlm))
theorem piece3873 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbejdfhkml P erbe erbl erdf erdj erej erfh erhk erkm erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbehdfjkml P erbe erbl erdf erdh ereh erfj erjk erkm erlm)
    (fun ebeh => piece3871 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebck ebcm ebde ebdg ebeh ebej ebek ebel ebfg ebgh ebgj ebhi ebij ebil eram erbd erbe erbf erbh erbl erbm erdf erdh erdk erdl erdm erfh erfk ergm erhj erik erjk erjl erkl erkm erlm))
theorem piece3897 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_11 P
    (fun erel => cyrbdfhjkmle P erbd erbe erdf erel erfh erhj erjk erkm erlm)
    (fun ebel => fork4_9 P
    (fun erej => cyrbejdfhkml P erbe erbl erdf erdj erej erfh erhk erkm erlm)
    (fun ebej => piece3895 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebef ebej ebel ebfg ebgh ebgm ebhi ebij ebil ebim eram erbd erbe erbf erbh erbl erbm ercl erdf erdh erdk erdl erdm erfh erfk erfl erfm erhj erik erjk erjl erkl erkm erlm))
theorem piece3913 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (eram : P.r 0 12) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_5 P
    (fun ercf => cyrbcfdhjkml P erbc erbl ercf erdf erdh erhj erjk erkm erlm)
    (fun ebcf => fork2_9 P
    (fun ercj => cyrbcjdfhkml P erbc erbl ercj erdf erdj erfh erhk erkm erlm)
    (fun ebcj => piece3911 P ebab ebad ebaf ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebef ebeh ebej ebfg ebgh ebgm ebhi ebij ebil ebim eram erbc erbd erbf erbh erbl erbm erdf erdh erdk erdl erdm erel erfh erfk erfl erfm erhj erik erjk erjl erkl erkm erlm))
theorem piece3922 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_6 P
    (fun erdg => cyrbfhjkmldg P erbf erbg erdg erdl erfh erhj erjk erkm erlm)
    (fun ebdg => fork6_9 P
    (fun ergj => cyrbgjdfhkml P erbg erbl erdf erdj erfh ergj erhk erkm erlm)
    (fun ebgj => piece3920 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebgh ebgj ebgl ebhi ebij ebil eram erbd erbf erbg erbh erbl erbm erdf erdh erdk erdl erdm erel erfh erfk erfl erfm erhj erik erjk erjl erkl erkm erlm))
theorem piece3939 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (eram : P.r 0 12) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbcjdfhkml P erbc erbl ercj erdf erdj erfh erhk erkm erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbchdfjkml P erbc erbl erch erdf erdh erfj erjk erkm erlm)
    (fun ebch => piece3937 P ebab ebad ebaf ebah ebaj ebak ebal ebbg ebcd ebcf ebch ebcj ebck ebcm ebdg ebef ebek ebel ebem ebfg ebgh ebgk ebhi ebij ebil ebim eram erbc erbd erbf erbh erbl erbm erdf erdh erdk erdl erdm erfh erfk erfl erfm ergl erhj erik erjk erjl erkl erkm erlm))
theorem piece3944 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbejdfhkml P erbe erbl erdf erdj erej erfh erhk erkm erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbehdfjkml P erbe erbl erdf erdh ereh erfj erjk erkm erlm)
    (fun ebeh => piece3942 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebeh ebej ebek ebel ebfg ebgh ebgj ebhi ebij ebil eram erbd erbe erbf erbh erbl erbm erdf erdh erdk erdl erdm erfh erfk erfl erfm ergl erhj erik erjk erjl erkl erkm erlm))
theorem piece3968 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (eram : P.r 0 12) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_4 P
    (fun erbe => cyrbedfhjklm P erbe erbm erde erdf erfh erhj erjk erkl erlm)
    (fun ebbe => fork4_9 P
    (fun erej => cyrbjedfhkml P erbj erbl erde erdf erej erfh erhk erkm erlm)
    (fun ebej => piece3966 P ebab ebad ebaf ebah ebaj ebak ebbe ebcd ebcf ebch ebck ebcl ebcm ebde ebdi ebej ebek ebel ebfi ebgh ebgk ebgl ebhi ebij ebil eram erbc erbf erbh erbj erbl erde erdf erdh erdj erdk erdl erdm erfj erfm erhj erik erjk erjl erkl erkm erlm))
theorem piece3979 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (eram : P.r 0 12) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_6 P
    (fun erbg => cyrbgdfhjklm P erbg erbm erdf erdg erfh erhj erjk erkl erlm)
    (fun ebbg => fork6_9 P
    (fun ergj => cyrbjgdfhkml P erbj erbl erdf erdg erfh ergj erhk erkm erlm)
    (fun ebgj => piece3977 P ebab ebad ebaf ebah ebaj ebak ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebhi ebij ebil ebim eram erbc erbf erbh erbj erbl erdf erdg erdh erdj erdk erdl erdm erfj erfm erhj erik erjk erjl erkl erkm erlm))
theorem piece3992 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (eram : P.r 0 12) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbhcdfjkml P erbh erbl ercd erch erdf erfj erjk erkm erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbfcdhjkml P erbf erbl ercd ercf erdh erhj erjk erkm erlm)
    (fun ebcf => piece3990 P ebab ebad ebaf ebah ebaj ebak ebbe ebcd ebcf ebch ebck ebcl ebcm ebde ebdi ebej ebek ebel ebfi ebgh ebgk ebgl ebhi ebij ebil eram erbe erbf erbh erbj erbl ercd erdf erdh erdj erdk erdl erdm erfj erfm erhj erik erjk erjl erkl erkm erlm))
theorem piece4005 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (eram : P.r 0 12) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbjcdfhkml P erbj erbl ercd ercj erdf erfh erhk erkm erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcdfjkml P erbh erbl ercd erch erdf erfj erjk erkm erlm)
    (fun ebch => piece4003 P ebab ebad ebaf ebah ebaj ebak ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebhi ebij ebil ebim eram erbf erbg erbh erbj erbl ercd erdf erdh erdj erdk erdl erdm erfj erfm erhj erik erjk erjl erkl erkm erlm))
theorem piece4010 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (eram : P.r 0 12) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbjedfhkml P erbj erbl erde erdf erej erfh erhk erkm erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhedfjkml P erbh erbl erde erdf ereh erfj erjk erkm erlm)
    (fun ebeh => piece4008 P ebab ebad ebaf ebah ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebeh ebej ebel ebfg ebfi ebgh ebgj ebhi ebij ebil eram erbf erbg erbh erbj erbl erde erdf erdh erdj erdk erdl erdm erfj erfm erhj erik erjk erjl erkl erkm erlm))
theorem piece4059 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebci : P.b 2 8) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erik : P.r 8 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  fork4_7 P
    (fun ereh => cyrbdfjkimeh P erbd erbh erdf ereh erem erfj erik erim erjk)
    (fun ebeh => fork1_4 P
    (fun erbe => cyrbdhfjkime P erbd erbe erdh erem erfh erfj erik erim erjk)
    (fun ebbe => piece4057 P ebab ebaj ebak ebbc ebbe ebcd ebcf ebch ebci ebcj ebde ebef ebeh ebej ebek ebfg ebgh ebgk ebhi ebij erbd erbf erbh erbj erbm ercm erdf erdh erdj erdm erem erfh erfj erhk erhm erik erim erjk erjm))
theorem piece4070 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erhk : P.r 7 10) (erhm : P.r 7 12) (erik : P.r 8 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  fork3_6 P
    (fun erdg => cyrbdgmikjfh P erbd erbh erdg erfh erfj ergm erik erim erjk)
    (fun ebdg => fork6_8 P
    (fun ergi => cyrbdhfjmgik P erbd erbk erdh erfh erfj ergi ergm erik erjm)
    (fun ebgi => piece4068 P ebab ebaj ebbc ebcd ebcf ebch ebcj ebde ebdg ebef ebek ebfg ebgh ebgi ebgk ebhi ebij erbd erbf erbh erbj erbm ercm erdf erdh erdj erdm erfh erfj ergm erhk erhm erik erim erjk erjm))
theorem piece4089 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergm : P.r 6 12) (erhj : P.r 7 9) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbdfjklmch P erbd erbh erch ercm erdf erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbdhjklmcf P erbd erbf ercf ercm erdh erhj erjk erkl erlm)
    (fun ebcf => piece4087 P ebab ebaj ebak ebam ebbc ebbe ebcd ebcf ebch ebck ebcl ebde ebdg ebef ebeh ebej ebel ebfg ebfi ebgh ebgj ebhi ebij ebil erbd erbf erbl erbm ercm erdf erem erfh erfk ergm erhj erik erjk erjl erkl erkm erlm))
theorem piece4116 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfk : P.r 5 10) (erhj : P.r 7 9) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyrablmkjhdf P erab eraf erbl erdf erdh erhj erjk erkm erlm)
    (fun ebaf => fork0_3 P
    (fun erad => cyrablmkjhfd P erab erad erbl erdf erfh erhj erjk erkm erlm)
    (fun ebad => piece4114 P ebab ebad ebaf ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebeh ebfg ebgh ebgm ebhi ebij ebil ebim erab erbd erbf erbh erbl erbm ercm erdf erdh erdk erdl erdm erem erfh erfk erhj erik erjk erjl erkl erkm erlm))
theorem piece4125 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbgjdfhkml P erbg erbl erdf erdj erfh ergj erhk erkm erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfhjkmldg P erbf erbg erdg erdl erfh erhj erjk erkm erlm)
    (fun ebdg => piece4123 P ebab ebaj ebak ebam ebbc ebbe ebcd ebcf ebch ebde ebdg ebef ebeh ebej ebel ebfg ebfi ebgh ebgj ebgl ebhi ebij ebil erbd erbf erbg erbh erbl erbm ercm erdf erdh erdk erdl erdm erem erfh erfk erhj erik erjk erjl erkl erkm erlm))
theorem piece4155 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebim : P.b 8 12) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergm : P.r 6 12) (erhj : P.r 7 9) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_3 P
    (fun erad => cyrablmkjhfd P erab erad erbl erdf erfh erhj erjk erkm erlm)
    (fun ebad => fork0_7 P
    (fun erah => cyrablmkjfdh P erab erah erbl erdf erdh erfj erjk erkm erlm)
    (fun ebah => piece4153 P ebab ebad ebaf ebah ebaj ebak ebal ebam ebbc ebbg ebcd ebcf ebdg ebdi ebef ebek ebem ebfg ebfi ebgh ebgk ebhi ebij ebim erab erbd erbf erbh erbl erbm ercm erdf erdh erdk erdl erdm erfh erfk ergm erhj erik erjk erjl erkl erkm erlm))
theorem piece4161 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbejdfhkml P erbe erbl erdf erdj erej erfh erhk erkm erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbehdfjkml P erbe erbl erdf erdh ereh erfj erjk erkm erlm)
    (fun ebeh => piece4159 P ebab ebaj ebak ebam ebbc ebbe ebcd ebcf ebch ebde ebdg ebef ebeh ebej ebel ebfg ebfi ebgh ebgj ebhi ebij ebil erbd erbe erbf erbh erbl erbm ercm erdf erdh erdk erdl erdm erfh erfk ergm erhj erik erjk erjl erkl erkm erlm))
theorem piece4183 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (eral : P.r 0 11) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_11 P
    (fun erel => cyrbdfhjkmle P erbd erbe erdf erel erfh erhj erjk erkm erlm)
    (fun ebel => fork4_9 P
    (fun erej => cyrbejdfhkml P erbe erbl erdf erdj erej erfh erhk erkm erlm)
    (fun ebej => piece4181 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebej ebel ebem ebfg ebgh ebgm ebhi ebij ebil ebim eral erbd erbe erbf erbh erbl erbm ercm erdf erdh erdk erdl erdm erfh erfk erfl erfm erhj erik erjk erjl erkl erkm erlm))
theorem piece4197 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyrablmkjhdf P erab eraf erbl erdf erdh erhj erjk erkm erlm)
    (fun ebaf => fork0_3 P
    (fun erad => cyrablmkjhfd P erab erad erbl erdf erfh erhj erjk erkm erlm)
    (fun ebad => piece4195 P ebab ebad ebaf ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebef ebeh ebem ebfg ebgh ebgm ebhi ebij ebil ebim erab erbd erbf erbh erbl erbm ercm erdf erdh erdk erdl erdm erel erfh erfk erfl erfm erhj erik erjk erjl erkl erkm erlm))
theorem piece4203 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbgjdfhkml P erbg erbl erdf erdj erfh ergj erhk erkm erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfhjkmldg P erbf erbg erdg erdl erfh erhj erjk erkm erlm)
    (fun ebdg => piece4201 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebde ebdg ebef ebeh ebej ebfg ebfi ebgh ebgj ebgl ebhi ebij ebil erbd erbf erbg erbh erbl erbm ercm erdf erdh erdk erdl erdm erel erfh erfk erfl erfm erhj erik erjk erjl erkl erkm erlm))
theorem piece4216 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_3 P
    (fun erad => cyrablmkjhfd P erab erad erbl erdf erfh erhj erjk erkm erlm)
    (fun ebad => fork0_7 P
    (fun erah => cyrablmkjfdh P erab erah erbl erdf erdh erfj erjk erkm erlm)
    (fun ebah => piece4214 P ebab ebad ebaf ebah ebaj ebak ebal ebam ebbc ebbg ebcd ebcf ebdg ebef ebek ebel ebem ebfg ebgh ebgk ebhi ebij ebil ebim erab erbd erbf erbh erbl erbm ercm erdf erdh erdk erdl erdm erfh erfk erfl erfm ergl erhj erik erjk erjl erkl erkm erlm))
theorem piece4221 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbejdfhkml P erbe erbl erdf erdj erej erfh erhk erkm erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbehdfjkml P erbe erbl erdf erdh ereh erfj erjk erkm erlm)
    (fun ebeh => piece4219 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebde ebdg ebef ebeh ebej ebel ebfg ebfi ebgh ebgj ebhi ebij ebil erbd erbe erbf erbh erbl erbm ercm erdf erdh erdk erdl erdm erfh erfk erfl erfm ergl erhj erik erjk erjl erkl erkm erlm))
theorem piece4243 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_7 P
    (fun ereh => cyrbhedfjkml P erbh erbl erde erdf ereh erfj erjk erkm erlm)
    (fun ebeh => fork1_4 P
    (fun erbe => cyrbedfhjklm P erbe erbm erde erdf erfh erhj erjk erkl erlm)
    (fun ebbe => piece4241 P ebab ebad ebaf ebah ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcl ebde ebdi ebef ebeh ebek ebfi ebgh ebgk ebgl ebhi ebij ebil erab erbf erbh erbj erbl ercm erde erdf erdh erdj erdk erdl erdm erfj erfm erhj erik erjk erjl erkl erkm erlm))
theorem piece4251 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_6 P
    (fun erbg => cyrbgdfhjklm P erbg erbm erdf erdg erfh erhj erjk erkl erlm)
    (fun ebbg => fork6_9 P
    (fun ergj => cyrbjgdfhkml P erbj erbl erdf erdg erfh ergj erhk erkm erlm)
    (fun ebgj => piece4249 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbg ebcd ebcf ebcj ebck ebcl ebde ebdg ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebgl ebhi ebij ebil ebim erab erbf erbh erbj erbl ercm erdf erdg erdh erdj erdk erdl erdm erfj erfm erhj erik erjk erjl erkl erkm erlm))
theorem piece4265 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erad : P.r 0 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyradfjkmlbh P erad erah erbh erbl erdf erfj erjk erkm erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyradhjkmlbf P erad eraf erbf erbl erdh erhj erjk erkm erlm)
    (fun ebaf => piece4263 P ebab ebad ebaf ebah ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcl ebde ebdi ebef ebeh ebek ebfi ebgh ebgk ebgl ebhi ebij ebil erad erbe erbf erbh erbj erbl ercm erdf erdh erdj erdk erdl erdm erfj erfm erhj erik erjk erjl erkl erkm erlm))
theorem piece4278 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erad : P.r 0 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyradhjkmlbf P erad eraf erbf erbl erdh erhj erjk erkm erlm)
    (fun ebaf => fork0_7 P
    (fun erah => cyradfjkmlbh P erad erah erbh erbl erdf erfj erjk erkm erlm)
    (fun ebah => piece4276 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbg ebcd ebcf ebcj ebck ebcl ebde ebdg ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebgl ebhi ebij ebil ebim erad erbf erbg erbh erbj erbl ercm erdf erdh erdj erdk erdl erdm erfj erfm erhj erik erjk erjl erkl erkm erlm))
theorem piece4283 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (ercm : P.r 2 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbjedfhkml P erbj erbl erde erdf erej erfh erhk erkm erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhedfjkml P erbh erbl erde erdf ereh erfj erjk erkm erlm)
    (fun ebeh => piece4281 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebde ebdg ebdi ebef ebeh ebej ebel ebfg ebfi ebgh ebgj ebhi ebij ebil erbf erbg erbh erbj erbl ercm erde erdf erdh erdj erdk erdl erdm erfj erfm erhj erik erjk erjl erkl erkm erlm))
theorem piece4329 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebei : P.b 4 8) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erhk : P.r 7 10) (erhm : P.r 7 12) (erik : P.r 8 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  fork6_9 P
    (fun ergj => cyrbdfhkimgj P erbd erbj erdf erfh ergj ergm erhk erik erim)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbdgmikjfh P erbd erbh erdg erfh erfj ergm erik erim erjk)
    (fun ebdg => piece4327 P ebab ebaj ebak ebbc ebbe ebcd ebck ebde ebdg ebef ebeh ebei ebek ebfg ebgh ebgj ebgk ebhi ebij erbd erbf erbh erbj erbm erdf erdh erdj erdm erem erfh erfj ergm erhk erhm erik erim erjk erjm))
theorem piece4349 (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergm : P.r 6 12) (erhj : P.r 7 9) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyrablmkjfdh P erab erah erbl erdf erdh erfj erjk erkm erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyrablmkjhdf P erab eraf erbl erdf erdh erhj erjk erkm erlm)
    (fun ebaf => piece4347 P ebad ebaf ebah ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebde ebdg ebef ebeh ebej ebek ebel ebfg ebgh ebgj ebhi ebij ebil erab erbd erbf erbh erbl erbm erdf erdh erdk erdl erdm erem erfh erfk ergm erhj erik erjk erjl erkl erkm erlm))
theorem piece4355 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergm : P.r 6 12) (erhj : P.r 7 9) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbchdfjkml P erbc erbl erch erdf erdh erfj erjk erkm erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbcfdhjkml P erbc erbl ercf erdf erdh erhj erjk erkm erlm)
    (fun ebcf => piece4353 P ebab ebaj ebak ebam ebbe ebcd ebcf ebch ebcj ebcl ebde ebdg ebef ebeh ebej ebel ebfg ebfi ebgh ebgj ebhi ebij ebil erbc erbd erbf erbh erbl erbm erdf erdh erdk erdl erdm erem erfh erfk ergm erhj erik erjk erjl erkl erkm erlm))
theorem piece4380 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (eral : P.r 0 11) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_5 P
    (fun ercf => cyrbcfdhjkml P erbc erbl ercf erdf erdh erhj erjk erkm erlm)
    (fun ebcf => fork2_9 P
    (fun ercj => cyrbcjdfhkml P erbc erbl ercj erdf erdj erfh erhk erkm erlm)
    (fun ebcj => piece4378 P ebab ebad ebaf ebaj ebak ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebef ebeh ebej ebfg ebgh ebgm ebhi ebij ebil ebim eral erbc erbd erbf erbh erbl erbm erdf erdh erdk erdl erdm erem erfh erfk erfl erfm erhj erik erjk erjl erkl erkm erlm))
theorem piece4389 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_6 P
    (fun erdg => cyrbfhjkmldg P erbf erbg erdg erdl erfh erhj erjk erkm erlm)
    (fun ebdg => fork6_9 P
    (fun ergj => cyrbgjdfhkml P erbg erbl erdf erdj erfh ergj erhk erkm erlm)
    (fun ebgj => piece4387 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbe ebcd ebck ebcm ebde ebdg ebef ebeh ebej ebek ebel ebfg ebfi ebgh ebgj ebgk ebgl ebhi ebij ebil eral erbd erbf erbg erbh erbl erbm erdf erdh erdk erdl erdm erem erfh erfk erfl erfm erhj erik erjk erjl erkl erkm erlm))
theorem piece4399 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyrablmkjhdf P erab eraf erbl erdf erdh erhj erjk erkm erlm)
    (fun ebaf => fork0_3 P
    (fun erad => cyrablmkjhfd P erab erad erbl erdf erfh erhj erjk erkm erlm)
    (fun ebad => piece4397 P ebab ebad ebaf ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebef ebeh ebej ebfg ebgh ebgm ebhi ebij ebil ebim erab erbd erbf erbh erbl erbm ercl erdf erdh erdk erdl erdm erem erfh erfk erfl erfm erhj erik erjk erjl erkl erkm erlm))
theorem piece4406 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbgjdfhkml P erbg erbl erdf erdj erfh ergj erhk erkm erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfhjkmldg P erbf erbg erdg erdl erfh erhj erjk erkm erlm)
    (fun ebdg => piece4404 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebde ebdg ebef ebeh ebej ebfg ebfi ebgh ebgj ebgl ebhi ebij ebil erbd erbf erbg erbh erbl erbm ercl erdf erdh erdk erdl erdm erem erfh erfk erfl erfm erhj erik erjk erjl erkl erkm erlm))
theorem piece4418 (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyrablmkjfdh P erab erah erbl erdf erdh erfj erjk erkm erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyrablmkjhdf P erab eraf erbl erdf erdh erhj erjk erkm erlm)
    (fun ebaf => piece4416 P ebad ebaf ebah ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebgh ebgj ebhi ebij ebil erab erbd erbf erbh erbl erbm erdf erdh erdk erdl erdm erem erfh erfk erfl erfm ergl erhj erik erjk erjl erkl erkm erlm))
theorem piece4423 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbchdfjkml P erbc erbl erch erdf erdh erfj erjk erkm erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbcfdhjkml P erbc erbl ercf erdf erdh erhj erjk erkm erlm)
    (fun ebcf => piece4421 P ebab ebaj ebak ebal ebam ebbe ebcd ebcf ebch ebcj ebcl ebde ebdg ebef ebeh ebej ebfg ebfi ebgh ebgj ebhi ebij ebil erbc erbd erbf erbh erbl erbm erdf erdh erdk erdl erdm erem erfh erfk erfl erfm ergl erhj erik erjk erjl erkl erkm erlm))
theorem piece4432 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbhcdfjkml P erbh erbl ercd erch erdf erfj erjk erkm erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbfcdhjkml P erbf erbl ercd ercf erdh erhj erjk erkm erlm)
    (fun ebcf => piece4430 P ebab ebad ebaf ebah ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebck ebcl ebde ebdi ebef ebeh ebfi ebgh ebgk ebgl ebhi ebij ebil erab erbf erbh erbj erbl ercd erdf erdh erdj erdk erdl erdm erem erfj erfm erhj erik erjk erjl erkl erkm erlm))
theorem piece4451 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erad : P.r 0 3) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyradfjkmlbh P erad erah erbh erbl erdf erfj erjk erkm erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyradhjkmlbf P erad eraf erbf erbl erdh erhj erjk erkm erlm)
    (fun ebaf => piece4449 P ebab ebad ebaf ebah ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebck ebcl ebde ebdi ebef ebeh ebfi ebgh ebgk ebgl ebhi ebij ebil erad erbc erbf erbh erbj erbl erdf erdh erdj erdk erdl erdm erem erfj erfm erhj erik erjk erjl erkl erkm erlm))
theorem piece4473 (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erad : P.r 0 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyradfjkmlbh P erad erah erbh erbl erdf erfj erjk erkm erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyradhjkmlbf P erad eraf erbf erbl erdh erhj erjk erkm erlm)
    (fun ebaf => piece4471 P ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebfg ebfi ebgh ebgj ebgl ebhi ebij ebil erad erbf erbg erbh erbj erbl erdf erdh erdj erdk erdl erdm erem erfj erfm erhj erik erjk erjl erkl erkm erlm))
theorem piece4477 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbhcdfjkml P erbh erbl ercd erch erdf erfj erjk erkm erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbfcdhjkml P erbf erbl ercd ercf erdh erhj erjk erkm erlm)
    (fun ebcf => piece4475 P ebab ebaj ebak ebal ebam ebbe ebcd ebcf ebch ebcj ebde ebdg ebdi ebef ebeh ebej ebfg ebfi ebgh ebgj ebgl ebhi ebij ebil erbf erbg erbh erbj erbl ercd erdf erdh erdj erdk erdl erdm erem erfj erfm erhj erik erjk erjl erkl erkm erlm))
theorem piece4524 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebim : P.b 8 12) (eral : P.r 0 11) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbcjdfhkml P erbc erbl ercj erdf erdj erfh erhk erkm erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbchdfjkml P erbc erbl erch erdf erdh erfj erjk erkm erlm)
    (fun ebch => piece4522 P ebab ebad ebaf ebah ebaj ebak ebam ebbg ebcd ebcf ebch ebcj ebck ebcl ebdg ebdi ebef ebek ebem ebfg ebfi ebgh ebgk ebhi ebij ebim eral erbc erbd erbf erbh erbl erbm erdf erdh erdk erdl erdm erfh erfk erfl erfm ergm erhj erik erjk erjl erkl erkm erlm))
theorem piece4531 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (eral : P.r 0 11) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbejdfhkml P erbe erbl erdf erdj erej erfh erhk erkm erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbehdfjkml P erbe erbl erdf erdh ereh erfj erjk erkm erlm)
    (fun ebeh => piece4529 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbe ebcd ebck ebcm ebde ebdg ebeh ebej ebek ebel ebfg ebfi ebgh ebgj ebgk ebhi ebij ebil eral erbd erbe erbf erbh erbl erbm erdf erdh erdk erdl erdm erfh erfk erfl erfm ergm erhj erik erjk erjl erkl erkm erlm))
theorem piece4540 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebim : P.b 8 12) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_3 P
    (fun erad => cyrablmkjhfd P erab erad erbl erdf erfh erhj erjk erkm erlm)
    (fun ebad => fork0_7 P
    (fun erah => cyrablmkjfdh P erab erah erbl erdf erdh erfj erjk erkm erlm)
    (fun ebah => piece4538 P ebab ebad ebaf ebah ebaj ebak ebal ebam ebbc ebbg ebcd ebcf ebdg ebdi ebef ebek ebem ebfg ebfi ebgh ebgk ebhi ebij ebim erab erbd erbf erbh erbl erbm ercl erdf erdh erdk erdl erdm erfh erfk erfl erfm ergm erhj erik erjk erjl erkl erkm erlm))
theorem piece4545 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbejdfhkml P erbe erbl erdf erdj erej erfh erhk erkm erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbehdfjkml P erbe erbl erdf erdh ereh erfj erjk erkm erlm)
    (fun ebeh => piece4543 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebde ebdg ebef ebeh ebej ebel ebfg ebfi ebgh ebgj ebhi ebij ebil erbd erbe erbf erbh erbl erbm ercl erdf erdh erdk erdl erdm erfh erfk erfl erfm ergm erhj erik erjk erjl erkl erkm erlm))
theorem piece4554 (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyrablmkjfdh P erab erah erbl erdf erdh erfj erjk erkm erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyrablmkjhdf P erab eraf erbl erdf erdh erhj erjk erkm erlm)
    (fun ebaf => piece4552 P ebad ebaf ebah ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebgh ebgj ebhi ebij ebil erab erbd erbf erbh erbl erbm erdf erdh erdk erdl erdm erel erfh erfk erfl erfm ergm erhj erik erjk erjl erkl erkm erlm))
theorem piece4559 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbchdfjkml P erbc erbl erch erdf erdh erfj erjk erkm erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbcfdhjkml P erbc erbl ercf erdf erdh erhj erjk erkm erlm)
    (fun ebcf => piece4557 P ebab ebaj ebak ebal ebam ebbe ebcd ebcf ebch ebcj ebcl ebde ebdg ebef ebeh ebej ebfg ebfi ebgh ebgj ebhi ebij ebil erbc erbd erbf erbh erbl erbm erdf erdh erdk erdl erdm erel erfh erfk erfl erfm ergm erhj erik erjk erjl erkl erkm erlm))
theorem piece4570 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbjcdfhkml P erbj erbl ercd ercj erdf erfh erhk erkm erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcdfjkml P erbh erbl ercd erch erdf erfj erjk erkm erlm)
    (fun ebch => piece4568 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebhi ebij ebil ebim erab erbf erbh erbj erbl ercd erdf erdh erdj erdk erdl erdm erfj erfm ergm erhj erik erjk erjl erkl erkm erlm))
theorem piece4575 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbjedfhkml P erbj erbl erde erdf erej erfh erhk erkm erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhedfjkml P erbh erbl erde erdf ereh erfj erjk erkm erlm)
    (fun ebeh => piece4573 P ebab ebad ebaf ebah ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebeh ebej ebel ebfg ebfi ebgh ebgj ebhi ebij ebil erab erbf erbh erbj erbl erde erdf erdh erdj erdk erdl erdm erfj erfm ergm erhj erik erjk erjl erkl erkm erlm))
theorem piece4584 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erad : P.r 0 3) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyradhjkmlbf P erad eraf erbf erbl erdh erhj erjk erkm erlm)
    (fun ebaf => fork0_7 P
    (fun erah => cyradfjkmlbh P erad erah erbh erbl erdf erfj erjk erkm erlm)
    (fun ebah => piece4582 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebhi ebij ebil ebim erad erbc erbf erbh erbj erbl erdf erdh erdj erdk erdl erdm erfj erfm ergm erhj erik erjk erjl erkl erkm erlm))
theorem piece4588 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbjedfhkml P erbj erbl erde erdf erej erfh erhk erkm erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhedfjkml P erbh erbl erde erdf ereh erfj erjk erkm erlm)
    (fun ebeh => piece4586 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebde ebdg ebdi ebef ebeh ebej ebel ebfg ebfi ebgh ebgj ebhi ebij ebil erbc erbf erbh erbj erbl erde erdf erdh erdj erdk erdl erdm erfj erfm ergm erhj erik erjk erjl erkl erkm erlm))
theorem piece4597 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erad : P.r 0 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyradfjkmlbh P erad erah erbh erbl erdf erfj erjk erkm erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyradhjkmlbf P erad eraf erbf erbl erdh erhj erjk erkm erlm)
    (fun ebaf => piece4595 P ebab ebad ebaf ebah ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebeh ebej ebel ebfg ebfi ebgh ebgj ebhi ebij ebil erad erbe erbf erbh erbj erbl erdf erdh erdj erdk erdl erdm erfj erfm ergm erhj erik erjk erjl erkl erkm erlm))
theorem piece4601 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbhcdfjkml P erbh erbl ercd erch erdf erfj erjk erkm erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbfcdhjkml P erbf erbl ercd ercf erdh erhj erjk erkm erlm)
    (fun ebcf => piece4599 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebde ebdg ebdi ebef ebeh ebej ebel ebfg ebfi ebgh ebgj ebhi ebij ebil erbe erbf erbh erbj erbl ercd erdf erdh erdj erdk erdl erdm erfj erfm ergm erhj erik erjk erjl erkl erkm erlm))
theorem piece4648 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (eral : P.r 0 11) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_11 P
    (fun erel => cyrbdfhjkmle P erbd erbe erdf erel erfh erhj erjk erkm erlm)
    (fun ebel => fork4_9 P
    (fun erej => cyrbejdfhkml P erbe erbl erdf erdj erej erfh erhk erkm erlm)
    (fun ebej => piece4646 P ebab ebad ebaf ebah ebaj ebak ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebef ebej ebel ebfg ebgh ebgm ebhi ebij ebil ebim eral erbd erbe erbf erbh erbl erbm ercl erdf erdh erdk erdl erdm erfh erfk erhj erik erjk erjl erkm erlm))
theorem piece4656 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcm : P.b 2 12) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebim : P.b 8 12) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_11 P
    (fun ergl => cyrbdfhjkmlg P erbd erbg erdf erfh ergl erhj erjk erkm erlm)
    (fun ebgl => fork6_9 P
    (fun ergj => cyrbgjdfhkml P erbg erbl erdf erdj erfh ergj erhk erkm erlm)
    (fun ebgj => piece4654 P ebab ebad ebaf ebah ebaj ebak ebbc ebbg ebcd ebcf ebch ebcm ebdi ebef ebek ebem ebfi ebgh ebgj ebgk ebgl ebhi ebij ebim eral erbd erbf erbg erbh erbl erbm ercl erdf erdh erdk erdl erdm erfh erfk erhj erik erjk erjl erkm erlm))
theorem piece4665 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (eral : P.r 0 11) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_5 P
    (fun ercf => cyrbcfdhjkml P erbc erbl ercf erdf erdh erhj erjk erkm erlm)
    (fun ebcf => fork2_9 P
    (fun ercj => cyrbcjdfhkml P erbc erbl ercj erdf erdj erfh erhk erkm erlm)
    (fun ebcj => piece4663 P ebab ebad ebaf ebaj ebak ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebef ebeh ebfg ebgh ebgm ebhi ebij ebil ebim eral erbc erbd erbf erbh erbl erbm erdf erdh erdk erdl erdm erel erfh erfk erhj erik erjk erjl erkm erlm))
theorem piece4672 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_6 P
    (fun erdg => cyrbfhjkmldg P erbf erbg erdg erdl erfh erhj erjk erkm erlm)
    (fun ebdg => fork6_9 P
    (fun ergj => cyrbgjdfhkml P erbg erbl erdf erdj erfh ergj erhk erkm erlm)
    (fun ebgj => piece4670 P ebab ebad ebaf ebah ebaj ebak ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebgh ebgj ebgl ebhi ebij ebil eral erbd erbf erbg erbh erbl erbm erdf erdh erdk erdl erdm erel erfh erfk erhj erik erjk erjl erkm erlm))
theorem piece4683 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (eral : P.r 0 11) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbcjdfhkml P erbc erbl ercj erdf erdj erfh erhk erkm erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbchdfjkml P erbc erbl erch erdf erdh erfj erjk erkm erlm)
    (fun ebch => piece4681 P ebab ebad ebaf ebah ebaj ebak ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebdg ebef ebek ebel ebem ebfg ebgh ebgk ebhi ebij ebil ebim eral erbc erbd erbf erbh erbl erbm erdf erdh erdk erdl erdm erfh erfk ergl erhj erik erjk erjl erkm erlm))
theorem piece4688 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (eral : P.r 0 11) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbejdfhkml P erbe erbl erdf erdj erej erfh erhk erkm erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbehdfjkml P erbe erbl erdf erdh ereh erfj erjk erkm erlm)
    (fun ebeh => piece4686 P ebab ebad ebaf ebah ebaj ebak ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebeh ebej ebek ebel ebfg ebgh ebgj ebhi ebij ebil eral erbd erbe erbf erbh erbl erbm erdf erdh erdk erdl erdm erfh erfk ergl erhj erik erjk erjl erkm erlm))
theorem piece4696 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (eral : P.r 0 11) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_4 P
    (fun erbe => cyrbedfhjklm P erbe erbm erde erdf erfh erhj erjk erkl erlm)
    (fun ebbe => fork4_9 P
    (fun erej => cyrbjedfhkml P erbj erbl erde erdf erej erfh erhk erkm erlm)
    (fun ebej => piece4694 P ebab ebad ebaf ebah ebaj ebak ebbe ebcd ebcf ebch ebck ebcl ebcm ebde ebdi ebej ebek ebel ebfi ebgh ebgk ebgl ebhi ebij ebil eral erbc erbf erbh erbj erbl erde erdf erdh erdj erdk erdl erdm erfj erfm erhj erik erjk erjl erkl erkm erlm))
theorem piece4700 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (eral : P.r 0 11) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_6 P
    (fun erbg => cyrbgdfhjklm P erbg erbm erdf erdg erfh erhj erjk erkl erlm)
    (fun ebbg => fork6_9 P
    (fun ergj => cyrbjgdfhkml P erbj erbl erdf erdg erfh ergj erhk erkm erlm)
    (fun ebgj => piece4698 P ebab ebad ebaf ebah ebaj ebak ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebhi ebij ebil ebim eral erbc erbf erbh erbj erbl erdf erdg erdh erdj erdk erdl erdm erfj erfm erhj erik erjk erjl erkl erkm erlm))
theorem piece4708 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (eral : P.r 0 11) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbhcdfjkml P erbh erbl ercd erch erdf erfj erjk erkm erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbfcdhjkml P erbf erbl ercd ercf erdh erhj erjk erkm erlm)
    (fun ebcf => piece4706 P ebab ebad ebaf ebah ebaj ebak ebbe ebcd ebcf ebch ebck ebcl ebcm ebde ebdi ebej ebek ebel ebfi ebgh ebgk ebgl ebhi ebij ebil eral erbe erbf erbh erbj erbl ercd erdf erdh erdj erdk erdl erdm erfj erfm erhj erik erjk erjl erkl erkm erlm))
theorem piece4718 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (eral : P.r 0 11) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbjcdfhkml P erbj erbl ercd ercj erdf erfh erhk erkm erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcdfjkml P erbh erbl ercd erch erdf erfj erjk erkm erlm)
    (fun ebch => piece4716 P ebab ebad ebaf ebah ebaj ebak ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebhi ebij ebil ebim eral erbf erbg erbh erbj erbl ercd erdf erdh erdj erdk erdl erdm erfj erfm erhj erik erjk erjl erkl erkm erlm))
theorem piece4723 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (eral : P.r 0 11) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbjedfhkml P erbj erbl erde erdf erej erfh erhk erkm erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhedfjkml P erbh erbl erde erdf ereh erfj erjk erkm erlm)
    (fun ebeh => piece4721 P ebab ebad ebaf ebah ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebeh ebej ebel ebfg ebfi ebgh ebgj ebhi ebij ebil eral erbf erbg erbh erbj erbl erde erdf erdh erdj erdk erdl erdm erfj erfm erhj erik erjk erjl erkl erkm erlm))
theorem piece4739 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfk : P.r 5 10) (erhj : P.r 7 9) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyrablmkjhdf P erab eraf erbl erdf erdh erhj erjk erkm erlm)
    (fun ebaf => fork0_3 P
    (fun erad => cyrablmkjhfd P erab erad erbl erdf erfh erhj erjk erkm erlm)
    (fun ebad => piece4737 P ebab ebad ebaf ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebef ebeh ebfg ebgh ebgm ebhi ebij ebil ebim erab erbd erbf erbh erbl erbm ercl erdf erdh erdk erdl erdm erel erfh erfk erhj erik erjk erjl erkm erlm))
theorem piece4745 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbgjdfhkml P erbg erbl erdf erdj erfh ergj erhk erkm erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfhjkmldg P erbf erbg erdg erdl erfh erhj erjk erkm erlm)
    (fun ebdg => piece4743 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebde ebdg ebef ebeh ebej ebfg ebfi ebgh ebgj ebgl ebhi ebij ebil erbd erbf erbg erbh erbl erbm ercl erdf erdh erdk erdl erdm erel erfh erfk erhj erik erjk erjl erkm erlm))
theorem piece4756 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebcm : P.b 2 12) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergl : P.r 6 11) (erhj : P.r 7 9) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_3 P
    (fun erad => cyrablmkjhfd P erab erad erbl erdf erfh erhj erjk erkm erlm)
    (fun ebad => fork0_7 P
    (fun erah => cyrablmkjfdh P erab erah erbl erdf erdh erfj erjk erkm erlm)
    (fun ebah => piece4754 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbg ebcd ebcf ebcm ebdg ebef ebek ebel ebem ebfg ebgh ebgk ebhi ebij ebil ebim erab erbd erbf erbh erbl erbm ercl erdf erdh erdk erdl erdm erfh erfk ergl erhj erik erjk erjl erkm erlm))
theorem piece4761 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbejdfhkml P erbe erbl erdf erdj erej erfh erhk erkm erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbehdfjkml P erbe erbl erdf erdh ereh erfj erjk erkm erlm)
    (fun ebeh => piece4759 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebde ebdg ebef ebeh ebej ebel ebfg ebfi ebgh ebgj ebhi ebij ebil erbd erbe erbf erbh erbl erbm ercl erdf erdh erdk erdl erdm erfh erfk ergl erhj erik erjk erjl erkm erlm))
theorem piece4773 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_7 P
    (fun ereh => cyrbhedfjkml P erbh erbl erde erdf ereh erfj erjk erkm erlm)
    (fun ebeh => fork1_4 P
    (fun erbe => cyrbedfhjklm P erbe erbm erde erdf erfh erhj erjk erkl erlm)
    (fun ebbe => piece4771 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebcm ebde ebdi ebef ebeh ebek ebfi ebgh ebgk ebgl ebhi ebij ebil erab erbf erbh erbj erbl ercl erde erdf erdh erdj erdk erdl erdm erfj erfm erhj erik erjk erjl erkl erkm erlm))
theorem piece4779 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_6 P
    (fun erbg => cyrbgdfhjklm P erbg erbm erdf erdg erfh erhj erjk erkl erlm)
    (fun ebbg => fork6_9 P
    (fun ergj => cyrbjgdfhkml P erbj erbl erdf erdg erfh ergj erhk erkm erlm)
    (fun ebgj => piece4777 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbg ebcd ebcf ebcj ebck ebcm ebde ebdg ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebgl ebhi ebij ebil ebim erab erbf erbh erbj erbl ercl erdf erdg erdh erdj erdk erdl erdm erfj erfm erhj erik erjk erjl erkl erkm erlm))
theorem piece4789 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erad : P.r 0 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyradfjkmlbh P erad erah erbh erbl erdf erfj erjk erkm erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyradhjkmlbf P erad eraf erbf erbl erdh erhj erjk erkm erlm)
    (fun ebaf => piece4787 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebcm ebde ebdi ebef ebeh ebek ebfi ebgh ebgk ebgl ebhi ebij ebil erad erbe erbf erbh erbj erbl ercl erdf erdh erdj erdk erdl erdm erfj erfm erhj erik erjk erjl erkl erkm erlm))
theorem piece4799 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erad : P.r 0 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyradhjkmlbf P erad eraf erbf erbl erdh erhj erjk erkm erlm)
    (fun ebaf => fork0_7 P
    (fun erah => cyradfjkmlbh P erad erah erbh erbl erdf erfj erjk erkm erlm)
    (fun ebah => piece4797 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbg ebcd ebcf ebcj ebck ebcm ebde ebdg ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebgl ebhi ebij ebil ebim erad erbf erbg erbh erbj erbl ercl erdf erdh erdj erdk erdl erdm erfj erfm erhj erik erjk erjl erkl erkm erlm))
theorem piece4803 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (ercl : P.r 2 11) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbjedfhkml P erbj erbl erde erdf erej erfh erhk erkm erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhedfjkml P erbh erbl erde erdf ereh erfj erjk erkm erlm)
    (fun ebeh => piece4801 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebde ebdg ebdi ebef ebeh ebej ebel ebfg ebfi ebgh ebgj ebhi ebij ebil erbf erbg erbh erbj erbl ercl erde erdf erdh erdj erdk erdl erdm erfj erfm erhj erik erjk erjl erkl erkm erlm))
theorem piece4819 (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergl : P.r 6 11) (erhj : P.r 7 9) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyrablmkjfdh P erab erah erbl erdf erdh erfj erjk erkm erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyrablmkjhdf P erab eraf erbl erdf erdh erhj erjk erkm erlm)
    (fun ebaf => piece4817 P ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebck ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebgh ebgj ebhi ebij ebil erab erbd erbf erbh erbl erbm erdf erdh erdk erdl erdm erel erfh erfk ergl erhj erik erjk erjl erkm erlm))
theorem piece4824 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergl : P.r 6 11) (erhj : P.r 7 9) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbchdfjkml P erbc erbl erch erdf erdh erfj erjk erkm erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbcfdhjkml P erbc erbl ercf erdf erdh erhj erjk erkm erlm)
    (fun ebcf => piece4822 P ebab ebaj ebak ebal ebam ebbe ebcd ebcf ebch ebcj ebcl ebde ebdg ebef ebeh ebej ebfg ebfi ebgh ebgj ebhi ebij ebil erbc erbd erbf erbh erbl erbm erdf erdh erdk erdl erdm erel erfh erfk ergl erhj erik erjk erjl erkm erlm))
theorem piece4832 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbhcdfjkml P erbh erbl ercd erch erdf erfj erjk erkm erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbfcdhjkml P erbf erbl ercd ercf erdh erhj erjk erkm erlm)
    (fun ebcf => piece4830 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebck ebcm ebde ebdi ebef ebeh ebfi ebgh ebgk ebgl ebhi ebij ebil erab erbf erbh erbj erbl ercd erdf erdh erdj erdk erdl erdm erel erfj erfm erhj erik erjk erjl erkl erkm erlm))
theorem piece4844 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erad : P.r 0 3) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyradfjkmlbh P erad erah erbh erbl erdf erfj erjk erkm erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyradhjkmlbf P erad eraf erbf erbl erdh erhj erjk erkm erlm)
    (fun ebaf => piece4842 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebck ebcm ebde ebdi ebef ebeh ebfi ebgh ebgk ebgl ebhi ebij ebil erad erbc erbf erbh erbj erbl erdf erdh erdj erdk erdl erdm erel erfj erfm erhj erik erjk erjl erkl erkm erlm))
theorem piece4856 (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erad : P.r 0 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyradfjkmlbh P erad erah erbh erbl erdf erfj erjk erkm erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyradhjkmlbf P erad eraf erbf erbl erdh erhj erjk erkm erlm)
    (fun ebaf => piece4854 P ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebfg ebfi ebgh ebgj ebgl ebhi ebij ebil erad erbf erbg erbh erbj erbl erdf erdh erdj erdk erdl erdm erel erfj erfm erhj erik erjk erjl erkl erkm erlm))
theorem piece4860 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbhcdfjkml P erbh erbl ercd erch erdf erfj erjk erkm erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbfcdhjkml P erbf erbl ercd ercf erdh erhj erjk erkm erlm)
    (fun ebcf => piece4858 P ebab ebaj ebak ebal ebam ebbe ebcd ebcf ebch ebcj ebde ebdg ebdi ebef ebeh ebej ebfg ebfi ebgh ebgj ebgl ebhi ebij ebil erbf erbg erbh erbj erbl ercd erdf erdh erdj erdk erdl erdm erel erfj erfm erhj erik erjk erjl erkl erkm erlm))
theorem piece4877 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbjcdfhkml P erbj erbl ercd ercj erdf erfh erhk erkm erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcdfjkml P erbh erbl ercd erch erdf erfj erjk erkm erlm)
    (fun ebch => piece4875 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebhi ebij ebil ebim erab erbf erbh erbj erbl ercd erdf erdh erdj erdk erdl erdm erfj erfm ergl erhj erik erjk erjl erkl erkm erlm))
theorem piece4882 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbjedfhkml P erbj erbl erde erdf erej erfh erhk erkm erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhedfjkml P erbh erbl erde erdf ereh erfj erjk erkm erlm)
    (fun ebeh => piece4880 P ebab ebad ebaf ebah ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebeh ebej ebel ebfg ebfi ebgh ebgj ebhi ebij ebil erab erbf erbh erbj erbl erde erdf erdh erdj erdk erdl erdm erfj erfm ergl erhj erik erjk erjl erkl erkm erlm))
theorem piece4891 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erad : P.r 0 3) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyradhjkmlbf P erad eraf erbf erbl erdh erhj erjk erkm erlm)
    (fun ebaf => fork0_7 P
    (fun erah => cyradfjkmlbh P erad erah erbh erbl erdf erfj erjk erkm erlm)
    (fun ebah => piece4889 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebhi ebij ebil ebim erad erbc erbf erbh erbj erbl erdf erdh erdj erdk erdl erdm erfj erfm ergl erhj erik erjk erjl erkl erkm erlm))
theorem piece4895 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbjedfhkml P erbj erbl erde erdf erej erfh erhk erkm erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhedfjkml P erbh erbl erde erdf ereh erfj erjk erkm erlm)
    (fun ebeh => piece4893 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebde ebdg ebdi ebef ebeh ebej ebel ebfg ebfi ebgh ebgj ebhi ebij ebil erbc erbf erbh erbj erbl erde erdf erdh erdj erdk erdl erdm erfj erfm ergl erhj erik erjk erjl erkl erkm erlm))
theorem piece4904 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erad : P.r 0 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyradfjkmlbh P erad erah erbh erbl erdf erfj erjk erkm erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyradhjkmlbf P erad eraf erbf erbl erdh erhj erjk erkm erlm)
    (fun ebaf => piece4902 P ebab ebad ebaf ebah ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebeh ebej ebel ebfg ebfi ebgh ebgj ebhi ebij ebil erad erbe erbf erbh erbj erbl erdf erdh erdj erdk erdl erdm erfj erfm ergl erhj erik erjk erjl erkl erkm erlm))
theorem piece4908 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbhcdfjkml P erbh erbl ercd erch erdf erfj erjk erkm erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbfcdhjkml P erbf erbl ercd ercf erdh erhj erjk erkm erlm)
    (fun ebcf => piece4906 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebde ebdg ebdi ebef ebeh ebej ebel ebfg ebfi ebgh ebgj ebhi ebij ebil erbe erbf erbh erbj erbl ercd erdf erdh erdj erdk erdl erdm erfj erfm ergl erhj erik erjk erjl erkl erkm erlm))
theorem piece4936 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork1_6 P
    (fun erbg => cyrbgfdhjklm P erbg erbm erdf erdh erfg erhj erjk erkl erlm)
    (fun ebbg => fork6_9 P
    (fun ergj => cyrbhklmdfgj P erbh erbj erdf erdm erfg ergj erhk erkl erlm)
    (fun ebgj => piece4934 P ebab ebad ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebel ebfg ebfi ebgh ebgj ebhi ebij ebil erab erbf erbh erbj ercd erdf erdh erdj erdk erdm erfg erfh erfj erfk erfm erhk erhl erik erjk erjl erkl erlm))
theorem piece4957 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork3_6 P
    (fun erdg => cyrbfgdmlkjh P erbf erbh erdg erdm erfg erhj erjk erkl erlm)
    (fun ebdg => fork6_9 P
    (fun ergj => cyrbhklmdfgj P erbh erbj erdf erdm erfg ergj erhk erkl erlm)
    (fun ebgj => piece4955 P ebab ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebel ebfg ebfi ebgh ebgj ebhi ebij ebil erab erbf erbh erbj erde erdf erdh erdj erdk erdm erfg erfh erfj erfk erfm erhk erhl erik erjk erjl erkl erlm))
theorem piece4971 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (ercf : P.r 2 5) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbhklmdfcj P erbh erbj ercf ercj erdf erdm erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcfdmlkj P erbh erbj ercf erch erdf erdm erjk erkl erlm)
    (fun ebch => piece4969 P ebab ebad ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebel ebfg ebfi ebgh ebgj ebhi ebij ebil erab erbf erbh erbj ercf erdf erdg erdh erdj erdk erdm erfh erfj erfk erfm erhk erhl erik erjk erjl erkl erlm))
theorem piece4975 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (eref : P.r 4 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbhklmdfej P erbh erbj erdf erdm eref erej erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhefdmlkj P erbh erbj erdf erdm eref ereh erjk erkl erlm)
    (fun ebeh => piece4973 P ebab ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebel ebfg ebfi ebgh ebgj ebhi ebij ebil erab erbf erbh erbj erdf erdg erdh erdj erdk erdm eref erfh erfj erfk erfm erhk erhl erik erjk erjl erkl erlm))
theorem piece4993 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erad : P.r 0 3) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork1_6 P
    (fun erbg => cyrbgfdhjklm P erbg erbm erdf erdh erfg erhj erjk erkl erlm)
    (fun ebbg => fork6_9 P
    (fun ergj => cyrbhklmdfgj P erbh erbj erdf erdm erfg ergj erhk erkl erlm)
    (fun ebgj => piece4991 P ebab ebad ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebel ebfg ebfi ebgh ebgj ebhi ebij ebil erad erbc erbf erbh erbj erdf erdh erdj erdk erdm erfg erfh erfj erfk erfm erhk erhl erik erjk erjl erkl erlm))
theorem piece5001 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (eraf : P.r 0 5) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun ebah => fork0_3 P
    (fun erad => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebad => piece4999 P ebab ebad ebah ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebck ebcl ebcm ebde ebdi ebef ebfg ebfi ebgk ebgl ebhi ebij ebil eraf erbc erbf erbh erbj erde erdf erdh erdj erdk erdm erfh erfj erfk erfm erhk erhl erik erjk erjl erkl erlm))
theorem piece5011 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbhklmdfgj P erbh erbj erdf erdm erfg ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfgdmlkjh P erbf erbh erdg erdm erfg erhj erjk erkl erlm)
    (fun ebdg => piece5009 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebcl ebde ebdg ebdi ebef ebeh ebej ebel ebem ebfg ebfi ebgh ebgj ebhi ebij ebil erbc erbf erbh erbj erde erdf erdh erdj erdk erdm erfg erfh erfj erfk erfm erhk erhl erik erjk erjl erkl erlm))
theorem piece5023 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (eraf : P.r 0 5) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_3 P
    (fun erad => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebad => fork0_7 P
    (fun erah => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun ebah => piece5021 P ebab ebad ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebel ebfg ebfi ebgh ebgj ebhi ebij ebil eraf erbc erbf erbh erbj erdf erdg erdh erdj erdk erdm erfh erfj erfk erfm erhk erhl erik erjk erjl erkl erlm))
theorem piece5028 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (eref : P.r 4 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbhklmdfej P erbh erbj erdf erdm eref erej erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhefdmlkj P erbh erbj erdf erdm eref ereh erjk erkl erlm)
    (fun ebeh => piece5026 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebcl ebde ebdg ebdi ebef ebeh ebej ebel ebem ebfg ebfi ebgh ebgj ebhi ebij ebil erbc erbf erbh erbj erdf erdg erdh erdj erdk erdm eref erfh erfj erfk erfm erhk erhl erik erjk erjl erkl erlm))
theorem piece5049 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erad : P.r 0 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork3_6 P
    (fun erdg => cyrbfgdmlkjh P erbf erbh erdg erdm erfg erhj erjk erkl erlm)
    (fun ebdg => fork6_9 P
    (fun ergj => cyrbhklmdfgj P erbh erbj erdf erdm erfg ergj erhk erkl erlm)
    (fun ebgj => piece5047 P ebab ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebel ebfg ebfi ebgh ebgj ebhi ebij ebil erad erbe erbf erbh erbj erdf erdh erdj erdk erdm erfg erfh erfj erfk erfm erhk erhl erik erjk erjl erkl erlm))
theorem piece5057 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (eraf : P.r 0 5) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun ebah => fork0_3 P
    (fun erad => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebad => piece5055 P ebab ebad ebah ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebck ebcl ebcm ebde ebdi ebef ebfg ebfi ebgk ebgl ebhi ebij ebil eraf erbe erbf erbh erbj ercd erdf erdh erdj erdk erdm erfh erfj erfk erfm erhk erhl erik erjk erjl erkl erlm))
theorem piece5061 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbhklmdfgj P erbh erbj erdf erdm erfg ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfgdmlkjh P erbf erbh erdg erdm erfg erhj erjk erkl erlm)
    (fun ebdg => piece5059 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebcl ebde ebdg ebdi ebef ebeh ebej ebel ebem ebfg ebfi ebgh ebgj ebhi ebij ebil erbe erbf erbh erbj ercd erdf erdh erdj erdk erdm erfg erfh erfj erfk erfm erhk erhl erik erjk erjl erkl erlm))
theorem piece5069 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (eraf : P.r 0 5) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_3 P
    (fun erad => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebad => fork0_7 P
    (fun erah => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun ebah => piece5067 P ebab ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebel ebfg ebfi ebgh ebgj ebhi ebij ebil eraf erbe erbf erbh erbj erdf erdg erdh erdj erdk erdm erfh erfj erfk erfm erhk erhl erik erjk erjl erkl erlm))
theorem piece5073 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (ercf : P.r 2 5) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbhklmdfcj P erbh erbj ercf ercj erdf erdm erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcfdmlkj P erbh erbj ercf erch erdf erdm erjk erkl erlm)
    (fun ebch => piece5071 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebcl ebde ebdg ebdi ebef ebeh ebej ebel ebem ebfg ebfi ebgh ebgj ebhi ebij ebil erbe erbf erbh erbj ercf erdf erdg erdh erdj erdk erdm erfh erfj erfk erfm erhk erhl erik erjk erjl erkl erlm))
theorem piece5090 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erad : P.r 0 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (ercf : P.r 2 5) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbhklmdfcj P erbh erbj ercf ercj erdf erdm erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcfdmlkj P erbh erbj ercf erch erdf erdm erjk erkl erlm)
    (fun ebch => piece5088 P ebab ebad ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebel ebfg ebfi ebgh ebgj ebhi ebij ebil erad erbf erbg erbh erbj ercf erdf erdh erdj erdk erdm erfh erfj erfk erfm erhk erhl erik erjk erjl erkl erlm))
theorem piece5094 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erad : P.r 0 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (eref : P.r 4 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbhklmdfej P erbh erbj erdf erdm eref erej erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhefdmlkj P erbh erbj erdf erdm eref ereh erjk erkl erlm)
    (fun ebeh => piece5092 P ebab ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebel ebfg ebfi ebgh ebgj ebhi ebij ebil erad erbf erbg erbh erbj erdf erdh erdj erdk erdm eref erfh erfj erfk erfm erhk erhl erik erjk erjl erkl erlm))
theorem piece5102 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (eraf : P.r 0 5) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_3 P
    (fun erad => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebad => fork0_7 P
    (fun erah => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun ebah => piece5100 P ebab ebad ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebel ebfg ebfi ebgh ebgj ebhi ebij ebil eraf erbf erbg erbh erbj ercd erdf erdh erdj erdk erdm erfh erfj erfk erfm erhk erhl erik erjk erjl erkl erlm))
theorem piece5106 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (eref : P.r 4 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbhklmdfej P erbh erbj erdf erdm eref erej erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhefdmlkj P erbh erbj erdf erdm eref ereh erjk erkl erlm)
    (fun ebeh => piece5104 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebcl ebde ebdg ebdi ebef ebeh ebej ebel ebem ebfg ebfi ebgh ebgj ebhi ebij ebil erbf erbg erbh erbj ercd erdf erdh erdj erdk erdm eref erfh erfj erfk erfm erhk erhl erik erjk erjl erkl erlm))
theorem piece5115 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (eraf : P.r 0 5) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_3 P
    (fun erad => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebad => fork0_7 P
    (fun erah => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun ebah => piece5113 P ebab ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebel ebfg ebfi ebgh ebgj ebhi ebij ebil eraf erbf erbg erbh erbj erde erdf erdh erdj erdk erdm erfh erfj erfk erfm erhk erhl erik erjk erjl erkl erlm))
theorem piece5119 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (ercf : P.r 2 5) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbhklmdfcj P erbh erbj ercf ercj erdf erdm erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcfdmlkj P erbh erbj ercf erch erdf erdm erjk erkl erlm)
    (fun ebch => piece5117 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebcl ebde ebdg ebdi ebef ebeh ebej ebel ebem ebfg ebfi ebgh ebgj ebhi ebij ebil erbf erbg erbh erbj ercf erde erdf erdh erdj erdk erdm erfh erfj erfk erfm erhk erhl erik erjk erjl erkl erlm))
theorem piece5187 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebim : P.b 8 12) (ebjl : P.b 9 11) (erac : P.r 0 2) (erae : P.r 0 4) (erag : P.r 0 6) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbk : P.r 1 10) (erce : P.r 2 4) (ercg : P.r 2 6) (erci : P.r 2 8) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (ereg : P.r 4 6) (erfh : P.r 5 7) (erfk : P.r 5 10) (erhj : P.r 7 9) (erik : P.r 8 10) (erjk : P.r 9 10) : False :=
  fork4_8 P
    (fun erei => fork6_8 P
    (fun ergi => piece5183 P ebab ebad ebaf ebaj ebbc ebbe ebbl ebcd ebcf ebch ebcj ebcm ebde ebdg ebef ebeh ebej ebfg ebfl ebgh ebgj ebgm ebhi ebhl ebij ebim ebjl erac erae erag eral erbd erbf erbk erce ercg erci erdf erdh erdj erdk erdm ereg erei erfh erfk ergi erhj erik erjk)
    (fun ebgi => cybabcdefljgih P ebab ebah ebbc ebcd ebde ebef ebfl ebgi ebgj ebhi ebjl))
    (fun ebei => cybabcdgfljeih P ebab ebah ebbc ebcd ebdg ebei ebej ebfg ebfl ebhi ebjl)
theorem piece5258 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjm : P.b 9 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erhk : P.r 7 10) (erhm : P.r 7 12) (erik : P.r 8 10) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  fork6_9 P
    (fun ergj => cyrbdfhkimgj P erbd erbj erdf erfh ergj ergm erhk erik erim)
    (fun ebgj => fork2_8 P
    (fun erci => cyrbdjfhmcik P erbd erbk erci ercm erdj erfh erfj erhm erik)
    (fun ebci => piece5256 P ebab ebad ebaf ebah ebak ebbc ebbe ebcd ebcf ebch ebci ebcj ebck ebde ebef ebeh ebek ebfg ebgh ebgj ebgk ebhi ebij ebjm eram erbd erbf ercm erdh erem erfh erfj ergm erik erim erjk))
theorem piece5292 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbk : P.r 1 10) (ercm : P.r 2 12) (erdh : P.r 3 7) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erik : P.r 8 10) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  fork9_12 P
    (fun erjm => fork6_8 P
    (fun ergi => cyrbdhfjmgik P erbd erbk erdh erfh erfj ergi ergm erik erjm)
    (fun ebgi => piece5289 P ebab ebad ebaf ebai ebaj ebbc ebbe ebbg ebcd ebcf ebch ebcj ebck ebde ebef ebeh ebek ebfg ebgh ebgi ebgj ebgk ebhi ebhm ebij eram erbd erbf ercm erdh erem erfh erfj ergm erik erim erjk))
    (fun ebjm => cybafgdebchmji P ebaf ebai ebbc ebbe ebch ebde ebdg ebfg ebhm ebij ebjm)
theorem piece5326 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbk : P.r 1 10) (ercm : P.r 2 12) (erdh : P.r 3 7) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erik : P.r 8 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  fork2_8 P
    (fun erci => cyrbdhfjmcik P erbd erbk erci ercm erdh erfh erfj erik erjm)
    (fun ebci => fork6_8 P
    (fun ergi => cyrbdhfjmgik P erbd erbk erdh erfh erfj ergi ergm erik erjm)
    (fun ebgi => piece5324 P ebab ebad ebaf ebaj ebbc ebbe ebbg ebcd ebcf ebch ebci ebcj ebck ebde ebef ebeh ebej ebek ebfg ebfm ebgh ebgi ebgj ebgk ebhi ebij eram erbd erbf ercm erdh erem erfh erfj ergm erik erim erjk))
theorem piece5371 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbk : P.r 1 10) (ercm : P.r 2 12) (erdh : P.r 3 7) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erik : P.r 8 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  fork2_8 P
    (fun erci => cyrbdhfjmcik P erbd erbk erci ercm erdh erfh erfj erik erjm)
    (fun ebci => fork6_8 P
    (fun ergi => cyrbdhfjmgik P erbd erbk erdh erfh erfj ergi ergm erik erjm)
    (fun ebgi => piece5369 P ebab ebad ebaf ebaj ebbc ebbe ebbg ebcd ebcf ebch ebci ebcj ebck ebde ebdg ebdm ebef ebeh ebej ebek ebfg ebgh ebgi ebgj ebgk ebhi ebij eram erbd erbf ercm erdh erem erfh erfj ergm erik erim erjk))
theorem piece5408 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbk : P.r 1 10) (ercm : P.r 2 12) (erdh : P.r 3 7) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erik : P.r 8 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  fork2_8 P
    (fun erci => cyrbdhfjmcik P erbd erbk erci ercm erdh erfh erfj erik erjm)
    (fun ebci => fork6_8 P
    (fun ergi => cyrbdhfjmgik P erbd erbk erdh erfh erfj ergi ergm erik erjm)
    (fun ebgi => piece5406 P ebab ebad ebaf ebaj ebbc ebbe ebbm ebcd ebcf ebch ebci ebcj ebck ebde ebdg ebef ebeh ebek ebfg ebgh ebgi ebgj ebgk ebhi ebij eram erbd erbf erbh ercm erdh erem erfh erfj ergm erik erim erjk))
theorem piece5427 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbg : P.b 1 6) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (ebjm : P.b 9 12) (erac : P.r 0 2) (erae : P.r 0 4) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbk : P.r 1 10) (erce : P.r 2 4) (ercg : P.r 2 6) (erci : P.r 2 8) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (ereg : P.r 4 6) (erfh : P.r 5 7) (ergi : P.r 6 8) (erhj : P.r 7 9) (erik : P.r 8 10) (erjk : P.r 9 10) : False :=
  star0 P
    (fun erab _ => cyrabfdkigec P erab erac erbf erce erdf erdk ereg ergi erik)
    (fun _ ebac => cybabedgfmhijc P ebab ebac ebbe ebcj ebde ebdg ebfg ebfm ebhi ebhm ebij)
    (fun erad _ => cyracegikbfd P erac erad erbf erbk erce erdf ereg ergi erik)
    (fun _ ebae => cybabcdgfmhije P ebab ebae ebbc ebcd ebdg ebej ebfg ebfm ebhi ebhm ebij)
    (fun eraf _ => cyracegikbdf P erac eraf erbd erbk erce erdf ereg ergi erik)
    (fun _ ebag => cybabcdefmhijg P ebab ebag ebbc ebcd ebde ebef ebfm ebgj ebhi ebhm ebij)
    (fun erah _ => cyracegikbdh P erac erah erbd erbk erce erdh ereg ergi erik)
    (fun _ ebai => cybabedgfmjchi P ebab ebai ebbe ebch ebcj ebde ebdg ebfg ebfm ebhi ebjm)
    (fun eraj _ => cyracegikbdj P erac eraj erbd erbk erce erdj ereg ergi erik)
    (fun erak ebak => piece5425 P ebab ebad ebaf ebak ebbc ebbg ebcd ebcf ebch ebdm ebef ebeh ebej ebek ebgh ebgj ebgk ebhi ebij erac erae erak eram erbd erbf erbk erce ercg erci ercm erdf erdh ereg erfh ergi erhj erik erjk)
    (fun eral ebal => fork1_11 P
    (fun erbl => cyracegikdbl P erac eral erbd erbl erce erdk ereg ergi erik)
    (fun ebbl => cybadefghijcbl P ebad ebal ebbc ebbl ebcj ebde ebef ebfg ebgh ebhi ebij))
    (fun _ ebam => cybadefghijcbm P ebad ebam ebbc ebbm ebcj ebde ebef ebfg ebgh ebhi ebij)
theorem piece5490 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (ercm : P.r 2 12) (erdf : P.r 3 5) (erem : P.r 4 12) (erfh : P.r 5 7) (ergm : P.r 6 12) (erhk : P.r 7 10) (erim : P.r 8 12) (erjl : P.r 9 11) (erjm : P.r 9 12) (erkl : P.r 10 11) : False :=
  fork1_8 P
    (fun erbi => cyrbdfhkljmi P erbd erbi erdf erfh erhk erim erjl erjm erkl)
    (fun ebbi => fork0_3 P
    (fun erad => cyradbfhkljm P erad eram erbd erbf erfh erhk erjl erjm erkl)
    (fun ebad => piece5488 P ebab ebad ebaf ebbe ebbi ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebeh ebej ebfg ebgh ebgj ebgk ebhi ebij ebik eram erbd erbf ercm erdf erem erfh ergm erhk erim erjl erjm erkl))
theorem piece5547 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjl : P.b 9 11) (erae : P.r 0 4) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercg : P.r 2 6) (erci : P.r 2 8) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (ereg : P.r 4 6) (erfh : P.r 5 7) (ergi : P.r 6 8) (erhj : P.r 7 9) (erim : P.r 8 12) (erjm : P.r 9 12) : False :=
  fork2_4 P
    (fun erce => fork0_2 P
    (fun erac => piece5543 P ebab ebad ebaf ebaj ebbc ebbe ebcd ebcf ebch ebcj ebde ebdg ebdi ebef ebeh ebej ebfg ebfi ebgh ebgj ebgk ebhi ebhl ebij ebik ebjl erac erae eral erbd erbf erbk erbm erce ercg erci ercm erdf erdh erdj erdm ereg erfh ergi erhj erim erjm)
    (fun ebac => cybacbedgfihlj P ebac ebaj ebbc ebbe ebde ebdg ebfg ebfi ebhi ebhl ebjl))
    (fun ebce => cybabecjlhifgd P ebab ebad ebbe ebce ebcj ebdg ebfg ebfi ebhi ebhl ebjl)
theorem piece5588 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erem : P.r 4 12) (erfh : P.r 5 7) (ergm : P.r 6 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork1_4 P
    (fun erbe => cyrbdfhjklme P erbd erbe erdf erem erfh erhj erjk erkl erlm)
    (fun ebbe => fork0_3 P
    (fun erad => cyradbfhjklm P erad eram erbd erbf erfh erhj erjk erkl erlm)
    (fun ebad => piece5586 P ebab ebad ebaf ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebeh ebfg ebgh ebgj ebhi ebij ebik ebim eram erbd erbf erbm ercm erdf erem erfh ergm erhj erjk erkl erlm))
theorem piece5607 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdl : P.b 3 11) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (ebjl : P.b 9 11) (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (ercm : P.r 2 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork2_11 P
    (fun ercl => fork4_11 P
    (fun erel => piece5605 P ebab ebaj ebak ebbc ebbl ebcd ebck ebde ebdl ebef ebek ebfg ebgh ebgk ebhi ebhl ebij ebik ebim ebjl eral eram erbd ercl ercm erdf erel erfh erhj erjk erjm erkm)
    (fun ebel => cybabcdelfghij P ebab ebaj ebbc ebcd ebde ebel ebfg ebfl ebgh ebhi ebij))
    (fun ebcl => cybabcldefghij P ebab ebaj ebbc ebcl ebde ebdl ebef ebfg ebgh ebhi ebij)
theorem piece5638 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbgjdfhklm P erbg erbm erdf erdj erfh ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfhjklmdg P erbf erbg erdg erdm erfh erhj erjk erkl erlm)
    (fun ebdg => piece5636 P ebab ebad ebaf ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebef ebeh ebfg ebgh ebgj ebgk ebgm ebhi ebij ebik eram erbd erbf erbg erbh erbm ercm erdf erdh erdm erem erfh erhj erjk erkl erlm))
theorem piece5665 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdl : P.b 3 11) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (ercm : P.r 2 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork2_11 P
    (fun ercl => fork4_11 P
    (fun erel => piece5663 P ebab ebaj ebak ebbc ebbl ebcd ebck ebde ebdl ebef ebek ebfg ebgh ebgk ebgm ebhi ebhl ebij ebik eral eram erbd ercl ercm erdf erel erfh erhj erjk erjm erkm)
    (fun ebel => cybabcdelfghij P ebab ebaj ebbc ebcd ebde ebel ebfg ebfl ebgh ebhi ebij))
    (fun ebcl => cybabcldefghij P ebab ebaj ebbc ebcl ebde ebdl ebef ebfg ebgh ebhi ebij)
theorem piece5676 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyrahbdfjklm P erah eram erbd erbh erdf erfj erjk erkl erlm)
    (fun ebah => fork0_3 P
    (fun erad => cyradbfhjklm P erad eram erbd erbf erfh erhj erjk erkl erlm)
    (fun ebad => piece5674 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebek ebem ebfg ebgh ebgj ebgk ebhi ebij ebik eram erbd erbf erbm ercm erdf erfh ergm erhj erim erjk erkl erlm))
theorem piece5692 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdl : P.b 3 11) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (ercm : P.r 2 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork2_11 P
    (fun ercl => fork4_11 P
    (fun erel => piece5690 P ebab ebaj ebak ebbc ebbl ebcd ebck ebde ebdl ebef ebek ebem ebfg ebfl ebgh ebgk ebhi ebhl ebij ebik eral eram erbd ercl ercm erdf erel erfh erhj erjk erjm erkm)
    (fun ebel => cybabcdelfghij P ebab ebaj ebbc ebcd ebde ebel ebfg ebfl ebgh ebhi ebij))
    (fun ebcl => cybabcldefghij P ebab ebaj ebbc ebcl ebde ebdl ebef ebfg ebgh ebhi ebij)
theorem piece5709 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  star1 P
    (fun erab _ => cyrabdfhjklm P erab eram erbd erdf erfh erhj erjk erkl erlm)
    (fun erbc _ => cyrbcmlkjhfd P erbc erbd ercm erdf erfh erhj erjk erkl erlm)
    (fun _ ebbd => cybabdcjihgkef P ebab ebaf ebbd ebcd ebcj ebef ebek ebgh ebgk ebhi ebij)
    (fun erbe ebbe => fork4_9 P
    (fun erej => cyrbejdfhklm P erbe erbm erdf erdj erej erfh erhk erkl erlm)
    (fun ebej => piece5702 P ebab ebad ebaf ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebef ebej ebek ebem ebfg ebgh ebgj ebhi ebij ebik eram erbd erbe erbf erbh erbm ercm erdf erdh erdm erfh ergm erhj erjk erkl erlm))
    (fun _ ebbf => cybabfcjihgked P ebab ebad ebbf ebcf ebcj ebde ebek ebgh ebgk ebhi ebij)
    (fun erbg _ => cyrbdfhjklmg P erbd erbg erdf erfh ergm erhj erjk erkl erlm)
    (fun _ ebbh => cybabhckijgfed P ebab ebad ebbh ebch ebck ebde ebef ebfg ebgj ebij ebik)
    (fun erbi _ => piece5708 P ebab ebad ebaf ebah ebaj ebal ebbc ebbg ebcd ebcf ebch ebcj ebck ebdg ebef ebek ebem ebfg ebgh ebgk ebhi ebij ebik ebim eram erbd erbf erbh erbi erbm ercm erdf erdh erdm erfh ergm erhj erjk erkl erlm)
    (fun _ ebbj => cybabjckihgfed P ebab ebad ebbj ebcj ebck ebde ebef ebfg ebgh ebhi ebik)
    (fun _ ebbk => cybabkcjihgfed P ebab ebad ebbk ebcj ebck ebde ebef ebfg ebgh ebhi ebij)
    (fun _ ebbl => cybablcjihgfed P ebab ebad ebbl ebcj ebcl ebde ebef ebfg ebgh ebhi ebij)
    (fun _ ebbm => cybabmedcjihgf P ebab ebaf ebbm ebcd ebcj ebde ebem ebfg ebgh ebhi ebij)
theorem piece5751 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  star1 P
    (fun erab _ => cyrabdfhjklm P erab eram erbd erdf erfh erhj erjk erkl erlm)
    (fun erbc _ => cyrbcmlkjhfd P erbc erbd ercm erdf erfh erhj erjk erkl erlm)
    (fun _ ebbd => cybabdcjihgkef P ebab ebaf ebbd ebcd ebcj ebef ebek ebgh ebgk ebhi ebij)
    (fun erbe ebbe => fork4_9 P
    (fun erej => cyrbejdfhklm P erbe erbm erdf erdj erej erfh erhk erkl erlm)
    (fun ebej => piece5734 P ebab ebad ebaf ebah ebaj ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebej ebek ebem ebfg ebgh ebgk ebhi ebij ebik eram erbd erbe erbf erbh erbm ercm erdf erdh erdm erfh erhj erim erjk erkl erlm))
    (fun _ ebbf => cybabfcjihgked P ebab ebad ebbf ebcf ebcj ebde ebek ebgh ebgk ebhi ebij)
    (fun erbg ebbg => fork6_9 P
    (fun ergj => cyrbgjdfhklm P erbg erbm erdf erdj erfh ergj erhk erkl erlm)
    (fun ebgj => piece5749 P ebab ebad ebaf ebah ebaj ebal ebbc ebbg ebcd ebcf ebch ebck ebdi ebef ebek ebem ebfi ebgh ebgj ebgk ebgm ebhi ebij ebik eram erbd erbf erbg erbh erbm ercm erdf erdh erdm erfh erhj erim erjk erkl erlm))
    (fun _ ebbh => cybabhcjikgfed P ebab ebad ebbh ebch ebcj ebde ebef ebfg ebgk ebij ebik)
    (fun erbi _ => cyrbdfhjklmi P erbd erbi erdf erfh erhj erim erjk erkl erlm)
    (fun _ ebbj => cybabjckihgfed P ebab ebad ebbj ebcj ebck ebde ebef ebfg ebgh ebhi ebik)
    (fun _ ebbk => cybabkcjihgfed P ebab ebad ebbk ebcj ebck ebde ebef ebfg ebgh ebhi ebij)
    (fun _ ebbl => cybablcjihgfed P ebab ebad ebbl ebcj ebcl ebde ebef ebfg ebgh ebhi ebij)
    (fun _ ebbm => cybabmedcjihgf P ebab ebaf ebbm ebcd ebcj ebde ebem ebfg ebgh ebhi ebij)
theorem piece5773 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfl : P.r 5 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbgjdfhklm P erbg erbm erdf erdj erfh ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfhjklmdg P erbf erbg erdg erdm erfh erhj erjk erkl erlm)
    (fun ebdg => piece5771 P ebab ebad ebaf ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebef ebeh ebem ebfg ebgh ebgj ebgk ebhi ebij ebik eram erbd erbf erbg erbh erbm ercm erdf erdh erdl erdm erel erfh erfl erhj erjk erkl erkm erlm))
theorem piece5787 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbejdfhklm P erbe erbm erdf erdj erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbehdfjklm P erbe erbm erdf erdh ereh erfj erjk erkl erlm)
    (fun ebeh => piece5785 P ebab ebad ebaf ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebef ebeh ebej ebek ebem ebfg ebgh ebgj ebhi ebij ebik eram erbd erbe erbf erbh erbm ercm erdf erdh erdl erdm erfh erfl ergl erhj erjk erkl erkm erlm))
theorem piece5805 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfl : P.r 5 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star1 P
    (fun erab _ => cyrabdfhjklm P erab eram erbd erdf erfh erhj erjk erkl erlm)
    (fun erbc _ => cyrbcmlkjhfd P erbc erbd ercm erdf erfh erhj erjk erkl erlm)
    (fun _ ebbd => cybabdcjihgkef P ebab ebaf ebbd ebcd ebcj ebef ebek ebgh ebgk ebhi ebij)
    (fun erbe ebbe => fork4_9 P
    (fun erej => cyrbejdfhklm P erbe erbm erdf erdj erej erfh erhk erkl erlm)
    (fun ebej => piece5796 P ebab ebad ebaf ebah ebaj ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebej ebek ebem ebfg ebgh ebgk ebhi ebij ebik eram erbd erbe erbf erbh erbm ercm erdf erdh erdl erdm erfh erfl erhj eril erjk erkl erkm erlm))
    (fun _ ebbf => cybabfcjihgked P ebab ebad ebbf ebcf ebcj ebde ebek ebgh ebgk ebhi ebij)
    (fun erbg ebbg => fork6_9 P
    (fun ergj => cyrbgjdfhklm P erbg erbm erdf erdj erfh ergj erhk erkl erlm)
    (fun ebgj => piece5803 P ebab ebad ebaf ebah ebaj ebal ebbc ebbg ebcd ebcf ebch ebcj ebck ebef ebek ebel ebem ebgh ebgj ebgk ebgl ebhi ebij ebik ebim eram erbd erbf erbg erbh erbm ercm erdf erdh erdl erdm erfh erfl erhj eril erjk erkl erkm erlm))
    (fun _ ebbh => cybabhcjikgfed P ebab ebad ebbh ebch ebcj ebde ebef ebfg ebgk ebij ebik)
    (fun erbi _ => cyrbdfhjkmli P erbd erbi erdf erfh erhj eril erjk erkm erlm)
    (fun _ ebbj => cybabjckihgfed P ebab ebad ebbj ebcj ebck ebde ebef ebfg ebgh ebhi ebik)
    (fun _ ebbk => cybabkcjihgfed P ebab ebad ebbk ebcj ebck ebde ebef ebfg ebgh ebhi ebij)
    (fun _ ebbl => cybablcjihgfed P ebab ebad ebbl ebcj ebcl ebde ebef ebfg ebgh ebhi ebij)
    (fun _ ebbm => cybabmedcjihgf P ebab ebaf ebbm ebcd ebcj ebde ebem ebfg ebgh ebhi ebij)
theorem piece5836 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  star3 P
    (fun erad _ => cyradbfhjklm P erad eram erbd erbf erfh erhj erjk erkl erlm)
    (fun _ ebbd => cybadbchgkijef P ebad ebaf ebbc ebbd ebch ebef ebej ebgh ebgk ebij ebik)
    (fun ercd _ => cyrbdcmlkjhf P erbd erbf ercd ercm erfh erhj erjk erkl erlm)
    (fun erde _ => cyrbedfhjklm P erbe erbm erde erdf erfh erhj erjk erkl erlm)
    (fun _ ebdf => cybabejikghcfd P ebab ebad ebbe ebcf ebch ebdf ebej ebgh ebgk ebij ebik)
    (fun erdg ebdg => fork6_9 P
    (fun ergj => cyrbjgdfhklm P erbj erbm erdf erdg erfh ergj erhk erkl erlm)
    (fun ebgj => piece5818 P ebab ebad ebaf ebah ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebef ebeh ebej ebem ebfg ebgh ebgj ebgk ebhi ebij ebik eram erbd erbe erbf erbh erbj erbm ercm erdf erdg erdh erdj erdm erfj erfm erhj erjk erkl erlm))
    (fun _ ebdh => cybabejikgfchd P ebab ebad ebbe ebcf ebch ebdh ebej ebfg ebgk ebij ebik)
    (fun erdi ebdi => fork5_8 P
    (fun erfi => cyrbdifhjklm P erbd erbm erdi erfh erfi erhj erjk erkl erlm)
    (fun ebfi => piece5833 P ebab ebad ebaf ebah ebaj ebbc ebbe ebcd ebcf ebch ebck ebcl ebde ebdi ebef ebeh ebej ebek ebem ebfi ebgh ebgk ebgl ebhi ebij ebik ebil eram erbd erbe erbf erbh erbj erbm ercm erdf erdh erdi erdj erdm erfj erfm erhj erjk erkl erlm))
    (fun _ ebdj => cybabehikgfcjd P ebab ebad ebbe ebcf ebcj ebdj ebeh ebfg ebgk ebhi ebik)
    (fun _ ebdk => cybabejihgfckd P ebab ebad ebbe ebcf ebck ebdk ebej ebfg ebgh ebhi ebij)
    (fun _ ebdl => cybabejihgfcld P ebab ebad ebbe ebcf ebcl ebdl ebej ebfg ebgh ebhi ebij)
    (fun _ ebdm => cybabcfghijemd P ebab ebad ebbc ebcf ebdm ebej ebem ebfg ebgh ebhi ebij)
theorem piece5844 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork4_7 P
    (fun ereh => cyrbhedfjklm P erbh erbm erde erdf ereh erfj erjk erkl erlm)
    (fun ebeh => fork1_4 P
    (fun erbe => cyrbedfhjklm P erbe erbm erde erdf erfh erhj erjk erkl erlm)
    (fun ebbe => piece5842 P ebab ebad ebaf ebah ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebef ebeh ebej ebem ebfg ebgh ebgj ebgk ebhi ebij ebik eram erbd erbf erbg erbh erbj erbm ercm erde erdf erdh erdj erdm erfj erfm erhj erjk erkl erlm))
theorem piece5871 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork1_4 P
    (fun erbe => cyrbedfhjklm P erbe erbm erde erdf erfh erhj erjk erkl erlm)
    (fun ebbe => fork4_9 P
    (fun erej => cyrbjedfhklm P erbj erbm erde erdf erej erfh erhk erkl erlm)
    (fun ebej => piece5869 P ebab ebad ebaf ebah ebaj ebbc ebbe ebcd ebcf ebch ebck ebcl ebde ebdi ebef ebeh ebej ebek ebem ebfi ebgh ebgk ebgl ebhi ebij ebik ebil eram erbd erbf erbh erbi erbj erbm ercm erde erdf erdh erdj erdm erfj erfm erhj erjk erkl erlm))
theorem piece5877 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork1_6 P
    (fun erbg => cyrbgdfhjklm P erbg erbm erdf erdg erfh erhj erjk erkl erlm)
    (fun ebbg => fork6_9 P
    (fun ergj => cyrbjgdfhklm P erbj erbm erdf erdg erfh ergj erhk erkl erlm)
    (fun ebgj => piece5875 P ebab ebad ebaf ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebde ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik ebil eram erbd erbf erbh erbi erbj erbm ercm erdf erdg erdh erdj erdm erfj erfm erhj erjk erkl erlm))
theorem piece5917 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbchdfjklm P erbc erbm erch erdf erdh erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbcfdhjklm P erbc erbm ercf erdf erdh erhj erjk erkl erlm)
    (fun ebcf => piece5915 P ebab ebad ebaf ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebeh ebfg ebgh ebgj ebhi ebij ebik eram erbc erbd erbf erbh erbm erdf erdh erdm erem erfh ergm erhj erjk erkl erlm))
theorem piece5942 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdl : P.b 3 11) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erdf : P.r 3 5) (erem : P.r 4 12) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork2_11 P
    (fun ercl => fork4_11 P
    (fun erel => piece5940 P ebab ebaj ebak ebbl ebcd ebck ebcm ebde ebef ebek ebfg ebgh ebgk ebhi ebij ebik eral eram erbd ercl erdf erel erem erfh erhj erjk erjm erkm)
    (fun ebel => cybabcdelfghij P ebab ebaj ebbc ebcd ebde ebel ebfg ebfl ebgh ebhi ebij))
    (fun ebcl => cybabcldefghij P ebab ebaj ebbc ebcl ebde ebdl ebef ebfg ebgh ebhi ebij)
theorem piece5950 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork2_5 P
    (fun ercf => cyrbcfdhjklm P erbc erbm ercf erdf erdh erhj erjk erkl erlm)
    (fun ebcf => fork2_9 P
    (fun ercj => cyrbcjdfhklm P erbc erbm ercj erdf erdj erfh erhk erkl erlm)
    (fun ebcj => piece5948 P ebab ebad ebaf ebaj ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebef ebeh ebfg ebgh ebgk ebhi ebij ebik eram erbc erbd erbf erbh erbm erdf erdh erdm erem erfh erhj erim erjk erkl erlm))
theorem piece5964 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork3_6 P
    (fun erdg => cyrbfhjklmdg P erbf erbg erdg erdm erfh erhj erjk erkl erlm)
    (fun ebdg => fork6_9 P
    (fun ergj => cyrbgjdfhklm P erbg erbm erdf erdj erfh ergj erhk erkl erlm)
    (fun ebgj => piece5962 P ebab ebad ebaf ebah ebaj ebal ebbc ebbe ebcd ebck ebcm ebde ebdg ebef ebeh ebej ebek ebel ebfg ebgh ebgj ebgk ebhi ebij ebik eram erbd erbf erbg erbh erbm erdf erdh erdm erem erfh erhj erim erjk erkl erlm))
theorem piece5984 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfl : P.r 5 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbgjdfhklm P erbg erbm erdf erdj erfh ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfhjklmdg P erbf erbg erdg erdm erfh erhj erjk erkl erlm)
    (fun ebdg => piece5982 P ebab ebad ebaf ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebdg ebef ebeh ebfg ebgh ebgj ebgk ebhi ebij ebik eram erbd erbf erbg erbh erbm ercl erdf erdh erdl erdm erem erfh erfl erhj erjk erkl erkm erlm))
theorem piece5996 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (ergl : P.r 6 11) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbchdfjklm P erbc erbm erch erdf erdh erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbcfdhjklm P erbc erbm ercf erdf erdh erhj erjk erkl erlm)
    (fun ebcf => piece5994 P ebab ebad ebaf ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebdg ebef ebeh ebfg ebgh ebgj ebhi ebij ebik eram erbc erbd erbf erbh erbm erdf erdh erdl erdm erem erfh erfl ergl erhj erjk erkl erkm erlm))
theorem piece6009 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfl : P.r 5 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_5 P
    (fun ercf => cyrbcfdhjklm P erbc erbm ercf erdf erdh erhj erjk erkl erlm)
    (fun ebcf => fork2_9 P
    (fun ercj => cyrbcjdfhklm P erbc erbm ercj erdf erdj erfh erhk erkl erlm)
    (fun ebcj => piece6007 P ebab ebad ebaf ebaj ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebef ebeh ebfg ebgh ebgk ebhi ebij ebik eram erbc erbd erbf erbh erbm erdf erdh erdl erdm erem erfh erfl erhj eril erjk erkl erkm erlm))
theorem piece6014 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfl : P.r 5 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_6 P
    (fun erdg => cyrbfhjklmdg P erbf erbg erdg erdm erfh erhj erjk erkl erlm)
    (fun ebdg => fork6_9 P
    (fun ergj => cyrbgjdfhklm P erbg erbm erdf erdj erfh ergj erhk erkl erlm)
    (fun ebgj => piece6012 P ebab ebad ebaf ebah ebaj ebal ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebgh ebgj ebgk ebhi ebij ebik eram erbd erbf erbg erbh erbm erdf erdh erdl erdm erem erfh erfl erhj eril erjk erkl erkm erlm))
theorem piece6030 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  star3 P
    (fun erad _ => cyradbfhjklm P erad eram erbd erbf erfh erhj erjk erkl erlm)
    (fun _ ebbd => cybadbcjikghef P ebad ebaf ebbc ebbd ebcj ebef ebeh ebgh ebgk ebij ebik)
    (fun ercd _ => cyrbcdfhjklm P erbc erbm ercd erdf erfh erhj erjk erkl erlm)
    (fun erde _ => cyrbdemlkjhf P erbd erbf erde erem erfh erhj erjk erkl erlm)
    (fun _ ebdf => cybabehgkijcfd P ebab ebad ebbe ebcf ebcj ebdf ebeh ebgh ebgk ebij ebik)
    (fun erdg ebdg => fork6_9 P
    (fun ergj => cyrbjgdfhklm P erbj erbm erdf erdg erfh ergj erhk erkl erlm)
    (fun ebgj => piece6019 P ebab ebad ebaf ebah ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebeh ebfg ebgh ebgj ebgk ebhi ebij ebik eram erbc erbd erbf erbh erbj erbm erdf erdg erdh erdj erdm erem erfj erfm erhj erjk erkl erlm))
    (fun _ ebdh => cybabefgkijchd P ebab ebad ebbe ebch ebcj ebdh ebef ebfg ebgk ebij ebik)
    (fun erdi ebdi => fork5_8 P
    (fun erfi => cyrbdifhjklm P erbd erbm erdi erfh erfi erhj erjk erkl erlm)
    (fun ebfi => piece6028 P ebab ebad ebaf ebah ebaj ebbe ebcf ebch ebcj ebck ebcl ebcm ebde ebdi ebef ebeh ebfi ebgh ebgk ebgl ebhi ebij ebik eram erbc erbd erbf erbh erbj erbm erdf erdh erdi erdj erdm erem erfj erfm erhj erjk erkl erlm))
    (fun _ ebdj => cybabefghikcjd P ebab ebad ebbe ebcj ebck ebdj ebef ebfg ebgh ebhi ebik)
    (fun _ ebdk => cybabefghijckd P ebab ebad ebbe ebcj ebck ebdk ebef ebfg ebgh ebhi ebij)
    (fun _ ebdl => cybabefghijcld P ebab ebad ebbe ebcj ebcl ebdl ebef ebfg ebgh ebhi ebij)
    (fun _ ebdm => cybabefghijcmd P ebab ebad ebbe ebcj ebcm ebdm ebef ebfg ebgh ebhi ebij)
theorem piece6039 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbhcdfjklm P erbh erbm ercd erch erdf erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbfcdhjklm P erbf erbm ercd ercf erdh erhj erjk erkl erlm)
    (fun ebcf => piece6037 P ebab ebad ebaf ebah ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebeh ebfg ebgh ebgj ebgk ebhi ebij ebik eram erbd erbf erbg erbh erbj erbm ercd erdf erdh erdj erdm erem erfj erfm erhj erjk erkl erlm))
theorem piece6060 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbe : P.b 1 4) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork2_5 P
    (fun ercf => cyrbfcdhjklm P erbf erbm ercd ercf erdh erhj erjk erkl erlm)
    (fun ebcf => fork2_9 P
    (fun ercj => cyrbjcdfhklm P erbj erbm ercd ercj erdf erfh erhk erkl erlm)
    (fun ebcj => piece6058 P ebab ebad ebaf ebah ebaj ebbe ebcf ebch ebcj ebck ebcl ebcm ebde ebdi ebef ebeh ebfi ebgh ebgk ebgl ebhi ebij ebik eram erbd erbf erbh erbi erbj erbm ercd erdf erdh erdj erdm erem erfj erfm erhj erjk erkl erlm))
theorem piece6092 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbcjdfhklm P erbc erbm ercj erdf erdj erfh erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbchdfjklm P erbc erbm erch erdf erdh erfj erjk erkl erlm)
    (fun ebch => piece6090 P ebab ebad ebaf ebah ebaj ebal ebbg ebcd ebcf ebch ebcj ebck ebcm ebdg ebdi ebef ebek ebem ebfg ebfi ebgh ebgk ebhi ebij ebik eram erbc erbd erbf erbh erbm erdf erdh erdm erfh ergm erhj erim erjk erkl erlm))
theorem piece6097 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbejdfhklm P erbe erbm erdf erdj erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbehdfjklm P erbe erbm erdf erdh ereh erfj erjk erkl erlm)
    (fun ebeh => piece6095 P ebab ebad ebaf ebah ebaj ebal ebbc ebbe ebcd ebck ebcm ebde ebdg ebeh ebej ebek ebel ebfg ebgh ebgj ebhi ebij ebik eram erbd erbe erbf erbh erbm erdf erdh erdm erfh ergm erhj erim erjk erkl erlm))
theorem piece6118 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdl : P.b 3 11) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergm : P.r 6 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork2_11 P
    (fun ercl => fork4_11 P
    (fun erel => piece6116 P ebab ebaj ebak ebbl ebcd ebck ebcm ebde ebef ebek ebfg ebgh ebgk ebhi ebij ebik eral eram erbd ercl erdf erel erfh ergm erhj erjk erjm erkm)
    (fun ebel => cybabcdelfghij P ebab ebaj ebbc ebcd ebde ebel ebfg ebfl ebgh ebhi ebij))
    (fun ebcl => cybabcldefghij P ebab ebaj ebbc ebcl ebde ebdl ebef ebfg ebgh ebhi ebij)
theorem piece6126 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbejdfhklm P erbe erbm erdf erdj erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbehdfjklm P erbe erbm erdf erdh ereh erfj erjk erkl erlm)
    (fun ebeh => piece6124 P ebab ebad ebaf ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebgh ebgj ebhi ebij ebik eram erbd erbe erbf erbh erbm ercl erdf erdh erdl erdm erfh erfl ergm erhj erjk erkl erkm erlm))
theorem piece6141 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (ergm : P.r 6 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbchdfjklm P erbc erbm erch erdf erdh erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbcfdhjklm P erbc erbm ercf erdf erdh erhj erjk erkl erlm)
    (fun ebcf => piece6139 P ebab ebad ebaf ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebdg ebef ebeh ebej ebfg ebgh ebgj ebhi ebij ebik eram erbc erbd erbf erbh erbm erdf erdh erdl erdm erel erfh erfl ergm erhj erjk erkl erkm erlm))
theorem piece6156 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eram : P.r 0 12) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbcjdfhklm P erbc erbm ercj erdf erdj erfh erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbchdfjklm P erbc erbm erch erdf erdh erfj erjk erkl erlm)
    (fun ebch => piece6154 P ebab ebad ebaf ebah ebaj ebal ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebdg ebef ebek ebel ebem ebfg ebgh ebgk ebhi ebij ebik ebim eram erbc erbd erbf erbh erbm erdf erdh erdl erdm erfh erfl ergm erhj eril erjk erkl erkm erlm))
theorem piece6161 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbejdfhklm P erbe erbm erdf erdj erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbehdfjklm P erbe erbm erdf erdh ereh erfj erjk erkl erlm)
    (fun ebeh => piece6159 P ebab ebad ebaf ebah ebaj ebal ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebeh ebej ebek ebfg ebgh ebgj ebhi ebij ebik eram erbd erbe erbf erbh erbm erdf erdh erdl erdm erfh erfl ergm erhj eril erjk erkl erkm erlm))
theorem piece6167 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork4_7 P
    (fun ereh => cyrbhedfjklm P erbh erbm erde erdf ereh erfj erjk erkl erlm)
    (fun ebeh => fork1_4 P
    (fun erbe => cyrbedfhjklm P erbe erbm erde erdf erfh erhj erjk erkl erlm)
    (fun ebbe => piece6165 P ebab ebad ebaf ebah ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebeh ebek ebfg ebgh ebgj ebhi ebij ebik eram erbc erbd erbf erbh erbj erbm erde erdf erdh erdj erdm erfj erfm ergm erhj erjk erkl erlm))
theorem piece6178 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbhcdfjklm P erbh erbm ercd erch erdf erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbfcdhjklm P erbf erbm ercd ercf erdh erhj erjk erkl erlm)
    (fun ebcf => piece6176 P ebab ebad ebaf ebah ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebeh ebek ebfg ebgh ebgj ebhi ebij ebik eram erbd erbe erbf erbh erbj erbm ercd erdf erdh erdj erdm erfj erfm ergm erhj erjk erkl erlm))
theorem piece6191 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbjcdfhklm P erbj erbm ercd ercj erdf erfh erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcdfjklm P erbh erbm ercd erch erdf erfj erjk erkl erlm)
    (fun ebch => piece6189 P ebab ebad ebaf ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebek ebel ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik ebil eram erbd erbf erbh erbi erbj erbm ercd erdf erdh erdj erdm erfj erfm ergm erhj erjk erkl erlm))
theorem piece6196 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbjedfhklm P erbj erbm erde erdf erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhedfjklm P erbh erbm erde erdf ereh erfj erjk erkl erlm)
    (fun ebeh => piece6194 P ebab ebad ebaf ebah ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik eram erbd erbf erbh erbi erbj erbm erde erdf erdh erdj erdm erfj erfm ergm erhj erjk erkl erlm))
theorem piece6224 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfl : P.r 5 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star1 P
    (fun erab _ => cyrabdfhjklm P erab eram erbd erdf erfh erhj erjk erkl erlm)
    (fun erbc _ => cyrbclmkjhfd P erbc erbd ercl erdf erfh erhj erjk erkm erlm)
    (fun _ ebbd => cybabdcjihgkef P ebab ebaf ebbd ebcd ebcj ebef ebek ebgh ebgk ebhi ebij)
    (fun erbe ebbe => fork4_9 P
    (fun erej => cyrbejdfhklm P erbe erbm erdf erdj erej erfh erhk erkl erlm)
    (fun ebej => piece6218 P ebab ebad ebaf ebaj ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebef ebej ebek ebfg ebgh ebgk ebhi ebij ebik eram erbd erbe erbf erbh erbm ercl erdf erdh erdl erdm erfh erfl erhj erim erjk erkl erkm erlm))
    (fun _ ebbf => cybabfcjihgked P ebab ebad ebbf ebcf ebcj ebde ebek ebgh ebgk ebhi ebij)
    (fun erbg ebbg => fork6_9 P
    (fun ergj => cyrbgjdfhklm P erbg erbm erdf erdj erfh ergj erhk erkl erlm)
    (fun ebgj => piece6222 P ebab ebad ebaf ebah ebaj ebal ebbg ebcd ebcf ebch ebck ebcm ebdi ebef ebek ebem ebfi ebgh ebgj ebgk ebgm ebhi ebij ebik eram erbd erbf erbg erbh erbm ercl erdf erdh erdl erdm erfh erfl erhj erim erjk erkl erkm erlm))
    (fun _ ebbh => cybabhcjikgfed P ebab ebad ebbh ebch ebcj ebde ebef ebfg ebgk ebij ebik)
    (fun erbi _ => cyrbdfhjklmi P erbd erbi erdf erfh erhj erim erjk erkl erlm)
    (fun _ ebbj => cybabjckihgfed P ebab ebad ebbj ebcj ebck ebde ebef ebfg ebgh ebhi ebik)
    (fun _ ebbk => cybabkcjihgfed P ebab ebad ebbk ebcj ebck ebde ebef ebfg ebgh ebhi ebij)
    (fun _ ebbl => cybadefghijcbl P ebad ebal ebbc ebbl ebcj ebde ebef ebfg ebgh ebhi ebij)
    (fun _ ebbm => cybabmcjihgfed P ebab ebad ebbm ebcj ebcm ebde ebef ebfg ebgh ebhi ebij)
theorem piece6231 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfl : P.r 5 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_5 P
    (fun ercf => cyrbcfdhjklm P erbc erbm ercf erdf erdh erhj erjk erkl erlm)
    (fun ebcf => fork2_9 P
    (fun ercj => cyrbcjdfhklm P erbc erbm ercj erdf erdj erfh erhk erkl erlm)
    (fun ebcj => piece6229 P ebab ebad ebaf ebaj ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebef ebeh ebej ebfg ebgh ebgk ebhi ebij ebik eram erbc erbd erbf erbh erbm erdf erdh erdl erdm erel erfh erfl erhj erim erjk erkl erkm erlm))
theorem piece6236 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfl : P.r 5 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_6 P
    (fun erdg => cyrbfhjklmdg P erbf erbg erdg erdm erfh erhj erjk erkl erlm)
    (fun ebdg => fork6_9 P
    (fun ergj => cyrbgjdfhklm P erbg erbm erdf erdj erfh ergj erhk erkl erlm)
    (fun ebgj => piece6234 P ebab ebad ebaf ebah ebaj ebal ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebeh ebej ebek ebfg ebgh ebgj ebgk ebhi ebij ebik eram erbd erbf erbg erbh erbm erdf erdh erdl erdm erel erfh erfl erhj erim erjk erkl erkm erlm))
theorem piece6244 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eram : P.r 0 12) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbcjdfhklm P erbc erbm ercj erdf erdj erfh erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbchdfjklm P erbc erbm erch erdf erdh erfj erjk erkl erlm)
    (fun ebch => piece6242 P ebab ebad ebaf ebah ebaj ebal ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebdg ebef ebek ebel ebfg ebgh ebgk ebhi ebij ebik ebil eram erbc erbd erbf erbh erbm erdf erdh erdl erdm erfh erfl ergl erhj erim erjk erkl erkm erlm))
theorem piece6249 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbejdfhklm P erbe erbm erdf erdj erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbehdfjklm P erbe erbm erdf erdh ereh erfj erjk erkl erlm)
    (fun ebeh => piece6247 P ebab ebad ebaf ebah ebaj ebal ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebeh ebej ebek ebfg ebgh ebgj ebhi ebij ebik eram erbd erbe erbf erbh erbm erdf erdh erdl erdm erfh erfl ergl erhj erim erjk erkl erkm erlm))
theorem piece6261 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebek : P.b 4 10) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork1_4 P
    (fun erbe => cyrbedfhjklm P erbe erbm erde erdf erfh erhj erjk erkl erlm)
    (fun ebbe => fork4_9 P
    (fun erej => cyrbjedfhklm P erbj erbm erde erdf erej erfh erhk erkl erlm)
    (fun ebej => piece6259 P ebab ebad ebaf ebah ebaj ebbe ebcd ebcf ebch ebck ebcl ebcm ebde ebdi ebej ebek ebfi ebgh ebgk ebgl ebhi ebij ebik eram erbc erbd erbf erbh erbj erbm erde erdf erdh erdj erdm erfj erfm erhj erim erjk erkl erlm))
theorem piece6265 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eram : P.r 0 12) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork1_6 P
    (fun erbg => cyrbgdfhjklm P erbg erbm erdf erdg erfh erhj erjk erkl erlm)
    (fun ebbg => fork6_9 P
    (fun ergj => cyrbjgdfhklm P erbj erbm erdf erdg erfh ergj erhk erkl erlm)
    (fun ebgj => piece6263 P ebab ebad ebaf ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebek ebel ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik ebil eram erbc erbd erbf erbh erbj erbm erdf erdg erdh erdj erdm erfj erfm erhj erim erjk erkl erlm))
theorem piece6274 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbhcdfjklm P erbh erbm ercd erch erdf erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbfcdhjklm P erbf erbm ercd ercf erdh erhj erjk erkl erlm)
    (fun ebcf => piece6272 P ebab ebad ebaf ebah ebaj ebbe ebcd ebcf ebch ebck ebcl ebcm ebde ebdi ebej ebek ebfi ebgh ebgk ebgl ebhi ebij ebik eram erbd erbe erbf erbh erbj erbm ercd erdf erdh erdj erdm erfj erfm erhj erim erjk erkl erlm))
theorem piece6285 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbjcdfhklm P erbj erbm ercd ercj erdf erfh erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcdfjklm P erbh erbm ercd erch erdf erfj erjk erkl erlm)
    (fun ebch => piece6283 P ebab ebad ebaf ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebek ebel ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik ebil eram erbd erbf erbg erbh erbj erbm ercd erdf erdh erdj erdm erfj erfm erhj erim erjk erkl erlm))
theorem piece6290 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbjedfhklm P erbj erbm erde erdf erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhedfjklm P erbh erbm erde erdf ereh erfj erjk erkl erlm)
    (fun ebeh => piece6288 P ebab ebad ebaf ebah ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik eram erbd erbf erbg erbh erbj erbm erde erdf erdh erdj erdm erfj erfm erhj erim erjk erkl erlm))
theorem piece6322 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdl : P.b 3 11) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork2_11 P
    (fun ercl => fork4_11 P
    (fun erel => piece6320 P ebab ebaj ebak ebbl ebcd ebck ebcm ebde ebef ebek ebfg ebgh ebgk ebhi ebij ebik eral eram erbd ercl erdf erel erfh erhj erim erjk erjm erkm)
    (fun ebel => cybabcdelfghij P ebab ebaj ebbc ebcd ebde ebel ebfg ebfl ebgh ebhi ebij))
    (fun ebcl => cybabcldefghij P ebab ebaj ebbc ebcl ebde ebdl ebef ebfg ebgh ebhi ebij)
theorem piece6335 (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbgjdfhklm P erbg erbm erdf erdj erfh ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfhjklmdg P erbf erbg erdg erdm erfh erhj erjk erkl erlm)
    (fun ebdg => piece6333 P ebad ebaf ebah ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebdg ebef ebeh ebej ebfg ebgh ebgj ebgk ebhi ebij ebik eram erbd erbf erbg erbh erbl erbm ercl erdf erdh erdl erdm erel erfh erfm erhj erjk erkl erkm erlm))
theorem piece6350 (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbejdfhklm P erbe erbm erdf erdj erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbehdfjklm P erbe erbm erdf erdh ereh erfj erjk erkl erlm)
    (fun ebeh => piece6348 P ebad ebaf ebah ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebgh ebgj ebhi ebij ebik eram erbd erbe erbf erbh erbl erbm ercl erdf erdh erdl erdm erfh erfm ergl erhj erjk erkl erkm erlm))
theorem piece6372 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star1 P
    (fun erab _ => cyrabdfhjklm P erab eram erbd erdf erfh erhj erjk erkl erlm)
    (fun erbc _ => cyrbclmkjhfd P erbc erbd ercl erdf erfh erhj erjk erkm erlm)
    (fun _ ebbd => cybabdcfekghij P ebab ebaj ebbd ebcd ebcf ebef ebek ebgh ebgk ebhi ebij)
    (fun erbe ebbe => fork4_9 P
    (fun erej => cyrbejdfhklm P erbe erbm erdf erdj erej erfh erhk erkl erlm)
    (fun ebej => piece6362 P ebab ebad ebaf ebah ebaj ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebef ebej ebek ebfg ebgh ebgk ebhi ebij ebik eram erbd erbe erbf erbh erbl erbm ercl erdf erdh erdl erdm erfh erfm erhj eril erjk erkl erkm erlm))
    (fun _ ebbf => cybabfcdekghij P ebab ebaj ebbf ebcd ebcf ebde ebek ebgh ebgk ebhi ebij)
    (fun erbg ebbg => fork6_9 P
    (fun ergj => cyrbgjdfhklm P erbg erbm erdf erdj erfh ergj erhk erkl erlm)
    (fun ebgj => piece6369 P ebab ebad ebaf ebah ebaj ebal ebbc ebbg ebcd ebcf ebck ebcm ebef ebek ebel ebem ebgh ebgj ebgk ebgl ebhi ebij ebik ebim eram erbd erbf erbg erbh erbl erbm ercl erdf erdh erdl erdm erfh erfm erhj eril erjk erkl erkm erlm))
    (fun _ ebbh => cybabhcdefgkij P ebab ebaj ebbh ebcd ebch ebde ebef ebfg ebgk ebij ebik)
    (fun erbi _ => cyrbdfhjkmli P erbd erbi erdf erfh erhj eril erjk erkm erlm)
    (fun _ ebbj => cybabjcdefgkih P ebab ebah ebbj ebcd ebcj ebde ebef ebfg ebgk ebhi ebik)
    (fun _ ebbk => cybabkcdefghij P ebab ebaj ebbk ebcd ebck ebde ebef ebfg ebgh ebhi ebij)
    (fun _ ebbl => cybabledcjihgf P ebab ebaf ebbl ebcd ebcj ebde ebel ebfg ebgh ebhi ebij)
    (fun _ ebbm => cybabmcdefghij P ebab ebaj ebbm ebcd ebcm ebde ebef ebfg ebgh ebhi ebij)
theorem piece6380 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star3 P
    (fun erad _ => cyradblkjhfm P erad eram erbd erbl erfh erfm erhj erjk erkl)
    (fun _ ebbd => cybadbchgkijef P ebad ebaf ebbc ebbd ebch ebef ebej ebgh ebgk ebij ebik)
    (fun ercd _ => cyrbdclfhjkm P erbd erbm ercd ercl erfh erfl erhj erjk erkm)
    (fun erde _ => cyrbedfhjklm P erbe erbm erde erdf erfh erhj erjk erkl erlm)
    (fun _ ebdf => cybabejikghcfd P ebab ebad ebbe ebcf ebch ebdf ebej ebgh ebgk ebij ebik)
    (fun erdg ebdg => fork6_9 P
    (fun ergj => cyrbjgdfhklm P erbj erbm erdf erdg erfh ergj erhk erkl erlm)
    (fun ebgj => piece6374 P ebab ebad ebaf ebah ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebdg ebef ebeh ebej ebel ebfg ebgh ebgj ebgk ebhi ebij ebik eram erbe erbf erbh erbj erbm ercl erdf erdg erdh erdj erdl erdm erfj erfm erhj erjk erkl erkm erlm))
    (fun _ ebdh => cybabejikgfchd P ebab ebad ebbe ebcf ebch ebdh ebej ebfg ebgk ebij ebik)
    (fun erdi ebdi => fork5_8 P
    (fun erfi => cyrbdifhjklm P erbd erbm erdi erfh erfi erhj erjk erkl erlm)
    (fun ebfi => piece6378 P ebab ebad ebaf ebah ebaj ebal ebbc ebbe ebcd ebcf ebch ebck ebcm ebde ebdi ebef ebeh ebej ebek ebfi ebgh ebgk ebgl ebhi ebij ebik ebil eram erbe erbf erbh erbj erbm ercl erdf erdh erdi erdj erdl erdm erfj erfm erhj erjk erkl erkm erlm))
    (fun _ ebdj => cybabehikgfcjd P ebab ebad ebbe ebcf ebcj ebdj ebeh ebfg ebgk ebhi ebik)
    (fun _ ebdk => cybabejihgfckd P ebab ebad ebbe ebcf ebck ebdk ebej ebfg ebgh ebhi ebij)
    (fun _ ebdl => cybabcfghijeld P ebab ebad ebbc ebcf ebdl ebej ebel ebfg ebgh ebhi ebij)
    (fun _ ebdm => cybadmcbejihgf P ebad ebaf ebbc ebbe ebcm ebdm ebej ebfg ebgh ebhi ebij)
theorem piece6386 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_7 P
    (fun ereh => cyrbhedfjklm P erbh erbm erde erdf ereh erfj erjk erkl erlm)
    (fun ebeh => fork1_4 P
    (fun erbe => cyrbedfhjklm P erbe erbm erde erdf erfh erhj erjk erkl erlm)
    (fun ebbe => piece6384 P ebab ebad ebaf ebah ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebdg ebef ebeh ebej ebel ebfg ebgh ebgj ebgk ebhi ebij ebik eram erbf erbg erbh erbj erbm ercl erde erdf erdh erdj erdl erdm erfj erfm erhj erjk erkl erkm erlm))
theorem piece6397 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eram : P.r 0 12) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_4 P
    (fun erbe => cyrbedfhjklm P erbe erbm erde erdf erfh erhj erjk erkl erlm)
    (fun ebbe => fork4_9 P
    (fun erej => cyrbjedfhklm P erbj erbm erde erdf erej erfh erhk erkl erlm)
    (fun ebej => piece6395 P ebab ebad ebaf ebah ebaj ebal ebbc ebbe ebcd ebcf ebch ebck ebcm ebde ebdi ebef ebeh ebej ebek ebfi ebgh ebgk ebgl ebhi ebij ebik ebil eram erbf erbh erbi erbj erbm ercl erde erdf erdh erdj erdl erdm erfj erfm erhj erjk erkl erkm erlm))
theorem piece6402 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eram : P.r 0 12) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_6 P
    (fun erbg => cyrbgdfhjklm P erbg erbm erdf erdg erfh erhj erjk erkl erlm)
    (fun ebbg => fork6_9 P
    (fun ergj => cyrbjgdfhklm P erbj erbm erdf erdg erfh ergj erhk erkl erlm)
    (fun ebgj => piece6400 P ebab ebad ebaf ebah ebaj ebal ebbc ebbg ebcd ebcf ebch ebcj ebck ebcm ebde ebek ebel ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik ebil eram erbf erbh erbi erbj erbm ercl erdf erdg erdh erdj erdl erdm erfj erfm erhj erjk erkl erkm erlm))
end WildCycles.Ring.G10
