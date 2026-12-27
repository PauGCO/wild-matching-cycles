import Check10L01P01
import Check10L01P02
import Check10L01P03
import Check10L01P04
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Ring.G10
variable (P : Panel 10)
theorem piece6417 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbchdfjklm P erbc erbm erch erdf erdh erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbcfdhjklm P erbc erbm ercf erdf erdh erhj erjk erkl erlm)
    (fun ebcf => piece6415 P ebab ebad ebaf ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebdg ebef ebeh ebfg ebgh ebgj ebhi ebij ebik eram erbc erbd erbf erbh erbl erbm erdf erdh erdl erdm erel erfh erfm ergl erhj erjk erkl erkm erlm))
theorem piece6433 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_5 P
    (fun ercf => cyrbcfdhjklm P erbc erbm ercf erdf erdh erhj erjk erkl erlm)
    (fun ebcf => fork2_9 P
    (fun ercj => cyrbcjdfhklm P erbc erbm ercj erdf erdj erfh erhk erkl erlm)
    (fun ebcj => piece6431 P ebab ebad ebaf ebaj ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebef ebeh ebfg ebgh ebgk ebhi ebij ebik eram erbc erbd erbf erbh erbl erbm erdf erdh erdl erdm erel erfh erfm erhj eril erjk erkl erkm erlm))
theorem piece6438 (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_6 P
    (fun erdg => cyrbfhjklmdg P erbf erbg erdg erdm erfh erhj erjk erkl erlm)
    (fun ebdg => fork6_9 P
    (fun ergj => cyrbgjdfhklm P erbg erbm erdf erdj erfh ergj erhk erkl erlm)
    (fun ebgj => piece6436 P ebad ebaf ebah ebaj ebal ebbc ebbe ebcd ebck ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebgh ebgj ebgk ebhi ebij ebik eram erbd erbf erbg erbh erbl erbm erdf erdh erdl erdm erel erfh erfm erhj eril erjk erkl erkm erlm))
theorem piece6448 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star3 P
    (fun erad _ => cyradblkjhfm P erad eram erbd erbl erfh erfm erhj erjk erkl)
    (fun _ ebbd => cybadbcjikghef P ebad ebaf ebbc ebbd ebcj ebef ebeh ebgh ebgk ebij ebik)
    (fun ercd _ => cyrbcdfhjklm P erbc erbm ercd erdf erfh erhj erjk erkl erlm)
    (fun erde _ => cyrbdelfhjkm P erbd erbm erde erel erfh erfl erhj erjk erkm)
    (fun _ ebdf => cybabehgkijcfd P ebab ebad ebbe ebcf ebcj ebdf ebeh ebgh ebgk ebij ebik)
    (fun erdg ebdg => fork6_9 P
    (fun ergj => cyrbjgdfhklm P erbj erbm erdf erdg erfh ergj erhk erkl erlm)
    (fun ebgj => piece6443 P ebab ebad ebaf ebah ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebfg ebgh ebgj ebgk ebhi ebij ebik eram erbc erbf erbh erbj erbm erdf erdg erdh erdj erdl erdm erel erfj erfm erhj erjk erkl erkm erlm))
    (fun _ ebdh => cybabefgkijchd P ebab ebad ebbe ebch ebcj ebdh ebef ebfg ebgk ebij ebik)
    (fun erdi ebdi => fork5_8 P
    (fun erfi => cyrbdifhjklm P erbd erbm erdi erfh erfi erhj erjk erkl erlm)
    (fun ebfi => piece6446 P ebab ebad ebaf ebah ebaj ebal ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdi ebef ebeh ebek ebfi ebgh ebgk ebgl ebhi ebij ebik eram erbc erbf erbh erbj erbm erdf erdh erdi erdj erdl erdm erel erfj erfm erhj erjk erkl erkm erlm))
    (fun _ ebdj => cybabefghikcjd P ebab ebad ebbe ebcj ebck ebdj ebef ebfg ebgh ebhi ebik)
    (fun _ ebdk => cybabefghijckd P ebab ebad ebbe ebcj ebck ebdk ebef ebfg ebgh ebhi ebij)
    (fun _ ebdl => cybabefghijcld P ebab ebad ebbe ebcj ebcl ebdl ebef ebfg ebgh ebhi ebij)
    (fun _ ebdm => cybabefghijcmd P ebab ebad ebbe ebcj ebcm ebdm ebef ebfg ebgh ebhi ebij)
theorem piece6455 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbhcdfjklm P erbh erbm ercd erch erdf erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbfcdhjklm P erbf erbm ercd ercf erdh erhj erjk erkl erlm)
    (fun ebcf => piece6453 P ebab ebad ebaf ebah ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebfg ebgh ebgj ebgk ebhi ebij ebik eram erbf erbg erbh erbj erbm ercd erdf erdh erdj erdl erdm erel erfj erfm erhj erjk erkl erkm erlm))
theorem piece6466 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_5 P
    (fun ercf => cyrbfcdhjklm P erbf erbm ercd ercf erdh erhj erjk erkl erlm)
    (fun ebcf => fork2_9 P
    (fun ercj => cyrbjcdfhklm P erbj erbm ercd ercj erdf erfh erhk erkl erlm)
    (fun ebcj => piece6464 P ebab ebad ebaf ebah ebaj ebal ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdi ebef ebeh ebek ebfi ebgh ebgk ebgl ebhi ebij ebik eram erbf erbh erbi erbj erbm ercd erdf erdh erdj erdl erdm erel erfj erfm erhj erjk erkl erkm erlm))
theorem piece6483 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eram : P.r 0 12) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbcjdfhklm P erbc erbm ercj erdf erdj erfh erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbchdfjklm P erbc erbm erch erdf erdh erfj erjk erkl erlm)
    (fun ebch => piece6481 P ebab ebad ebaf ebah ebaj ebal ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebdg ebef ebek ebel ebem ebfg ebgh ebgk ebhi ebij ebik ebim eram erbc erbd erbf erbh erbl erbm erdf erdh erdl erdm erfh erfm ergl erhj eril erjk erkl erkm erlm))
theorem piece6488 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbejdfhklm P erbe erbm erdf erdj erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbehdfjklm P erbe erbm erdf erdh ereh erfj erjk erkl erlm)
    (fun ebeh => piece6486 P ebab ebad ebaf ebah ebaj ebal ebbc ebbe ebcd ebck ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebgh ebgj ebhi ebij ebik eram erbd erbe erbf erbh erbl erbm erdf erdh erdl erdm erfh erfm ergl erhj eril erjk erkl erkm erlm))
theorem piece6493 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_7 P
    (fun ereh => cyrbhedfjklm P erbh erbm erde erdf ereh erfj erjk erkl erlm)
    (fun ebeh => fork1_4 P
    (fun erbe => cyrbedfhjklm P erbe erbm erde erdf erfh erhj erjk erkl erlm)
    (fun ebbe => piece6491 P ebab ebad ebaf ebah ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebeh ebej ebek ebfg ebgh ebgj ebhi ebij ebik eram erbc erbf erbh erbj erbm erde erdf erdh erdj erdl erdm erfj erfm ergl erhj erjk erkl erkm erlm))
theorem piece6505 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbhcdfjklm P erbh erbm ercd erch erdf erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbfcdhjklm P erbf erbm ercd ercf erdh erhj erjk erkl erlm)
    (fun ebcf => piece6503 P ebab ebad ebaf ebah ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebeh ebej ebek ebfg ebgh ebgj ebhi ebij ebik eram erbe erbf erbh erbj erbm ercd erdf erdh erdj erdl erdm erfj erfm ergl erhj erjk erkl erkm erlm))
theorem piece6516 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eram : P.r 0 12) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbjcdfhklm P erbj erbm ercd ercj erdf erfh erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcdfjklm P erbh erbm ercd erch erdf erfj erjk erkl erlm)
    (fun ebch => piece6514 P ebab ebad ebaf ebah ebaj ebal ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebek ebel ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik ebil eram erbf erbh erbi erbj erbm ercd erdf erdh erdj erdl erdm erfj erfm ergl erhj erjk erkl erkm erlm))
theorem piece6521 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbjedfhklm P erbj erbm erde erdf erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhedfjklm P erbh erbm erde erdf ereh erfj erjk erkl erlm)
    (fun ebeh => piece6519 P ebab ebad ebaf ebah ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik eram erbf erbh erbi erbj erbm erde erdf erdh erdj erdl erdm erfj erfm ergl erhj erjk erkl erkm erlm))
theorem piece6534 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebek : P.b 4 10) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_4 P
    (fun erbe => cyrbedfhjklm P erbe erbm erde erdf erfh erhj erjk erkl erlm)
    (fun ebbe => fork4_9 P
    (fun erej => cyrbjedfhklm P erbj erbm erde erdf erej erfh erhk erkl erlm)
    (fun ebej => piece6532 P ebab ebad ebaf ebah ebaj ebal ebbe ebcd ebcf ebch ebck ebcl ebcm ebde ebdi ebej ebek ebfi ebgh ebgk ebgl ebhi ebij ebik eram erbc erbf erbh erbj erbm erde erdf erdh erdj erdl erdm erfj erfm erhj eril erjk erkl erkm erlm))
theorem piece6538 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eram : P.r 0 12) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_6 P
    (fun erbg => cyrbgdfhjklm P erbg erbm erdf erdg erfh erhj erjk erkl erlm)
    (fun ebbg => fork6_9 P
    (fun ergj => cyrbjgdfhklm P erbj erbm erdf erdg erfh ergj erhk erkl erlm)
    (fun ebgj => piece6536 P ebab ebad ebaf ebah ebaj ebal ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik ebim eram erbc erbf erbh erbj erbm erdf erdg erdh erdj erdl erdm erfj erfm erhj eril erjk erkl erkm erlm))
theorem piece6546 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbhcdfjklm P erbh erbm ercd erch erdf erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbfcdhjklm P erbf erbm ercd ercf erdh erhj erjk erkl erlm)
    (fun ebcf => piece6544 P ebab ebad ebaf ebah ebaj ebal ebbe ebcd ebcf ebch ebck ebcl ebcm ebde ebdi ebej ebek ebfi ebgh ebgk ebgl ebhi ebij ebik eram erbe erbf erbh erbj erbm ercd erdf erdh erdj erdl erdm erfj erfm erhj eril erjk erkl erkm erlm))
theorem piece6556 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eram : P.r 0 12) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbjcdfhklm P erbj erbm ercd ercj erdf erfh erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcdfjklm P erbh erbm ercd erch erdf erfj erjk erkl erlm)
    (fun ebch => piece6554 P ebab ebad ebaf ebah ebaj ebal ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik ebim eram erbf erbg erbh erbj erbm ercd erdf erdh erdj erdl erdm erfj erfm erhj eril erjk erkl erkm erlm))
theorem piece6561 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbjedfhklm P erbj erbm erde erdf erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhedfjklm P erbh erbm erde erdf ereh erfj erjk erkl erlm)
    (fun ebeh => piece6559 P ebab ebad ebaf ebah ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik eram erbf erbg erbh erbj erbm erde erdf erdh erdj erdl erdm erfj erfm erhj eril erjk erkl erkm erlm))
theorem piece6579 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eram : P.r 0 12) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbhklmdfgj P erbh erbj erdf erdm erfg ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfgdmlkjh P erbf erbh erdg erdm erfg erhj erjk erkl erlm)
    (fun ebdg => piece6577 P ebab ebad ebaf ebah ebaj ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebek ebfg ebgh ebgj ebgk ebij ebik ebil eram erbc erbf erbh erbj erde erdf erdh erdj erdl erdm erfg erfh erfj erfk erfm erhk erjk erkl erlm))
theorem piece6598 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eram : P.r 0 12) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  star5 P
    (fun eraf _ => cyrafbhjkldm P eraf eram erbf erbh erdl erdm erhj erjk erkl)
    (fun _ ebbf => cybabfchijgked P ebab ebad ebbf ebcf ebch ebde ebek ebgj ebgk ebhi ebij)
    (fun ercf _ => cyrbcfdmlkjh P erbc erbh ercf erdf erdm erhj erjk erkl erlm)
    (fun _ ebdf => cybabghikelcdf P ebab ebaf ebbg ebcd ebcl ebdf ebek ebel ebgh ebhi ebik)
    (fun eref _ => fork1_4 P
    (fun erbe => cyrbefdhjklm P erbe erbm erdf erdh eref erhj erjk erkl erlm)
    (fun ebbe => piece6594 P ebab ebad ebaf ebah ebaj ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebek ebfg ebgh ebgj ebgk ebij ebik ebil eram erbc erbf erbh erbj erdf erdg erdh erdj erdl erdm eref erfh erfj erfk erfm erhk erjk erkl erlm))
    (fun erfg _ => cyrbfgdhjklm P erbf erbm erdg erdh erfg erhj erjk erkl erlm)
    (fun _ ebfh => cybabgdekijchf P ebab ebaf ebbg ebch ebcj ebde ebdg ebek ebfh ebij ebik)
    (fun erfi ebfi => piece6597 P ebab ebad ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebfg ebfi ebgh ebgj ebhi ebij ebik eram erbc erbf erbh erbj erdf erdg erdh erdj erdl erdm erfh erfi erfj erfk erfm erhk erjk erkl erlm)
    (fun _ ebfj => cybabgdekihcjf P ebab ebaf ebbg ebch ebcj ebde ebdg ebek ebfj ebhi ebik)
    (fun _ ebfk => cybabgdelihckf P ebab ebaf ebbg ebch ebck ebde ebdg ebel ebfk ebhi ebil)
    (fun _ ebfl => cybabgdekihclf P ebab ebaf ebbg ebch ebcl ebde ebdg ebek ebfl ebhi ebik)
    (fun _ ebfm => cybabgdekihcmf P ebab ebaf ebbg ebch ebcm ebde ebdg ebek ebfm ebhi ebik)
theorem piece6605 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (eref : P.r 4 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork1_4 P
    (fun erbe => cyrbefdhjklm P erbe erbm erdf erdh eref erhj erjk erkl erlm)
    (fun ebbe => fork4_9 P
    (fun erej => cyrbhklmdfej P erbh erbj erdf erdm eref erej erhk erkl erlm)
    (fun ebej => piece6603 P ebab ebad ebah ebaj ebbc ebbe ebcd ebcf ebch ebck ebcl ebcm ebde ebdi ebef ebej ebek ebfg ebfi ebgk ebgl ebhi ebij ebik eram erbc erbf erbh erbj erdf erdh erdi erdj erdl erdm eref erfh erfj erfk erfm erhk erjk erkl erlm))
theorem piece6609 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork1_6 P
    (fun erbg => cyrbgfdhjklm P erbg erbm erdf erdh erfg erhj erjk erkl erlm)
    (fun ebbg => fork6_9 P
    (fun ergj => cyrbhklmdfgj P erbh erbj erdf erdm erfg ergj erhk erkl erlm)
    (fun ebgj => piece6607 P ebab ebad ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebfg ebfi ebgh ebgj ebhi ebij ebik eram erbc erbf erbh erbj erdf erdh erdi erdj erdl erdm erfg erfh erfj erfk erfm erhk erjk erkl erlm))
theorem piece6628 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eram : P.r 0 12) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbhklmdfgj P erbh erbj erdf erdm erfg ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfgdmlkjh P erbf erbh erdg erdm erfg erhj erjk erkl erlm)
    (fun ebdg => piece6626 P ebab ebad ebaf ebah ebaj ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebek ebfg ebgh ebgj ebgk ebij ebik ebil eram erbe erbf erbh erbj ercd erdf erdh erdj erdl erdm erfg erfh erfj erfk erfm erhk erjk erkl erlm))
theorem piece6639 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eram : P.r 0 12) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (ercf : P.r 2 5) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbhklmdfcj P erbh erbj ercf ercj erdf erdm erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcfdmlkj P erbh erbj ercf erch erdf erdm erjk erkl erlm)
    (fun ebch => piece6637 P ebab ebad ebaf ebah ebaj ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebek ebfg ebgh ebgj ebgk ebij ebik ebil eram erbe erbf erbh erbj ercf erdf erdg erdh erdj erdl erdm erfh erfj erfk erfm erhk erjk erkl erlm))
theorem piece6650 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork3_6 P
    (fun erdg => cyrbfgdmlkjh P erbf erbh erdg erdm erfg erhj erjk erkl erlm)
    (fun ebdg => fork6_9 P
    (fun ergj => cyrbhklmdfgj P erbh erbj erdf erdm erfg ergj erhk erkl erlm)
    (fun ebgj => piece6648 P ebab ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik eram erbe erbf erbh erbj erdf erdh erdi erdj erdl erdm erfg erfh erfj erfk erfm erhk erjk erkl erlm))
theorem piece6663 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eram : P.r 0 12) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  star5 P
    (fun eraf _ => cyrafbhjkldm P eraf eram erbf erbh erdl erdm erhj erjk erkl)
    (fun _ ebbf => cybabfchijgked P ebab ebad ebbf ebcf ebch ebde ebek ebgj ebgk ebhi ebij)
    (fun ercf _ => cyrbfcdhjklm P erbf erbm ercd ercf erdh erhj erjk erkl erlm)
    (fun _ ebdf => cybabghikelcdf P ebab ebaf ebbg ebcd ebcl ebdf ebek ebel ebgh ebhi ebik)
    (fun eref _ => fork1_4 P
    (fun erbe => cyrbefdhjklm P erbe erbm erdf erdh eref erhj erjk erkl erlm)
    (fun ebbe => piece6659 P ebab ebad ebaf ebah ebaj ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebek ebfg ebgh ebgj ebgk ebij ebik ebil eram erbf erbg erbh erbj ercd erdf erdh erdj erdl erdm eref erfh erfj erfk erfm erhk erjk erkl erlm))
    (fun erfg _ => cyrbgfdmlkjh P erbg erbh erdf erdm erfg erhj erjk erkl erlm)
    (fun _ ebfh => cybabgdekijchf P ebab ebaf ebbg ebch ebcj ebde ebdg ebek ebfh ebij ebik)
    (fun erfi ebfi => piece6662 P ebab ebad ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebfg ebfi ebgh ebgj ebhi ebij ebik eram erbf erbg erbh erbj ercd erdf erdh erdj erdl erdm erfh erfi erfj erfk erfm erhk erjk erkl erlm)
    (fun _ ebfj => cybabgdekihcjf P ebab ebaf ebbg ebch ebcj ebde ebdg ebek ebfj ebhi ebik)
    (fun _ ebfk => cybabgdelihckf P ebab ebaf ebbg ebch ebck ebde ebdg ebel ebfk ebhi ebil)
    (fun _ ebfl => cybabgdekihclf P ebab ebaf ebbg ebch ebcl ebde ebdg ebek ebfl ebhi ebik)
    (fun _ ebfm => cybabgdekihcmf P ebab ebaf ebbg ebch ebcm ebde ebdg ebek ebfm ebhi ebik)
theorem piece6670 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eram : P.r 0 12) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (ercf : P.r 2 5) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbhklmdfcj P erbh erbj ercf ercj erdf erdm erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcfdmlkj P erbh erbj ercf erch erdf erdm erjk erkl erlm)
    (fun ebch => piece6668 P ebab ebad ebaf ebah ebaj ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebek ebfg ebgh ebgj ebgk ebij ebik ebil eram erbf erbg erbh erbj ercf erde erdf erdh erdj erdl erdm erfh erfj erfk erfm erhk erjk erkl erlm))
theorem piece6680 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (ercf : P.r 2 5) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbhklmdfcj P erbh erbj ercf ercj erdf erdm erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcfdmlkj P erbh erbj ercf erch erdf erdm erjk erkl erlm)
    (fun ebch => piece6678 P ebab ebad ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebfg ebfi ebgh ebgj ebhi ebij ebik eram erbf erbg erbh erbj ercf erdf erdh erdi erdj erdl erdm erfh erfj erfk erfm erhk erjk erkl erlm))
theorem piece6684 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (eref : P.r 4 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbhklmdfej P erbh erbj erdf erdm eref erej erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhefdmlkj P erbh erbj erdf erdm eref ereh erjk erkl erlm)
    (fun ebeh => piece6682 P ebab ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik eram erbf erbg erbh erbj erdf erdh erdi erdj erdl erdm eref erfh erfj erfk erfm erhk erjk erkl erlm))
theorem piece6697 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (eref : P.r 4 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork1_4 P
    (fun erbe => cyrbefdhjklm P erbe erbm erdf erdh eref erhj erjk erkl erlm)
    (fun ebbe => fork4_9 P
    (fun erej => cyrbhklmdfej P erbh erbj erdf erdm eref erej erhk erkl erlm)
    (fun ebej => piece6695 P ebab ebad ebah ebaj ebbc ebbe ebcd ebcf ebch ebck ebcl ebcm ebde ebdi ebef ebej ebek ebfg ebfi ebgk ebgl ebhi ebij ebik eram erbf erbh erbi erbj ercd erdf erdh erdj erdl erdm eref erfh erfj erfk erfm erhk erjk erkl erlm))
theorem piece6701 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork1_6 P
    (fun erbg => cyrbgfdhjklm P erbg erbm erdf erdh erfg erhj erjk erkl erlm)
    (fun ebbg => fork6_9 P
    (fun ergj => cyrbhklmdfgj P erbh erbj erdf erdm erfg ergj erhk erkl erlm)
    (fun ebgj => piece6699 P ebab ebad ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebfg ebfi ebgh ebgj ebhi ebij ebik eram erbf erbh erbi erbj ercd erdf erdh erdj erdl erdm erfg erfh erfj erfk erfm erhk erjk erkl erlm))
theorem piece6713 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork3_6 P
    (fun erdg => cyrbfgdmlkjh P erbf erbh erdg erdm erfg erhj erjk erkl erlm)
    (fun ebdg => fork6_9 P
    (fun ergj => cyrbhklmdfgj P erbh erbj erdf erdm erfg ergj erhk erkl erlm)
    (fun ebgj => piece6711 P ebab ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik eram erbf erbh erbi erbj erde erdf erdh erdj erdl erdm erfg erfh erfj erfk erfm erhk erjk erkl erlm))
theorem piece6721 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (ercf : P.r 2 5) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbhklmdfcj P erbh erbj ercf ercj erdf erdm erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcfdmlkj P erbh erbj ercf erch erdf erdm erjk erkl erlm)
    (fun ebch => piece6719 P ebab ebad ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebfg ebfi ebgh ebgj ebhi ebij ebik eram erbf erbh erbi erbj ercf erdf erdg erdh erdj erdl erdm erfh erfj erfk erfm erhk erjk erkl erlm))
theorem piece6725 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (eref : P.r 4 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbhklmdfej P erbh erbj erdf erdm eref erej erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhefdmlkj P erbh erbj erdf erdm eref ereh erjk erkl erlm)
    (fun ebeh => piece6723 P ebab ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik eram erbf erbh erbi erbj erdf erdg erdh erdj erdl erdm eref erfh erfj erfk erfm erhk erjk erkl erlm))
theorem piece6779 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjl : P.b 9 11) (erag : P.r 0 6) (erai : P.r 0 8) (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork0_4 P
    (fun erae => fork0_2 P
    (fun erac => piece6776 P ebab ebaj ebak ebbc ebbe ebbl ebcd ebcf ebch ebcj ebck ebcm ebde ebdg ebdi ebef ebeh ebej ebfg ebfi ebfl ebgh ebgj ebhi ebhl ebij ebik ebjl erac erae erag erai eral eram erbd erbf erbk erdf erdh erdm erfh erfj erfm erhj erhk erhm erjk erjm erkm)
    (fun ebac => cybabejlhifgdc P ebab ebac ebbe ebcd ebdg ebej ebfg ebfi ebhi ebhl ebjl))
    (fun ebae => cybabcjlhifgde P ebab ebae ebbc ebcj ebde ebdg ebfg ebfi ebhi ebhl ebjl)
theorem piece6815 (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (ergm : P.r 6 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyrabmlkjhdf P erab eraf erbm erdf erdh erhj erjk erkl erlm)
    (fun ebaf => fork0_3 P
    (fun erad => cyrabmlkjhfd P erab erad erbm erdf erfh erhj erjk erkl erlm)
    (fun ebad => piece6813 P ebad ebaf ebaj ebak ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebef ebeh ebfg ebgh ebgj ebhi ebij ebik erab erbd erbf erbh erbm ercm erdf erdh erdm erem erfh ergm erhj erjk erkl erlm))
theorem piece6844 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbh : P.r 1 7) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork7_11 P
    (fun erhl => cyrbdfjkmclh P erbd erbh ercl ercm erdf erfj erhl erjk erkm)
    (fun ebhl => fork4_11 P
    (fun erel => piece6842 P ebab ebaj ebak ebam ebbc ebbl ebcd ebck ebde ebef ebek ebfg ebgh ebgk ebhi ebhl ebij ebik eral erbd ercl ercm erdf erel erem erfh erhj erjk erjm erkm)
    (fun ebel => cybabcdelfghij P ebab ebaj ebbc ebcd ebde ebel ebfg ebfl ebgh ebhi ebij))
theorem piece6856 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyrabmlkjhdf P erab eraf erbm erdf erdh erhj erjk erkl erlm)
    (fun ebaf => fork0_3 P
    (fun erad => cyrabmlkjhfd P erab erad erbm erdf erfh erhj erjk erkl erlm)
    (fun ebad => piece6854 P ebab ebad ebaf ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebeh ebfg ebgh ebgk ebhi ebij ebik erab erbd erbf erbh erbm ercm erdf erdh erdm erem erfh erhj erim erjk erkl erlm))
theorem piece6867 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbgjdfhklm P erbg erbm erdf erdj erfh ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfhjklmdg P erbf erbg erdg erdm erfh erhj erjk erkl erlm)
    (fun ebdg => piece6865 P ebab ebaj ebak ebam ebbc ebbe ebcd ebcf ebch ebde ebdg ebef ebeh ebej ebel ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik erbd erbf erbg erbh erbm ercm erdf erdh erdm erem erfh erhj erim erjk erkl erlm))
theorem piece6891 (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfl : P.r 5 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbgjdfhklm P erbg erbm erdf erdj erfh ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfhjklmdg P erbf erbg erdg erdm erfh erhj erjk erkl erlm)
    (fun ebdg => piece6889 P ebad ebaf ebah ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebef ebeh ebej ebfg ebgh ebgj ebgk ebhi ebij ebik eral erbd erbf erbg erbh erbm ercm erdf erdh erdl erdm erem erfh erfl erhj erjk erkl erkm erlm))
theorem piece6902 (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfl : P.r 5 11) (ergl : P.r 6 11) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyrabmlkjhdf P erab eraf erbm erdf erdh erhj erjk erkl erlm)
    (fun ebaf => fork0_3 P
    (fun erad => cyrabmlkjhfd P erab erad erbm erdf erfh erhj erjk erkl erlm)
    (fun ebad => piece6900 P ebad ebaf ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebef ebeh ebfg ebgh ebgj ebhi ebij ebik erab erbd erbf erbh erbm ercm erdf erdh erdl erdm erem erfh erfl ergl erhj erjk erkl erkm erlm))
theorem piece6916 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfl : P.r 5 11) (erhj : P.r 7 9) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyrabmlkjhdf P erab eraf erbm erdf erdh erhj erjk erkl erlm)
    (fun ebaf => fork0_3 P
    (fun erad => cyrabmlkjhfd P erab erad erbm erdf erfh erhj erjk erkl erlm)
    (fun ebad => piece6914 P ebab ebad ebaf ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebeh ebfg ebgh ebgk ebhi ebij ebik erab erbd erbf erbh erbm ercm erdf erdh erdl erdm erem erfh erfl erhj eril erjk erkl erkm erlm))
theorem piece6920 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfl : P.r 5 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbgjdfhklm P erbg erbm erdf erdj erfh ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfhjklmdg P erbf erbg erdg erdm erfh erhj erjk erkl erlm)
    (fun ebdg => piece6918 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebde ebdg ebef ebeh ebej ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik erbd erbf erbg erbh erbm ercm erdf erdh erdl erdm erem erfh erfl erhj eril erjk erkl erkm erlm))
theorem piece6943 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  star3 P
    (fun erad _ => cyrabmlkjhfd P erab erad erbm erdf erfh erhj erjk erkl erlm)
    (fun _ ebbd => cybadbcfehgkij P ebad ebaj ebbc ebbd ebcf ebef ebeh ebgh ebgk ebij ebik)
    (fun ercd _ => cyrbdcmlkjhf P erbd erbf ercd ercm erfh erhj erjk erkl erlm)
    (fun erde _ => cyrbdemlkjhf P erbd erbf erde erem erfh erhj erjk erkl erlm)
    (fun _ ebdf => cybadfcbehgkij P ebad ebaj ebbc ebbe ebcf ebdf ebeh ebgh ebgk ebij ebik)
    (fun erdg ebdg => fork6_9 P
    (fun ergj => cyrbjgdfhklm P erbj erbm erdf erdg erfh ergj erhk erkl erlm)
    (fun ebgj => piece6930 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebef ebeh ebfg ebgh ebgj ebgk ebhi ebij ebik erab erbd erbf erbh erbj erbm ercm erdf erdg erdh erdj erdm erem erfj erfm erhj erjk erkl erlm))
    (fun _ ebdh => cybadhcbefgkij P ebad ebaj ebbc ebbe ebch ebdh ebef ebfg ebgk ebij ebik)
    (fun erdi ebdi => fork5_8 P
    (fun erfi => cyrbdifhjklm P erbd erbm erdi erfh erfi erhj erjk erkl erlm)
    (fun ebfi => piece6939 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbe ebcd ebcf ebch ebck ebcl ebde ebdi ebef ebeh ebfi ebgh ebgk ebgl ebhi ebij ebik ebil erab erbd erbf erbh erbj erbm ercm erdf erdh erdi erdj erdm erem erfj erfm erhj erjk erkl erlm))
    (fun _ ebdj => cybadjcbefgkih P ebad ebah ebbc ebbe ebcj ebdj ebef ebfg ebgk ebhi ebik)
    (fun _ ebdk => cybadkcbefghij P ebad ebaj ebbc ebbe ebck ebdk ebef ebfg ebgh ebhi ebij)
    (fun _ ebdl => cybadlcbefghij P ebad ebaj ebbc ebbe ebcl ebdl ebef ebfg ebgh ebhi ebij)
    (fun _ ebdm => cybadmgfcbejih P ebad ebah ebbc ebbe ebcf ebdm ebej ebfg ebgm ebhi ebij)
theorem piece6953 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebaf => piece6951 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebef ebeh ebfg ebgh ebgj ebgk ebhi ebij ebik erad erbd erbf erbg erbh erbj erbm ercm erdf erdh erdj erdm erem erfj erfm erhj erjk erkl erlm))
theorem piece6972 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erad : P.r 0 3) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebaf => piece6970 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbe ebcd ebcf ebch ebck ebcl ebde ebdi ebef ebeh ebfi ebgh ebgk ebgl ebhi ebij ebik ebil erad erbd erbf erbh erbi erbj erbm ercm erdf erdh erdj erdm erem erfj erfm erhj erjk erkl erlm))
theorem piece7005 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdl : P.b 3 11) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbh : P.r 1 7) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork7_11 P
    (fun erhl => cyrbdfjkmclh P erbd erbh ercl ercm erdf erfj erhl erjk erkm)
    (fun ebhl => fork4_11 P
    (fun erel => piece7003 P ebab ebaj ebak ebbc ebbl ebcd ebck ebde ebdl ebef ebek ebfg ebgh ebgk ebgm ebhi ebhl ebij ebik eral erbd ercl ercm erdf erel erem erfh erhj erjk erjm erkm)
    (fun ebel => cybabcdelfghij P ebab ebaj ebbc ebcd ebde ebel ebfg ebfl ebgh ebhi ebij))
theorem piece7018 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_3 P
    (fun erad => cyrabmlkjhfd P erab erad erbm erdf erfh erhj erjk erkl erlm)
    (fun ebad => fork0_7 P
    (fun erah => cyrabmlkjfdh P erab erah erbm erdf erdh erfj erjk erkl erlm)
    (fun ebah => piece7016 P ebab ebad ebaf ebah ebaj ebal ebam ebbc ebbg ebcd ebcf ebck ebdg ebdi ebef ebek ebem ebfg ebfi ebgh ebgk ebhi ebij ebik erab erbd erbf erbh erbm ercm erdf erdh erdm erfh ergm erhj erim erjk erkl erlm))
theorem piece7025 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbejdfhklm P erbe erbm erdf erdj erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbehdfjklm P erbe erbm erdf erdh ereh erfj erjk erkl erlm)
    (fun ebeh => piece7023 P ebab ebaj ebak ebam ebbc ebbe ebcd ebcf ebch ebde ebdg ebef ebeh ebej ebek ebel ebfg ebfi ebgh ebgj ebhi ebij ebik erbd erbe erbf erbh erbm ercm erdf erdh erdm erfh ergm erhj erim erjk erkl erlm))
theorem piece7048 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbh : P.r 1 7) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork7_11 P
    (fun erhl => cyrbdfjkmclh P erbd erbh ercl ercm erdf erfj erhl erjk erkm)
    (fun ebhl => fork4_11 P
    (fun erel => piece7046 P ebab ebaj ebak ebam ebbc ebbl ebcd ebck ebde ebef ebek ebfg ebgh ebgk ebhi ebhl ebij ebik eral erbd ercl ercm erdf erel erfh ergm erhj erjk erjm erkm)
    (fun ebel => cybabcdelfghij P ebab ebaj ebbc ebcd ebde ebel ebfg ebfl ebgh ebhi ebij))
theorem piece7056 (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbejdfhklm P erbe erbm erdf erdj erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbehdfjklm P erbe erbm erdf erdh ereh erfj erjk erkl erlm)
    (fun ebeh => piece7054 P ebad ebaf ebah ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebef ebeh ebej ebek ebfg ebgh ebgj ebhi ebij ebik eral erbd erbe erbf erbh erbm ercm erdf erdh erdl erdm erfh erfl ergm erhj erjk erkl erkm erlm))
theorem piece7070 (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfl : P.r 5 11) (ergm : P.r 6 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyrabmlkjhdf P erab eraf erbm erdf erdh erhj erjk erkl erlm)
    (fun ebaf => fork0_3 P
    (fun erad => cyrabmlkjhfd P erab erad erbm erdf erfh erhj erjk erkl erlm)
    (fun ebad => piece7068 P ebad ebaf ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebef ebeh ebfg ebgh ebgj ebhi ebij ebik erab erbd erbf erbh erbm ercm erdf erdh erdl erdm erel erfh erfl ergm erhj erjk erkl erkm erlm))
theorem piece7087 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (ergm : P.r 6 12) (erhj : P.r 7 9) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_3 P
    (fun erad => cyrabmlkjhfd P erab erad erbm erdf erfh erhj erjk erkl erlm)
    (fun ebad => fork0_7 P
    (fun erah => cyrabmlkjfdh P erab erah erbm erdf erdh erfj erjk erkl erlm)
    (fun ebah => piece7085 P ebab ebad ebaf ebah ebaj ebal ebam ebbc ebbg ebcd ebcf ebck ebdg ebef ebek ebel ebem ebfg ebgh ebgk ebhi ebij ebik ebim erab erbd erbf erbh erbm ercm erdf erdh erdl erdm erfh erfl ergm erhj eril erjk erkl erkm erlm))
theorem piece7092 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbejdfhklm P erbe erbm erdf erdj erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbehdfjklm P erbe erbm erdf erdh ereh erfj erjk erkl erlm)
    (fun ebeh => piece7090 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erbd erbe erbf erbh erbm ercm erdf erdh erdl erdm erfh erfl ergm erhj eril erjk erkl erkm erlm))
theorem piece7098 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbjedfhklm P erbj erbm erde erdf erej erfh erhk erkl erlm)
    (fun ebej => fork1_4 P
    (fun erbe => cyrbedfhjklm P erbe erbm erde erdf erfh erhj erjk erkl erlm)
    (fun ebbe => piece7096 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebef ebej ebek ebfg ebgh ebgj ebhi ebij ebik erab erbd erbf erbh erbj erbm ercm erde erdf erdh erdj erdm erfj erfm ergm erhj erjk erkl erlm))
theorem piece7113 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebaf => piece7111 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebef ebej ebek ebfg ebgh ebgj ebhi ebij ebik erad erbd erbe erbf erbh erbj erbm ercm erdf erdh erdj erdm erfj erfm ergm erhj erjk erkl erlm))
theorem piece7124 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erad : P.r 0 3) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebaf => fork0_7 P
    (fun erah => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebah => piece7122 P ebab ebaf ebah ebaj ebak ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebek ebel ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik ebil erad erbd erbf erbh erbi erbj erbm ercm erdf erdh erdj erdm erfj erfm ergm erhj erjk erkl erlm))
theorem piece7128 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbjedfhklm P erbj erbm erde erdf erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhedfjklm P erbh erbm erde erdf ereh erfj erjk erkl erlm)
    (fun ebeh => piece7126 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebde ebdg ebdi ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erbd erbf erbh erbi erbj erbm ercm erde erdf erdh erdj erdm erfj erfm ergm erhj erjk erkl erlm))
theorem piece7156 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdl : P.b 3 11) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbh : P.r 1 7) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork7_11 P
    (fun erhl => cyrbdfjkmclh P erbd erbh ercl ercm erdf erfj erhl erjk erkm)
    (fun ebhl => fork4_11 P
    (fun erel => piece7154 P ebab ebaj ebak ebbc ebbl ebcd ebck ebde ebdl ebef ebek ebem ebfg ebfl ebgh ebgk ebhi ebhl ebij ebik eral erbd ercl ercm erdf erel erfh ergm erhj erjk erjm erkm)
    (fun ebel => cybabcdelfghij P ebab ebaj ebbc ebcd ebde ebel ebfg ebfl ebgh ebhi ebij))
theorem piece7173 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfl : P.r 5 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star1 P
    (fun erab _ => cyrabdfhjkml P erab eral erbd erdf erfh erhj erjk erkm erlm)
    (fun erbc _ => cyrbcmlkjhfd P erbc erbd ercm erdf erfh erhj erjk erkl erlm)
    (fun _ ebbd => cybabdcfekghij P ebab ebaj ebbd ebcd ebcf ebef ebek ebgh ebgk ebhi ebij)
    (fun erbe ebbe => fork4_9 P
    (fun erej => cyrbejdfhklm P erbe erbm erdf erdj erej erfh erhk erkl erlm)
    (fun ebej => piece7164 P ebab ebad ebaf ebah ebaj ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebej ebek ebfg ebgh ebgk ebhi ebij ebik eral erbd erbe erbf erbh erbm ercm erdf erdh erdl erdm erfh erfl erhj erim erjk erkl erkm erlm))
    (fun _ ebbf => cybabfcdekghij P ebab ebaj ebbf ebcd ebcf ebde ebek ebgh ebgk ebhi ebij)
    (fun erbg ebbg => fork6_9 P
    (fun ergj => cyrbgjdfhklm P erbg erbm erdf erdj erfh ergj erhk erkl erlm)
    (fun ebgj => piece7171 P ebab ebad ebaf ebah ebaj ebam ebbc ebbg ebcd ebcf ebck ebcl ebdi ebef ebek ebem ebfi ebgh ebgj ebgk ebgm ebhi ebij ebik eral erbd erbf erbg erbh erbm ercm erdf erdh erdl erdm erfh erfl erhj erim erjk erkl erkm erlm))
    (fun _ ebbh => cybabhcdefgkij P ebab ebaj ebbh ebcd ebch ebde ebef ebfg ebgk ebij ebik)
    (fun erbi _ => cyrbdfhjklmi P erbd erbi erdf erfh erhj erim erjk erkl erlm)
    (fun _ ebbj => cybabjcdefghik P ebab ebak ebbj ebcd ebcj ebde ebef ebfg ebgh ebhi ebik)
    (fun _ ebbk => cybabkcdefghij P ebab ebaj ebbk ebcd ebck ebde ebef ebfg ebgh ebhi ebij)
    (fun _ ebbl => cybablcdefghij P ebab ebaj ebbl ebcd ebcl ebde ebef ebfg ebgh ebhi ebij)
    (fun _ ebbm => cybabmedcjihgf P ebab ebaf ebbm ebcd ebcj ebde ebem ebfg ebgh ebhi ebij)
theorem piece7180 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfl : P.r 5 11) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyrabmlkjhdf P erab eraf erbm erdf erdh erhj erjk erkl erlm)
    (fun ebaf => fork0_3 P
    (fun erad => cyrabmlkjhfd P erab erad erbm erdf erfh erhj erjk erkl erlm)
    (fun ebad => piece7178 P ebab ebad ebaf ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebef ebeh ebfg ebgh ebgk ebhi ebij ebik erab erbd erbf erbh erbm ercm erdf erdh erdl erdm erel erfh erfl erhj erim erjk erkl erkm erlm))
theorem piece7184 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfl : P.r 5 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbgjdfhklm P erbg erbm erdf erdj erfh ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfhjklmdg P erbf erbg erdg erdm erfh erhj erjk erkl erlm)
    (fun ebdg => piece7182 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebde ebdg ebef ebeh ebej ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik erbd erbf erbg erbh erbm ercm erdf erdh erdl erdm erel erfh erfl erhj erim erjk erkl erkm erlm))
theorem piece7194 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (ergl : P.r 6 11) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_3 P
    (fun erad => cyrabmlkjhfd P erab erad erbm erdf erfh erhj erjk erkl erlm)
    (fun ebad => fork0_7 P
    (fun erah => cyrabmlkjfdh P erab erah erbm erdf erdh erfj erjk erkl erlm)
    (fun ebah => piece7192 P ebab ebad ebaf ebah ebaj ebal ebam ebbc ebbg ebcd ebcf ebck ebdg ebef ebek ebel ebfg ebgh ebgk ebhi ebij ebik ebil erab erbd erbf erbh erbm ercm erdf erdh erdl erdm erfh erfl ergl erhj erim erjk erkl erkm erlm))
theorem piece7199 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbejdfhklm P erbe erbm erdf erdj erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbehdfjklm P erbe erbm erdf erdh ereh erfj erjk erkl erlm)
    (fun ebeh => piece7197 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erbd erbe erbf erbh erbm ercm erdf erdh erdl erdm erfh erfl ergl erhj erim erjk erkl erkm erlm))
theorem piece7211 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork4_7 P
    (fun ereh => cyrbhedfjklm P erbh erbm erde erdf ereh erfj erjk erkl erlm)
    (fun ebeh => fork1_4 P
    (fun erbe => cyrbedfhjklm P erbe erbm erde erdf erfh erhj erjk erkl erlm)
    (fun ebbe => piece7209 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbe ebcd ebcf ebch ebck ebcl ebde ebdi ebef ebeh ebek ebel ebfi ebgh ebgk ebgl ebhi ebij ebik erab erbd erbf erbh erbj erbm ercm erde erdf erdh erdj erdm erfj erfm erhj erim erjk erkl erlm))
theorem piece7216 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork1_6 P
    (fun erbg => cyrbgdfhjklm P erbg erbm erdf erdg erfh erhj erjk erkl erlm)
    (fun ebbg => fork6_9 P
    (fun ergj => cyrbjgdfhklm P erbj erbm erdf erdg erfh ergj erhk erkl erlm)
    (fun ebgj => piece7214 P ebab ebad ebaf ebah ebaj ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebek ebel ebfg ebfi ebgh ebgj ebgk ebgl ebhi ebij ebik ebil erab erbd erbf erbh erbj erbm ercm erdf erdg erdh erdj erdm erfj erfm erhj erim erjk erkl erlm))
theorem piece7226 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebaf => piece7224 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbe ebcd ebcf ebch ebck ebcl ebde ebdi ebef ebeh ebek ebel ebfi ebgh ebgk ebgl ebhi ebij ebik erad erbd erbe erbf erbh erbj erbm ercm erdf erdh erdj erdm erfj erfm erhj erim erjk erkl erlm))
theorem piece7236 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erad : P.r 0 3) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebaf => fork0_7 P
    (fun erah => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebah => piece7234 P ebab ebad ebaf ebah ebaj ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebek ebel ebfg ebfi ebgh ebgj ebgk ebgl ebhi ebij ebik ebil erad erbd erbf erbg erbh erbj erbm ercm erdf erdh erdj erdm erfj erfm erhj erim erjk erkl erlm))
theorem piece7240 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbjedfhklm P erbj erbm erde erdf erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhedfjklm P erbh erbm erde erdf ereh erfj erjk erkl erlm)
    (fun ebeh => piece7238 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebde ebdg ebdi ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erbd erbf erbg erbh erbj erbm ercm erde erdf erdh erdj erdm erfj erfm erhj erim erjk erkl erlm))
theorem piece7269 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdl : P.b 3 11) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbh : P.r 1 7) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork7_11 P
    (fun erhl => cyrbdfjkmclh P erbd erbh ercl ercm erdf erfj erhl erjk erkm)
    (fun ebhl => fork4_11 P
    (fun erel => piece7267 P ebab ebaj ebak ebbc ebbl ebcd ebck ebde ebdl ebef ebek ebem ebfg ebfl ebgh ebgk ebhi ebhl ebij ebik eral erbd ercl ercm erdf erel erfh erhj erim erjk erjm erkm)
    (fun ebel => cybabcdelfghij P ebab ebaj ebbc ebcd ebde ebel ebfg ebfl ebgh ebhi ebij))
theorem piece7279 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbgjdfhklm P erbg erbm erdf erdj erfh ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfhjklmdg P erbf erbg erdg erdm erfh erhj erjk erkl erlm)
    (fun ebdg => piece7277 P ebab ebad ebaf ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebef ebeh ebem ebfg ebgh ebgj ebgk ebhi ebij ebik eral erbd erbf erbg erbh erbl erbm ercm erdf erdh erdl erdm erel erfh erfm erhj erjk erkl erkm erlm))
theorem piece7290 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbejdfhklm P erbe erbm erdf erdj erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbehdfjklm P erbe erbm erdf erdh ereh erfj erjk erkl erlm)
    (fun ebeh => piece7288 P ebab ebad ebaf ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebef ebeh ebej ebek ebem ebfg ebgh ebgj ebhi ebij ebik eral erbd erbe erbf erbh erbl erbm ercm erdf erdh erdl erdm erfh erfm ergl erhj erjk erkl erkm erlm))
theorem piece7305 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star1 P
    (fun erab _ => cyrabdfhjkml P erab eral erbd erdf erfh erhj erjk erkm erlm)
    (fun erbc _ => cyrbcmlkjhfd P erbc erbd ercm erdf erfh erhj erjk erkl erlm)
    (fun _ ebbd => cybabdcjihgkef P ebab ebaf ebbd ebcd ebcj ebef ebek ebgh ebgk ebhi ebij)
    (fun erbe ebbe => fork4_9 P
    (fun erej => cyrbejdfhklm P erbe erbm erdf erdj erej erfh erhk erkl erlm)
    (fun ebej => piece7299 P ebab ebad ebaf ebaj ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebej ebek ebem ebfg ebgh ebgk ebhi ebij ebik eral erbd erbe erbf erbh erbl erbm ercm erdf erdh erdl erdm erfh erfm erhj eril erjk erkl erkm erlm))
    (fun _ ebbf => cybabfcjihgked P ebab ebad ebbf ebcf ebcj ebde ebek ebgh ebgk ebhi ebij)
    (fun erbg ebbg => fork6_9 P
    (fun ergj => cyrbgjdfhklm P erbg erbm erdf erdj erfh ergj erhk erkl erlm)
    (fun ebgj => piece7303 P ebab ebad ebaf ebah ebaj ebam ebbg ebcd ebcf ebch ebck ebcl ebef ebek ebel ebem ebgh ebgj ebgk ebgl ebhi ebij ebik ebim eral erbd erbf erbg erbh erbl erbm ercm erdf erdh erdl erdm erfh erfm erhj eril erjk erkl erkm erlm))
    (fun _ ebbh => cybabhcjikgfed P ebab ebad ebbh ebch ebcj ebde ebef ebfg ebgk ebij ebik)
    (fun erbi _ => cyrbdfhjkmli P erbd erbi erdf erfh erhj eril erjk erkm erlm)
    (fun _ ebbj => cybabjckihgfed P ebab ebad ebbj ebcj ebck ebde ebef ebfg ebgh ebhi ebik)
    (fun _ ebbk => cybabkcjihgfed P ebab ebad ebbk ebcj ebck ebde ebef ebfg ebgh ebhi ebij)
    (fun _ ebbl => cybablcjihgfed P ebab ebad ebbl ebcj ebcl ebde ebef ebfg ebgh ebhi ebij)
    (fun _ ebbm => cybabmedcjihgf P ebab ebaf ebbm ebcd ebcj ebde ebem ebfg ebgh ebhi ebij)
theorem piece7313 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eral : P.r 0 11) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star3 P
    (fun erad _ => cyradbmkjhfl P erad eral erbd erbm erfh erfl erhj erjk erkm)
    (fun _ ebbd => cybadbchgkijef P ebad ebaf ebbc ebbd ebch ebef ebej ebgh ebgk ebij ebik)
    (fun ercd _ => cyrbdcmfhjkl P erbd erbl ercd ercm erfh erfm erhj erjk erkl)
    (fun erde _ => cyrbedfhjklm P erbe erbm erde erdf erfh erhj erjk erkl erlm)
    (fun _ ebdf => cybabejikghcfd P ebab ebad ebbe ebcf ebch ebdf ebej ebgh ebgk ebij ebik)
    (fun erdg ebdg => fork6_9 P
    (fun ergj => cyrbjgdfhklm P erbj erbm erdf erdg erfh ergj erhk erkl erlm)
    (fun ebgj => piece7307 P ebab ebad ebaf ebah ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebef ebeh ebej ebem ebfg ebgh ebgj ebgk ebhi ebij ebik eral erbe erbf erbh erbj erbm ercm erdf erdg erdh erdj erdl erdm erfj erfm erhj erjk erkl erkm erlm))
    (fun _ ebdh => cybabejikgfchd P ebab ebad ebbe ebcf ebch ebdh ebej ebfg ebgk ebij ebik)
    (fun erdi ebdi => fork5_8 P
    (fun erfi => cyrbdifhjklm P erbd erbm erdi erfh erfi erhj erjk erkl erlm)
    (fun ebfi => piece7311 P ebab ebad ebaf ebah ebaj ebam ebbc ebbe ebcd ebcf ebch ebck ebcl ebde ebdi ebef ebeh ebej ebek ebfi ebgh ebgk ebgl ebhi ebij ebik ebil eral erbe erbf erbh erbj erbm ercm erdf erdh erdi erdj erdl erdm erfj erfm erhj erjk erkl erkm erlm))
    (fun _ ebdj => cybabehikgfcjd P ebab ebad ebbe ebcf ebcj ebdj ebeh ebfg ebgk ebhi ebik)
    (fun _ ebdk => cybabejihgfckd P ebab ebad ebbe ebcf ebck ebdk ebej ebfg ebgh ebhi ebij)
    (fun _ ebdl => cybadlcbejihgf P ebad ebaf ebbc ebbe ebcl ebdl ebej ebfg ebgh ebhi ebij)
    (fun _ ebdm => cybabcfghijemd P ebab ebad ebbc ebcf ebdm ebej ebem ebfg ebgh ebhi ebij)
theorem piece7319 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_7 P
    (fun ereh => cyrbhedfjklm P erbh erbm erde erdf ereh erfj erjk erkl erlm)
    (fun ebeh => fork1_4 P
    (fun erbe => cyrbedfhjklm P erbe erbm erde erdf erfh erhj erjk erkl erlm)
    (fun ebbe => piece7317 P ebab ebad ebaf ebah ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebef ebeh ebej ebem ebfg ebgh ebgj ebgk ebhi ebij ebik eral erbf erbg erbh erbj erbm ercm erde erdf erdh erdj erdl erdm erfj erfm erhj erjk erkl erkm erlm))
theorem piece7330 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eral : P.r 0 11) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_4 P
    (fun erbe => cyrbedfhjklm P erbe erbm erde erdf erfh erhj erjk erkl erlm)
    (fun ebbe => fork4_9 P
    (fun erej => cyrbjedfhklm P erbj erbm erde erdf erej erfh erhk erkl erlm)
    (fun ebej => piece7328 P ebab ebad ebaf ebah ebaj ebam ebbc ebbe ebcd ebcf ebch ebck ebcl ebde ebdi ebef ebeh ebej ebek ebfi ebgh ebgk ebgl ebhi ebij ebik ebil eral erbf erbh erbi erbj erbm ercm erde erdf erdh erdj erdl erdm erfj erfm erhj erjk erkl erkm erlm))
theorem piece7335 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eral : P.r 0 11) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_6 P
    (fun erbg => cyrbgdfhjklm P erbg erbm erdf erdg erfh erhj erjk erkl erlm)
    (fun ebbg => fork6_9 P
    (fun ergj => cyrbjgdfhklm P erbj erbm erdf erdg erfh ergj erhk erkl erlm)
    (fun ebgj => piece7333 P ebab ebad ebaf ebah ebaj ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebde ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik ebil eral erbf erbh erbi erbj erbm ercm erdf erdg erdh erdj erdl erdm erfj erfm erhj erjk erkl erkm erlm))
theorem piece7349 (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyrabmlkjhdf P erab eraf erbm erdf erdh erhj erjk erkl erlm)
    (fun ebaf => fork0_3 P
    (fun erad => cyrabmlkjhfd P erab erad erbm erdf erfh erhj erjk erkl erlm)
    (fun ebad => piece7347 P ebad ebaf ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebef ebeh ebem ebfg ebgh ebgj ebhi ebij ebik erab erbd erbf erbh erbl erbm ercm erdf erdh erdl erdm erel erfh erfm ergl erhj erjk erkl erkm erlm))
theorem piece7367 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfm : P.r 5 12) (erhj : P.r 7 9) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyrabmlkjhdf P erab eraf erbm erdf erdh erhj erjk erkl erlm)
    (fun ebaf => fork0_3 P
    (fun erad => cyrabmlkjhfd P erab erad erbm erdf erfh erhj erjk erkl erlm)
    (fun ebad => piece7365 P ebab ebad ebaf ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebef ebeh ebem ebfg ebgh ebgk ebhi ebij ebik erab erbd erbf erbh erbl erbm ercm erdf erdh erdl erdm erel erfh erfm erhj eril erjk erkl erkm erlm))
theorem piece7372 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbgjdfhklm P erbg erbm erdf erdj erfh ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfhjklmdg P erbf erbg erdg erdm erfh erhj erjk erkl erlm)
    (fun ebdg => piece7370 P ebab ebaj ebak ebal ebam ebbe ebcd ebcf ebch ebcj ebde ebdg ebef ebeh ebej ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik erbd erbf erbg erbh erbl erbm ercm erdf erdh erdl erdm erel erfh erfm erhj eril erjk erkl erkm erlm))
theorem piece7383 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star3 P
    (fun erad _ => cyrabmlkjhfd P erab erad erbm erdf erfh erhj erjk erkl erlm)
    (fun _ ebbd => cybadbcfehgkij P ebad ebaj ebbc ebbd ebcf ebef ebeh ebgh ebgk ebij ebik)
    (fun ercd _ => cyrbdcmfhjkl P erbd erbl ercd ercm erfh erfm erhj erjk erkl)
    (fun erde _ => cyrbdelfhjkm P erbd erbm erde erel erfh erfl erhj erjk erkm)
    (fun _ ebdf => cybadfcbehgkij P ebad ebaj ebbc ebbe ebcf ebdf ebeh ebgh ebgk ebij ebik)
    (fun erdg ebdg => fork6_9 P
    (fun ergj => cyrbjgdfhklm P erbj erbm erdf erdg erfh ergj erhk erkl erlm)
    (fun ebgj => piece7378 P ebab ebad ebaf ebah ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebef ebeh ebej ebem ebfg ebgh ebgj ebgk ebhi ebij ebik erab erbf erbh erbj erbm ercm erdf erdg erdh erdj erdl erdm erel erfj erfm erhj erjk erkl erkm erlm))
    (fun _ ebdh => cybadhcbefgkij P ebad ebaj ebbc ebbe ebch ebdh ebef ebfg ebgk ebij ebik)
    (fun erdi ebdi => fork5_8 P
    (fun erfi => cyrbdifhjklm P erbd erbm erdi erfh erfi erhj erjk erkl erlm)
    (fun ebfi => piece7381 P ebab ebad ebaf ebah ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebck ebde ebdi ebef ebeh ebfi ebgh ebgk ebgl ebhi ebij ebik ebil erab erbf erbh erbj erbm ercm erdf erdh erdi erdj erdl erdm erel erfj erfm erhj erjk erkl erkm erlm))
    (fun _ ebdj => cybadjcbefgkih P ebad ebah ebbc ebbe ebcj ebdj ebef ebfg ebgk ebhi ebik)
    (fun _ ebdk => cybadkcbefghij P ebad ebaj ebbc ebbe ebck ebdk ebef ebfg ebgh ebhi ebij)
    (fun _ ebdl => cybadlcbejihgf P ebad ebaf ebbc ebbe ebcl ebdl ebej ebfg ebgh ebhi ebij)
    (fun _ ebdm => cybadmebcjihgf P ebad ebaf ebbc ebbe ebcj ebdm ebem ebfg ebgh ebhi ebij)
theorem piece7390 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebaf => piece7388 P ebab ebad ebaf ebah ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebef ebeh ebej ebem ebfg ebgh ebgj ebgk ebhi ebij ebik erad erbf erbg erbh erbj erbm ercm erdf erdh erdj erdl erdm erel erfj erfm erhj erjk erkl erkm erlm))
theorem piece7401 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erad : P.r 0 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebaf => piece7399 P ebab ebad ebaf ebah ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebck ebde ebdi ebef ebeh ebfi ebgh ebgk ebgl ebhi ebij ebik ebil erad erbf erbh erbi erbj erbm ercm erdf erdh erdj erdl erdm erel erfj erfm erhj erjk erkl erkm erlm))
theorem piece7420 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_3 P
    (fun erad => cyrabmlkjhfd P erab erad erbm erdf erfh erhj erjk erkl erlm)
    (fun ebad => fork0_7 P
    (fun erah => cyrabmlkjfdh P erab erah erbm erdf erdh erfj erjk erkl erlm)
    (fun ebah => piece7418 P ebab ebad ebaf ebah ebaj ebal ebam ebbc ebbg ebcd ebcf ebck ebdg ebef ebek ebel ebem ebfg ebgh ebgk ebhi ebij ebik ebim erab erbd erbf erbh erbl erbm ercm erdf erdh erdl erdm erfh erfm ergl erhj eril erjk erkl erkm erlm))
theorem piece7426 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbejdfhklm P erbe erbm erdf erdj erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbehdfjklm P erbe erbm erdf erdh ereh erfj erjk erkl erlm)
    (fun ebeh => piece7424 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erbd erbe erbf erbh erbl erbm ercm erdf erdh erdl erdm erfh erfm ergl erhj eril erjk erkl erkm erlm))
theorem piece7434 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbjedfhklm P erbj erbm erde erdf erej erfh erhk erkl erlm)
    (fun ebej => fork1_4 P
    (fun erbe => cyrbedfhjklm P erbe erbm erde erdf erfh erhj erjk erkl erlm)
    (fun ebbe => piece7432 P ebab ebad ebaf ebah ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebef ebej ebek ebem ebfg ebgh ebgj ebhi ebij ebik erab erbf erbh erbj erbm ercm erde erdf erdh erdj erdl erdm erfj erfm ergl erhj erjk erkl erkm erlm))
theorem piece7445 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebaf => piece7443 P ebab ebad ebaf ebah ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebef ebej ebek ebem ebfg ebgh ebgj ebhi ebij ebik erad erbe erbf erbh erbj erbm ercm erdf erdh erdj erdl erdm erfj erfm ergl erhj erjk erkl erkm erlm))
theorem piece7455 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erad : P.r 0 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebaf => fork0_7 P
    (fun erah => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebah => piece7453 P ebab ebad ebaf ebah ebaj ebak ebal ebam ebbc ebbg ebcd ebcf ebcj ebck ebcl ebde ebdg ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik ebil erad erbf erbh erbi erbj erbm ercm erdf erdh erdj erdl erdm erfj erfm ergl erhj erjk erkl erkm erlm))
theorem piece7459 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbjedfhklm P erbj erbm erde erdf erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhedfjklm P erbh erbm erde erdf ereh erfj erjk erkl erlm)
    (fun ebeh => piece7457 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebde ebdg ebdi ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erbf erbh erbi erbj erbm ercm erde erdf erdh erdj erdl erdm erfj erfm ergl erhj erjk erkl erkm erlm))
theorem piece7473 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_7 P
    (fun ereh => cyrbhedfjklm P erbh erbm erde erdf ereh erfj erjk erkl erlm)
    (fun ebeh => fork1_4 P
    (fun erbe => cyrbedfhjklm P erbe erbm erde erdf erfh erhj erjk erkl erlm)
    (fun ebbe => piece7471 P ebab ebad ebaf ebah ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebck ebde ebdi ebef ebeh ebel ebfi ebgh ebgk ebgl ebhi ebij ebik erab erbf erbh erbj erbm ercm erde erdf erdh erdj erdl erdm erfj erfm erhj eril erjk erkl erkm erlm))
theorem piece7477 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_6 P
    (fun erbg => cyrbgdfhjklm P erbg erbm erdf erdg erfh erhj erjk erkl erlm)
    (fun ebbg => fork6_9 P
    (fun ergj => cyrbjgdfhklm P erbj erbm erdf erdg erfh ergj erhk erkl erlm)
    (fun ebgj => piece7475 P ebab ebad ebaf ebah ebaj ebal ebam ebbc ebbg ebcd ebcf ebcj ebck ebcl ebde ebdg ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebgl ebhi ebij ebik ebim erab erbf erbh erbj erbm ercm erdf erdg erdh erdj erdl erdm erfj erfm erhj eril erjk erkl erkm erlm))
theorem piece7485 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebel : P.b 4 11) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebaf => piece7483 P ebab ebad ebaf ebah ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebck ebde ebdi ebef ebeh ebel ebfi ebgh ebgk ebgl ebhi ebij ebik erad erbe erbf erbh erbj erbm ercm erdf erdh erdj erdl erdm erfj erfm erhj eril erjk erkl erkm erlm))
theorem piece7495 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erad : P.r 0 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebaf => fork0_7 P
    (fun erah => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebah => piece7493 P ebab ebad ebaf ebah ebaj ebal ebam ebbc ebbg ebcd ebcf ebcj ebck ebcl ebde ebdg ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebgl ebhi ebij ebik ebim erad erbf erbg erbh erbj erbm ercm erdf erdh erdj erdl erdm erfj erfm erhj eril erjk erkl erkm erlm))
theorem piece7499 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbjedfhklm P erbj erbm erde erdf erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhedfjklm P erbh erbm erde erdf ereh erfj erjk erkl erlm)
    (fun ebeh => piece7497 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebde ebdg ebdi ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erbf erbg erbh erbj erbm ercm erde erdf erdh erdj erdl erdm erfj erfm erhj eril erjk erkl erkm erlm))
theorem piece7520 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (ercm : P.r 2 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbhklmdfgj P erbh erbj erdf erdm erfg ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfgdmlkjh P erbf erbh erdg erdm erfg erhj erjk erkl erlm)
    (fun ebdg => piece7518 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbe ebcd ebch ebcj ebck ebcl ebde ebdg ebef ebek ebel ebfg ebgh ebgj ebgk ebij ebik ebil erab erbf erbh erbj ercm erde erdf erdh erdj erdl erdm erfg erfh erfj erfk erfm erhk erjk erkl erlm))
theorem piece7552 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  star5 P
    (fun eraf _ => cyrabhjklmdf P erab eraf erbh erdf erdm erhj erjk erkl erlm)
    (fun _ ebbf => cybabfcdekghij P ebab ebaj ebbf ebcd ebcf ebde ebek ebgh ebgk ebhi ebij)
    (fun ercf _ => cyrbfcmdlkjh P erbf erbh ercf ercm erdl erdm erhj erjk erkl)
    (fun _ ebdf => cybafdcbglekih P ebaf ebah ebbc ebbg ebcd ebdf ebek ebel ebgl ebhi ebik)
    (fun eref ebef => fork1_4 P
    (fun erbe => cyrbefdhjklm P erbe erbm erdf erdh eref erhj erjk erkl erlm)
    (fun ebbe => piece7540 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbe ebcd ebch ebcj ebck ebcl ebde ebdg ebef ebek ebel ebfg ebgh ebgj ebgk ebij ebik ebil erab erbf erbh erbj ercm erdf erdg erdh erdj erdl erdm eref erfh erfj erfk erfm erhk erjk erkl erlm))
    (fun erfg _ => cyrbfgdhjklm P erbf erbm erdg erdh erfg erhj erjk erkl erlm)
    (fun _ ebfh => cybadekijgbchf P ebad ebaf ebbc ebbg ebch ebde ebek ebfh ebgj ebij ebik)
    (fun erfi ebfi => piece7550 P ebab ebad ebaf ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebek ebem ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik erab erbf erbh erbj ercm erdf erdg erdh erdj erdl erdm erfh erfi erfj erfk erfm erhk erjk erkl erlm)
    (fun _ ebfj => cybadekihgbcjf P ebad ebaf ebbc ebbg ebcj ebde ebek ebfj ebgh ebhi ebik)
    (fun _ ebfk => cybadelihgbckf P ebad ebaf ebbc ebbg ebck ebde ebel ebfk ebgh ebhi ebil)
    (fun _ ebfl => cybadekihgbclf P ebad ebaf ebbc ebbg ebcl ebde ebek ebfl ebgh ebhi ebik)
    (fun _ ebfm => cybabghijcdemf P ebab ebaf ebbg ebcd ebcj ebde ebem ebfm ebgh ebhi ebij)
theorem piece7559 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (eref : P.r 4 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork4_7 P
    (fun ereh => cyrbhefdmlkj P erbh erbj erdf erdm eref ereh erjk erkl erlm)
    (fun ebeh => fork1_4 P
    (fun erbe => cyrbefdhjklm P erbe erbm erdf erdh eref erhj erjk erkl erlm)
    (fun ebbe => piece7557 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbe ebcd ebcf ebch ebck ebcl ebde ebdi ebef ebeh ebek ebel ebem ebfg ebfi ebgk ebgl ebhi ebij ebik erab erbf erbh erbj ercm erdf erdh erdi erdj erdl erdm eref erfh erfj erfk erfm erhk erjk erkl erlm))
theorem piece7563 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork1_6 P
    (fun erbg => cyrbgfdhjklm P erbg erbm erdf erdh erfg erhj erjk erkl erlm)
    (fun ebbg => fork6_9 P
    (fun ergj => cyrbhklmdfgj P erbh erbj erdf erdm erfg ergj erhk erkl erlm)
    (fun ebgj => piece7561 P ebab ebad ebaf ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebek ebem ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik erab erbf erbh erbj ercm erdf erdh erdi erdj erdl erdm erfg erfh erfj erfk erfm erhk erjk erkl erlm))
theorem piece7581 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erad : P.r 0 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbhklmdfgj P erbh erbj erdf erdm erfg ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfgdmlkjh P erbf erbh erdg erdm erfg erhj erjk erkl erlm)
    (fun ebdg => piece7579 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbe ebcd ebch ebcj ebck ebcl ebde ebdg ebef ebek ebel ebfg ebgh ebgj ebgk ebij ebik ebil erad erbe erbf erbh erbj ercm erdf erdh erdj erdl erdm erfg erfh erfj erfk erfm erhk erjk erkl erlm))
theorem piece7591 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eraf : P.r 0 5) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun ebah => fork0_3 P
    (fun erad => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebad => piece7589 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbe ebcd ebch ebcj ebck ebcl ebde ebdg ebef ebek ebel ebfg ebgh ebgj ebgk ebij ebik ebil eraf erbe erbf erbh erbj ercm erdf erdg erdh erdj erdl erdm erfh erfj erfk erfm erhk erjk erkl erlm))
theorem piece7603 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eraf : P.r 0 5) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun ebah => fork0_3 P
    (fun erad => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebad => piece7601 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbe ebcd ebcf ebch ebck ebcl ebde ebdi ebef ebeh ebek ebel ebem ebfg ebfi ebgk ebgl ebhi ebij ebik eraf erbe erbf erbh erbj ercm erdf erdh erdi erdj erdl erdm erfh erfj erfk erfm erhk erjk erkl erlm))
theorem piece7607 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbhklmdfgj P erbh erbj erdf erdm erfg ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfgdmlkjh P erbf erbh erdg erdm erfg erhj erjk erkl erlm)
    (fun ebdg => piece7605 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebde ebdg ebdi ebef ebeh ebej ebek ebel ebfg ebfi ebgj ebgk ebhi ebij ebik erbe erbf erbh erbj ercm erdf erdh erdi erdj erdl erdm erfg erfh erfj erfk erfm erhk erjk erkl erlm))
theorem piece7619 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erad : P.r 0 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  star5 P
    (fun eraf _ => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun _ ebbf => cybabfcdekghij P ebab ebaj ebbf ebcd ebcf ebde ebek ebgh ebgk ebhi ebij)
    (fun ercf _ => cyrbfcmdlkjh P erbf erbh ercf ercm erdl erdm erhj erjk erkl)
    (fun _ ebdf => cybafdcbglekih P ebaf ebah ebbc ebbg ebcd ebdf ebek ebel ebgl ebhi ebik)
    (fun eref ebef => fork1_4 P
    (fun erbe => cyrbefdhjklm P erbe erbm erdf erdh eref erhj erjk erkl erlm)
    (fun ebbe => piece7615 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbe ebcd ebch ebcj ebck ebcl ebde ebdg ebef ebek ebel ebfg ebgh ebgj ebgk ebij ebik ebil erad erbf erbg erbh erbj ercm erdf erdh erdj erdl erdm eref erfh erfj erfk erfm erhk erjk erkl erlm))
    (fun erfg _ => cyrbgfdmlkjh P erbg erbh erdf erdm erfg erhj erjk erkl erlm)
    (fun _ ebfh => cybadekijgbchf P ebad ebaf ebbc ebbg ebch ebde ebek ebfh ebgj ebij ebik)
    (fun erfi ebfi => piece7618 P ebab ebad ebaf ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebek ebem ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik erad erbf erbg erbh erbj ercm erdf erdh erdj erdl erdm erfh erfi erfj erfk erfm erhk erjk erkl erlm)
    (fun _ ebfj => cybadekihgbcjf P ebad ebaf ebbc ebbg ebcj ebde ebek ebfj ebgh ebhi ebik)
    (fun _ ebfk => cybadelihgbckf P ebad ebaf ebbc ebbg ebck ebde ebel ebfk ebgh ebhi ebil)
    (fun _ ebfl => cybadekihgbclf P ebad ebaf ebbc ebbg ebcl ebde ebek ebfl ebgh ebhi ebik)
    (fun _ ebfm => cybabghijcdemf P ebab ebaf ebbg ebcd ebcj ebde ebem ebfm ebgh ebhi ebij)
theorem piece7625 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eraf : P.r 0 5) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun ebah => fork0_3 P
    (fun erad => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebad => piece7623 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbe ebcd ebch ebcj ebck ebcl ebde ebdg ebef ebek ebel ebfg ebgh ebgj ebgk ebij ebik ebil eraf erbf erbg erbh erbj ercm erde erdf erdh erdj erdl erdm erfh erfj erfk erfm erhk erjk erkl erlm))
theorem piece7636 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eraf : P.r 0 5) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_3 P
    (fun erad => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebad => fork0_7 P
    (fun erah => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun ebah => piece7634 P ebab ebad ebaf ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebek ebem ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik eraf erbf erbg erbh erbj ercm erdf erdh erdi erdj erdl erdm erfh erfj erfk erfm erhk erjk erkl erlm))
theorem piece7640 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (eref : P.r 4 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbhklmdfej P erbh erbj erdf erdm eref erej erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhefdmlkj P erbh erbj erdf erdm eref ereh erjk erkl erlm)
    (fun ebeh => piece7638 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebde ebdg ebdi ebef ebeh ebej ebek ebel ebfg ebfi ebgj ebgk ebhi ebij ebik erbf erbg erbh erbj ercm erdf erdh erdi erdj erdl erdm eref erfh erfj erfk erfm erhk erjk erkl erlm))
theorem piece7652 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (eref : P.r 4 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork4_7 P
    (fun ereh => cyrbhefdmlkj P erbh erbj erdf erdm eref ereh erjk erkl erlm)
    (fun ebeh => fork1_4 P
    (fun erbe => cyrbefdhjklm P erbe erbm erdf erdh eref erhj erjk erkl erlm)
    (fun ebbe => piece7650 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbe ebcd ebcf ebch ebck ebcl ebde ebdi ebef ebeh ebek ebel ebem ebfg ebfi ebgk ebgl ebhi ebij ebik erad erbf erbh erbi erbj ercm erdf erdh erdj erdl erdm eref erfh erfj erfk erfm erhk erjk erkl erlm))
theorem piece7656 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork1_6 P
    (fun erbg => cyrbgfdhjklm P erbg erbm erdf erdh erfg erhj erjk erkl erlm)
    (fun ebbg => fork6_9 P
    (fun ergj => cyrbhklmdfgj P erbh erbj erdf erdm erfg ergj erhk erkl erlm)
    (fun ebgj => piece7654 P ebab ebad ebaf ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebek ebem ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik erad erbf erbh erbi erbj ercm erdf erdh erdj erdl erdm erfg erfh erfj erfk erfm erhk erjk erkl erlm))
theorem piece7663 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eraf : P.r 0 5) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun ebah => fork0_3 P
    (fun erad => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebad => piece7661 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbe ebcd ebcf ebch ebck ebcl ebde ebdi ebef ebeh ebek ebel ebem ebfg ebfi ebgk ebgl ebhi ebij ebik eraf erbf erbh erbi erbj ercm erde erdf erdh erdj erdl erdm erfh erfj erfk erfm erhk erjk erkl erlm))
theorem piece7667 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (ercm : P.r 2 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbhklmdfgj P erbh erbj erdf erdm erfg ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfgdmlkjh P erbf erbh erdg erdm erfg erhj erjk erkl erlm)
    (fun ebdg => piece7665 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebde ebdg ebdi ebef ebeh ebej ebek ebel ebfg ebfi ebgj ebgk ebhi ebij ebik erbf erbh erbi erbj ercm erde erdf erdh erdj erdl erdm erfg erfh erfj erfk erfm erhk erjk erkl erlm))
theorem piece7675 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eraf : P.r 0 5) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_3 P
    (fun erad => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebad => fork0_7 P
    (fun erah => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun ebah => piece7673 P ebab ebad ebaf ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebek ebem ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik eraf erbf erbh erbi erbj ercm erdf erdg erdh erdj erdl erdm erfh erfj erfk erfm erhk erjk erkl erlm))
theorem piece7679 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (eref : P.r 4 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbhklmdfej P erbh erbj erdf erdm eref erej erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhefdmlkj P erbh erbj erdf erdm eref ereh erjk erkl erlm)
    (fun ebeh => piece7677 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebde ebdg ebdi ebef ebeh ebej ebek ebel ebfg ebfi ebgj ebgk ebhi ebij ebik erbf erbh erbi erbj ercm erdf erdg erdh erdj erdl erdm eref erfh erfj erfk erfm erhk erjk erkl erlm))
theorem piece7733 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjl : P.b 9 11) (ebkl : P.b 10 11) (erag : P.r 0 6) (erai : P.r 0 8) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork0_4 P
    (fun erae => fork0_2 P
    (fun erac => piece7731 P ebab ebad ebaf ebah ebaj ebak ebbc ebbe ebbl ebcd ebck ebde ebdg ebef ebeh ebej ebfg ebfi ebgh ebgj ebhi ebhl ebij ebik ebjl ebkl erac erae erag erai eral erbd erbf erbk erbm ercm erdf erdh erdk erdm erfh erfj erfk erhj erhk erjk erjm erkm)
    (fun ebac => cybacbedgfihlj P ebac ebaj ebbc ebbe ebde ebdg ebfg ebfi ebhi ebhl ebjl))
    (fun ebae => cybaebcdgfihlj P ebae ebaj ebbc ebbe ebcd ebdg ebfg ebfi ebhi ebhl ebjl)
theorem piece7770 (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyrabmlkjfdh P erab erah erbm erdf erdh erfj erjk erkl erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyrabmlkjhdf P erab eraf erbm erdf erdh erhj erjk erkl erlm)
    (fun ebaf => piece7768 P ebad ebaf ebah ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebde ebdg ebef ebeh ebej ebek ebel ebfg ebgh ebgj ebhi ebij ebik erab erbd erbf erbh erbm erdf erdh erdm erem erfh ergm erhj erim erjk erkl erlm))
theorem piece7776 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergm : P.r 6 12) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbchdfjklm P erbc erbm erch erdf erdh erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbcfdhjklm P erbc erbm ercf erdf erdh erhj erjk erkl erlm)
    (fun ebcf => piece7774 P ebab ebaj ebak ebam ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebef ebeh ebej ebel ebfg ebfi ebgh ebgj ebhi ebij ebik erbc erbd erbf erbh erbm erdf erdh erdm erem erfh ergm erhj erim erjk erkl erlm))
theorem piece7801 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erdf : P.r 3 5) (erem : P.r 4 12) (erfh : P.r 5 7) (ergm : P.r 6 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork2_11 P
    (fun ercl => fork4_11 P
    (fun erel => piece7799 P ebab ebaj ebak ebam ebbc ebbl ebcd ebck ebde ebef ebek ebfg ebgh ebgk ebhi ebij ebik eral erbd ercl erdf erel erem erfh ergm erhj erjk erjm erkm)
    (fun ebel => cybabledckghij P ebab ebaj ebbl ebcd ebck ebde ebel ebgh ebgk ebhi ebij))
    (fun ebcl => cybablcdefghij P ebab ebaj ebbl ebcd ebcl ebde ebef ebfg ebgh ebhi ebij)
theorem piece7807 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (ergm : P.r 6 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbchdfjklm P erbc erbm erch erdf erdh erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbcfdhjklm P erbc erbm ercf erdf erdh erhj erjk erkl erlm)
    (fun ebcf => piece7805 P ebab ebad ebaf ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebef ebeh ebfg ebgh ebgj ebhi ebij ebik eral erbc erbd erbf erbh erbm erdf erdh erdl erdm erem erfh erfl ergm erhj erjk erkl erkm erlm))
theorem piece7826 (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfl : P.r 5 11) (ergm : P.r 6 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyrabmlkjhdf P erab eraf erbm erdf erdh erhj erjk erkl erlm)
    (fun ebaf => fork0_3 P
    (fun erad => cyrabmlkjhfd P erab erad erbm erdf erfh erhj erjk erkl erlm)
    (fun ebad => piece7824 P ebad ebaf ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebef ebeh ebfg ebgh ebgj ebhi ebij ebik erab erbd erbf erbh erbm ercl erdf erdh erdl erdm erem erfh erfl ergm erhj erjk erkl erkm erlm))
theorem piece7840 (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (ergm : P.r 6 12) (erhj : P.r 7 9) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyrabmlkjfdh P erab erah erbm erdf erdh erfj erjk erkl erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyrabmlkjhdf P erab eraf erbm erdf erdh erhj erjk erkl erlm)
    (fun ebaf => piece7838 P ebad ebaf ebah ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcl ebde ebdg ebef ebeh ebej ebek ebfg ebgh ebgj ebhi ebij ebik erab erbd erbf erbh erbm erdf erdh erdl erdm erem erfh erfl ergm erhj eril erjk erkl erkm erlm))
theorem piece7845 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (ergm : P.r 6 12) (erhj : P.r 7 9) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbchdfjklm P erbc erbm erch erdf erdh erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbcfdhjklm P erbc erbm ercf erdf erdh erhj erjk erkl erlm)
    (fun ebcf => piece7843 P ebab ebaj ebak ebal ebam ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebef ebeh ebej ebfg ebfi ebgh ebgj ebhi ebij ebik erbc erbd erbf erbh erbm erdf erdh erdl erdm erem erfh erfl ergm erhj eril erjk erkl erkm erlm))
theorem piece7852 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbhcdfjklm P erbh erbm ercd erch erdf erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbfcdhjklm P erbf erbm ercd ercf erdh erhj erjk erkl erlm)
    (fun ebcf => piece7850 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebef ebeh ebfg ebgh ebgj ebhi ebij ebik erab erbd erbf erbh erbj erbm ercd erdf erdh erdj erdm erem erfj erfm ergm erhj erjk erkl erlm))
theorem piece7868 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebaf => piece7866 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebef ebeh ebfg ebgh ebgj ebhi ebij ebik erad erbc erbd erbf erbh erbj erbm erdf erdh erdj erdm erem erfj erfm ergm erhj erjk erkl erlm))
theorem piece7882 (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebaf => piece7880 P ebaf ebah ebaj ebak ebam ebbc ebbe ebcd ebck ebcl ebde ebdg ebef ebeh ebej ebfg ebfi ebgh ebgj ebhi ebij ebik erad erbd erbf erbh erbi erbj erbm erdf erdh erdj erdm erem erfj erfm ergm erhj erjk erkl erlm))
theorem piece7886 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbe : P.b 1 4) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbhcdfjklm P erbh erbm ercd erch erdf erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbfcdhjklm P erbf erbm ercd ercf erdh erhj erjk erkl erlm)
    (fun ebcf => piece7884 P ebab ebaj ebak ebal ebam ebbe ebcf ebch ebcj ebck ebde ebdg ebdi ebef ebeh ebej ebfg ebfi ebgh ebgj ebhi ebij ebik erbd erbf erbh erbi erbj erbm ercd erdf erdh erdj erdm erem erfj erfm ergm erhj erjk erkl erlm))
theorem piece7915 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erdf : P.r 3 5) (erem : P.r 4 12) (erfh : P.r 5 7) (ergm : P.r 6 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork2_11 P
    (fun ercl => fork4_11 P
    (fun erel => piece7913 P ebab ebaj ebak ebbl ebcd ebck ebcm ebde ebef ebek ebfg ebgh ebgk ebhi ebij ebik eral erbd ercl erdf erel erem erfh ergm erhj erjk erjm erkm)
    (fun ebel => cybabledckghij P ebab ebaj ebbl ebcd ebck ebde ebel ebgh ebgk ebhi ebij))
    (fun ebcl => cybablcdefghij P ebab ebaj ebbl ebcd ebcl ebde ebef ebfg ebgh ebhi ebij)
theorem piece7922 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfl : P.r 5 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_5 P
    (fun ercf => cyrbcfdhjklm P erbc erbm ercf erdf erdh erhj erjk erkl erlm)
    (fun ebcf => fork2_9 P
    (fun ercj => cyrbcjdfhklm P erbc erbm ercj erdf erdj erfh erhk erkl erlm)
    (fun ebcj => piece7920 P ebab ebad ebaf ebaj ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebeh ebfg ebgh ebgk ebhi ebij ebik eral erbc erbd erbf erbh erbm erdf erdh erdl erdm erem erfh erfl erhj erim erjk erkl erkm erlm))
theorem piece7928 (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfl : P.r 5 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_6 P
    (fun erdg => cyrbfhjklmdg P erbf erbg erdg erdm erfh erhj erjk erkl erlm)
    (fun ebdg => fork6_9 P
    (fun ergj => cyrbgjdfhklm P erbg erbm erdf erdj erfh ergj erhk erkl erlm)
    (fun ebgj => piece7926 P ebad ebaf ebah ebaj ebam ebbc ebbe ebcd ebck ebde ebdg ebef ebeh ebej ebek ebel ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik eral erbd erbf erbg erbh erbm erdf erdh erdl erdm erem erfh erfl erhj erim erjk erkl erkm erlm))
theorem piece7936 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfl : P.r 5 11) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyrabmlkjhdf P erab eraf erbm erdf erdh erhj erjk erkl erlm)
    (fun ebaf => fork0_3 P
    (fun erad => cyrabmlkjhfd P erab erad erbm erdf erfh erhj erjk erkl erlm)
    (fun ebad => piece7934 P ebab ebad ebaf ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebef ebeh ebfg ebgh ebgk ebhi ebij ebik erab erbd erbf erbh erbm ercl erdf erdh erdl erdm erem erfh erfl erhj erim erjk erkl erkm erlm))
theorem piece7940 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfl : P.r 5 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbgjdfhklm P erbg erbm erdf erdj erfh ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfhjklmdg P erbf erbg erdg erdm erfh erhj erjk erkl erlm)
    (fun ebdg => piece7938 P ebab ebaj ebak ebal ebam ebbe ebcd ebcf ebch ebcj ebde ebdg ebef ebeh ebej ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik erbd erbf erbg erbh erbm ercl erdf erdh erdl erdm erem erfh erfl erhj erim erjk erkl erkm erlm))
theorem piece7948 (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (ergl : P.r 6 11) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyrabmlkjfdh P erab erah erbm erdf erdh erfj erjk erkl erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyrabmlkjhdf P erab eraf erbm erdf erdh erhj erjk erkl erlm)
    (fun ebaf => piece7946 P ebad ebaf ebah ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcl ebde ebdg ebef ebeh ebej ebek ebfg ebgh ebgj ebhi ebij ebik erab erbd erbf erbh erbm erdf erdh erdl erdm erem erfh erfl ergl erhj erim erjk erkl erkm erlm))
theorem piece7953 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (ergl : P.r 6 11) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbchdfjklm P erbc erbm erch erdf erdh erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbcfdhjklm P erbc erbm ercf erdf erdh erhj erjk erkl erlm)
    (fun ebcf => piece7951 P ebab ebaj ebak ebal ebam ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebef ebeh ebej ebfg ebfi ebgh ebgj ebhi ebij ebik erbc erbd erbf erbh erbm erdf erdh erdl erdm erem erfh erfl ergl erhj erim erjk erkl erkm erlm))
theorem piece7961 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbhcdfjklm P erbh erbm ercd erch erdf erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbfcdhjklm P erbf erbm ercd ercf erdh erhj erjk erkl erlm)
    (fun ebcf => piece7959 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbe ebcd ebcf ebch ebck ebcl ebde ebdi ebef ebeh ebfi ebgh ebgk ebgl ebhi ebij ebik erab erbd erbf erbh erbj erbm ercd erdf erdh erdj erdm erem erfj erfm erhj erim erjk erkl erlm))
theorem piece7973 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebaf => piece7971 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbe ebcd ebcf ebch ebck ebcl ebde ebdi ebef ebeh ebfi ebgh ebgk ebgl ebhi ebij ebik erad erbc erbd erbf erbh erbj erbm erdf erdh erdj erdm erem erfj erfm erhj erim erjk erkl erlm))
theorem piece7990 (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebaf => piece7988 P ebaf ebah ebaj ebam ebbc ebbe ebcd ebck ebcl ebde ebdg ebef ebeh ebej ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik erad erbd erbf erbg erbh erbj erbm erdf erdh erdj erdm erem erfj erfm erhj erim erjk erkl erlm))
theorem piece7994 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbhcdfjklm P erbh erbm ercd erch erdf erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbfcdhjklm P erbf erbm ercd ercf erdh erhj erjk erkl erlm)
    (fun ebcf => piece7992 P ebab ebaj ebak ebal ebam ebbe ebcd ebcf ebch ebcj ebde ebdg ebdi ebef ebeh ebej ebfg ebfi ebgj ebgk ebhi ebij ebik erbd erbf erbg erbh erbj erbm ercd erdf erdh erdj erdm erem erfj erfm erhj erim erjk erkl erlm))
theorem piece8018 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erdf : P.r 3 5) (erem : P.r 4 12) (erfh : P.r 5 7) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork2_11 P
    (fun ercl => fork4_11 P
    (fun erel => piece8016 P ebab ebaj ebak ebbl ebcd ebck ebcm ebde ebef ebek ebfg ebgh ebgk ebhi ebij ebik eral erbd ercl erdf erel erem erfh erhj erim erjk erjm erkm)
    (fun ebel => cybabledckghij P ebab ebaj ebbl ebcd ebck ebde ebel ebgh ebgk ebhi ebij))
    (fun ebcl => cybablcdefghij P ebab ebaj ebbl ebcd ebcl ebde ebef ebfg ebgh ebhi ebij)
theorem piece8026 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbgjdfhklm P erbg erbm erdf erdj erfh ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfhjklmdg P erbf erbg erdg erdm erfh erhj erjk erkl erlm)
    (fun ebdg => piece8024 P ebab ebad ebaf ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebdg ebef ebeh ebel ebfg ebgh ebgj ebgk ebhi ebij ebik eral erbd erbf erbg erbh erbl erbm ercl erdf erdh erdl erdm erem erfh erfm erhj erjk erkl erkm erlm))
theorem piece8039 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbchdfjklm P erbc erbm erch erdf erdh erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbcfdhjklm P erbc erbm ercf erdf erdh erhj erjk erkl erlm)
    (fun ebcf => piece8037 P ebab ebad ebaf ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebeh ebfg ebgh ebgj ebhi ebij ebik eral erbc erbd erbf erbh erbl erbm erdf erdh erdl erdm erem erfh erfm ergl erhj erjk erkl erkm erlm))
theorem piece8050 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_5 P
    (fun ercf => cyrbcfdhjklm P erbc erbm ercf erdf erdh erhj erjk erkl erlm)
    (fun ebcf => fork2_9 P
    (fun ercj => cyrbcjdfhklm P erbc erbm ercj erdf erdj erfh erhk erkl erlm)
    (fun ebcj => piece8048 P ebab ebad ebaf ebaj ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebef ebeh ebej ebfg ebgh ebgk ebhi ebij ebik eral erbc erbd erbf erbh erbl erbm erdf erdh erdl erdm erem erfh erfm erhj eril erjk erkl erkm erlm))
theorem piece8055 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_6 P
    (fun erdg => cyrbfhjklmdg P erbf erbg erdg erdm erfh erhj erjk erkl erlm)
    (fun ebdg => fork6_9 P
    (fun ergj => cyrbgjdfhklm P erbg erbm erdf erdj erfh ergj erhk erkl erlm)
    (fun ebgj => piece8053 P ebab ebad ebaf ebah ebaj ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebeh ebej ebek ebfg ebgh ebgj ebgk ebhi ebij ebik eral erbd erbf erbg erbh erbl erbm erdf erdh erdl erdm erem erfh erfm erhj eril erjk erkl erkm erlm))
theorem piece8065 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star3 P
    (fun erad _ => cyradbmkjhfl P erad eral erbd erbm erfh erfl erhj erjk erkm)
    (fun _ ebbd => cybadbcjikghef P ebad ebaf ebbc ebbd ebcj ebef ebeh ebgh ebgk ebij ebik)
    (fun ercd _ => cyrbcdfhjklm P erbc erbm ercd erdf erfh erhj erjk erkl erlm)
    (fun erde _ => cyrbdemfhjkl P erbd erbl erde erem erfh erfm erhj erjk erkl)
    (fun _ ebdf => cybabehgkijcfd P ebab ebad ebbe ebcf ebcj ebdf ebeh ebgh ebgk ebij ebik)
    (fun erdg ebdg => fork6_9 P
    (fun ergj => cyrbjgdfhklm P erbj erbm erdf erdg erfh ergj erhk erkl erlm)
    (fun ebgj => piece8060 P ebab ebad ebaf ebah ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebfg ebgh ebgj ebgk ebhi ebij ebik eral erbc erbf erbh erbj erbm erdf erdg erdh erdj erdl erdm erem erfj erfm erhj erjk erkl erkm erlm))
    (fun _ ebdh => cybabefgkijchd P ebab ebad ebbe ebch ebcj ebdh ebef ebfg ebgk ebij ebik)
    (fun erdi ebdi => fork5_8 P
    (fun erfi => cyrbdifhjklm P erbd erbm erdi erfh erfi erhj erjk erkl erlm)
    (fun ebfi => piece8063 P ebab ebad ebaf ebah ebaj ebam ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebdi ebef ebeh ebek ebfi ebgh ebgk ebgl ebhi ebij ebik eral erbc erbf erbh erbj erbm erdf erdh erdi erdj erdl erdm erem erfj erfm erhj erjk erkl erkm erlm))
    (fun _ ebdj => cybabefghikcjd P ebab ebad ebbe ebcj ebck ebdj ebef ebfg ebgh ebhi ebik)
    (fun _ ebdk => cybabefghijckd P ebab ebad ebbe ebcj ebck ebdk ebef ebfg ebgh ebhi ebij)
    (fun _ ebdl => cybabefghijcld P ebab ebad ebbe ebcj ebcl ebdl ebef ebfg ebgh ebhi ebij)
    (fun _ ebdm => cybabefghijcmd P ebab ebad ebbe ebcj ebcm ebdm ebef ebfg ebgh ebhi ebij)
theorem piece8072 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbhcdfjklm P erbh erbm ercd erch erdf erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbfcdhjklm P erbf erbm ercd ercf erdh erhj erjk erkl erlm)
    (fun ebcf => piece8070 P ebab ebad ebaf ebah ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebfg ebgh ebgj ebgk ebhi ebij ebik eral erbf erbg erbh erbj erbm ercd erdf erdh erdj erdl erdm erem erfj erfm erhj erjk erkl erkm erlm))
theorem piece8083 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_5 P
    (fun ercf => cyrbfcdhjklm P erbf erbm ercd ercf erdh erhj erjk erkl erlm)
    (fun ebcf => fork2_9 P
    (fun ercj => cyrbjcdfhklm P erbj erbm ercd ercj erdf erfh erhk erkl erlm)
    (fun ebcj => piece8081 P ebab ebad ebaf ebah ebaj ebam ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebdi ebef ebeh ebek ebfi ebgh ebgk ebgl ebhi ebij ebik eral erbf erbh erbi erbj erbm ercd erdf erdh erdj erdl erdm erem erfj erfm erhj erjk erkl erkm erlm))
theorem piece8101 (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyrabmlkjhdf P erab eraf erbm erdf erdh erhj erjk erkl erlm)
    (fun ebaf => fork0_3 P
    (fun erad => cyrabmlkjhfd P erab erad erbm erdf erfh erhj erjk erkl erlm)
    (fun ebad => piece8099 P ebad ebaf ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebdg ebef ebeh ebej ebfg ebgh ebgj ebhi ebij ebik erab erbd erbf erbh erbl erbm ercl erdf erdh erdl erdm erem erfh erfm ergl erhj erjk erkl erkm erlm))
theorem piece8111 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfm : P.r 5 12) (erhj : P.r 7 9) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyrabmlkjhdf P erab eraf erbm erdf erdh erhj erjk erkl erlm)
    (fun ebaf => fork0_3 P
    (fun erad => cyrabmlkjhfd P erab erad erbm erdf erfh erhj erjk erkl erlm)
    (fun ebad => piece8109 P ebab ebad ebaf ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebef ebeh ebej ebfg ebgh ebgk ebhi ebij ebik erab erbd erbf erbh erbl erbm ercl erdf erdh erdl erdm erem erfh erfm erhj eril erjk erkl erkm erlm))
theorem piece8115 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbgjdfhklm P erbg erbm erdf erdj erfh ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfhjklmdg P erbf erbg erdg erdm erfh erhj erjk erkl erlm)
    (fun ebdg => piece8113 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebde ebdg ebef ebeh ebej ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik erbd erbf erbg erbh erbl erbm ercl erdf erdh erdl erdm erem erfh erfm erhj eril erjk erkl erkm erlm))
theorem piece8128 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star3 P
    (fun erad _ => cyrabmlkjhfd P erab erad erbm erdf erfh erhj erjk erkl erlm)
    (fun _ ebbd => cybadbcfehgkij P ebad ebaj ebbc ebbd ebcf ebef ebeh ebgh ebgk ebij ebik)
    (fun ercd _ => cyrbdclfhjkm P erbd erbm ercd ercl erfh erfl erhj erjk erkm)
    (fun erde _ => cyrbdemfhjkl P erbd erbl erde erem erfh erfm erhj erjk erkl)
    (fun _ ebdf => cybadfcbehgkij P ebad ebaj ebbc ebbe ebcf ebdf ebeh ebgh ebgk ebij ebik)
    (fun erdg ebdg => fork6_9 P
    (fun ergj => cyrbjgdfhklm P erbj erbm erdf erdg erfh ergj erhk erkl erlm)
    (fun ebgj => piece8122 P ebab ebad ebaf ebah ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebdg ebef ebeh ebej ebel ebfg ebgh ebgj ebgk ebhi ebij ebik erab erbf erbh erbj erbm ercl erdf erdg erdh erdj erdl erdm erem erfj erfm erhj erjk erkl erkm erlm))
    (fun _ ebdh => cybadhcbefgkij P ebad ebaj ebbc ebbe ebch ebdh ebef ebfg ebgk ebij ebik)
    (fun erdi ebdi => fork5_8 P
    (fun erfi => cyrbdifhjklm P erbd erbm erdi erfh erfi erhj erjk erkl erlm)
    (fun ebfi => piece8125 P ebab ebad ebaf ebah ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebck ebde ebdi ebef ebeh ebfi ebgh ebgk ebgl ebhi ebij ebik ebil erab erbf erbh erbj erbm ercl erdf erdh erdi erdj erdl erdm erem erfj erfm erhj erjk erkl erkm erlm))
    (fun _ ebdj => cybadjcbefgkih P ebad ebah ebbc ebbe ebcj ebdj ebef ebfg ebgk ebhi ebik)
    (fun _ ebdk => cybadkcbefghij P ebad ebaj ebbc ebbe ebck ebdk ebef ebfg ebgh ebhi ebij)
    (fun _ ebdl => cybadlebcjihgf P ebad ebaf ebbc ebbe ebcj ebdl ebel ebfg ebgh ebhi ebij)
    (fun _ ebdm => cybadmcbejihgf P ebad ebaf ebbc ebbe ebcm ebdm ebej ebfg ebgh ebhi ebij)
theorem piece8136 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebaf => piece8134 P ebab ebad ebaf ebah ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebdg ebef ebeh ebej ebel ebfg ebgh ebgj ebgk ebhi ebij ebik erad erbf erbg erbh erbj erbm ercl erdf erdh erdj erdl erdm erem erfj erfm erhj erjk erkl erkm erlm))
theorem piece8146 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erad : P.r 0 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebaf => piece8144 P ebab ebad ebaf ebah ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebck ebde ebdi ebef ebeh ebfi ebgh ebgk ebgl ebhi ebij ebik ebil erad erbf erbh erbi erbj erbm ercl erdf erdh erdj erdl erdm erem erfj erfm erhj erjk erkl erkm erlm))
theorem piece8163 (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyrabmlkjfdh P erab erah erbm erdf erdh erfj erjk erkl erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyrabmlkjhdf P erab eraf erbm erdf erdh erhj erjk erkl erlm)
    (fun ebaf => piece8161 P ebad ebaf ebah ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebgh ebgj ebhi ebij ebik erab erbd erbf erbh erbl erbm erdf erdh erdl erdm erem erfh erfm ergl erhj eril erjk erkl erkm erlm))
theorem piece8168 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbcjdfhklm P erbc erbm ercj erdf erdj erfh erhk erkl erlm)
    (fun ebcj => fork2_5 P
    (fun ercf => cyrbcfdhjklm P erbc erbm ercf erdf erdh erhj erjk erkl erlm)
    (fun ebcf => piece8166 P ebab ebaj ebak ebal ebam ebbe ebcd ebcf ebcj ebck ebde ebdg ebef ebeh ebej ebfg ebfi ebgh ebgj ebhi ebij ebik erbc erbd erbf erbh erbl erbm erdf erdh erdl erdm erem erfh erfm ergl erhj eril erjk erkl erkm erlm))
theorem piece8177 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbhcdfjklm P erbh erbm ercd erch erdf erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbfcdhjklm P erbf erbm ercd ercf erdh erhj erjk erkl erlm)
    (fun ebcf => piece8175 P ebab ebad ebaf ebah ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebeh ebfg ebgh ebgj ebhi ebij ebik erab erbf erbh erbj erbm ercd erdf erdh erdj erdl erdm erem erfj erfm ergl erhj erjk erkl erkm erlm))
theorem piece8189 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebaf => piece8187 P ebab ebad ebaf ebah ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebeh ebfg ebgh ebgj ebhi ebij ebik erad erbc erbf erbh erbj erbm erdf erdh erdj erdl erdm erem erfj erfm ergl erhj erjk erkl erkm erlm))
theorem piece8201 (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebaf => piece8199 P ebad ebaf ebah ebaj ebak ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebfg ebfi ebgh ebgj ebhi ebij ebik erad erbf erbh erbi erbj erbm erdf erdh erdj erdl erdm erem erfj erfm ergl erhj erjk erkl erkm erlm))
theorem piece8205 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbhcdfjklm P erbh erbm ercd erch erdf erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbfcdhjklm P erbf erbm ercd ercf erdh erhj erjk erkl erlm)
    (fun ebcf => piece8203 P ebab ebaj ebak ebal ebam ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebdi ebef ebeh ebej ebfg ebfi ebgh ebgj ebhi ebij ebik erbf erbh erbi erbj erbm ercd erdf erdh erdj erdl erdm erem erfj erfm ergl erhj erjk erkl erkm erlm))
theorem piece8219 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbhcdfjklm P erbh erbm ercd erch erdf erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbfcdhjklm P erbf erbm ercd ercf erdh erhj erjk erkl erlm)
    (fun ebcf => piece8217 P ebab ebad ebaf ebah ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebck ebcl ebde ebdi ebef ebeh ebfi ebgh ebgk ebgl ebhi ebij ebik erab erbf erbh erbj erbm ercd erdf erdh erdj erdl erdm erem erfj erfm erhj eril erjk erkl erkm erlm))
theorem piece8230 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebaf => piece8228 P ebab ebad ebaf ebah ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebck ebcl ebde ebdi ebef ebeh ebfi ebgh ebgk ebgl ebhi ebij ebik erad erbc erbf erbh erbj erbm erdf erdh erdj erdl erdm erem erfj erfm erhj eril erjk erkl erkm erlm))
theorem piece8241 (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebaf => piece8239 P ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik erad erbf erbg erbh erbj erbm erdf erdh erdj erdl erdm erem erfj erfm erhj eril erjk erkl erkm erlm))
theorem piece8245 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbhcdfjklm P erbh erbm ercd erch erdf erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbfcdhjklm P erbf erbm ercd ercf erdh erhj erjk erkl erlm)
    (fun ebcf => piece8243 P ebab ebaj ebak ebal ebam ebbe ebcd ebcf ebch ebcj ebde ebdg ebdi ebef ebeh ebej ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik erbf erbg erbh erbj erbm ercd erdf erdh erdj erdl erdm erem erfj erfm erhj eril erjk erkl erkm erlm))
theorem piece8257 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbhklmdfgj P erbh erbj erdf erdm erfg ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfgdmlkjh P erbf erbh erdg erdm erfg erhj erjk erkl erlm)
    (fun ebdg => piece8255 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbe ebcd ebch ebcj ebck ebcl ebde ebdg ebef ebfg ebgh ebgj ebgk ebij ebik ebil erab erbf erbh erbj ercd erdf erdh erdj erdl erdm erem erfg erfh erfj erfk erfm erhk erjk erkl erlm))
theorem piece8268 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (ercf : P.r 2 5) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbhklmdfcj P erbh erbj ercf ercj erdf erdm erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcfdmlkj P erbh erbj ercf erch erdf erdm erjk erkl erlm)
    (fun ebch => piece8266 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbe ebcd ebch ebcj ebck ebcl ebde ebdg ebef ebfg ebgh ebgj ebgk ebij ebik ebil erab erbf erbh erbj ercf erdf erdg erdh erdj erdl erdm erem erfh erfj erfk erfm erhk erjk erkl erlm))
theorem piece8285 (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork3_6 P
    (fun erdg => cyrbfgdmlkjh P erbf erbh erdg erdm erfg erhj erjk erkl erlm)
    (fun ebdg => fork6_9 P
    (fun ergj => cyrbhklmdfgj P erbh erbj erdf erdm erfg ergj erhk erkl erlm)
    (fun ebgj => piece8283 P ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik erab erbf erbh erbj erdf erdh erdi erdj erdl erdm erem erfg erfh erfj erfk erfm erhk erjk erkl erlm))
theorem piece8297 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erad : P.r 0 3) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbhklmdfgj P erbh erbj erdf erdm erfg ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfgdmlkjh P erbf erbh erdg erdm erfg erhj erjk erkl erlm)
    (fun ebdg => piece8295 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbe ebcd ebch ebcj ebck ebcl ebde ebdg ebef ebfg ebgh ebgj ebgk ebij ebik ebil erad erbc erbf erbh erbj erdf erdh erdj erdl erdm erem erfg erfh erfj erfk erfm erhk erjk erkl erlm))
theorem piece8308 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eraf : P.r 0 5) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun ebah => fork0_3 P
    (fun erad => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebad => piece8306 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbe ebcd ebch ebcj ebck ebcl ebde ebdg ebef ebfg ebgh ebgj ebgk ebij ebik ebil eraf erbc erbf erbh erbj erdf erdg erdh erdj erdl erdm erem erfh erfj erfk erfm erhk erjk erkl erlm))
theorem piece8326 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eraf : P.r 0 5) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun ebah => fork0_3 P
    (fun erad => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebad => piece8324 P ebab ebad ebah ebaj ebak ebam ebbc ebbe ebcd ebcf ebch ebck ebcl ebcm ebde ebdi ebef ebfg ebfi ebgk ebgl ebhi ebij ebik eraf erbc erbf erbh erbj erdf erdh erdi erdj erdl erdm erem erfh erfj erfk erfm erhk erjk erkl erlm))
theorem piece8331 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbhklmdfgj P erbh erbj erdf erdm erfg ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfgdmlkjh P erbf erbh erdg erdm erfg erhj erjk erkl erlm)
    (fun ebdg => piece8329 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebdi ebef ebeh ebej ebek ebel ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik erbc erbf erbh erbj erdf erdh erdi erdj erdl erdm erem erfg erfh erfj erfk erfm erhk erjk erkl erlm))
theorem piece8344 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erad : P.r 0 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (ercf : P.r 2 5) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbhklmdfcj P erbh erbj ercf ercj erdf erdm erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcfdmlkj P erbh erbj ercf erch erdf erdm erjk erkl erlm)
    (fun ebch => piece8342 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbe ebcd ebch ebcj ebck ebcl ebde ebdg ebef ebfg ebgh ebgj ebgk ebij ebik ebil erad erbf erbg erbh erbj ercf erdf erdh erdj erdl erdm erem erfh erfj erfk erfm erhk erjk erkl erlm))
theorem piece8353 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eraf : P.r 0 5) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun ebah => fork0_3 P
    (fun erad => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebad => piece8351 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbe ebcd ebch ebcj ebck ebcl ebde ebdg ebef ebfg ebgh ebgj ebgk ebij ebik ebil eraf erbf erbg erbh erbj ercd erdf erdh erdj erdl erdm erem erfh erfj erfk erfm erhk erjk erkl erlm))
theorem piece8364 (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eraf : P.r 0 5) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_3 P
    (fun erad => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebad => fork0_7 P
    (fun erah => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun ebah => piece8362 P ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik eraf erbf erbg erbh erbj erdf erdh erdi erdj erdl erdm erem erfh erfj erfk erfm erhk erjk erkl erlm))
theorem piece8368 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (ercf : P.r 2 5) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbhklmdfcj P erbh erbj ercf ercj erdf erdm erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcfdmlkj P erbh erbj ercf erch erdf erdm erjk erkl erlm)
    (fun ebch => piece8366 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebdi ebef ebeh ebej ebek ebel ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik erbf erbg erbh erbj ercf erdf erdh erdi erdj erdl erdm erem erfh erfj erfk erfm erhk erjk erkl erlm))
theorem piece8385 (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork3_6 P
    (fun erdg => cyrbfgdmlkjh P erbf erbh erdg erdm erfg erhj erjk erkl erlm)
    (fun ebdg => fork6_9 P
    (fun ergj => cyrbhklmdfgj P erbh erbj erdf erdm erfg ergj erhk erkl erlm)
    (fun ebgj => piece8383 P ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik erad erbf erbh erbi erbj erdf erdh erdj erdl erdm erem erfg erfh erfj erfk erfm erhk erjk erkl erlm))
theorem piece8392 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eraf : P.r 0 5) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun ebah => fork0_3 P
    (fun erad => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebad => piece8390 P ebab ebad ebah ebaj ebak ebam ebbc ebbe ebcd ebcf ebch ebck ebcl ebcm ebde ebdi ebef ebfg ebfi ebgk ebgl ebhi ebij ebik eraf erbf erbh erbi erbj ercd erdf erdh erdj erdl erdm erem erfh erfj erfk erfm erhk erjk erkl erlm))
theorem piece8396 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbhklmdfgj P erbh erbj erdf erdm erfg ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfgdmlkjh P erbf erbh erdg erdm erfg erhj erjk erkl erlm)
    (fun ebdg => piece8394 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebdi ebef ebeh ebej ebek ebel ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik erbf erbh erbi erbj ercd erdf erdh erdj erdl erdm erem erfg erfh erfj erfk erfm erhk erjk erkl erlm))
theorem piece8404 (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eraf : P.r 0 5) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_3 P
    (fun erad => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebad => fork0_7 P
    (fun erah => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun ebah => piece8402 P ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik eraf erbf erbh erbi erbj erdf erdg erdh erdj erdl erdm erem erfh erfj erfk erfm erhk erjk erkl erlm))
theorem piece8408 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (ercf : P.r 2 5) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbhklmdfcj P erbh erbj ercf ercj erdf erdm erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcfdmlkj P erbh erbj ercf erch erdf erdm erjk erkl erlm)
    (fun ebch => piece8406 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebdi ebef ebeh ebej ebek ebel ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik erbf erbh erbi erbj ercf erdf erdg erdh erdj erdl erdm erem erfh erfj erfk erfm erhk erjk erkl erlm))
theorem piece8467 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjl : P.b 9 11) (ebkl : P.b 10 11) (erac : P.r 0 2) (erag : P.r 0 6) (erai : P.r 0 8) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork0_4 P
    (fun erae => fork2_4 P
    (fun erce => piece8463 P ebab ebad ebaf ebaj ebbc ebbg ebbl ebcd ebcf ebch ebcj ebck ebde ebdg ebef ebek ebfg ebfi ebgh ebgj ebhi ebhl ebij ebik ebjl ebkl erac erae erag erai eral erbd erbf erbj erbm erce erdf erdh erdj erdm erem erfh erfj erhj erhk erhm erjk erjm erkm)
    (fun ebce => cybabgfihljced P ebab ebad ebbg ebce ebcj ebde ebfg ebfi ebhi ebhl ebjl))
    (fun ebae => cybaedcbgfihlj P ebae ebaj ebbc ebbg ebcd ebde ebfg ebfi ebhi ebhl ebjl)
theorem piece8497 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbcjdfhklm P erbc erbm ercj erdf erdj erfh erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbchdfjklm P erbc erbm erch erdf erdh erfj erjk erkl erlm)
    (fun ebch => piece8495 P ebab ebad ebaf ebah ebaj ebam ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebdg ebdi ebef ebek ebem ebfg ebfi ebgh ebgk ebhi ebij ebik eral erbc erbd erbf erbh erbm erdf erdh erdl erdm erfh erfl ergm erhj erim erjk erkl erkm erlm))
theorem piece8503 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbejdfhklm P erbe erbm erdf erdj erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbehdfjklm P erbe erbm erdf erdh ereh erfj erjk erkl erlm)
    (fun ebeh => piece8501 P ebab ebad ebaf ebah ebaj ebam ebbc ebbe ebcd ebck ebde ebdg ebef ebeh ebej ebek ebel ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik eral erbd erbe erbf erbh erbm erdf erdh erdl erdm erfh erfl ergm erhj erim erjk erkl erkm erlm))
theorem piece8512 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (ergm : P.r 6 12) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_3 P
    (fun erad => cyrabmlkjhfd P erab erad erbm erdf erfh erhj erjk erkl erlm)
    (fun ebad => fork0_7 P
    (fun erah => cyrabmlkjfdh P erab erah erbm erdf erdh erfj erjk erkl erlm)
    (fun ebah => piece8510 P ebab ebad ebaf ebah ebaj ebal ebam ebbc ebbg ebcd ebcf ebck ebdg ebdi ebef ebek ebem ebfg ebfi ebgh ebgk ebhi ebij ebik erab erbd erbf erbh erbm ercl erdf erdh erdl erdm erfh erfl ergm erhj erim erjk erkl erkm erlm))
theorem piece8517 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbejdfhklm P erbe erbm erdf erdj erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbehdfjklm P erbe erbm erdf erdh ereh erfj erjk erkl erlm)
    (fun ebeh => piece8515 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erbd erbe erbf erbh erbm ercl erdf erdh erdl erdm erfh erfl ergm erhj erim erjk erkl erkm erlm))
theorem piece8525 (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (ergm : P.r 6 12) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyrabmlkjfdh P erab erah erbm erdf erdh erfj erjk erkl erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyrabmlkjhdf P erab eraf erbm erdf erdh erhj erjk erkl erlm)
    (fun ebaf => piece8523 P ebad ebaf ebah ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcl ebde ebdg ebef ebeh ebej ebek ebfg ebgh ebgj ebhi ebij ebik erab erbd erbf erbh erbm erdf erdh erdl erdm erel erfh erfl ergm erhj erim erjk erkl erkm erlm))
theorem piece8530 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfl : P.r 5 11) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbcjdfhklm P erbc erbm ercj erdf erdj erfh erhk erkl erlm)
    (fun ebcj => fork2_5 P
    (fun ercf => cyrbcfdhjklm P erbc erbm ercf erdf erdh erhj erjk erkl erlm)
    (fun ebcf => piece8528 P ebab ebaj ebak ebal ebam ebbe ebcd ebcf ebcj ebck ebde ebdg ebef ebeh ebej ebfg ebfi ebgh ebgj ebhi ebij ebik erbc erbd erbf erbh erbm erdf erdh erdl erdm erel erfh erfl ergm erhj erim erjk erkl erkm erlm))
theorem piece8538 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbjcdfhklm P erbj erbm ercd ercj erdf erfh erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcdfjklm P erbh erbm ercd erch erdf erfj erjk erkl erlm)
    (fun ebch => piece8536 P ebab ebad ebaf ebah ebaj ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebek ebel ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik ebil erab erbd erbf erbh erbj erbm ercd erdf erdh erdj erdm erfj erfm ergm erhj erim erjk erkl erlm))
theorem piece8543 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbjedfhklm P erbj erbm erde erdf erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhedfjklm P erbh erbm erde erdf ereh erfj erjk erkl erlm)
    (fun ebeh => piece8541 P ebab ebad ebaf ebah ebaj ebam ebbc ebbe ebcd ebck ebcl ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erab erbd erbf erbh erbj erbm erde erdf erdh erdj erdm erfj erfm ergm erhj erim erjk erkl erlm))
theorem piece8552 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erad : P.r 0 3) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebaf => fork0_7 P
    (fun erah => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebah => piece8550 P ebab ebad ebaf ebah ebaj ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebek ebel ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik ebil erad erbc erbd erbf erbh erbj erbm erdf erdh erdj erdm erfj erfm ergm erhj erim erjk erkl erlm))
theorem piece8556 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbjedfhklm P erbj erbm erde erdf erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhedfjklm P erbh erbm erde erdf ereh erfj erjk erkl erlm)
    (fun ebeh => piece8554 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebde ebdg ebdi ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erbc erbd erbf erbh erbj erbm erde erdf erdh erdj erdm erfj erfm ergm erhj erim erjk erkl erlm))
theorem piece8566 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebaf => piece8564 P ebab ebad ebaf ebah ebaj ebam ebbc ebbe ebcd ebck ebcl ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erad erbd erbe erbf erbh erbj erbm erdf erdh erdj erdm erfj erfm ergm erhj erim erjk erkl erlm))
theorem piece8570 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbhcdfjklm P erbh erbm ercd erch erdf erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbfcdhjklm P erbf erbm ercd ercf erdh erhj erjk erkl erlm)
    (fun ebcf => piece8568 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebde ebdg ebdi ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erbd erbe erbf erbh erbj erbm ercd erdf erdh erdj erdm erfj erfm ergm erhj erim erjk erkl erlm))
theorem piece8598 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergm : P.r 6 12) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork2_11 P
    (fun ercl => fork4_11 P
    (fun erel => piece8596 P ebab ebaj ebak ebbl ebcd ebck ebcm ebde ebef ebek ebfg ebgh ebgk ebhi ebij ebik eral erbd ercl erdf erel erfh ergm erhj erim erjk erjm erkm)
    (fun ebel => cybabledckghij P ebab ebaj ebbl ebcd ebck ebde ebel ebgh ebgk ebhi ebij))
    (fun ebcl => cybablcdefghij P ebab ebaj ebbl ebcd ebcl ebde ebef ebfg ebgh ebhi ebij)
theorem piece8604 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbejdfhklm P erbe erbm erdf erdj erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbehdfjklm P erbe erbm erdf erdh ereh erfj erjk erkl erlm)
    (fun ebeh => piece8602 P ebab ebad ebaf ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebdg ebef ebeh ebej ebek ebel ebfg ebgh ebgj ebhi ebij ebik eral erbd erbe erbf erbh erbl erbm ercl erdf erdh erdl erdm erfh erfm ergm erhj erjk erkl erkm erlm))
end WildCycles.Ring.G10
