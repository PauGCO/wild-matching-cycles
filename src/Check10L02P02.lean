import Check10L00P05
import Check10L01P04
import Check10L01P05
import Check10L01P06
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Ring.G10
variable (P : Panel 10)
theorem piece8615 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbchdfjklm P erbc erbm erch erdf erdh erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbcfdhjklm P erbc erbm ercf erdf erdh erhj erjk erkl erlm)
    (fun ebcf => piece8613 P ebab ebad ebaf ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebeh ebfg ebgh ebgj ebhi ebij ebik eral erbc erbd erbf erbh erbl erbm erdf erdh erdl erdm erel erfh erfm ergm erhj erjk erkl erkm erlm))
theorem piece8626 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eral : P.r 0 11) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbcjdfhklm P erbc erbm ercj erdf erdj erfh erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbchdfjklm P erbc erbm erch erdf erdh erfj erjk erkl erlm)
    (fun ebch => piece8624 P ebab ebad ebaf ebah ebaj ebam ebbg ebcd ebcf ebch ebcj ebck ebcl ebdg ebef ebek ebel ebem ebfg ebgh ebgk ebhi ebij ebik ebim eral erbc erbd erbf erbh erbl erbm erdf erdh erdl erdm erfh erfm ergm erhj eril erjk erkl erkm erlm))
theorem piece8631 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbejdfhklm P erbe erbm erdf erdj erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbehdfjklm P erbe erbm erdf erdh ereh erfj erjk erkl erlm)
    (fun ebeh => piece8629 P ebab ebad ebaf ebah ebaj ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebeh ebej ebek ebfg ebgh ebgj ebhi ebij ebik eral erbd erbe erbf erbh erbl erbm erdf erdh erdl erdm erfh erfm ergm erhj eril erjk erkl erkm erlm))
theorem piece8636 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_7 P
    (fun ereh => cyrbhedfjklm P erbh erbm erde erdf ereh erfj erjk erkl erlm)
    (fun ebeh => fork1_4 P
    (fun erbe => cyrbedfhjklm P erbe erbm erde erdf erfh erhj erjk erkl erlm)
    (fun ebbe => piece8634 P ebab ebad ebaf ebah ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebeh ebej ebek ebfg ebgh ebgj ebhi ebij ebik eral erbc erbf erbh erbj erbm erde erdf erdh erdj erdl erdm erfj erfm ergm erhj erjk erkl erkm erlm))
theorem piece8648 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbhcdfjklm P erbh erbm ercd erch erdf erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbfcdhjklm P erbf erbm ercd ercf erdh erhj erjk erkl erlm)
    (fun ebcf => piece8646 P ebab ebad ebaf ebah ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebeh ebej ebek ebfg ebgh ebgj ebhi ebij ebik eral erbe erbf erbh erbj erbm ercd erdf erdh erdj erdl erdm erfj erfm ergm erhj erjk erkl erkm erlm))
theorem piece8659 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eral : P.r 0 11) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbjcdfhklm P erbj erbm ercd ercj erdf erfh erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcdfjklm P erbh erbm ercd erch erdf erfj erjk erkl erlm)
    (fun ebch => piece8657 P ebab ebad ebaf ebah ebaj ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebek ebel ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik ebil eral erbf erbh erbi erbj erbm ercd erdf erdh erdj erdl erdm erfj erfm ergm erhj erjk erkl erkm erlm))
theorem piece8664 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbjedfhklm P erbj erbm erde erdf erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhedfjklm P erbh erbm erde erdf ereh erfj erjk erkl erlm)
    (fun ebeh => piece8662 P ebab ebad ebaf ebah ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik eral erbf erbh erbi erbj erbm erde erdf erdh erdj erdl erdm erfj erfm ergm erhj erjk erkl erkm erlm))
theorem piece8678 (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyrabmlkjhdf P erab eraf erbm erdf erdh erhj erjk erkl erlm)
    (fun ebaf => fork0_3 P
    (fun erad => cyrabmlkjhfd P erab erad erbm erdf erfh erhj erjk erkl erlm)
    (fun ebad => piece8676 P ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebdg ebef ebeh ebfg ebgh ebgj ebhi ebij ebik erab erbd erbf erbh erbl erbm ercl erdf erdh erdl erdm erel erfh erfm ergm erhj erjk erkl erkm erlm))
theorem piece8691 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_3 P
    (fun erad => cyrabmlkjhfd P erab erad erbm erdf erfh erhj erjk erkl erlm)
    (fun ebad => fork0_7 P
    (fun erah => cyrabmlkjfdh P erab erah erbm erdf erdh erfj erjk erkl erlm)
    (fun ebah => piece8689 P ebab ebad ebaf ebah ebaj ebal ebam ebbc ebbg ebcd ebcf ebck ebdg ebef ebek ebel ebem ebfg ebgh ebgk ebhi ebij ebik ebim erab erbd erbf erbh erbl erbm ercl erdf erdh erdl erdm erfh erfm ergm erhj eril erjk erkl erkm erlm))
theorem piece8696 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbejdfhklm P erbe erbm erdf erdj erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbehdfjklm P erbe erbm erdf erdh ereh erfj erjk erkl erlm)
    (fun ebeh => piece8694 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erbd erbe erbf erbh erbl erbm ercl erdf erdh erdl erdm erfh erfm ergm erhj eril erjk erkl erkm erlm))
theorem piece8702 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbjedfhklm P erbj erbm erde erdf erej erfh erhk erkl erlm)
    (fun ebej => fork1_4 P
    (fun erbe => cyrbedfhjklm P erbe erbm erde erdf erfh erhj erjk erkl erlm)
    (fun ebbe => piece8700 P ebab ebad ebaf ebah ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebdg ebef ebej ebek ebel ebfg ebgh ebgj ebhi ebij ebik erab erbf erbh erbj erbm ercl erde erdf erdh erdj erdl erdm erfj erfm ergm erhj erjk erkl erkm erlm))
theorem piece8713 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebaf => piece8711 P ebab ebad ebaf ebah ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebdg ebef ebej ebek ebel ebfg ebgh ebgj ebhi ebij ebik erad erbe erbf erbh erbj erbm ercl erdf erdh erdj erdl erdm erfj erfm ergm erhj erjk erkl erkm erlm))
theorem piece8723 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erad : P.r 0 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebaf => fork0_7 P
    (fun erah => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebah => piece8721 P ebab ebad ebaf ebah ebaj ebak ebal ebam ebbc ebbg ebcd ebcf ebcj ebck ebcm ebde ebdg ebek ebel ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik ebil erad erbf erbh erbi erbj erbm ercl erdf erdh erdj erdl erdm erfj erfm ergm erhj erjk erkl erkm erlm))
theorem piece8727 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbjedfhklm P erbj erbm erde erdf erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhedfjklm P erbh erbm erde erdf ereh erfj erjk erkl erlm)
    (fun ebeh => piece8725 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebde ebdg ebdi ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erbf erbh erbi erbj erbm ercl erde erdf erdh erdj erdl erdm erfj erfm ergm erhj erjk erkl erkm erlm))
theorem piece8742 (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyrabmlkjfdh P erab erah erbm erdf erdh erfj erjk erkl erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyrabmlkjhdf P erab eraf erbm erdf erdh erhj erjk erkl erlm)
    (fun ebaf => piece8740 P ebad ebaf ebah ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebgh ebgj ebhi ebij ebik erab erbd erbf erbh erbl erbm erdf erdh erdl erdm erel erfh erfm ergm erhj eril erjk erkl erkm erlm))
theorem piece8747 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbchdfjklm P erbc erbm erch erdf erdh erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbcfdhjklm P erbc erbm ercf erdf erdh erhj erjk erkl erlm)
    (fun ebcf => piece8745 P ebab ebaj ebak ebal ebam ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebef ebeh ebej ebfg ebfi ebgh ebgj ebhi ebij ebik erbc erbd erbf erbh erbl erbm erdf erdh erdl erdm erel erfh erfm ergm erhj eril erjk erkl erkm erlm))
theorem piece8754 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbhcdfjklm P erbh erbm ercd erch erdf erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbfcdhjklm P erbf erbm ercd ercf erdh erhj erjk erkl erlm)
    (fun ebcf => piece8752 P ebab ebad ebaf ebah ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebeh ebfg ebgh ebgj ebhi ebij ebik erab erbf erbh erbj erbm ercd erdf erdh erdj erdl erdm erel erfj erfm ergm erhj erjk erkl erkm erlm))
theorem piece8766 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebaf => piece8764 P ebab ebad ebaf ebah ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebeh ebfg ebgh ebgj ebhi ebij ebik erad erbc erbf erbh erbj erbm erdf erdh erdj erdl erdm erel erfj erfm ergm erhj erjk erkl erkm erlm))
theorem piece8777 (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebaf => piece8775 P ebad ebaf ebah ebaj ebak ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebfg ebfi ebgh ebgj ebhi ebij ebik erad erbf erbh erbi erbj erbm erdf erdh erdj erdl erdm erel erfj erfm ergm erhj erjk erkl erkm erlm))
theorem piece8781 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbhcdfjklm P erbh erbm ercd erch erdf erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbfcdhjklm P erbf erbm ercd ercf erdh erhj erjk erkl erlm)
    (fun ebcf => piece8779 P ebab ebaj ebak ebal ebam ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebdi ebef ebeh ebej ebfg ebfi ebgh ebgj ebhi ebij ebik erbf erbh erbi erbj erbm ercd erdf erdh erdj erdl erdm erel erfj erfm ergm erhj erjk erkl erkm erlm))
theorem piece8795 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbjcdfhklm P erbj erbm ercd ercj erdf erfh erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcdfjklm P erbh erbm ercd erch erdf erfj erjk erkl erlm)
    (fun ebch => piece8793 P ebab ebad ebaf ebah ebaj ebal ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik ebim erab erbf erbh erbj erbm ercd erdf erdh erdj erdl erdm erfj erfm ergm erhj eril erjk erkl erkm erlm))
theorem piece8800 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbjedfhklm P erbj erbm erde erdf erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhedfjklm P erbh erbm erde erdf ereh erfj erjk erkl erlm)
    (fun ebeh => piece8798 P ebab ebad ebaf ebah ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erab erbf erbh erbj erbm erde erdf erdh erdj erdl erdm erfj erfm ergm erhj eril erjk erkl erkm erlm))
theorem piece8809 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erad : P.r 0 3) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebaf => fork0_7 P
    (fun erah => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebah => piece8807 P ebab ebad ebaf ebah ebaj ebal ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik ebim erad erbc erbf erbh erbj erbm erdf erdh erdj erdl erdm erfj erfm ergm erhj eril erjk erkl erkm erlm))
theorem piece8813 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbjedfhklm P erbj erbm erde erdf erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhedfjklm P erbh erbm erde erdf ereh erfj erjk erkl erlm)
    (fun ebeh => piece8811 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebde ebdg ebdi ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erbc erbf erbh erbj erbm erde erdf erdh erdj erdl erdm erfj erfm ergm erhj eril erjk erkl erkm erlm))
theorem piece8822 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebaf => piece8820 P ebab ebad ebaf ebah ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erad erbe erbf erbh erbj erbm erdf erdh erdj erdl erdm erfj erfm ergm erhj eril erjk erkl erkm erlm))
theorem piece8826 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbhcdfjklm P erbh erbm ercd erch erdf erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbfcdhjklm P erbf erbm ercd ercf erdh erhj erjk erkl erlm)
    (fun ebcf => piece8824 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebde ebdg ebdi ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erbe erbf erbh erbj erbm ercd erdf erdh erdj erdl erdm erfj erfm ergm erhj eril erjk erkl erkm erlm))
theorem piece8839 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  star5 P
    (fun eraf _ => cyrabhjklmdf P erab eraf erbh erdf erdm erhj erjk erkl erlm)
    (fun _ ebbf => cybabfcdekghij P ebab ebaj ebbf ebcd ebcf ebde ebek ebgh ebgk ebhi ebij)
    (fun ercf _ => cyrbfcdhjklm P erbf erbm ercd ercf erdh erhj erjk erkl erlm)
    (fun _ ebdf => cybabghikelcdf P ebab ebaf ebbg ebcd ebcl ebdf ebek ebel ebgh ebhi ebik)
    (fun eref ebef => fork1_4 P
    (fun erbe => cyrbefdhjklm P erbe erbm erdf erdh eref erhj erjk erkl erlm)
    (fun ebbe => piece8835 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbe ebcd ebch ebcj ebck ebcl ebde ebdg ebef ebfg ebgh ebgj ebgk ebij ebik ebil erab erbf erbh erbj ercd erdf erdh erdj erdl erdm eref erfh erfj erfk erfm ergm erhk erjk erkl erlm))
    (fun erfg _ => cyrbfgmdlkjh P erbf erbh erdl erdm erfg ergm erhj erjk erkl)
    (fun _ ebfh => cybabgdekijchf P ebab ebaf ebbg ebch ebcj ebde ebdg ebek ebfh ebij ebik)
    (fun erfi ebfi => piece8838 P ebab ebad ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erab erbf erbh erbj ercd erdf erdh erdj erdl erdm erfh erfi erfj erfk erfm ergm erhk erjk erkl erlm)
    (fun _ ebfj => cybabgdekihcjf P ebab ebaf ebbg ebch ebcj ebde ebdg ebek ebfj ebhi ebik)
    (fun _ ebfk => cybabgdelihckf P ebab ebaf ebbg ebch ebck ebde ebdg ebel ebfk ebhi ebil)
    (fun _ ebfl => cybabgdekihclf P ebab ebaf ebbg ebch ebcl ebde ebdg ebek ebfl ebhi ebik)
    (fun _ ebfm => cybabgdekihcmf P ebab ebaf ebbg ebch ebcm ebde ebdg ebek ebfm ebhi ebik)
theorem piece8846 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (ercf : P.r 2 5) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbhklmdfcj P erbh erbj ercf ercj erdf erdm erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcfdmlkj P erbh erbj ercf erch erdf erdm erjk erkl erlm)
    (fun ebch => piece8844 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbe ebcd ebch ebcj ebck ebcl ebde ebdg ebef ebfg ebgh ebgj ebgk ebij ebik ebil erab erbf erbh erbj ercf erde erdf erdh erdj erdl erdm erfh erfj erfk erfm ergm erhk erjk erkl erlm))
theorem piece8857 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (ercf : P.r 2 5) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbhklmdfcj P erbh erbj ercf ercj erdf erdm erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcfdmlkj P erbh erbj ercf erch erdf erdm erjk erkl erlm)
    (fun ebch => piece8855 P ebab ebad ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erab erbf erbh erbj ercf erdf erdh erdi erdj erdl erdm erfh erfj erfk erfm ergm erhk erjk erkl erlm))
theorem piece8861 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (eref : P.r 4 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbhklmdfej P erbh erbj erdf erdm eref erej erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhefdmlkj P erbh erbj erdf erdm eref ereh erjk erkl erlm)
    (fun ebeh => piece8859 P ebab ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erab erbf erbh erbj erdf erdh erdi erdj erdl erdm eref erfh erfj erfk erfm ergm erhk erjk erkl erlm))
theorem piece8874 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erad : P.r 0 3) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  star5 P
    (fun eraf _ => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun _ ebbf => cybabfcdekghij P ebab ebaj ebbf ebcd ebcf ebde ebek ebgh ebgk ebhi ebij)
    (fun ercf _ => cyrbcfdmlkjh P erbc erbh ercf erdf erdm erhj erjk erkl erlm)
    (fun _ ebdf => cybabghikelcdf P ebab ebaf ebbg ebcd ebcl ebdf ebek ebel ebgh ebhi ebik)
    (fun eref ebef => fork1_4 P
    (fun erbe => cyrbefdhjklm P erbe erbm erdf erdh eref erhj erjk erkl erlm)
    (fun ebbe => piece8870 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbe ebcd ebch ebcj ebck ebcl ebde ebdg ebef ebfg ebgh ebgj ebgk ebij ebik ebil erad erbc erbf erbh erbj erdf erdh erdj erdl erdm eref erfh erfj erfk erfm ergm erhk erjk erkl erlm))
    (fun erfg _ => cyrbfgmdlkjh P erbf erbh erdl erdm erfg ergm erhj erjk erkl)
    (fun _ ebfh => cybabgdekijchf P ebab ebaf ebbg ebch ebcj ebde ebdg ebek ebfh ebij ebik)
    (fun erfi ebfi => piece8873 P ebab ebad ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erad erbc erbf erbh erbj erdf erdh erdj erdl erdm erfh erfi erfj erfk erfm ergm erhk erjk erkl erlm)
    (fun _ ebfj => cybabgdekihcjf P ebab ebaf ebbg ebch ebcj ebde ebdg ebek ebfj ebhi ebik)
    (fun _ ebfk => cybabgdelihckf P ebab ebaf ebbg ebch ebck ebde ebdg ebel ebfk ebhi ebil)
    (fun _ ebfl => cybabgdekihclf P ebab ebaf ebbg ebch ebcl ebde ebdg ebek ebfl ebhi ebik)
    (fun _ ebfm => cybabgdekihcmf P ebab ebaf ebbg ebch ebcm ebde ebdg ebek ebfm ebhi ebik)
theorem piece8880 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eraf : P.r 0 5) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun ebah => fork0_3 P
    (fun erad => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebad => piece8878 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbe ebcd ebch ebcj ebck ebcl ebde ebdg ebef ebfg ebgh ebgj ebgk ebij ebik ebil eraf erbc erbf erbh erbj erde erdf erdh erdj erdl erdm erfh erfj erfk erfm ergm erhk erjk erkl erlm))
theorem piece8891 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eraf : P.r 0 5) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_3 P
    (fun erad => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebad => fork0_7 P
    (fun erah => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun ebah => piece8889 P ebab ebad ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebfg ebfi ebgh ebgj ebhi ebij ebik eraf erbc erbf erbh erbj erdf erdh erdi erdj erdl erdm erfh erfj erfk erfm ergm erhk erjk erkl erlm))
theorem piece8896 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (eref : P.r 4 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbhklmdfej P erbh erbj erdf erdm eref erej erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhefdmlkj P erbh erbj erdf erdm eref ereh erjk erkl erlm)
    (fun ebeh => piece8894 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebdi ebef ebeh ebej ebek ebel ebfg ebfi ebgh ebgj ebhi ebij ebik erbc erbf erbh erbj erdf erdh erdi erdj erdl erdm eref erfh erfj erfk erfm ergm erhk erjk erkl erlm))
theorem piece8907 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erad : P.r 0 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (ercf : P.r 2 5) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbhklmdfcj P erbh erbj ercf ercj erdf erdm erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcfdmlkj P erbh erbj ercf erch erdf erdm erjk erkl erlm)
    (fun ebch => piece8905 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbe ebcd ebch ebcj ebck ebcl ebde ebdg ebef ebfg ebgh ebgj ebgk ebij ebik ebil erad erbe erbf erbh erbj ercf erdf erdh erdj erdl erdm erfh erfj erfk erfm ergm erhk erjk erkl erlm))
theorem piece8916 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eraf : P.r 0 5) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun ebah => fork0_3 P
    (fun erad => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebad => piece8914 P ebab ebad ebaf ebah ebaj ebak ebam ebbc ebbe ebcd ebch ebcj ebck ebcl ebde ebdg ebef ebfg ebgh ebgj ebgk ebij ebik ebil eraf erbe erbf erbh erbj ercd erdf erdh erdj erdl erdm erfh erfj erfk erfm ergm erhk erjk erkl erlm))
theorem piece8927 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eraf : P.r 0 5) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_3 P
    (fun erad => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebad => fork0_7 P
    (fun erah => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun ebah => piece8925 P ebab ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik eraf erbe erbf erbh erbj erdf erdh erdi erdj erdl erdm erfh erfj erfk erfm ergm erhk erjk erkl erlm))
theorem piece8931 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (ercf : P.r 2 5) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbhklmdfcj P erbh erbj ercf ercj erdf erdm erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcfdmlkj P erbh erbj ercf erch erdf erdm erjk erkl erlm)
    (fun ebch => piece8929 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebdi ebef ebeh ebej ebek ebel ebfg ebfi ebgh ebgj ebhi ebij ebik erbe erbf erbh erbj ercf erdf erdh erdi erdj erdl erdm erfh erfj erfk erfm ergm erhk erjk erkl erlm))
theorem piece8943 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (ercf : P.r 2 5) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbhklmdfcj P erbh erbj ercf ercj erdf erdm erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcfdmlkj P erbh erbj ercf erch erdf erdm erjk erkl erlm)
    (fun ebch => piece8941 P ebab ebad ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erad erbf erbh erbi erbj ercf erdf erdh erdj erdl erdm erfh erfj erfk erfm ergm erhk erjk erkl erlm))
theorem piece8947 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (eref : P.r 4 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbhklmdfej P erbh erbj erdf erdm eref erej erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhefdmlkj P erbh erbj erdf erdm eref ereh erjk erkl erlm)
    (fun ebeh => piece8945 P ebab ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erad erbf erbh erbi erbj erdf erdh erdj erdl erdm eref erfh erfj erfk erfm ergm erhk erjk erkl erlm))
theorem piece8955 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eraf : P.r 0 5) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_3 P
    (fun erad => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebad => fork0_7 P
    (fun erah => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun ebah => piece8953 P ebab ebad ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebfg ebfi ebgh ebgj ebhi ebij ebik eraf erbf erbh erbi erbj ercd erdf erdh erdj erdl erdm erfh erfj erfk erfm ergm erhk erjk erkl erlm))
theorem piece8959 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (eref : P.r 4 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbhklmdfej P erbh erbj erdf erdm eref erej erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhefdmlkj P erbh erbj erdf erdm eref ereh erjk erkl erlm)
    (fun ebeh => piece8957 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebdi ebef ebeh ebej ebek ebel ebfg ebfi ebgh ebgj ebhi ebij ebik erbf erbh erbi erbj ercd erdf erdh erdj erdl erdm eref erfh erfj erfk erfm ergm erhk erjk erkl erlm))
theorem piece8968 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eraf : P.r 0 5) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_3 P
    (fun erad => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebad => fork0_7 P
    (fun erah => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun ebah => piece8966 P ebab ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik eraf erbf erbh erbi erbj erde erdf erdh erdj erdl erdm erfh erfj erfk erfm ergm erhk erjk erkl erlm))
theorem piece8972 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (ercf : P.r 2 5) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbhklmdfcj P erbh erbj ercf ercj erdf erdm erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcfdmlkj P erbh erbj ercf erch erdf erdm erjk erkl erlm)
    (fun ebch => piece8970 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebdi ebef ebeh ebej ebek ebel ebfg ebfi ebgh ebgj ebhi ebij ebik erbf erbh erbi erbj ercf erde erdf erdh erdj erdl erdm erfh erfj erfk erfm ergm erhk erjk erkl erlm))
theorem piece9024 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjl : P.b 9 11) (ebkl : P.b 10 11) (erac : P.r 0 2) (erae : P.r 0 4) (erag : P.r 0 6) (erai : P.r 0 8) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (erce : P.r 2 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhm : P.r 7 12) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork2_6 P
    (fun ercg => fork4_6 P
    (fun ereg => piece9022 P ebab ebad ebaf ebaj ebbc ebbe ebbl ebcd ebcf ebch ebcj ebck ebde ebdi ebef ebeh ebej ebfg ebfi ebgh ebgk ebhi ebhl ebij ebik ebjl ebkl erac erae erag erai eral erbd erbf erbh erbm erce ercg erdf erdh erdm ereg erfh erfj erfk erfm ergm erhj erhm erjk erkm)
    (fun ebeg => cybabcdihljegf P ebab ebaf ebbc ebcd ebdi ebeg ebej ebfg ebhi ebhl ebjl))
    (fun ebcg => cybabedihljcgf P ebab ebaf ebbe ebcg ebcj ebde ebdi ebfg ebhi ebhl ebjl)
theorem piece9056 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_11 P
    (fun erel => cyrbdfhjkmle P erbd erbe erdf erel erfh erhj erjk erkm erlm)
    (fun ebel => fork4_9 P
    (fun erej => cyrbejdfhklm P erbe erbm erdf erdj erej erfh erhk erkl erlm)
    (fun ebej => piece9054 P ebab ebad ebaf ebah ebaj ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebef ebej ebek ebel ebfg ebgh ebgk ebhi ebij ebik eral erbd erbe erbf erbh erbl erbm ercl erdf erdh erdl erdm erfh erfm erhj erim erjk erkl erkm erlm))
theorem piece9062 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_11 P
    (fun ergl => cyrbdfhjkmlg P erbd erbg erdf erfh ergl erhj erjk erkm erlm)
    (fun ebgl => fork6_9 P
    (fun ergj => cyrbgjdfhklm P erbg erbm erdf erdj erfh ergj erhk erkl erlm)
    (fun ebgj => piece9060 P ebab ebad ebaf ebah ebaj ebam ebbc ebbg ebcd ebcf ebch ebck ebdi ebef ebek ebem ebfi ebgh ebgj ebgk ebgl ebgm ebhi ebij ebik eral erbd erbf erbg erbh erbl erbm ercl erdf erdh erdl erdm erfh erfm erhj erim erjk erkl erkm erlm))
theorem piece9070 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_5 P
    (fun ercf => cyrbcfdhjklm P erbc erbm ercf erdf erdh erhj erjk erkl erlm)
    (fun ebcf => fork2_9 P
    (fun ercj => cyrbcjdfhklm P erbc erbm ercj erdf erdj erfh erhk erkl erlm)
    (fun ebcj => piece9068 P ebab ebad ebaf ebaj ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebef ebeh ebfg ebgh ebgk ebhi ebij ebik eral erbc erbd erbf erbh erbl erbm erdf erdh erdl erdm erel erfh erfm erhj erim erjk erkl erkm erlm))
theorem piece9075 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_6 P
    (fun erdg => cyrbfhjklmdg P erbf erbg erdg erdm erfh erhj erjk erkl erlm)
    (fun ebdg => fork6_9 P
    (fun ergj => cyrbgjdfhklm P erbg erbm erdf erdj erfh ergj erhk erkl erlm)
    (fun ebgj => piece9073 P ebab ebad ebaf ebah ebaj ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebgh ebgj ebgk ebhi ebij ebik eral erbd erbf erbg erbh erbl erbm erdf erdh erdl erdm erel erfh erfm erhj erim erjk erkl erkm erlm))
theorem piece9083 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eral : P.r 0 11) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbcjdfhklm P erbc erbm ercj erdf erdj erfh erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbchdfjklm P erbc erbm erch erdf erdh erfj erjk erkl erlm)
    (fun ebch => piece9081 P ebab ebad ebaf ebah ebaj ebam ebbg ebcd ebcf ebch ebcj ebck ebcl ebdg ebef ebek ebel ebfg ebgh ebgk ebhi ebij ebik ebil eral erbc erbd erbf erbh erbl erbm erdf erdh erdl erdm erfh erfm ergl erhj erim erjk erkl erkm erlm))
theorem piece9088 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbejdfhklm P erbe erbm erdf erdj erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbehdfjklm P erbe erbm erdf erdh ereh erfj erjk erkl erlm)
    (fun ebeh => piece9086 P ebab ebad ebaf ebah ebaj ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebeh ebej ebek ebfg ebgh ebgj ebhi ebij ebik eral erbd erbe erbf erbh erbl erbm erdf erdh erdl erdm erfh erfm ergl erhj erim erjk erkl erkm erlm))
theorem piece9096 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebek : P.b 4 10) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_4 P
    (fun erbe => cyrbedfhjklm P erbe erbm erde erdf erfh erhj erjk erkl erlm)
    (fun ebbe => fork4_9 P
    (fun erej => cyrbjedfhklm P erbj erbm erde erdf erej erfh erhk erkl erlm)
    (fun ebej => piece9094 P ebab ebad ebaf ebah ebaj ebam ebbe ebcd ebcf ebch ebck ebcl ebde ebdi ebej ebek ebfi ebgh ebgk ebgl ebhi ebij ebik eral erbc erbf erbh erbj erbm erde erdf erdh erdj erdl erdm erfj erfm erhj erim erjk erkl erkm erlm))
theorem piece9100 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eral : P.r 0 11) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_6 P
    (fun erbg => cyrbgdfhjklm P erbg erbm erdf erdg erfh erhj erjk erkl erlm)
    (fun ebbg => fork6_9 P
    (fun ergj => cyrbjgdfhklm P erbj erbm erdf erdg erfh ergj erhk erkl erlm)
    (fun ebgj => piece9098 P ebab ebad ebaf ebah ebaj ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebek ebel ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik ebil eral erbc erbf erbh erbj erbm erdf erdg erdh erdj erdl erdm erfj erfm erhj erim erjk erkl erkm erlm))
theorem piece9108 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbhcdfjklm P erbh erbm ercd erch erdf erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbfcdhjklm P erbf erbm ercd ercf erdh erhj erjk erkl erlm)
    (fun ebcf => piece9106 P ebab ebad ebaf ebah ebaj ebam ebbe ebcd ebcf ebch ebck ebcl ebde ebdi ebej ebek ebfi ebgh ebgk ebgl ebhi ebij ebik eral erbe erbf erbh erbj erbm ercd erdf erdh erdj erdl erdm erfj erfm erhj erim erjk erkl erkm erlm))
theorem piece9118 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eral : P.r 0 11) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbjcdfhklm P erbj erbm ercd ercj erdf erfh erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcdfjklm P erbh erbm ercd erch erdf erfj erjk erkl erlm)
    (fun ebch => piece9116 P ebab ebad ebaf ebah ebaj ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebek ebel ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik ebil eral erbf erbg erbh erbj erbm ercd erdf erdh erdj erdl erdm erfj erfm erhj erim erjk erkl erkm erlm))
theorem piece9123 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbjedfhklm P erbj erbm erde erdf erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhedfjklm P erbh erbm erde erdf ereh erfj erjk erkl erlm)
    (fun ebeh => piece9121 P ebab ebad ebaf ebah ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik eral erbf erbg erbh erbj erbm erde erdf erdh erdj erdl erdm erfj erfm erhj erim erjk erkl erkm erlm))
theorem piece9138 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfm : P.r 5 12) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyrabmlkjhdf P erab eraf erbm erdf erdh erhj erjk erkl erlm)
    (fun ebaf => fork0_3 P
    (fun erad => cyrabmlkjhfd P erab erad erbm erdf erfh erhj erjk erkl erlm)
    (fun ebad => piece9136 P ebab ebad ebaf ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebef ebeh ebfg ebgh ebgk ebhi ebij ebik erab erbd erbf erbh erbl erbm ercl erdf erdh erdl erdm erel erfh erfm erhj erim erjk erkl erkm erlm))
theorem piece9142 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbgjdfhklm P erbg erbm erdf erdj erfh ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfhjklmdg P erbf erbg erdg erdm erfh erhj erjk erkl erlm)
    (fun ebdg => piece9140 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebde ebdg ebef ebeh ebej ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik erbd erbf erbg erbh erbl erbm ercl erdf erdh erdl erdm erel erfh erfm erhj erim erjk erkl erkm erlm))
theorem piece9151 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_3 P
    (fun erad => cyrabmlkjhfd P erab erad erbm erdf erfh erhj erjk erkl erlm)
    (fun ebad => fork0_7 P
    (fun erah => cyrabmlkjfdh P erab erah erbm erdf erdh erfj erjk erkl erlm)
    (fun ebah => piece9149 P ebab ebad ebaf ebah ebaj ebal ebam ebbc ebbg ebcd ebcf ebck ebdg ebef ebek ebel ebfg ebgh ebgk ebhi ebij ebik ebil erab erbd erbf erbh erbl erbm ercl erdf erdh erdl erdm erfh erfm ergl erhj erim erjk erkl erkm erlm))
theorem piece9156 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbejdfhklm P erbe erbm erdf erdj erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbehdfjklm P erbe erbm erdf erdh ereh erfj erjk erkl erlm)
    (fun ebeh => piece9154 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erbd erbe erbf erbh erbl erbm ercl erdf erdh erdl erdm erfh erfm ergl erhj erim erjk erkl erkm erlm))
theorem piece9164 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_7 P
    (fun ereh => cyrbhedfjklm P erbh erbm erde erdf ereh erfj erjk erkl erlm)
    (fun ebeh => fork1_4 P
    (fun erbe => cyrbedfhjklm P erbe erbm erde erdf erfh erhj erjk erkl erlm)
    (fun ebbe => piece9162 P ebab ebad ebaf ebah ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebck ebde ebdi ebef ebeh ebel ebfi ebgh ebgk ebgl ebhi ebij ebik erab erbf erbh erbj erbm ercl erde erdf erdh erdj erdl erdm erfj erfm erhj erim erjk erkl erkm erlm))
theorem piece9168 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_6 P
    (fun erbg => cyrbgdfhjklm P erbg erbm erdf erdg erfh erhj erjk erkl erlm)
    (fun ebbg => fork6_9 P
    (fun ergj => cyrbjgdfhklm P erbj erbm erdf erdg erfh ergj erhk erkl erlm)
    (fun ebgj => piece9166 P ebab ebad ebaf ebah ebaj ebal ebam ebbc ebbg ebcd ebcf ebcj ebck ebcm ebde ebdg ebek ebel ebfg ebfi ebgh ebgj ebgk ebgl ebhi ebij ebik ebil erab erbf erbh erbj erbm ercl erdf erdg erdh erdj erdl erdm erfj erfm erhj erim erjk erkl erkm erlm))
theorem piece9176 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebel : P.b 4 11) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebaf => piece9174 P ebab ebad ebaf ebah ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebck ebde ebdi ebef ebeh ebel ebfi ebgh ebgk ebgl ebhi ebij ebik erad erbe erbf erbh erbj erbm ercl erdf erdh erdj erdl erdm erfj erfm erhj erim erjk erkl erkm erlm))
theorem piece9186 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erad : P.r 0 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebaf => fork0_7 P
    (fun erah => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebah => piece9184 P ebab ebad ebaf ebah ebaj ebal ebam ebbc ebbg ebcd ebcf ebcj ebck ebcm ebde ebdg ebek ebel ebfg ebfi ebgh ebgj ebgk ebgl ebhi ebij ebik ebil erad erbf erbg erbh erbj erbm ercl erdf erdh erdj erdl erdm erfj erfm erhj erim erjk erkl erkm erlm))
theorem piece9190 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbjedfhklm P erbj erbm erde erdf erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhedfjklm P erbh erbm erde erdf ereh erfj erjk erkl erlm)
    (fun ebeh => piece9188 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebde ebdg ebdi ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erbf erbg erbh erbj erbm ercl erde erdf erdh erdj erdl erdm erfj erfm erhj erim erjk erkl erkm erlm))
theorem piece9204 (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyrabmlkjfdh P erab erah erbm erdf erdh erfj erjk erkl erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyrabmlkjhdf P erab eraf erbm erdf erdh erhj erjk erkl erlm)
    (fun ebaf => piece9202 P ebad ebaf ebah ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebgh ebgj ebhi ebij ebik erab erbd erbf erbh erbl erbm erdf erdh erdl erdm erel erfh erfm ergl erhj erim erjk erkl erkm erlm))
theorem piece9209 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbchdfjklm P erbc erbm erch erdf erdh erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbcfdhjklm P erbc erbm ercf erdf erdh erhj erjk erkl erlm)
    (fun ebcf => piece9207 P ebab ebaj ebak ebal ebam ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebef ebeh ebej ebfg ebfi ebgh ebgj ebhi ebij ebik erbc erbd erbf erbh erbl erbm erdf erdh erdl erdm erel erfh erfm ergl erhj erim erjk erkl erkm erlm))
theorem piece9217 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbhcdfjklm P erbh erbm ercd erch erdf erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbfcdhjklm P erbf erbm ercd ercf erdh erhj erjk erkl erlm)
    (fun ebcf => piece9215 P ebab ebad ebaf ebah ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebck ebcl ebde ebdi ebef ebeh ebfi ebgh ebgk ebgl ebhi ebij ebik erab erbf erbh erbj erbm ercd erdf erdh erdj erdl erdm erel erfj erfm erhj erim erjk erkl erkm erlm))
theorem piece9228 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebaf => piece9226 P ebab ebad ebaf ebah ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebck ebcl ebde ebdi ebef ebeh ebfi ebgh ebgk ebgl ebhi ebij ebik erad erbc erbf erbh erbj erbm erdf erdh erdj erdl erdm erel erfj erfm erhj erim erjk erkl erkm erlm))
theorem piece9239 (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebaf => piece9237 P ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik erad erbf erbg erbh erbj erbm erdf erdh erdj erdl erdm erel erfj erfm erhj erim erjk erkl erkm erlm))
theorem piece9243 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbhcdfjklm P erbh erbm ercd erch erdf erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbfcdhjklm P erbf erbm ercd ercf erdh erhj erjk erkl erlm)
    (fun ebcf => piece9241 P ebab ebaj ebak ebal ebam ebbe ebcd ebcf ebch ebcj ebde ebdg ebdi ebef ebeh ebej ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik erbf erbg erbh erbj erbm ercd erdf erdh erdj erdl erdm erel erfj erfm erhj erim erjk erkl erkm erlm))
theorem piece9256 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbjcdfhklm P erbj erbm ercd ercj erdf erfh erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcdfjklm P erbh erbm ercd erch erdf erfj erjk erkl erlm)
    (fun ebch => piece9254 P ebab ebad ebaf ebah ebaj ebal ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebek ebel ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik ebil erab erbf erbh erbj erbm ercd erdf erdh erdj erdl erdm erfj erfm ergl erhj erim erjk erkl erkm erlm))
theorem piece9261 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbjedfhklm P erbj erbm erde erdf erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhedfjklm P erbh erbm erde erdf ereh erfj erjk erkl erlm)
    (fun ebeh => piece9259 P ebab ebad ebaf ebah ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erab erbf erbh erbj erbm erde erdf erdh erdj erdl erdm erfj erfm ergl erhj erim erjk erkl erkm erlm))
theorem piece9270 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erad : P.r 0 3) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebaf => fork0_7 P
    (fun erah => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebah => piece9268 P ebab ebad ebaf ebah ebaj ebal ebam ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebek ebel ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik ebil erad erbc erbf erbh erbj erbm erdf erdh erdj erdl erdm erfj erfm ergl erhj erim erjk erkl erkm erlm))
theorem piece9274 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbjedfhklm P erbj erbm erde erdf erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhedfjklm P erbh erbm erde erdf ereh erfj erjk erkl erlm)
    (fun ebeh => piece9272 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebde ebdg ebdi ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erbc erbf erbh erbj erbm erde erdf erdh erdj erdl erdm erfj erfm ergl erhj erim erjk erkl erkm erlm))
theorem piece9283 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebaf => piece9281 P ebab ebad ebaf ebah ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erad erbe erbf erbh erbj erbm erdf erdh erdj erdl erdm erfj erfm ergl erhj erim erjk erkl erkm erlm))
theorem piece9287 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbhcdfjklm P erbh erbm ercd erch erdf erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbfcdhjklm P erbf erbm ercd ercf erdh erhj erjk erkl erlm)
    (fun ebcf => piece9285 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebde ebdg ebdi ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erbe erbf erbh erbj erbm ercd erdf erdh erdj erdl erdm erfj erfm ergl erhj erim erjk erkl erkm erlm))
theorem piece9302 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork1_6 P
    (fun erbg => cyrbgfdhjklm P erbg erbm erdf erdh erfg erhj erjk erkl erlm)
    (fun ebbg => fork6_9 P
    (fun ergj => cyrbhklmdfgj P erbh erbj erdf erdm erfg ergj erhk erkl erlm)
    (fun ebgj => piece9300 P ebab ebad ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erab erbf erbh erbj ercd erdf erdh erdj erdl erdm erfg erfh erfj erfk erfm erhk erim erjk erkl erlm))
theorem piece9314 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork3_6 P
    (fun erdg => cyrbfgdmlkjh P erbf erbh erdg erdm erfg erhj erjk erkl erlm)
    (fun ebdg => fork6_9 P
    (fun ergj => cyrbhklmdfgj P erbh erbj erdf erdm erfg ergj erhk erkl erlm)
    (fun ebgj => piece9312 P ebab ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erab erbf erbh erbj erde erdf erdh erdj erdl erdm erfg erfh erfj erfk erfm erhk erim erjk erkl erlm))
theorem piece9323 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (ercf : P.r 2 5) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbhklmdfcj P erbh erbj ercf ercj erdf erdm erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcfdmlkj P erbh erbj ercf erch erdf erdm erjk erkl erlm)
    (fun ebch => piece9321 P ebab ebad ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erab erbf erbh erbj ercf erdf erdg erdh erdj erdl erdm erfh erfj erfk erfm erhk erim erjk erkl erlm))
theorem piece9327 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (eref : P.r 4 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbhklmdfej P erbh erbj erdf erdm eref erej erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhefdmlkj P erbh erbj erdf erdm eref ereh erjk erkl erlm)
    (fun ebeh => piece9325 P ebab ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erab erbf erbh erbj erdf erdg erdh erdj erdl erdm eref erfh erfj erfk erfm erhk erim erjk erkl erlm))
theorem piece9342 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork1_6 P
    (fun erbg => cyrbgfdhjklm P erbg erbm erdf erdh erfg erhj erjk erkl erlm)
    (fun ebbg => fork6_9 P
    (fun ergj => cyrbhklmdfgj P erbh erbj erdf erdm erfg ergj erhk erkl erlm)
    (fun ebgj => piece9340 P ebab ebad ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erad erbc erbf erbh erbj erdf erdh erdj erdl erdm erfg erfh erfj erfk erfm erhk erim erjk erkl erlm))
theorem piece9350 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eraf : P.r 0 5) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun ebah => fork0_3 P
    (fun erad => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebad => piece9348 P ebab ebad ebah ebaj ebak ebam ebbc ebbe ebcd ebcf ebch ebck ebcl ebcm ebde ebdi ebef ebfg ebfi ebgk ebgl ebhi ebij ebik eraf erbc erbf erbh erbj erde erdf erdh erdj erdl erdm erfh erfj erfk erfm erhk erim erjk erkl erlm))
theorem piece9354 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbhklmdfgj P erbh erbj erdf erdm erfg ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfgdmlkjh P erbf erbh erdg erdm erfg erhj erjk erkl erlm)
    (fun ebdg => piece9352 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebdi ebef ebeh ebej ebek ebel ebfg ebfi ebgh ebgj ebhi ebij ebik erbc erbf erbh erbj erde erdf erdh erdj erdl erdm erfg erfh erfj erfk erfm erhk erim erjk erkl erlm))
theorem piece9363 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eraf : P.r 0 5) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_3 P
    (fun erad => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebad => fork0_7 P
    (fun erah => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun ebah => piece9361 P ebab ebad ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebfg ebfi ebgh ebgj ebhi ebij ebik eraf erbc erbf erbh erbj erdf erdg erdh erdj erdl erdm erfh erfj erfk erfm erhk erim erjk erkl erlm))
theorem piece9367 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (eref : P.r 4 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbhklmdfej P erbh erbj erdf erdm eref erej erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhefdmlkj P erbh erbj erdf erdm eref ereh erjk erkl erlm)
    (fun ebeh => piece9365 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebdi ebef ebeh ebej ebek ebel ebfg ebfi ebgh ebgj ebhi ebij ebik erbc erbf erbh erbj erdf erdg erdh erdj erdl erdm eref erfh erfj erfk erfm erhk erim erjk erkl erlm))
theorem piece9384 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork3_6 P
    (fun erdg => cyrbfgdmlkjh P erbf erbh erdg erdm erfg erhj erjk erkl erlm)
    (fun ebdg => fork6_9 P
    (fun ergj => cyrbhklmdfgj P erbh erbj erdf erdm erfg ergj erhk erkl erlm)
    (fun ebgj => piece9382 P ebab ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erad erbe erbf erbh erbj erdf erdh erdj erdl erdm erfg erfh erfj erfk erfm erhk erim erjk erkl erlm))
theorem piece9392 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eraf : P.r 0 5) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun ebah => fork0_3 P
    (fun erad => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebad => piece9390 P ebab ebad ebah ebaj ebak ebam ebbc ebbe ebcd ebcf ebch ebck ebcl ebcm ebde ebdi ebef ebfg ebfi ebgk ebgl ebhi ebij ebik eraf erbe erbf erbh erbj ercd erdf erdh erdj erdl erdm erfh erfj erfk erfm erhk erim erjk erkl erlm))
theorem piece9396 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbhklmdfgj P erbh erbj erdf erdm erfg ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfgdmlkjh P erbf erbh erdg erdm erfg erhj erjk erkl erlm)
    (fun ebdg => piece9394 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebdi ebef ebeh ebej ebek ebel ebfg ebfi ebgh ebgj ebhi ebij ebik erbe erbf erbh erbj ercd erdf erdh erdj erdl erdm erfg erfh erfj erfk erfm erhk erim erjk erkl erlm))
theorem piece9404 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eraf : P.r 0 5) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_3 P
    (fun erad => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebad => fork0_7 P
    (fun erah => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun ebah => piece9402 P ebab ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik eraf erbe erbf erbh erbj erdf erdg erdh erdj erdl erdm erfh erfj erfk erfm erhk erim erjk erkl erlm))
theorem piece9408 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (ercf : P.r 2 5) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbhklmdfcj P erbh erbj ercf ercj erdf erdm erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcfdmlkj P erbh erbj ercf erch erdf erdm erjk erkl erlm)
    (fun ebch => piece9406 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebdi ebef ebeh ebej ebek ebel ebfg ebfi ebgh ebgj ebhi ebij ebik erbe erbf erbh erbj ercf erdf erdg erdh erdj erdl erdm erfh erfj erfk erfm erhk erim erjk erkl erlm))
theorem piece9418 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (ercf : P.r 2 5) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbhklmdfcj P erbh erbj ercf ercj erdf erdm erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcfdmlkj P erbh erbj ercf erch erdf erdm erjk erkl erlm)
    (fun ebch => piece9416 P ebab ebad ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erad erbf erbg erbh erbj ercf erdf erdh erdj erdl erdm erfh erfj erfk erfm erhk erim erjk erkl erlm))
theorem piece9422 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (eref : P.r 4 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbhklmdfej P erbh erbj erdf erdm eref erej erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhefdmlkj P erbh erbj erdf erdm eref ereh erjk erkl erlm)
    (fun ebeh => piece9420 P ebab ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erad erbf erbg erbh erbj erdf erdh erdj erdl erdm eref erfh erfj erfk erfm erhk erim erjk erkl erlm))
theorem piece9430 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eraf : P.r 0 5) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_3 P
    (fun erad => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebad => fork0_7 P
    (fun erah => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun ebah => piece9428 P ebab ebad ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebfg ebfi ebgh ebgj ebhi ebij ebik eraf erbf erbg erbh erbj ercd erdf erdh erdj erdl erdm erfh erfj erfk erfm erhk erim erjk erkl erlm))
theorem piece9434 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (eref : P.r 4 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbhklmdfej P erbh erbj erdf erdm eref erej erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhefdmlkj P erbh erbj erdf erdm eref ereh erjk erkl erlm)
    (fun ebeh => piece9432 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebdi ebef ebeh ebej ebek ebel ebfg ebfi ebgh ebgj ebhi ebij ebik erbf erbg erbh erbj ercd erdf erdh erdj erdl erdm eref erfh erfj erfk erfm erhk erim erjk erkl erlm))
theorem piece9443 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eraf : P.r 0 5) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork0_3 P
    (fun erad => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebad => fork0_7 P
    (fun erah => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun ebah => piece9441 P ebab ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik eraf erbf erbg erbh erbj erde erdf erdh erdj erdl erdm erfh erfj erfk erfm erhk erim erjk erkl erlm))
theorem piece9447 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (ercf : P.r 2 5) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbhklmdfcj P erbh erbj ercf ercj erdf erdm erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcfdmlkj P erbh erbj ercf erch erdf erdm erjk erkl erlm)
    (fun ebch => piece9445 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebdi ebef ebeh ebej ebek ebel ebfg ebfi ebgh ebgj ebhi ebij ebik erbf erbg erbh erbj ercf erde erdf erdh erdj erdl erdm erfh erfj erfk erfm erhk erim erjk erkl erlm))
theorem piece9492 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjl : P.b 9 11) (erac : P.r 0 2) (erae : P.r 0 4) (erag : P.r 0 6) (erai : P.r 0 8) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erce : P.r 2 4) (ercg : P.r 2 6) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (ereg : P.r 4 6) (erfh : P.r 5 7) (erfm : P.r 5 12) (erhj : P.r 7 9) (erim : P.r 8 12) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork4_8 P
    (fun erei => fork6_8 P
    (fun ergi => piece9490 P ebab ebad ebaf ebaj ebbc ebbe ebbl ebcd ebcf ebch ebcj ebck ebde ebdg ebef ebeh ebej ebfg ebfl ebgh ebgj ebgk ebhi ebhl ebij ebik ebjl erac erae erag erai eral erbd erbf erbm erce ercg erdf erdh erdj erdk erdm ereg erei erfh erfm ergi erhj erim erjk erkm)
    (fun ebgi => cybabcdefljgih P ebab ebah ebbc ebcd ebde ebef ebfl ebgi ebgj ebhi ebjl))
    (fun ebei => cybabcdgfljeih P ebab ebah ebbc ebcd ebdg ebei ebej ebfg ebfl ebhi ebjl)
theorem piece9550 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbl : P.r 1 11) (ercl : P.r 2 11) (erdf : P.r 3 5) (erel : P.r 4 11) (erfh : P.r 5 7) (ergl : P.r 6 11) (erhk : P.r 7 10) (erjl : P.r 9 11) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  star1 P
    (fun erab _ => cyrabdfhkmjl P erab eral erbd erdf erfh erhk erjl erjm erkm)
    (fun erbc _ => cyrbcljmkhfd P erbc erbd ercl erdf erfh erhk erjl erjm erkm)
    (fun _ ebbd => cybabdckijghef P ebab ebaf ebbd ebcd ebck ebef ebeh ebgh ebgj ebij ebik)
    (fun erbe _ => cyrbdfhkmjle P erbd erbe erdf erel erfh erhk erjl erjm erkm)
    (fun _ ebbf => cybabfckijghed P ebab ebad ebbf ebcf ebck ebde ebeh ebgh ebgj ebij ebik)
    (fun erbg _ => cyrbdfhkmjlg P erbd erbg erdf erfh ergl erhk erjl erjm erkm)
    (fun _ ebbh => cybabhckijgfed P ebab ebad ebbh ebch ebck ebde ebef ebfg ebgj ebij ebik)
    (fun erbi ebbi => fork8_11 P
    (fun eril => cyrbdfhkmjli P erbd erbi erdf erfh erhk eril erjl erjm erkm)
    (fun ebil => piece9542 P ebab ebad ebaf ebbc ebbe ebbi ebcf ebch ebcj ebck ebcm ebef ebeh ebfg ebgh ebgj ebhi ebij ebik ebil eral erbd erbf erbi erbl ercl erdf erel erfh ergl erhk erjl erjm erkm))
    (fun _ ebbj => cybabjckihgfed P ebab ebad ebbj ebcj ebck ebde ebef ebfg ebgh ebhi ebik)
    (fun _ ebbk => cybabkcjihgfed P ebab ebad ebbk ebcj ebck ebde ebef ebfg ebgh ebhi ebij)
    (fun erbl ebbl => piece9549 P ebab ebad ebaf ebbe ebbl ebcf ebch ebcj ebck ebcm ebde ebef ebeh ebej ebfg ebgh ebgj ebgk ebhi ebij ebik eral erbd erbf erbl ercl erdf erel erfh ergl erhk erjl erjm erkm)
    (fun _ ebbm => cybabmcjihgfed P ebab ebad ebbm ebcj ebcm ebde ebef ebfg ebgh ebhi ebij)
theorem piece9559 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbgjdfhklm P erbg erbm erdf erdj erfh ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfhjklmdg P erbf erbg erdg erdm erfh erhj erjk erkl erlm)
    (fun ebdg => piece9557 P ebab ebad ebaf ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebdg ebef ebeh ebfg ebgh ebgj ebgk ebgl ebhi ebij ebik eral erbd erbf erbg erbh erbm ercl erdf erdh erdm erel erfh erhj erjk erkl erkm erlm))
theorem piece9580 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star1 P
    (fun erab _ => cyrabdfhjkml P erab eral erbd erdf erfh erhj erjk erkm erlm)
    (fun erbc _ => cyrbclmkjhfd P erbc erbd ercl erdf erfh erhj erjk erkm erlm)
    (fun _ ebbd => cybabdcjihgkef P ebab ebaf ebbd ebcd ebcj ebef ebek ebgh ebgk ebhi ebij)
    (fun erbe ebbe => fork4_9 P
    (fun erej => cyrbejdfhklm P erbe erbm erdf erdj erej erfh erhk erkl erlm)
    (fun ebej => piece9575 P ebab ebad ebaf ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebdg ebef ebej ebek ebel ebfg ebgh ebgj ebhi ebij ebik eral erbd erbe erbf erbh erbm ercl erdf erdh erdm erfh ergl erhj erjk erkl erkm erlm))
    (fun _ ebbf => cybabfcjihgked P ebab ebad ebbf ebcf ebcj ebde ebek ebgh ebgk ebhi ebij)
    (fun erbg _ => cyrbdfhjkmlg P erbd erbg erdf erfh ergl erhj erjk erkm erlm)
    (fun _ ebbh => cybabhckijgfed P ebab ebad ebbh ebch ebck ebde ebef ebfg ebgj ebij ebik)
    (fun erbi _ => fork8_11 P
    (fun eril => cyrbdfhjkmli P erbd erbi erdf erfh erhj eril erjk erkm erlm)
    (fun ebil => piece9578 P ebab ebad ebaf ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcm ebdg ebef ebek ebel ebfg ebgh ebgk ebhi ebij ebik ebil eral erbd erbf erbh erbi erbm ercl erdf erdh erdm erfh ergl erhj erjk erkl erkm erlm))
    (fun _ ebbj => cybabjckihgfed P ebab ebad ebbj ebcj ebck ebde ebef ebfg ebgh ebhi ebik)
    (fun _ ebbk => cybabkcjihgfed P ebab ebad ebbk ebcj ebck ebde ebef ebfg ebgh ebhi ebij)
    (fun _ ebbl => cybabledcjihgf P ebab ebaf ebbl ebcd ebcj ebde ebel ebfg ebgh ebhi ebij)
    (fun _ ebbm => cybabmcjihgfed P ebab ebad ebbm ebcj ebcm ebde ebef ebfg ebgh ebhi ebij)
theorem piece9592 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star1 P
    (fun erab _ => cyrabdfhjkml P erab eral erbd erdf erfh erhj erjk erkm erlm)
    (fun erbc _ => cyrbclmkjhfd P erbc erbd ercl erdf erfh erhj erjk erkm erlm)
    (fun _ ebbd => cybabdcjihgkef P ebab ebaf ebbd ebcd ebcj ebef ebek ebgh ebgk ebhi ebij)
    (fun erbe ebbe => fork4_9 P
    (fun erej => cyrbejdfhklm P erbe erbm erdf erdj erej erfh erhk erkl erlm)
    (fun ebej => piece9585 P ebab ebad ebaf ebah ebaj ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebef ebej ebek ebel ebfg ebgh ebgk ebhi ebij ebik eral erbd erbe erbf erbh erbm ercl erdf erdh erdm erfh erhj eril erjk erkl erkm erlm))
    (fun _ ebbf => cybabfcjihgked P ebab ebad ebbf ebcf ebcj ebde ebek ebgh ebgk ebhi ebij)
    (fun erbg ebbg => fork6_9 P
    (fun ergj => cyrbgjdfhklm P erbg erbm erdf erdj erfh ergj erhk erkl erlm)
    (fun ebgj => piece9590 P ebab ebad ebaf ebah ebaj ebbc ebbg ebcd ebcf ebch ebck ebcm ebef ebek ebel ebem ebgh ebgj ebgk ebgl ebhi ebij ebik ebim eral erbd erbf erbg erbh erbm ercl erdf erdh erdm erfh erhj eril erjk erkl erkm erlm))
    (fun _ ebbh => cybabhcjikgfed P ebab ebad ebbh ebch ebcj ebde ebef ebfg ebgk ebij ebik)
    (fun erbi _ => cyrbdfhjkmli P erbd erbi erdf erfh erhj eril erjk erkm erlm)
    (fun _ ebbj => cybabjchikgfed P ebab ebad ebbj ebch ebcj ebde ebef ebfg ebgk ebhi ebik)
    (fun _ ebbk => cybabkcjihgfed P ebab ebad ebbk ebcj ebck ebde ebef ebfg ebgh ebhi ebij)
    (fun _ ebbl => cybabledcjihgf P ebab ebaf ebbl ebcd ebcj ebde ebel ebfg ebgh ebhi ebij)
    (fun _ ebbm => cybabmcjihgfed P ebab ebad ebbm ebcj ebcm ebde ebef ebfg ebgh ebhi ebij)
theorem piece9605 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eral : P.r 0 11) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star3 P
    (fun erad _ => cyradbfhjkml P erad eral erbd erbf erfh erhj erjk erkm erlm)
    (fun _ ebbd => cybadbchgkijef P ebad ebaf ebbc ebbd ebch ebef ebej ebgh ebgk ebij ebik)
    (fun ercd _ => cyrbdclmkjhf P erbd erbf ercd ercl erfh erhj erjk erkm erlm)
    (fun erde _ => cyrbedfhjklm P erbe erbm erde erdf erfh erhj erjk erkl erlm)
    (fun _ ebdf => cybabejikghcfd P ebab ebad ebbe ebcf ebch ebdf ebej ebgh ebgk ebij ebik)
    (fun erdg ebdg => fork6_9 P
    (fun ergj => cyrbjgdfhklm P erbj erbm erdf erdg erfh ergj erhk erkl erlm)
    (fun ebgj => piece9596 P ebab ebad ebaf ebah ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebdg ebef ebeh ebej ebel ebfg ebgh ebgj ebgk ebhi ebij ebik eral erbd erbe erbf erbh erbj erbm ercl erdf erdg erdh erdj erdm erfj erfm erhj erjk erkl erkm erlm))
    (fun _ ebdh => cybabejikgfchd P ebab ebad ebbe ebcf ebch ebdh ebej ebfg ebgk ebij ebik)
    (fun erdi ebdi => fork5_8 P
    (fun erfi => cyrbdifhjklm P erbd erbm erdi erfh erfi erhj erjk erkl erlm)
    (fun ebfi => piece9603 P ebab ebad ebaf ebah ebaj ebbc ebbe ebcd ebcf ebch ebck ebcm ebde ebdi ebef ebeh ebej ebek ebel ebfi ebgh ebgk ebgl ebhi ebij ebik ebil eral erbd erbe erbf erbh erbj erbm ercl erdf erdh erdi erdj erdm erfj erfm erhj erjk erkl erkm erlm))
    (fun _ ebdj => cybabehikgfcjd P ebab ebad ebbe ebcf ebcj ebdj ebeh ebfg ebgk ebhi ebik)
    (fun _ ebdk => cybabejihgfckd P ebab ebad ebbe ebcf ebck ebdk ebej ebfg ebgh ebhi ebij)
    (fun _ ebdl => cybabcfghijeld P ebab ebad ebbc ebcf ebdl ebej ebel ebfg ebgh ebhi ebij)
    (fun _ ebdm => cybabejihgfcmd P ebab ebad ebbe ebcf ebcm ebdm ebej ebfg ebgh ebhi ebij)
theorem piece9611 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_7 P
    (fun ereh => cyrbhedfjklm P erbh erbm erde erdf ereh erfj erjk erkl erlm)
    (fun ebeh => fork1_4 P
    (fun erbe => cyrbedfhjklm P erbe erbm erde erdf erfh erhj erjk erkl erlm)
    (fun ebbe => piece9609 P ebab ebad ebaf ebah ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebdg ebef ebeh ebej ebel ebfg ebgh ebgj ebgk ebhi ebij ebik eral erbd erbf erbg erbh erbj erbm ercl erde erdf erdh erdj erdm erfj erfm erhj erjk erkl erkm erlm))
theorem piece9623 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_4 P
    (fun erbe => cyrbedfhjklm P erbe erbm erde erdf erfh erhj erjk erkl erlm)
    (fun ebbe => fork4_9 P
    (fun erej => cyrbjedfhklm P erbj erbm erde erdf erej erfh erhk erkl erlm)
    (fun ebej => piece9621 P ebab ebad ebaf ebah ebaj ebbc ebbe ebcd ebcf ebch ebck ebcm ebde ebdi ebef ebeh ebej ebek ebel ebfi ebgh ebgk ebgl ebhi ebij ebik ebil eral erbd erbf erbh erbi erbj erbm ercl erde erdf erdh erdj erdm erfj erfm erhj erjk erkl erkm erlm))
theorem piece9628 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_6 P
    (fun erbg => cyrbgdfhjklm P erbg erbm erdf erdg erfh erhj erjk erkl erlm)
    (fun ebbg => fork6_9 P
    (fun ergj => cyrbjgdfhklm P erbj erbm erdf erdg erfh ergj erhk erkl erlm)
    (fun ebgj => piece9626 P ebab ebad ebaf ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcm ebde ebek ebel ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik ebil eral erbd erbf erbh erbi erbj erbm ercl erdf erdg erdh erdj erdm erfj erfm erhj erjk erkl erkm erlm))
theorem piece9647 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergl : P.r 6 11) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbchdfjklm P erbc erbm erch erdf erdh erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbcfdhjklm P erbc erbm ercf erdf erdh erhj erjk erkl erlm)
    (fun ebcf => piece9645 P ebab ebad ebaf ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebeh ebfg ebgh ebgj ebhi ebij ebik eral erbc erbd erbf erbh erbm erdf erdh erdm erel erfh ergl erhj erjk erkl erkm erlm))
theorem piece9657 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_5 P
    (fun ercf => cyrbcfdhjklm P erbc erbm ercf erdf erdh erhj erjk erkl erlm)
    (fun ebcf => fork2_9 P
    (fun ercj => cyrbcjdfhklm P erbc erbm ercj erdf erdj erfh erhk erkl erlm)
    (fun ebcj => piece9655 P ebab ebad ebaf ebaj ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebef ebeh ebfg ebgh ebgk ebhi ebij ebik eral erbc erbd erbf erbh erbm erdf erdh erdm erel erfh erhj eril erjk erkl erkm erlm))
theorem piece9662 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_6 P
    (fun erdg => cyrbfhjklmdg P erbf erbg erdg erdm erfh erhj erjk erkl erlm)
    (fun ebdg => fork6_9 P
    (fun ergj => cyrbgjdfhklm P erbg erbm erdf erdj erfh ergj erhk erkl erlm)
    (fun ebgj => piece9660 P ebab ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebgh ebgj ebgk ebhi ebij ebik eral erbd erbf erbg erbh erbm erdf erdh erdm erel erfh erhj eril erjk erkl erkm erlm))
theorem piece9671 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star3 P
    (fun erad _ => cyradbfhjkml P erad eral erbd erbf erfh erhj erjk erkm erlm)
    (fun _ ebbd => cybadbcjikghef P ebad ebaf ebbc ebbd ebcj ebef ebeh ebgh ebgk ebij ebik)
    (fun ercd _ => cyrbcdfhjklm P erbc erbm ercd erdf erfh erhj erjk erkl erlm)
    (fun erde _ => cyrbdelmkjhf P erbd erbf erde erel erfh erhj erjk erkm erlm)
    (fun _ ebdf => cybabehgkijcfd P ebab ebad ebbe ebcf ebcj ebdf ebeh ebgh ebgk ebij ebik)
    (fun erdg ebdg => fork6_9 P
    (fun ergj => cyrbjgdfhklm P erbj erbm erdf erdg erfh ergj erhk erkl erlm)
    (fun ebgj => piece9666 P ebab ebad ebaf ebah ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebeh ebfg ebgh ebgj ebgk ebhi ebij ebik eral erbc erbd erbf erbh erbj erbm erdf erdg erdh erdj erdm erel erfj erfm erhj erjk erkl erkm erlm))
    (fun _ ebdh => cybabefgkijchd P ebab ebad ebbe ebch ebcj ebdh ebef ebfg ebgk ebij ebik)
    (fun erdi ebdi => fork5_8 P
    (fun erfi => cyrbdifhjklm P erbd erbm erdi erfh erfi erhj erjk erkl erlm)
    (fun ebfi => piece9669 P ebab ebad ebaf ebah ebaj ebbe ebcf ebch ebcj ebck ebcl ebcm ebde ebdi ebef ebeh ebfi ebgh ebgk ebgl ebhi ebij ebik eral erbc erbd erbf erbh erbj erbm erdf erdh erdi erdj erdm erel erfj erfm erhj erjk erkl erkm erlm))
    (fun _ ebdj => cybabefghikcjd P ebab ebad ebbe ebcj ebck ebdj ebef ebfg ebgh ebhi ebik)
    (fun _ ebdk => cybabefghijckd P ebab ebad ebbe ebcj ebck ebdk ebef ebfg ebgh ebhi ebij)
    (fun _ ebdl => cybabefghijcld P ebab ebad ebbe ebcj ebcl ebdl ebef ebfg ebgh ebhi ebij)
    (fun _ ebdm => cybabefghijcmd P ebab ebad ebbe ebcj ebcm ebdm ebef ebfg ebgh ebhi ebij)
theorem piece9678 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erel : P.r 4 11) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbhcdfjklm P erbh erbm ercd erch erdf erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbfcdhjklm P erbf erbm ercd ercf erdh erhj erjk erkl erlm)
    (fun ebcf => piece9676 P ebab ebad ebaf ebah ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebeh ebfg ebgh ebgj ebgk ebhi ebij ebik eral erbd erbf erbg erbh erbj erbm ercd erdf erdh erdj erdm erel erfj erfm erhj erjk erkl erkm erlm))
theorem piece9690 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbe : P.b 1 4) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_5 P
    (fun ercf => cyrbfcdhjklm P erbf erbm ercd ercf erdh erhj erjk erkl erlm)
    (fun ebcf => fork2_9 P
    (fun ercj => cyrbjcdfhklm P erbj erbm ercd ercj erdf erfh erhk erkl erlm)
    (fun ebcj => piece9688 P ebab ebad ebaf ebah ebaj ebbe ebcf ebch ebcj ebck ebcl ebcm ebde ebdi ebef ebeh ebfi ebgh ebgk ebgl ebhi ebij ebik eral erbd erbf erbh erbi erbj erbm ercd erdf erdh erdj erdm erel erfj erfm erhj erjk erkl erkm erlm))
theorem piece9707 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eral : P.r 0 11) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbcjdfhklm P erbc erbm ercj erdf erdj erfh erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbchdfjklm P erbc erbm erch erdf erdh erfj erjk erkl erlm)
    (fun ebch => piece9705 P ebab ebad ebaf ebah ebaj ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebdg ebef ebek ebel ebem ebfg ebgh ebgk ebhi ebij ebik ebim eral erbc erbd erbf erbh erbm erdf erdh erdm erfh ergl erhj eril erjk erkl erkm erlm))
theorem piece9712 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbejdfhklm P erbe erbm erdf erdj erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbehdfjklm P erbe erbm erdf erdh ereh erfj erjk erkl erlm)
    (fun ebeh => piece9710 P ebab ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebeh ebej ebek ebfg ebgh ebgj ebhi ebij ebik eral erbd erbe erbf erbh erbm erdf erdh erdm erfh ergl erhj eril erjk erkl erkm erlm))
theorem piece9718 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_7 P
    (fun ereh => cyrbhedfjklm P erbh erbm erde erdf ereh erfj erjk erkl erlm)
    (fun ebeh => fork1_4 P
    (fun erbe => cyrbedfhjklm P erbe erbm erde erdf erfh erhj erjk erkl erlm)
    (fun ebbe => piece9716 P ebab ebad ebaf ebah ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebeh ebek ebfg ebgh ebgj ebhi ebij ebik eral erbc erbd erbf erbh erbj erbm erde erdf erdh erdj erdm erfj erfm ergl erhj erjk erkl erkm erlm))
theorem piece9729 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbhcdfjklm P erbh erbm ercd erch erdf erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbfcdhjklm P erbf erbm ercd ercf erdh erhj erjk erkl erlm)
    (fun ebcf => piece9727 P ebab ebad ebaf ebah ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebeh ebek ebfg ebgh ebgj ebhi ebij ebik eral erbd erbe erbf erbh erbj erbm ercd erdf erdh erdj erdm erfj erfm ergl erhj erjk erkl erkm erlm))
theorem piece9740 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbjcdfhklm P erbj erbm ercd ercj erdf erfh erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcdfjklm P erbh erbm ercd erch erdf erfj erjk erkl erlm)
    (fun ebch => piece9738 P ebab ebad ebaf ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebek ebel ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik ebil eral erbd erbf erbh erbi erbj erbm ercd erdf erdh erdj erdm erfj erfm ergl erhj erjk erkl erkm erlm))
theorem piece9745 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbjedfhklm P erbj erbm erde erdf erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhedfjklm P erbh erbm erde erdf ereh erfj erjk erkl erlm)
    (fun ebeh => piece9743 P ebab ebad ebaf ebah ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik eral erbd erbf erbh erbi erbj erbm erde erdf erdh erdj erdm erfj erfm ergl erhj erjk erkl erkm erlm))
theorem piece9758 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebek : P.b 4 10) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_4 P
    (fun erbe => cyrbedfhjklm P erbe erbm erde erdf erfh erhj erjk erkl erlm)
    (fun ebbe => fork4_9 P
    (fun erej => cyrbjedfhklm P erbj erbm erde erdf erej erfh erhk erkl erlm)
    (fun ebej => piece9756 P ebab ebad ebaf ebah ebaj ebbe ebcd ebcf ebch ebck ebcl ebcm ebde ebdi ebej ebek ebfi ebgh ebgk ebgl ebhi ebij ebik eral erbc erbd erbf erbh erbj erbm erde erdf erdh erdj erdm erfj erfm erhj eril erjk erkl erkm erlm))
theorem piece9762 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eral : P.r 0 11) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_6 P
    (fun erbg => cyrbgdfhjklm P erbg erbm erdf erdg erfh erhj erjk erkl erlm)
    (fun ebbg => fork6_9 P
    (fun ergj => cyrbjgdfhklm P erbj erbm erdf erdg erfh ergj erhk erkl erlm)
    (fun ebgj => piece9760 P ebab ebad ebaf ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik ebim eral erbc erbd erbf erbh erbj erbm erdf erdg erdh erdj erdm erfj erfm erhj eril erjk erkl erkm erlm))
theorem piece9771 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbhcdfjklm P erbh erbm ercd erch erdf erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbfcdhjklm P erbf erbm ercd ercf erdh erhj erjk erkl erlm)
    (fun ebcf => piece9769 P ebab ebad ebaf ebah ebaj ebbe ebcd ebcf ebch ebck ebcl ebcm ebde ebdi ebej ebek ebfi ebgh ebgk ebgl ebhi ebij ebik eral erbd erbe erbf erbh erbj erbm ercd erdf erdh erdj erdm erfj erfm erhj eril erjk erkl erkm erlm))
theorem piece9782 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbjcdfhklm P erbj erbm ercd ercj erdf erfh erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcdfjklm P erbh erbm ercd erch erdf erfj erjk erkl erlm)
    (fun ebch => piece9780 P ebab ebad ebaf ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik ebim eral erbd erbf erbg erbh erbj erbm ercd erdf erdh erdj erdm erfj erfm erhj eril erjk erkl erkm erlm))
theorem piece9787 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbjedfhklm P erbj erbm erde erdf erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhedfjklm P erbh erbm erde erdf ereh erfj erjk erkl erlm)
    (fun ebeh => piece9785 P ebab ebad ebaf ebah ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik eral erbd erbf erbg erbh erbj erbm erde erdf erdh erdj erdm erfj erfm erhj eril erjk erkl erkm erlm))
theorem piece9804 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eral : P.r 0 11) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbhklmdfgj P erbh erbj erdf erdm erfg ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfgdmlkjh P erbf erbh erdg erdm erfg erhj erjk erkl erlm)
    (fun ebdg => piece9802 P ebab ebad ebaf ebah ebaj ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebek ebfg ebgh ebgj ebgk ebij ebik ebil eral erbc erbf erbh erbj erde erdf erdh erdj erdl erdm erfg erfh erfj erfk erfm erhk erjk erkl erkm erlm))
theorem piece9817 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eral : P.r 0 11) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star5 P
    (fun eraf _ => cyrafbhjkmdl P eraf eral erbf erbh erdl erdm erhj erjk erkm)
    (fun _ ebbf => cybabfchijgked P ebab ebad ebbf ebcf ebch ebde ebek ebgj ebgk ebhi ebij)
    (fun ercf _ => cyrbcfdmlkjh P erbc erbh ercf erdf erdm erhj erjk erkl erlm)
    (fun _ ebdf => cybabghikelcdf P ebab ebaf ebbg ebcd ebcl ebdf ebek ebel ebgh ebhi ebik)
    (fun eref _ => fork1_4 P
    (fun erbe => cyrbefdhjklm P erbe erbm erdf erdh eref erhj erjk erkl erlm)
    (fun ebbe => piece9813 P ebab ebad ebaf ebah ebaj ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebek ebfg ebgh ebgj ebgk ebij ebik ebil eral erbc erbf erbh erbj erdf erdg erdh erdj erdl erdm eref erfh erfj erfk erfm erhk erjk erkl erkm erlm))
    (fun erfg _ => cyrbfgdhjklm P erbf erbm erdg erdh erfg erhj erjk erkl erlm)
    (fun _ ebfh => cybabgdekijchf P ebab ebaf ebbg ebch ebcj ebde ebdg ebek ebfh ebij ebik)
    (fun erfi ebfi => piece9816 P ebab ebad ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebfg ebfi ebgh ebgj ebhi ebij ebik eral erbc erbf erbh erbj erdf erdg erdh erdj erdl erdm erfh erfi erfj erfk erfm erhk erjk erkl erkm erlm)
    (fun _ ebfj => cybabgdekihcjf P ebab ebaf ebbg ebch ebcj ebde ebdg ebek ebfj ebhi ebik)
    (fun _ ebfk => cybabgdelihckf P ebab ebaf ebbg ebch ebck ebde ebdg ebel ebfk ebhi ebil)
    (fun _ ebfl => cybabgdekihclf P ebab ebaf ebbg ebch ebcl ebde ebdg ebek ebfl ebhi ebik)
    (fun _ ebfm => cybabgdekihcmf P ebab ebaf ebbg ebch ebcm ebde ebdg ebek ebfm ebhi ebik)
theorem piece9823 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (eref : P.r 4 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_4 P
    (fun erbe => cyrbefdhjklm P erbe erbm erdf erdh eref erhj erjk erkl erlm)
    (fun ebbe => fork4_9 P
    (fun erej => cyrbhklmdfej P erbh erbj erdf erdm eref erej erhk erkl erlm)
    (fun ebej => piece9821 P ebab ebad ebah ebaj ebbc ebbe ebcd ebcf ebch ebck ebcl ebcm ebde ebdi ebef ebej ebek ebfg ebfi ebgk ebgl ebhi ebij ebik eral erbc erbf erbh erbj erdf erdh erdi erdj erdl erdm eref erfh erfj erfk erfm erhk erjk erkl erkm erlm))
theorem piece9827 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_6 P
    (fun erbg => cyrbgfdhjklm P erbg erbm erdf erdh erfg erhj erjk erkl erlm)
    (fun ebbg => fork6_9 P
    (fun ergj => cyrbhklmdfgj P erbh erbj erdf erdm erfg ergj erhk erkl erlm)
    (fun ebgj => piece9825 P ebab ebad ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebfg ebfi ebgh ebgj ebhi ebij ebik eral erbc erbf erbh erbj erdf erdh erdi erdj erdl erdm erfg erfh erfj erfk erfm erhk erjk erkl erkm erlm))
theorem piece9839 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eral : P.r 0 11) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbhklmdfgj P erbh erbj erdf erdm erfg ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfgdmlkjh P erbf erbh erdg erdm erfg erhj erjk erkl erlm)
    (fun ebdg => piece9837 P ebab ebad ebaf ebah ebaj ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebek ebfg ebgh ebgj ebgk ebij ebik ebil eral erbe erbf erbh erbj ercd erdf erdh erdj erdl erdm erfg erfh erfj erfk erfm erhk erjk erkl erkm erlm))
theorem piece9850 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eral : P.r 0 11) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (ercf : P.r 2 5) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbhklmdfcj P erbh erbj ercf ercj erdf erdm erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcfdmlkj P erbh erbj ercf erch erdf erdm erjk erkl erlm)
    (fun ebch => piece9848 P ebab ebad ebaf ebah ebaj ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebek ebfg ebgh ebgj ebgk ebij ebik ebil eral erbe erbf erbh erbj ercf erdf erdg erdh erdj erdl erdm erfh erfj erfk erfm erhk erjk erkl erkm erlm))
theorem piece9861 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_6 P
    (fun erdg => cyrbfgdmlkjh P erbf erbh erdg erdm erfg erhj erjk erkl erlm)
    (fun ebdg => fork6_9 P
    (fun ergj => cyrbhklmdfgj P erbh erbj erdf erdm erfg ergj erhk erkl erlm)
    (fun ebgj => piece9859 P ebab ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik eral erbe erbf erbh erbj erdf erdh erdi erdj erdl erdm erfg erfh erfj erfk erfm erhk erjk erkl erkm erlm))
theorem piece9872 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eral : P.r 0 11) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star5 P
    (fun eraf _ => cyrafbhjkmdl P eraf eral erbf erbh erdl erdm erhj erjk erkm)
    (fun _ ebbf => cybabfchijgked P ebab ebad ebbf ebcf ebch ebde ebek ebgj ebgk ebhi ebij)
    (fun ercf _ => cyrbfcdhjklm P erbf erbm ercd ercf erdh erhj erjk erkl erlm)
    (fun _ ebdf => cybabghikelcdf P ebab ebaf ebbg ebcd ebcl ebdf ebek ebel ebgh ebhi ebik)
    (fun eref _ => fork1_4 P
    (fun erbe => cyrbefdhjklm P erbe erbm erdf erdh eref erhj erjk erkl erlm)
    (fun ebbe => piece9868 P ebab ebad ebaf ebah ebaj ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebek ebfg ebgh ebgj ebgk ebij ebik ebil eral erbf erbg erbh erbj ercd erdf erdh erdj erdl erdm eref erfh erfj erfk erfm erhk erjk erkl erkm erlm))
    (fun erfg _ => cyrbgfdmlkjh P erbg erbh erdf erdm erfg erhj erjk erkl erlm)
    (fun _ ebfh => cybabgdekijchf P ebab ebaf ebbg ebch ebcj ebde ebdg ebek ebfh ebij ebik)
    (fun erfi ebfi => piece9871 P ebab ebad ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebfg ebfi ebgh ebgj ebhi ebij ebik eral erbf erbg erbh erbj ercd erdf erdh erdj erdl erdm erfh erfi erfj erfk erfm erhk erjk erkl erkm erlm)
    (fun _ ebfj => cybabgdekihcjf P ebab ebaf ebbg ebch ebcj ebde ebdg ebek ebfj ebhi ebik)
    (fun _ ebfk => cybabgdelihckf P ebab ebaf ebbg ebch ebck ebde ebdg ebel ebfk ebhi ebil)
    (fun _ ebfl => cybabgdekihclf P ebab ebaf ebbg ebch ebcl ebde ebdg ebek ebfl ebhi ebik)
    (fun _ ebfm => cybabgdekihcmf P ebab ebaf ebbg ebch ebcm ebde ebdg ebek ebfm ebhi ebik)
theorem piece9879 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eral : P.r 0 11) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (ercf : P.r 2 5) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbhklmdfcj P erbh erbj ercf ercj erdf erdm erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcfdmlkj P erbh erbj ercf erch erdf erdm erjk erkl erlm)
    (fun ebch => piece9877 P ebab ebad ebaf ebah ebaj ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebek ebfg ebgh ebgj ebgk ebij ebik ebil eral erbf erbg erbh erbj ercf erde erdf erdh erdj erdl erdm erfh erfj erfk erfm erhk erjk erkl erkm erlm))
theorem piece9889 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (ercf : P.r 2 5) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbhklmdfcj P erbh erbj ercf ercj erdf erdm erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcfdmlkj P erbh erbj ercf erch erdf erdm erjk erkl erlm)
    (fun ebch => piece9887 P ebab ebad ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebfg ebfi ebgh ebgj ebhi ebij ebik eral erbf erbg erbh erbj ercf erdf erdh erdi erdj erdl erdm erfh erfj erfk erfm erhk erjk erkl erkm erlm))
theorem piece9893 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (eref : P.r 4 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbhklmdfej P erbh erbj erdf erdm eref erej erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhefdmlkj P erbh erbj erdf erdm eref ereh erjk erkl erlm)
    (fun ebeh => piece9891 P ebab ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik eral erbf erbg erbh erbj erdf erdh erdi erdj erdl erdm eref erfh erfj erfk erfm erhk erjk erkl erkm erlm))
theorem piece9903 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (eref : P.r 4 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_4 P
    (fun erbe => cyrbefdhjklm P erbe erbm erdf erdh eref erhj erjk erkl erlm)
    (fun ebbe => fork4_9 P
    (fun erej => cyrbhklmdfej P erbh erbj erdf erdm eref erej erhk erkl erlm)
    (fun ebej => piece9901 P ebab ebad ebah ebaj ebbc ebbe ebcd ebcf ebch ebck ebcl ebcm ebde ebdi ebef ebej ebek ebfg ebfi ebgk ebgl ebhi ebij ebik eral erbf erbh erbi erbj ercd erdf erdh erdj erdl erdm eref erfh erfj erfk erfm erhk erjk erkl erkm erlm))
theorem piece9907 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_6 P
    (fun erbg => cyrbgfdhjklm P erbg erbm erdf erdh erfg erhj erjk erkl erlm)
    (fun ebbg => fork6_9 P
    (fun ergj => cyrbhklmdfgj P erbh erbj erdf erdm erfg ergj erhk erkl erlm)
    (fun ebgj => piece9905 P ebab ebad ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebfg ebfi ebgh ebgj ebhi ebij ebik eral erbf erbh erbi erbj ercd erdf erdh erdj erdl erdm erfg erfh erfj erfk erfm erhk erjk erkl erkm erlm))
theorem piece9919 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_6 P
    (fun erdg => cyrbfgdmlkjh P erbf erbh erdg erdm erfg erhj erjk erkl erlm)
    (fun ebdg => fork6_9 P
    (fun ergj => cyrbhklmdfgj P erbh erbj erdf erdm erfg ergj erhk erkl erlm)
    (fun ebgj => piece9917 P ebab ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik eral erbf erbh erbi erbj erde erdf erdh erdj erdl erdm erfg erfh erfj erfk erfm erhk erjk erkl erkm erlm))
theorem piece9927 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (ercf : P.r 2 5) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbhklmdfcj P erbh erbj ercf ercj erdf erdm erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcfdmlkj P erbh erbj ercf erch erdf erdm erjk erkl erlm)
    (fun ebch => piece9925 P ebab ebad ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebfg ebfi ebgh ebgj ebhi ebij ebik eral erbf erbh erbi erbj ercf erdf erdg erdh erdj erdl erdm erfh erfj erfk erfm erhk erjk erkl erkm erlm))
theorem piece9931 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (eref : P.r 4 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbhklmdfej P erbh erbj erdf erdm eref erej erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhefdmlkj P erbh erbj erdf erdm eref ereh erjk erkl erlm)
    (fun ebeh => piece9929 P ebab ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik eral erbf erbh erbi erbj erdf erdg erdh erdj erdl erdm eref erfh erfj erfk erfm erhk erjk erkl erkm erlm))
theorem piece9952 (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (ergl : P.r 6 11) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyrabmlkjhdf P erab eraf erbm erdf erdh erhj erjk erkl erlm)
    (fun ebaf => fork0_3 P
    (fun erad => cyrabmlkjhfd P erab erad erbm erdf erfh erhj erjk erkl erlm)
    (fun ebad => piece9950 P ebad ebaf ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebdg ebef ebeh ebfg ebgh ebgj ebhi ebij ebik erab erbd erbf erbh erbm ercl erdf erdh erdm erel erfh ergl erhj erjk erkl erkm erlm))
theorem piece9962 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erhj : P.r 7 9) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyrabmlkjhdf P erab eraf erbm erdf erdh erhj erjk erkl erlm)
    (fun ebaf => fork0_3 P
    (fun erad => cyrabmlkjhfd P erab erad erbm erdf erfh erhj erjk erkl erlm)
    (fun ebad => piece9960 P ebab ebad ebaf ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebef ebeh ebfg ebgh ebgk ebhi ebij ebik erab erbd erbf erbh erbm ercl erdf erdh erdm erel erfh erhj eril erjk erkl erkm erlm))
theorem piece9966 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbgjdfhklm P erbg erbm erdf erdj erfh ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfhjklmdg P erbf erbg erdg erdm erfh erhj erjk erkl erlm)
    (fun ebdg => piece9964 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebde ebdg ebef ebeh ebej ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik erbd erbf erbg erbh erbm ercl erdf erdh erdm erel erfh erhj eril erjk erkl erkm erlm))
theorem piece9979 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star3 P
    (fun erad _ => cyrabmlkjhfd P erab erad erbm erdf erfh erhj erjk erkl erlm)
    (fun _ ebbd => cybadbcfehgkij P ebad ebaj ebbc ebbd ebcf ebef ebeh ebgh ebgk ebij ebik)
    (fun ercd _ => cyrbdclmkjhf P erbd erbf ercd ercl erfh erhj erjk erkm erlm)
    (fun erde _ => cyrbdelmkjhf P erbd erbf erde erel erfh erhj erjk erkm erlm)
    (fun _ ebdf => cybadfcbehgkij P ebad ebaj ebbc ebbe ebcf ebdf ebeh ebgh ebgk ebij ebik)
    (fun erdg ebdg => fork6_9 P
    (fun ergj => cyrbjgdfhklm P erbj erbm erdf erdg erfh ergj erhk erkl erlm)
    (fun ebgj => piece9971 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebdg ebef ebeh ebfg ebgh ebgj ebgk ebhi ebij ebik erab erbd erbf erbh erbj erbm ercl erdf erdg erdh erdj erdm erel erfj erfm erhj erjk erkl erkm erlm))
    (fun _ ebdh => cybadhcbefgkij P ebad ebaj ebbc ebbe ebch ebdh ebef ebfg ebgk ebij ebik)
    (fun erdi ebdi => fork5_8 P
    (fun erfi => cyrbdifhjklm P erbd erbm erdi erfh erfi erhj erjk erkl erlm)
    (fun ebfi => piece9976 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebck ebcm ebde ebdi ebef ebeh ebfi ebgh ebgk ebgl ebhi ebij ebik ebil erab erbd erbf erbh erbj erbm ercl erdf erdh erdi erdj erdm erel erfj erfm erhj erjk erkl erkm erlm))
    (fun _ ebdj => cybadjcbefgkih P ebad ebah ebbc ebbe ebcj ebdj ebef ebfg ebgk ebhi ebik)
    (fun _ ebdk => cybadkcbefghij P ebad ebaj ebbc ebbe ebck ebdk ebef ebfg ebgh ebhi ebij)
    (fun _ ebdl => cybadlgfcbejih P ebad ebah ebbc ebbe ebcf ebdl ebej ebfg ebgl ebhi ebij)
    (fun _ ebdm => cybadmcbefghij P ebad ebaj ebbc ebbe ebcm ebdm ebef ebfg ebgh ebhi ebij)
theorem piece9986 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erel : P.r 4 11) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebaf => piece9984 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebdg ebef ebeh ebfg ebgh ebgj ebgk ebhi ebij ebik erad erbd erbf erbg erbh erbj erbm ercl erdf erdh erdj erdm erel erfj erfm erhj erjk erkl erkm erlm))
theorem piece9997 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erad : P.r 0 3) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erel : P.r 4 11) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebaf => piece9995 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebck ebcm ebde ebdi ebef ebeh ebfi ebgh ebgk ebgl ebhi ebij ebik ebil erad erbd erbf erbh erbi erbj erbm ercl erdf erdh erdj erdm erel erfj erfm erhj erjk erkl erkm erlm))
theorem piece10014 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergl : P.r 6 11) (erhj : P.r 7 9) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_3 P
    (fun erad => cyrabmlkjhfd P erab erad erbm erdf erfh erhj erjk erkl erlm)
    (fun ebad => fork0_7 P
    (fun erah => cyrabmlkjfdh P erab erah erbm erdf erdh erfj erjk erkl erlm)
    (fun ebah => piece10012 P ebab ebad ebaf ebah ebaj ebal ebbc ebbg ebcd ebcf ebck ebcm ebdg ebef ebek ebel ebem ebfg ebgh ebgk ebhi ebij ebik ebim erab erbd erbf erbh erbm ercl erdf erdh erdm erfh ergl erhj eril erjk erkl erkm erlm))
theorem piece10020 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbejdfhklm P erbe erbm erdf erdj erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbehdfjklm P erbe erbm erdf erdh ereh erfj erjk erkl erlm)
    (fun ebeh => piece10018 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erbd erbe erbf erbh erbm ercl erdf erdh erdm erfh ergl erhj eril erjk erkl erkm erlm))
theorem piece10030 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbjedfhklm P erbj erbm erde erdf erej erfh erhk erkl erlm)
    (fun ebej => fork1_4 P
    (fun erbe => cyrbedfhjklm P erbe erbm erde erdf erfh erhj erjk erkl erlm)
    (fun ebbe => piece10028 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebdg ebef ebej ebek ebfg ebgh ebgj ebhi ebij ebik erab erbd erbf erbh erbj erbm ercl erde erdf erdh erdj erdm erfj erfm ergl erhj erjk erkl erkm erlm))
theorem piece10042 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebaf => piece10040 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebdg ebef ebej ebek ebfg ebgh ebgj ebhi ebij ebik erad erbd erbe erbf erbh erbj erbm ercl erdf erdh erdj erdm erfj erfm ergl erhj erjk erkl erkm erlm))
theorem piece10052 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erad : P.r 0 3) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebaf => fork0_7 P
    (fun erah => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebah => piece10050 P ebab ebaf ebah ebaj ebak ebal ebbc ebbg ebcd ebcf ebch ebcj ebck ebcm ebde ebdg ebek ebel ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik ebil erad erbd erbf erbh erbi erbj erbm ercl erdf erdh erdj erdm erfj erfm ergl erhj erjk erkl erkm erlm))
theorem piece10056 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbjedfhklm P erbj erbm erde erdf erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhedfjklm P erbh erbm erde erdf ereh erfj erjk erkl erlm)
    (fun ebeh => piece10054 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebde ebdg ebdi ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erbd erbf erbh erbi erbj erbm ercl erde erdf erdh erdj erdm erfj erfm ergl erhj erjk erkl erkm erlm))
theorem piece10069 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_7 P
    (fun ereh => cyrbhedfjklm P erbh erbm erde erdf ereh erfj erjk erkl erlm)
    (fun ebeh => fork1_4 P
    (fun erbe => cyrbedfhjklm P erbe erbm erde erdf erfh erhj erjk erkl erlm)
    (fun ebbe => piece10067 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebck ebcm ebde ebdi ebef ebeh ebek ebel ebfi ebgh ebgk ebgl ebhi ebij ebik erab erbd erbf erbh erbj erbm ercl erde erdf erdh erdj erdm erfj erfm erhj eril erjk erkl erkm erlm))
theorem piece10073 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_6 P
    (fun erbg => cyrbgdfhjklm P erbg erbm erdf erdg erfh erhj erjk erkl erlm)
    (fun ebbg => fork6_9 P
    (fun ergj => cyrbjgdfhklm P erbj erbm erdf erdg erfh ergj erhk erkl erlm)
    (fun ebgj => piece10071 P ebab ebad ebaf ebah ebaj ebal ebbc ebbg ebcd ebcf ebch ebcj ebck ebcm ebde ebdg ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebgl ebhi ebij ebik ebim erab erbd erbf erbh erbj erbm ercl erdf erdg erdh erdj erdm erfj erfm erhj eril erjk erkl erkm erlm))
theorem piece10082 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebaf => piece10080 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebck ebcm ebde ebdi ebef ebeh ebek ebel ebfi ebgh ebgk ebgl ebhi ebij ebik erad erbd erbe erbf erbh erbj erbm ercl erdf erdh erdj erdm erfj erfm erhj eril erjk erkl erkm erlm))
theorem piece10092 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erad : P.r 0 3) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebaf => fork0_7 P
    (fun erah => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebah => piece10090 P ebab ebad ebaf ebah ebaj ebal ebbc ebbg ebcd ebcf ebch ebcj ebck ebcm ebde ebdg ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebgl ebhi ebij ebik ebim erad erbd erbf erbg erbh erbj erbm ercl erdf erdh erdj erdm erfj erfm erhj eril erjk erkl erkm erlm))
theorem piece10096 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbjedfhklm P erbj erbm erde erdf erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhedfjklm P erbh erbm erde erdf ereh erfj erjk erkl erlm)
    (fun ebeh => piece10094 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebde ebdg ebdi ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erbd erbf erbg erbh erbj erbm ercl erde erdf erdh erdj erdm erfj erfm erhj eril erjk erkl erkm erlm))
theorem piece10114 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (ercl : P.r 2 11) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbhklmdfgj P erbh erbj erdf erdm erfg ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfgdmlkjh P erbf erbh erdg erdm erfg erhj erjk erkl erlm)
    (fun ebdg => piece10112 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebch ebcj ebck ebcm ebde ebdg ebef ebek ebel ebfg ebgh ebgj ebgk ebij ebik ebil erab erbf erbh erbj ercl erde erdf erdh erdj erdl erdm erfg erfh erfj erfk erfm erhk erjk erkl erkm erlm))
theorem piece10133 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star5 P
    (fun eraf _ => cyrabhjklmdf P erab eraf erbh erdf erdm erhj erjk erkl erlm)
    (fun _ ebbf => cybabfcdekghij P ebab ebaj ebbf ebcd ebcf ebde ebek ebgh ebgk ebhi ebij)
    (fun ercf _ => cyrbfcldmkjh P erbf erbh ercf ercl erdl erdm erhj erjk erkm)
    (fun _ ebdf => cybafdcbglekih P ebaf ebah ebbc ebbg ebcd ebdf ebek ebel ebgl ebhi ebik)
    (fun eref ebef => fork1_4 P
    (fun erbe => cyrbefdhjklm P erbe erbm erdf erdh eref erhj erjk erkl erlm)
    (fun ebbe => piece10127 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebch ebcj ebck ebcm ebde ebdg ebef ebek ebel ebfg ebgh ebgj ebgk ebij ebik ebil erab erbf erbh erbj ercl erdf erdg erdh erdj erdl erdm eref erfh erfj erfk erfm erhk erjk erkl erkm erlm))
    (fun erfg _ => cyrbfgdhjklm P erbf erbm erdg erdh erfg erhj erjk erkl erlm)
    (fun _ ebfh => cybadekijgbchf P ebad ebaf ebbc ebbg ebch ebde ebek ebfh ebgj ebij ebik)
    (fun erfi ebfi => piece10132 P ebab ebad ebaf ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcm ebde ebef ebek ebel ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik erab erbf erbh erbj ercl erdf erdg erdh erdj erdl erdm erfh erfi erfj erfk erfm erhk erjk erkl erkm erlm)
    (fun _ ebfj => cybadekihgbcjf P ebad ebaf ebbc ebbg ebcj ebde ebek ebfj ebgh ebhi ebik)
    (fun _ ebfk => cybadelihgbckf P ebad ebaf ebbc ebbg ebck ebde ebel ebfk ebgh ebhi ebil)
    (fun _ ebfl => cybabghijcdelf P ebab ebaf ebbg ebcd ebcj ebde ebel ebfl ebgh ebhi ebij)
    (fun _ ebfm => cybadekihgbcmf P ebad ebaf ebbc ebbg ebcm ebde ebek ebfm ebgh ebhi ebik)
theorem piece10139 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (eref : P.r 4 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_7 P
    (fun ereh => cyrbhefdmlkj P erbh erbj erdf erdm eref ereh erjk erkl erlm)
    (fun ebeh => fork1_4 P
    (fun erbe => cyrbefdhjklm P erbe erbm erdf erdh eref erhj erjk erkl erlm)
    (fun ebbe => piece10137 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebck ebcm ebde ebdi ebef ebeh ebek ebel ebfg ebfi ebgk ebgl ebhi ebij ebik erab erbf erbh erbj ercl erdf erdh erdi erdj erdl erdm eref erfh erfj erfk erfm erhk erjk erkl erkm erlm))
theorem piece10143 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_6 P
    (fun erbg => cyrbgfdhjklm P erbg erbm erdf erdh erfg erhj erjk erkl erlm)
    (fun ebbg => fork6_9 P
    (fun ergj => cyrbhklmdfgj P erbh erbj erdf erdm erfg ergj erhk erkl erlm)
    (fun ebgj => piece10141 P ebab ebad ebaf ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcm ebde ebef ebek ebel ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik erab erbf erbh erbj ercl erdf erdh erdi erdj erdl erdm erfg erfh erfj erfk erfm erhk erjk erkl erkm erlm))
theorem piece10158 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erad : P.r 0 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbhklmdfgj P erbh erbj erdf erdm erfg ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfgdmlkjh P erbf erbh erdg erdm erfg erhj erjk erkl erlm)
    (fun ebdg => piece10156 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebch ebcj ebck ebcm ebde ebdg ebef ebek ebel ebfg ebgh ebgj ebgk ebij ebik ebil erad erbe erbf erbh erbj ercl erdf erdh erdj erdl erdm erfg erfh erfj erfk erfm erhk erjk erkl erkm erlm))
theorem piece10168 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eraf : P.r 0 5) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun ebah => fork0_3 P
    (fun erad => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebad => piece10166 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebch ebcj ebck ebcm ebde ebdg ebef ebek ebel ebfg ebgh ebgj ebgk ebij ebik ebil eraf erbe erbf erbh erbj ercl erdf erdg erdh erdj erdl erdm erfh erfj erfk erfm erhk erjk erkl erkm erlm))
theorem piece10178 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eraf : P.r 0 5) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun ebah => fork0_3 P
    (fun erad => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebad => piece10176 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebck ebcm ebde ebdi ebef ebeh ebek ebel ebfg ebfi ebgk ebgl ebhi ebij ebik eraf erbe erbf erbh erbj ercl erdf erdh erdi erdj erdl erdm erfh erfj erfk erfm erhk erjk erkl erkm erlm))
theorem piece10182 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbhklmdfgj P erbh erbj erdf erdm erfg ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfgdmlkjh P erbf erbh erdg erdm erfg erhj erjk erkl erlm)
    (fun ebdg => piece10180 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebde ebdg ebdi ebef ebeh ebej ebek ebem ebfg ebfi ebgj ebgk ebhi ebij ebik erbe erbf erbh erbj ercl erdf erdh erdi erdj erdl erdm erfg erfh erfj erfk erfm erhk erjk erkl erkm erlm))
theorem piece10193 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erad : P.r 0 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star5 P
    (fun eraf _ => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun _ ebbf => cybabfcdekghij P ebab ebaj ebbf ebcd ebcf ebde ebek ebgh ebgk ebhi ebij)
    (fun ercf _ => cyrbfcldmkjh P erbf erbh ercf ercl erdl erdm erhj erjk erkm)
    (fun _ ebdf => cybafdcbglekih P ebaf ebah ebbc ebbg ebcd ebdf ebek ebel ebgl ebhi ebik)
    (fun eref ebef => fork1_4 P
    (fun erbe => cyrbefdhjklm P erbe erbm erdf erdh eref erhj erjk erkl erlm)
    (fun ebbe => piece10189 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebch ebcj ebck ebcm ebde ebdg ebef ebek ebel ebfg ebgh ebgj ebgk ebij ebik ebil erad erbf erbg erbh erbj ercl erdf erdh erdj erdl erdm eref erfh erfj erfk erfm erhk erjk erkl erkm erlm))
    (fun erfg _ => cyrbgfdmlkjh P erbg erbh erdf erdm erfg erhj erjk erkl erlm)
    (fun _ ebfh => cybadekijgbchf P ebad ebaf ebbc ebbg ebch ebde ebek ebfh ebgj ebij ebik)
    (fun erfi ebfi => piece10192 P ebab ebad ebaf ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcm ebde ebef ebek ebel ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik erad erbf erbg erbh erbj ercl erdf erdh erdj erdl erdm erfh erfi erfj erfk erfm erhk erjk erkl erkm erlm)
    (fun _ ebfj => cybadekihgbcjf P ebad ebaf ebbc ebbg ebcj ebde ebek ebfj ebgh ebhi ebik)
    (fun _ ebfk => cybadelihgbckf P ebad ebaf ebbc ebbg ebck ebde ebel ebfk ebgh ebhi ebil)
    (fun _ ebfl => cybabghijcdelf P ebab ebaf ebbg ebcd ebcj ebde ebel ebfl ebgh ebhi ebij)
    (fun _ ebfm => cybadekihgbcmf P ebad ebaf ebbc ebbg ebcm ebde ebek ebfm ebgh ebhi ebik)
theorem piece10199 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eraf : P.r 0 5) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun ebah => fork0_3 P
    (fun erad => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebad => piece10197 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebch ebcj ebck ebcm ebde ebdg ebef ebek ebel ebfg ebgh ebgj ebgk ebij ebik ebil eraf erbf erbg erbh erbj ercl erde erdf erdh erdj erdl erdm erfh erfj erfk erfm erhk erjk erkl erkm erlm))
theorem piece10210 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eraf : P.r 0 5) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_3 P
    (fun erad => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebad => fork0_7 P
    (fun erah => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun ebah => piece10208 P ebab ebad ebaf ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcm ebde ebef ebek ebel ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik eraf erbf erbg erbh erbj ercl erdf erdh erdi erdj erdl erdm erfh erfj erfk erfm erhk erjk erkl erkm erlm))
theorem piece10214 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (eref : P.r 4 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbhklmdfej P erbh erbj erdf erdm eref erej erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhefdmlkj P erbh erbj erdf erdm eref ereh erjk erkl erlm)
    (fun ebeh => piece10212 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebde ebdg ebdi ebef ebeh ebej ebek ebem ebfg ebfi ebgj ebgk ebhi ebij ebik erbf erbg erbh erbj ercl erdf erdh erdi erdj erdl erdm eref erfh erfj erfk erfm erhk erjk erkl erkm erlm))
theorem piece10224 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (eref : P.r 4 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_7 P
    (fun ereh => cyrbhefdmlkj P erbh erbj erdf erdm eref ereh erjk erkl erlm)
    (fun ebeh => fork1_4 P
    (fun erbe => cyrbefdhjklm P erbe erbm erdf erdh eref erhj erjk erkl erlm)
    (fun ebbe => piece10222 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebck ebcm ebde ebdi ebef ebeh ebek ebel ebfg ebfi ebgk ebgl ebhi ebij ebik erad erbf erbh erbi erbj ercl erdf erdh erdj erdl erdm eref erfh erfj erfk erfm erhk erjk erkl erkm erlm))
theorem piece10228 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_6 P
    (fun erbg => cyrbgfdhjklm P erbg erbm erdf erdh erfg erhj erjk erkl erlm)
    (fun ebbg => fork6_9 P
    (fun ergj => cyrbhklmdfgj P erbh erbj erdf erdm erfg ergj erhk erkl erlm)
    (fun ebgj => piece10226 P ebab ebad ebaf ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcm ebde ebef ebek ebel ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik erad erbf erbh erbi erbj ercl erdf erdh erdj erdl erdm erfg erfh erfj erfk erfm erhk erjk erkl erkm erlm))
theorem piece10235 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eraf : P.r 0 5) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun ebah => fork0_3 P
    (fun erad => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebad => piece10233 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebck ebcm ebde ebdi ebef ebeh ebek ebel ebfg ebfi ebgk ebgl ebhi ebij ebik eraf erbf erbh erbi erbj ercl erde erdf erdh erdj erdl erdm erfh erfj erfk erfm erhk erjk erkl erkm erlm))
theorem piece10239 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (ercl : P.r 2 11) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbhklmdfgj P erbh erbj erdf erdm erfg ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfgdmlkjh P erbf erbh erdg erdm erfg erhj erjk erkl erlm)
    (fun ebdg => piece10237 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebde ebdg ebdi ebef ebeh ebej ebek ebem ebfg ebfi ebgj ebgk ebhi ebij ebik erbf erbh erbi erbj ercl erde erdf erdh erdj erdl erdm erfg erfh erfj erfk erfm erhk erjk erkl erkm erlm))
theorem piece10247 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eraf : P.r 0 5) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_3 P
    (fun erad => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebad => fork0_7 P
    (fun erah => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun ebah => piece10245 P ebab ebad ebaf ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcm ebde ebef ebek ebel ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik eraf erbf erbh erbi erbj ercl erdf erdg erdh erdj erdl erdm erfh erfj erfk erfm erhk erjk erkl erkm erlm))
theorem piece10251 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (eref : P.r 4 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbhklmdfej P erbh erbj erdf erdm eref erej erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhefdmlkj P erbh erbj erdf erdm eref ereh erjk erkl erlm)
    (fun ebeh => piece10249 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebde ebdg ebdi ebef ebeh ebej ebek ebem ebfg ebfi ebgj ebgk ebhi ebij ebik erbf erbh erbi erbj ercl erdf erdg erdh erdj erdl erdm eref erfh erfj erfk erfm erhk erjk erkl erkm erlm))
theorem piece10269 (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergl : P.r 6 11) (erhj : P.r 7 9) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyrabmlkjfdh P erab erah erbm erdf erdh erfj erjk erkl erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyrabmlkjhdf P erab eraf erbm erdf erdh erhj erjk erkl erlm)
    (fun ebaf => piece10267 P ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebck ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebgh ebgj ebhi ebij ebik erab erbd erbf erbh erbm erdf erdh erdm erel erfh ergl erhj eril erjk erkl erkm erlm))
theorem piece10274 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbcjdfhklm P erbc erbm ercj erdf erdj erfh erhk erkl erlm)
    (fun ebcj => fork2_5 P
    (fun ercf => cyrbcfdhjklm P erbc erbm ercf erdf erdh erhj erjk erkl erlm)
    (fun ebcf => piece10272 P ebab ebaj ebak ebal ebam ebbe ebcd ebcf ebcj ebck ebde ebdg ebef ebeh ebej ebfg ebfi ebgh ebgj ebhi ebij ebik erbc erbd erbf erbh erbm erdf erdh erdm erel erfh ergl erhj eril erjk erkl erkm erlm))
theorem piece10280 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erel : P.r 4 11) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbhcdfjklm P erbh erbm ercd erch erdf erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbfcdhjklm P erbf erbm ercd ercf erdh erhj erjk erkl erlm)
    (fun ebcf => piece10278 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebdg ebef ebeh ebfg ebgh ebgj ebhi ebij ebik erab erbd erbf erbh erbj erbm ercd erdf erdh erdj erdm erel erfj erfm ergl erhj erjk erkl erkm erlm))
theorem piece10293 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erel : P.r 4 11) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebaf => piece10291 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebdg ebef ebeh ebfg ebgh ebgj ebhi ebij ebik erad erbc erbd erbf erbh erbj erbm erdf erdh erdj erdm erel erfj erfm ergl erhj erjk erkl erkm erlm))
theorem piece10304 (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erel : P.r 4 11) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebaf => piece10302 P ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebck ebcm ebde ebdg ebef ebeh ebej ebfg ebfi ebgh ebgj ebhi ebij ebik erad erbd erbf erbh erbi erbj erbm erdf erdh erdj erdm erel erfj erfm ergl erhj erjk erkl erkm erlm))
theorem piece10308 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbe : P.b 1 4) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erel : P.r 4 11) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbhcdfjklm P erbh erbm ercd erch erdf erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbfcdhjklm P erbf erbm ercd ercf erdh erhj erjk erkl erlm)
    (fun ebcf => piece10306 P ebab ebaj ebak ebal ebam ebbe ebcf ebch ebcj ebck ebde ebdg ebdi ebef ebeh ebej ebfg ebfi ebgh ebgj ebhi ebij ebik erbd erbf erbh erbi erbj erbm ercd erdf erdh erdj erdm erel erfj erfm ergl erhj erjk erkl erkm erlm))
theorem piece10322 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erel : P.r 4 11) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbhcdfjklm P erbh erbm ercd erch erdf erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbfcdhjklm P erbf erbm ercd ercf erdh erhj erjk erkl erlm)
    (fun ebcf => piece10320 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebck ebcl ebcm ebde ebdi ebef ebeh ebfi ebgh ebgk ebgl ebhi ebij ebik erab erbd erbf erbh erbj erbm ercd erdf erdh erdj erdm erel erfj erfm erhj eril erjk erkl erkm erlm))
theorem piece10333 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erel : P.r 4 11) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebaf => piece10331 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebck ebcl ebcm ebde ebdi ebef ebeh ebfi ebgh ebgk ebgl ebhi ebij ebik erad erbc erbd erbf erbh erbj erbm erdf erdh erdj erdm erel erfj erfm erhj eril erjk erkl erkm erlm))
theorem piece10344 (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erel : P.r 4 11) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebaf => piece10342 P ebaf ebah ebaj ebal ebbc ebbe ebcd ebck ebcm ebde ebdg ebef ebeh ebej ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik erad erbd erbf erbg erbh erbj erbm erdf erdh erdj erdm erel erfj erfm erhj eril erjk erkl erkm erlm))
theorem piece10348 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erel : P.r 4 11) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbhcdfjklm P erbh erbm ercd erch erdf erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbfcdhjklm P erbf erbm ercd ercf erdh erhj erjk erkl erlm)
    (fun ebcf => piece10346 P ebab ebaj ebak ebal ebam ebbe ebcd ebcf ebch ebcj ebde ebdg ebdi ebef ebeh ebej ebfg ebfi ebgj ebgk ebhi ebij ebik erbd erbf erbg erbh erbj erbm ercd erdf erdh erdj erdm erel erfj erfm erhj eril erjk erkl erkm erlm))
theorem piece10360 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbhklmdfgj P erbh erbj erdf erdm erfg ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfgdmlkjh P erbf erbh erdg erdm erfg erhj erjk erkl erlm)
    (fun ebdg => piece10358 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebfg ebgh ebgj ebgk ebij ebik ebil erab erbf erbh erbj ercd erdf erdh erdj erdl erdm erel erfg erfh erfj erfk erfm erhk erjk erkl erkm erlm))
theorem piece10371 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (ercf : P.r 2 5) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbhklmdfcj P erbh erbj ercf ercj erdf erdm erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcfdmlkj P erbh erbj ercf erch erdf erdm erjk erkl erlm)
    (fun ebch => piece10369 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebfg ebgh ebgj ebgk ebij ebik ebil erab erbf erbh erbj ercf erdf erdg erdh erdj erdl erdm erel erfh erfj erfk erfm erhk erjk erkl erkm erlm))
theorem piece10383 (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_6 P
    (fun erdg => cyrbfgdmlkjh P erbf erbh erdg erdm erfg erhj erjk erkl erlm)
    (fun ebdg => fork6_9 P
    (fun ergj => cyrbhklmdfgj P erbh erbj erdf erdm erfg ergj erhk erkl erlm)
    (fun ebgj => piece10381 P ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik erab erbf erbh erbj erdf erdh erdi erdj erdl erdm erel erfg erfh erfj erfk erfm erhk erjk erkl erkm erlm))
theorem piece10393 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erad : P.r 0 3) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbhklmdfgj P erbh erbj erdf erdm erfg ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfgdmlkjh P erbf erbh erdg erdm erfg erhj erjk erkl erlm)
    (fun ebdg => piece10391 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebfg ebgh ebgj ebgk ebij ebik ebil erad erbc erbf erbh erbj erdf erdh erdj erdl erdm erel erfg erfh erfj erfk erfm erhk erjk erkl erkm erlm))
theorem piece10403 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eraf : P.r 0 5) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun ebah => fork0_3 P
    (fun erad => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebad => piece10401 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebfg ebgh ebgj ebgk ebij ebik ebil eraf erbc erbf erbh erbj erdf erdg erdh erdj erdl erdm erel erfh erfj erfk erfm erhk erjk erkl erkm erlm))
end WildCycles.Ring.G10
