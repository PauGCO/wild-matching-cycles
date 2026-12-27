import Check10L00P08
import Check10L01P06
import Check10L01P07
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Ring.G10
variable (P : Panel 10)
theorem piece10413 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eraf : P.r 0 5) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun ebah => fork0_3 P
    (fun erad => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebad => piece10411 P ebab ebad ebah ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebck ebcl ebcm ebde ebdi ebef ebfg ebfi ebgk ebgl ebhi ebij ebik eraf erbc erbf erbh erbj erdf erdh erdi erdj erdl erdm erel erfh erfj erfk erfm erhk erjk erkl erkm erlm))
theorem piece10417 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbhklmdfgj P erbh erbj erdf erdm erfg ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfgdmlkjh P erbf erbh erdg erdm erfg erhj erjk erkl erlm)
    (fun ebdg => piece10415 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebdi ebef ebeh ebej ebek ebem ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik erbc erbf erbh erbj erdf erdh erdi erdj erdl erdm erel erfg erfh erfj erfk erfm erhk erjk erkl erkm erlm))
theorem piece10428 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erad : P.r 0 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (ercf : P.r 2 5) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbhklmdfcj P erbh erbj ercf ercj erdf erdm erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcfdmlkj P erbh erbj ercf erch erdf erdm erjk erkl erlm)
    (fun ebch => piece10426 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebfg ebgh ebgj ebgk ebij ebik ebil erad erbf erbg erbh erbj ercf erdf erdh erdj erdl erdm erel erfh erfj erfk erfm erhk erjk erkl erkm erlm))
theorem piece10437 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eraf : P.r 0 5) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun ebah => fork0_3 P
    (fun erad => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebad => piece10435 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebfg ebgh ebgj ebgk ebij ebik ebil eraf erbf erbg erbh erbj ercd erdf erdh erdj erdl erdm erel erfh erfj erfk erfm erhk erjk erkl erkm erlm))
theorem piece10448 (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eraf : P.r 0 5) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_3 P
    (fun erad => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebad => fork0_7 P
    (fun erah => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun ebah => piece10446 P ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik eraf erbf erbg erbh erbj erdf erdh erdi erdj erdl erdm erel erfh erfj erfk erfm erhk erjk erkl erkm erlm))
theorem piece10452 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (ercf : P.r 2 5) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbhklmdfcj P erbh erbj ercf ercj erdf erdm erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcfdmlkj P erbh erbj ercf erch erdf erdm erjk erkl erlm)
    (fun ebch => piece10450 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebdi ebef ebeh ebej ebek ebem ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik erbf erbg erbh erbj ercf erdf erdh erdi erdj erdl erdm erel erfh erfj erfk erfm erhk erjk erkl erkm erlm))
theorem piece10464 (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_6 P
    (fun erdg => cyrbfgdmlkjh P erbf erbh erdg erdm erfg erhj erjk erkl erlm)
    (fun ebdg => fork6_9 P
    (fun ergj => cyrbhklmdfgj P erbh erbj erdf erdm erfg ergj erhk erkl erlm)
    (fun ebgj => piece10462 P ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik erad erbf erbh erbi erbj erdf erdh erdj erdl erdm erel erfg erfh erfj erfk erfm erhk erjk erkl erkm erlm))
theorem piece10471 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eraf : P.r 0 5) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun ebah => fork0_3 P
    (fun erad => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebad => piece10469 P ebab ebad ebah ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebck ebcl ebcm ebde ebdi ebef ebfg ebfi ebgk ebgl ebhi ebij ebik eraf erbf erbh erbi erbj ercd erdf erdh erdj erdl erdm erel erfh erfj erfk erfm erhk erjk erkl erkm erlm))
theorem piece10475 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbhklmdfgj P erbh erbj erdf erdm erfg ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfgdmlkjh P erbf erbh erdg erdm erfg erhj erjk erkl erlm)
    (fun ebdg => piece10473 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebdi ebef ebeh ebej ebek ebem ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik erbf erbh erbi erbj ercd erdf erdh erdj erdl erdm erel erfg erfh erfj erfk erfm erhk erjk erkl erkm erlm))
theorem piece10483 (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eraf : P.r 0 5) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_3 P
    (fun erad => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebad => fork0_7 P
    (fun erah => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun ebah => piece10481 P ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik eraf erbf erbh erbi erbj erdf erdg erdh erdj erdl erdm erel erfh erfj erfk erfm erhk erjk erkl erkm erlm))
theorem piece10487 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (ercf : P.r 2 5) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbhklmdfcj P erbh erbj ercf ercj erdf erdm erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcfdmlkj P erbh erbj ercf erch erdf erdm erjk erkl erlm)
    (fun ebch => piece10485 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebdi ebef ebeh ebej ebek ebem ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik erbf erbh erbi erbj ercf erdf erdg erdh erdj erdl erdm erel erfh erfj erfk erfm erhk erjk erkl erkm erlm))
theorem piece10506 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbjcdfhklm P erbj erbm ercd ercj erdf erfh erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcdfjklm P erbh erbm ercd erch erdf erfj erjk erkl erlm)
    (fun ebch => piece10504 P ebab ebad ebaf ebah ebaj ebal ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik ebim erab erbd erbf erbh erbj erbm ercd erdf erdh erdj erdm erfj erfm ergl erhj eril erjk erkl erkm erlm))
theorem piece10511 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbjedfhklm P erbj erbm erde erdf erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhedfjklm P erbh erbm erde erdf ereh erfj erjk erkl erlm)
    (fun ebeh => piece10509 P ebab ebad ebaf ebah ebaj ebal ebbc ebbe ebcd ebck ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erab erbd erbf erbh erbj erbm erde erdf erdh erdj erdm erfj erfm ergl erhj eril erjk erkl erkm erlm))
theorem piece10520 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erad : P.r 0 3) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebaf => fork0_7 P
    (fun erah => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebah => piece10518 P ebab ebad ebaf ebah ebaj ebal ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebek ebel ebem ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik ebim erad erbc erbd erbf erbh erbj erbm erdf erdh erdj erdm erfj erfm ergl erhj eril erjk erkl erkm erlm))
theorem piece10524 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbjedfhklm P erbj erbm erde erdf erej erfh erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhedfjklm P erbh erbm erde erdf ereh erfj erjk erkl erlm)
    (fun ebeh => piece10522 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebde ebdg ebdi ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erbc erbd erbf erbh erbj erbm erde erdf erdh erdj erdm erfj erfm ergl erhj eril erjk erkl erkm erlm))
theorem piece10534 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebaf => piece10532 P ebab ebad ebaf ebah ebaj ebal ebbc ebbe ebcd ebck ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erad erbd erbe erbf erbh erbj erbm erdf erdh erdj erdm erfj erfm ergl erhj eril erjk erkl erkm erlm))
theorem piece10538 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyrbhcdfjklm P erbh erbm ercd erch erdf erfj erjk erkl erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbfcdhjklm P erbf erbm ercd ercf erdh erhj erjk erkl erlm)
    (fun ebcf => piece10536 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebde ebdg ebdi ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erbd erbe erbf erbh erbj erbm ercd erdf erdh erdj erdm erfj erfm ergl erhj eril erjk erkl erkm erlm))
theorem piece10554 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star5 P
    (fun eraf _ => cyrabhjklmdf P erab eraf erbh erdf erdm erhj erjk erkl erlm)
    (fun _ ebbf => cybabfcdekghij P ebab ebaj ebbf ebcd ebcf ebde ebek ebgh ebgk ebhi ebij)
    (fun ercf _ => cyrbfcdhjklm P erbf erbm ercd ercf erdh erhj erjk erkl erlm)
    (fun _ ebdf => cybabghikelcdf P ebab ebaf ebbg ebcd ebcl ebdf ebek ebel ebgh ebhi ebik)
    (fun eref ebef => fork1_4 P
    (fun erbe => cyrbefdhjklm P erbe erbm erdf erdh eref erhj erjk erkl erlm)
    (fun ebbe => piece10550 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebfg ebgh ebgj ebgk ebij ebik ebil erab erbf erbh erbj ercd erdf erdh erdj erdl erdm eref erfh erfj erfk erfm ergl erhk erjk erkl erkm erlm))
    (fun erfg _ => cyrbfgldmkjh P erbf erbh erdl erdm erfg ergl erhj erjk erkm)
    (fun _ ebfh => cybabgdekijchf P ebab ebaf ebbg ebch ebcj ebde ebdg ebek ebfh ebij ebik)
    (fun erfi ebfi => piece10553 P ebab ebad ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erab erbf erbh erbj ercd erdf erdh erdj erdl erdm erfh erfi erfj erfk erfm ergl erhk erjk erkl erkm erlm)
    (fun _ ebfj => cybabgdekihcjf P ebab ebaf ebbg ebch ebcj ebde ebdg ebek ebfj ebhi ebik)
    (fun _ ebfk => cybabgdelihckf P ebab ebaf ebbg ebch ebck ebde ebdg ebel ebfk ebhi ebil)
    (fun _ ebfl => cybabgdekihclf P ebab ebaf ebbg ebch ebcl ebde ebdg ebek ebfl ebhi ebik)
    (fun _ ebfm => cybabgdekihcmf P ebab ebaf ebbg ebch ebcm ebde ebdg ebek ebfm ebhi ebik)
theorem piece10561 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (ercf : P.r 2 5) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbhklmdfcj P erbh erbj ercf ercj erdf erdm erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcfdmlkj P erbh erbj ercf erch erdf erdm erjk erkl erlm)
    (fun ebch => piece10559 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebfg ebgh ebgj ebgk ebij ebik ebil erab erbf erbh erbj ercf erde erdf erdh erdj erdl erdm erfh erfj erfk erfm ergl erhk erjk erkl erkm erlm))
theorem piece10571 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (ercf : P.r 2 5) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbhklmdfcj P erbh erbj ercf ercj erdf erdm erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcfdmlkj P erbh erbj ercf erch erdf erdm erjk erkl erlm)
    (fun ebch => piece10569 P ebab ebad ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erab erbf erbh erbj ercf erdf erdh erdi erdj erdl erdm erfh erfj erfk erfm ergl erhk erjk erkl erkm erlm))
theorem piece10575 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (eref : P.r 4 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbhklmdfej P erbh erbj erdf erdm eref erej erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhefdmlkj P erbh erbj erdf erdm eref ereh erjk erkl erlm)
    (fun ebeh => piece10573 P ebab ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erab erbf erbh erbj erdf erdh erdi erdj erdl erdm eref erfh erfj erfk erfm ergl erhk erjk erkl erkm erlm))
theorem piece10588 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erad : P.r 0 3) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star5 P
    (fun eraf _ => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun _ ebbf => cybabfcdekghij P ebab ebaj ebbf ebcd ebcf ebde ebek ebgh ebgk ebhi ebij)
    (fun ercf _ => cyrbcfdmlkjh P erbc erbh ercf erdf erdm erhj erjk erkl erlm)
    (fun _ ebdf => cybabghikelcdf P ebab ebaf ebbg ebcd ebcl ebdf ebek ebel ebgh ebhi ebik)
    (fun eref ebef => fork1_4 P
    (fun erbe => cyrbefdhjklm P erbe erbm erdf erdh eref erhj erjk erkl erlm)
    (fun ebbe => piece10584 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebfg ebgh ebgj ebgk ebij ebik ebil erad erbc erbf erbh erbj erdf erdh erdj erdl erdm eref erfh erfj erfk erfm ergl erhk erjk erkl erkm erlm))
    (fun erfg _ => cyrbfgldmkjh P erbf erbh erdl erdm erfg ergl erhj erjk erkm)
    (fun _ ebfh => cybabgdekijchf P ebab ebaf ebbg ebch ebcj ebde ebdg ebek ebfh ebij ebik)
    (fun erfi ebfi => piece10587 P ebab ebad ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erad erbc erbf erbh erbj erdf erdh erdj erdl erdm erfh erfi erfj erfk erfm ergl erhk erjk erkl erkm erlm)
    (fun _ ebfj => cybabgdekihcjf P ebab ebaf ebbg ebch ebcj ebde ebdg ebek ebfj ebhi ebik)
    (fun _ ebfk => cybabgdelihckf P ebab ebaf ebbg ebch ebck ebde ebdg ebel ebfk ebhi ebil)
    (fun _ ebfl => cybabgdekihclf P ebab ebaf ebbg ebch ebcl ebde ebdg ebek ebfl ebhi ebik)
    (fun _ ebfm => cybabgdekihcmf P ebab ebaf ebbg ebch ebcm ebde ebdg ebek ebfm ebhi ebik)
theorem piece10594 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eraf : P.r 0 5) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun ebah => fork0_3 P
    (fun erad => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebad => piece10592 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebfg ebgh ebgj ebgk ebij ebik ebil eraf erbc erbf erbh erbj erde erdf erdh erdj erdl erdm erfh erfj erfk erfm ergl erhk erjk erkl erkm erlm))
theorem piece10605 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eraf : P.r 0 5) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_3 P
    (fun erad => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebad => fork0_7 P
    (fun erah => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun ebah => piece10603 P ebab ebad ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebfg ebfi ebgh ebgj ebhi ebij ebik eraf erbc erbf erbh erbj erdf erdh erdi erdj erdl erdm erfh erfj erfk erfm ergl erhk erjk erkl erkm erlm))
theorem piece10609 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (eref : P.r 4 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbhklmdfej P erbh erbj erdf erdm eref erej erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhefdmlkj P erbh erbj erdf erdm eref ereh erjk erkl erlm)
    (fun ebeh => piece10607 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebdi ebef ebeh ebej ebek ebem ebfg ebfi ebgh ebgj ebhi ebij ebik erbc erbf erbh erbj erdf erdh erdi erdj erdl erdm eref erfh erfj erfk erfm ergl erhk erjk erkl erkm erlm))
theorem piece10620 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erad : P.r 0 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (ercf : P.r 2 5) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbhklmdfcj P erbh erbj ercf ercj erdf erdm erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcfdmlkj P erbh erbj ercf erch erdf erdm erjk erkl erlm)
    (fun ebch => piece10618 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebfg ebgh ebgj ebgk ebij ebik ebil erad erbe erbf erbh erbj ercf erdf erdh erdj erdl erdm erfh erfj erfk erfm ergl erhk erjk erkl erkm erlm))
theorem piece10629 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eraf : P.r 0 5) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun ebah => fork0_3 P
    (fun erad => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebad => piece10627 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebfg ebgh ebgj ebgk ebij ebik ebil eraf erbe erbf erbh erbj ercd erdf erdh erdj erdl erdm erfh erfj erfk erfm ergl erhk erjk erkl erkm erlm))
theorem piece10640 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eraf : P.r 0 5) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_3 P
    (fun erad => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebad => fork0_7 P
    (fun erah => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun ebah => piece10638 P ebab ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik eraf erbe erbf erbh erbj erdf erdh erdi erdj erdl erdm erfh erfj erfk erfm ergl erhk erjk erkl erkm erlm))
theorem piece10644 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (ercf : P.r 2 5) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbhklmdfcj P erbh erbj ercf ercj erdf erdm erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcfdmlkj P erbh erbj ercf erch erdf erdm erjk erkl erlm)
    (fun ebch => piece10642 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebdi ebef ebeh ebej ebek ebem ebfg ebfi ebgh ebgj ebhi ebij ebik erbe erbf erbh erbj ercf erdf erdh erdi erdj erdl erdm erfh erfj erfk erfm ergl erhk erjk erkl erkm erlm))
theorem piece10654 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (ercf : P.r 2 5) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbhklmdfcj P erbh erbj ercf ercj erdf erdm erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcfdmlkj P erbh erbj ercf erch erdf erdm erjk erkl erlm)
    (fun ebch => piece10652 P ebab ebad ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erad erbf erbh erbi erbj ercf erdf erdh erdj erdl erdm erfh erfj erfk erfm ergl erhk erjk erkl erkm erlm))
theorem piece10658 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (eref : P.r 4 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbhklmdfej P erbh erbj erdf erdm eref erej erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhefdmlkj P erbh erbj erdf erdm eref ereh erjk erkl erlm)
    (fun ebeh => piece10656 P ebab ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erad erbf erbh erbi erbj erdf erdh erdj erdl erdm eref erfh erfj erfk erfm ergl erhk erjk erkl erkm erlm))
theorem piece10666 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eraf : P.r 0 5) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_3 P
    (fun erad => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebad => fork0_7 P
    (fun erah => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun ebah => piece10664 P ebab ebad ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebfg ebfi ebgh ebgj ebhi ebij ebik eraf erbf erbh erbi erbj ercd erdf erdh erdj erdl erdm erfh erfj erfk erfm ergl erhk erjk erkl erkm erlm))
theorem piece10670 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (eref : P.r 4 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbhklmdfej P erbh erbj erdf erdm eref erej erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhefdmlkj P erbh erbj erdf erdm eref ereh erjk erkl erlm)
    (fun ebeh => piece10668 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebdi ebef ebeh ebej ebek ebem ebfg ebfi ebgh ebgj ebhi ebij ebik erbf erbh erbi erbj ercd erdf erdh erdj erdl erdm eref erfh erfj erfk erfm ergl erhk erjk erkl erkm erlm))
theorem piece10679 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eraf : P.r 0 5) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbm : P.r 1 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_3 P
    (fun erad => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebad => fork0_7 P
    (fun erah => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun ebah => piece10677 P ebab ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik eraf erbf erbh erbi erbj erde erdf erdh erdj erdl erdm erfh erfj erfk erfm ergl erhk erjk erkl erkm erlm))
theorem piece10683 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (ercf : P.r 2 5) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbhklmdfcj P erbh erbj ercf ercj erdf erdm erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcfdmlkj P erbh erbj ercf erch erdf erdm erjk erkl erlm)
    (fun ebch => piece10681 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebdi ebef ebeh ebej ebek ebem ebfg ebfi ebgh ebgj ebhi ebij ebik erbf erbh erbi erbj ercf erde erdf erdh erdj erdl erdm erfh erfj erfk erfm ergl erhk erjk erkl erkm erlm))
theorem piece10703 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_6 P
    (fun erbg => cyrbgfdhjklm P erbg erbm erdf erdh erfg erhj erjk erkl erlm)
    (fun ebbg => fork6_9 P
    (fun ergj => cyrbhklmdfgj P erbh erbj erdf erdm erfg ergj erhk erkl erlm)
    (fun ebgj => piece10701 P ebab ebad ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erab erbf erbh erbj ercd erdf erdh erdj erdl erdm erfg erfh erfj erfk erfm erhk eril erjk erkl erkm erlm))
theorem piece10715 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_6 P
    (fun erdg => cyrbfgdmlkjh P erbf erbh erdg erdm erfg erhj erjk erkl erlm)
    (fun ebdg => fork6_9 P
    (fun ergj => cyrbhklmdfgj P erbh erbj erdf erdm erfg ergj erhk erkl erlm)
    (fun ebgj => piece10713 P ebab ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erab erbf erbh erbj erde erdf erdh erdj erdl erdm erfg erfh erfj erfk erfm erhk eril erjk erkl erkm erlm))
theorem piece10723 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (ercf : P.r 2 5) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbhklmdfcj P erbh erbj ercf ercj erdf erdm erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcfdmlkj P erbh erbj ercf erch erdf erdm erjk erkl erlm)
    (fun ebch => piece10721 P ebab ebad ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erab erbf erbh erbj ercf erdf erdg erdh erdj erdl erdm erfh erfj erfk erfm erhk eril erjk erkl erkm erlm))
theorem piece10727 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (eref : P.r 4 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbhklmdfej P erbh erbj erdf erdm eref erej erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhefdmlkj P erbh erbj erdf erdm eref ereh erjk erkl erlm)
    (fun ebeh => piece10725 P ebab ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erab erbf erbh erbj erdf erdg erdh erdj erdl erdm eref erfh erfj erfk erfm erhk eril erjk erkl erkm erlm))
theorem piece10742 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_6 P
    (fun erbg => cyrbgfdhjklm P erbg erbm erdf erdh erfg erhj erjk erkl erlm)
    (fun ebbg => fork6_9 P
    (fun ergj => cyrbhklmdfgj P erbh erbj erdf erdm erfg ergj erhk erkl erlm)
    (fun ebgj => piece10740 P ebab ebad ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erad erbc erbf erbh erbj erdf erdh erdj erdl erdm erfg erfh erfj erfk erfm erhk eril erjk erkl erkm erlm))
theorem piece10750 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eraf : P.r 0 5) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun ebah => fork0_3 P
    (fun erad => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebad => piece10748 P ebab ebad ebah ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebck ebcl ebcm ebde ebdi ebef ebfg ebfi ebgk ebgl ebhi ebij ebik eraf erbc erbf erbh erbj erde erdf erdh erdj erdl erdm erfh erfj erfk erfm erhk eril erjk erkl erkm erlm))
theorem piece10754 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbhklmdfgj P erbh erbj erdf erdm erfg ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfgdmlkjh P erbf erbh erdg erdm erfg erhj erjk erkl erlm)
    (fun ebdg => piece10752 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebdi ebef ebeh ebej ebek ebem ebfg ebfi ebgh ebgj ebhi ebij ebik erbc erbf erbh erbj erde erdf erdh erdj erdl erdm erfg erfh erfj erfk erfm erhk eril erjk erkl erkm erlm))
theorem piece10762 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eraf : P.r 0 5) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_3 P
    (fun erad => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebad => fork0_7 P
    (fun erah => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun ebah => piece10760 P ebab ebad ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebfg ebfi ebgh ebgj ebhi ebij ebik eraf erbc erbf erbh erbj erdf erdg erdh erdj erdl erdm erfh erfj erfk erfm erhk eril erjk erkl erkm erlm))
theorem piece10766 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (eref : P.r 4 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbhklmdfej P erbh erbj erdf erdm eref erej erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhefdmlkj P erbh erbj erdf erdm eref ereh erjk erkl erlm)
    (fun ebeh => piece10764 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebdi ebef ebeh ebej ebek ebem ebfg ebfi ebgh ebgj ebhi ebij ebik erbc erbf erbh erbj erdf erdg erdh erdj erdl erdm eref erfh erfj erfk erfm erhk eril erjk erkl erkm erlm))
theorem piece10781 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_6 P
    (fun erdg => cyrbfgdmlkjh P erbf erbh erdg erdm erfg erhj erjk erkl erlm)
    (fun ebdg => fork6_9 P
    (fun ergj => cyrbhklmdfgj P erbh erbj erdf erdm erfg ergj erhk erkl erlm)
    (fun ebgj => piece10779 P ebab ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erad erbe erbf erbh erbj erdf erdh erdj erdl erdm erfg erfh erfj erfk erfm erhk eril erjk erkl erkm erlm))
theorem piece10788 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eraf : P.r 0 5) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_7 P
    (fun erah => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun ebah => fork0_3 P
    (fun erad => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebad => piece10786 P ebab ebad ebah ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebck ebcl ebcm ebde ebdi ebef ebfg ebfi ebgk ebgl ebhi ebij ebik eraf erbe erbf erbh erbj ercd erdf erdh erdj erdl erdm erfh erfj erfk erfm erhk eril erjk erkl erkm erlm))
theorem piece10792 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbhklmdfgj P erbh erbj erdf erdm erfg ergj erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfgdmlkjh P erbf erbh erdg erdm erfg erhj erjk erkl erlm)
    (fun ebdg => piece10790 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebdi ebef ebeh ebej ebek ebem ebfg ebfi ebgh ebgj ebhi ebij ebik erbe erbf erbh erbj ercd erdf erdh erdj erdl erdm erfg erfh erfj erfk erfm erhk eril erjk erkl erkm erlm))
theorem piece10800 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eraf : P.r 0 5) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_3 P
    (fun erad => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebad => fork0_7 P
    (fun erah => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun ebah => piece10798 P ebab ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik eraf erbe erbf erbh erbj erdf erdg erdh erdj erdl erdm erfh erfj erfk erfm erhk eril erjk erkl erkm erlm))
theorem piece10804 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (ercf : P.r 2 5) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbhklmdfcj P erbh erbj ercf ercj erdf erdm erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcfdmlkj P erbh erbj ercf erch erdf erdm erjk erkl erlm)
    (fun ebch => piece10802 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebdi ebef ebeh ebej ebek ebem ebfg ebfi ebgh ebgj ebhi ebij ebik erbe erbf erbh erbj ercf erdf erdg erdh erdj erdl erdm erfh erfj erfk erfm erhk eril erjk erkl erkm erlm))
theorem piece10814 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (ercf : P.r 2 5) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbhklmdfcj P erbh erbj ercf ercj erdf erdm erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcfdmlkj P erbh erbj ercf erch erdf erdm erjk erkl erlm)
    (fun ebch => piece10812 P ebab ebad ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erad erbf erbg erbh erbj ercf erdf erdh erdj erdl erdm erfh erfj erfk erfm erhk eril erjk erkl erkm erlm))
theorem piece10818 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (eref : P.r 4 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbhklmdfej P erbh erbj erdf erdm eref erej erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhefdmlkj P erbh erbj erdf erdm eref ereh erjk erkl erlm)
    (fun ebeh => piece10816 P ebab ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik erad erbf erbg erbh erbj erdf erdh erdj erdl erdm eref erfh erfj erfk erfm erhk eril erjk erkl erkm erlm))
theorem piece10826 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eraf : P.r 0 5) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_3 P
    (fun erad => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebad => fork0_7 P
    (fun erah => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun ebah => piece10824 P ebab ebad ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebfg ebfi ebgh ebgj ebhi ebij ebik eraf erbf erbg erbh erbj ercd erdf erdh erdj erdl erdm erfh erfj erfk erfm erhk eril erjk erkl erkm erlm))
theorem piece10830 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (eref : P.r 4 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbhklmdfej P erbh erbj erdf erdm eref erej erhk erkl erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbhefdmlkj P erbh erbj erdf erdm eref ereh erjk erkl erlm)
    (fun ebeh => piece10828 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebdi ebef ebeh ebej ebek ebem ebfg ebfi ebgh ebgj ebhi ebij ebik erbf erbg erbh erbj ercd erdf erdh erdj erdl erdm eref erfh erfj erfk erfm erhk eril erjk erkl erkm erlm))
theorem piece10839 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eraf : P.r 0 5) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbm : P.r 1 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_3 P
    (fun erad => cyradhjklmbf P erad eraf erbf erbm erdh erhj erjk erkl erlm)
    (fun ebad => fork0_7 P
    (fun erah => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun ebah => piece10837 P ebab ebad ebaf ebah ebaj ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebhi ebij ebik eraf erbf erbg erbh erbj erde erdf erdh erdj erdl erdm erfh erfj erfk erfm erhk eril erjk erkl erkm erlm))
theorem piece10843 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (ercf : P.r 2 5) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbhklmdfcj P erbh erbj ercf ercj erdf erdm erhk erkl erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbhcfdmlkj P erbh erbj ercf erch erdf erdm erjk erkl erlm)
    (fun ebch => piece10841 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebdi ebef ebeh ebej ebek ebem ebfg ebfi ebgh ebgj ebhi ebij ebik erbf erbg erbh erbj ercf erde erdf erdh erdj erdl erdm erfh erfj erfk erfm erhk eril erjk erkl erkm erlm))
theorem piece10869 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebik : P.b 8 10) (ebil : P.b 8 11) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (eref : P.r 4 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergh : P.r 6 7) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbfklmdhgj P erbf erbj erdh erdm erfk ergh ergj erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfjklmdgh P erbf erbh erdg erdm erfj ergh erjk erkl erlm)
    (fun ebdg => piece10867 P ebab ebad ebaf ebaj ebak ebal ebbc ebbe ebcd ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebfg ebgh ebgj ebgk ebhi ebik ebil erab erbf erbh erbj erbl ercd erdf erdh erdj erdl erdm eref erfh erfj erfk erfm ergh erhj erhk erjk erkl erkm erlm))
theorem piece10882 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (eref : P.r 4 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhi : P.r 7 8) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork5_8 P
    (fun erfi => cyrbdjklmfih P erbd erbh erdj erfi erfm erhi erjk erkl erlm)
    (fun ebfi => fork3_8 P
    (fun erdi => cyrbfjklmdih P erbf erbh erdi erdm erfj erhi erjk erkl erlm)
    (fun ebdi => piece10880 P ebab ebad ebaj ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdi ebef ebfg ebfi ebgh ebgk ebhi ebij ebik erab erbf erbh erbj erbl ercd erdf erdh erdj erdl erdm eref erfh erfj erfk erfm erhi erhj erhk erjk erkl erkm erlm))
theorem piece10908 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star7 P
    (fun erah _ => cyrabfmlkjdh P erab erah erbf erdh erdj erfm erjk erkl erlm)
    (fun _ ebbh => cybabhcdefgjik P ebab ebak ebbh ebcd ebch ebde ebef ebfg ebgj ebij ebik)
    (fun erch _ => cyrbhcdfmlkj P erbh erbj ercd erch erdf erfm erjk erkl erlm)
    (fun _ ebdh => cybabgfekijcdh P ebab ebah ebbg ebcd ebcj ebdh ebef ebek ebfg ebij ebik)
    (fun ereh _ => fork1_4 P
    (fun erbe => cyrbehdfjklm P erbe erbm erdf erdh ereh erfj erjk erkl erlm)
    (fun ebbe => piece10893 P ebab ebad ebaf ebaj ebak ebal ebbc ebbe ebcd ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebfg ebgh ebgj ebgk ebhi ebik ebil erab erbf erbh erbj erbl ercd erdf erdh erdj erdl erdm ereh erfg erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
    (fun _ ebfh => cybabgdekijcfh P ebab ebah ebbg ebcf ebcj ebde ebdg ebek ebfh ebij ebik)
    (fun ergh _ => cyrbhgfdmlkj P erbh erbj erdf erdm erfg ergh erjk erkl erlm)
    (fun erhi ebhi => fork5_8 P
    (fun erfi => cyrbdjklmfih P erbd erbh erdj erfi erfm erhi erjk erkl erlm)
    (fun ebfi => piece10902 P ebab ebad ebah ebaj ebal ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebfg ebfi ebgh ebhi ebij ebik erab erbf erbh erbj erbl ercd erdf erdh erdj erdl erdm erfg erfh erfj erfk erfm erhi erhj erhk erjk erkl erkm erlm))
    (fun _ ebhj => cybabgdekilcjh P ebab ebah ebbg ebcj ebcl ebde ebdg ebek ebhj ebik ebil)
    (fun _ ebhk => cybabgdelijckh P ebab ebah ebbg ebcj ebck ebde ebdg ebel ebhk ebij ebil)
    (fun _ ebhl => cybabgdekijclh P ebab ebah ebbg ebcj ebcl ebde ebdg ebek ebhl ebij ebik)
    (fun _ ebhm => cybabgdekijcmh P ebab ebah ebbg ebcj ebcm ebde ebdg ebek ebhm ebij ebik)
theorem piece10924 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergh : P.r 6 7) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_6 P
    (fun erdg => cyrbfjklmdgh P erbf erbh erdg erdm erfj ergh erjk erkl erlm)
    (fun ebdg => fork1_6 P
    (fun erbg => cyrbghdfjklm P erbg erbm erdf erdh erfj ergh erjk erkl erlm)
    (fun ebbg => piece10922 P ebab ebad ebah ebaj ebal ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebfg ebfi ebgh ebhi ebij ebik erab erbf erbh erbj erbl ercd erdf erdh erdj erdl erdm erfh erfi erfj erfk erfm ergh erhj erhk erjk erkl erkm erlm))
theorem piece10945 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebik : P.b 8 10) (ebil : P.b 8 11) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (ercf : P.r 2 5) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergh : P.r 6 7) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbfklmdhgj P erbf erbj erdh erdm erfk ergh ergj erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfjklmdgh P erbf erbh erdg erdm erfj ergh erjk erkl erlm)
    (fun ebdg => piece10943 P ebab ebad ebaf ebaj ebak ebal ebbc ebbe ebcd ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebfg ebgh ebgj ebgk ebhi ebik ebil erab erbf erbh erbj erbl ercf erde erdf erdh erdj erdl erdm erfh erfj erfk erfm ergh erhj erhk erjk erkl erkm erlm))
theorem piece10949 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (ercf : P.r 2 5) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhi : P.r 7 8) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork5_8 P
    (fun erfi => cyrbdjklmfih P erbd erbh erdj erfi erfm erhi erjk erkl erlm)
    (fun ebfi => fork3_8 P
    (fun erdi => cyrbfjklmdih P erbf erbh erdi erdm erfj erhi erjk erkl erlm)
    (fun ebdi => piece10947 P ebab ebad ebaj ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdi ebef ebfg ebfi ebgh ebgk ebhi ebij ebik erab erbf erbh erbj erbl ercf erde erdf erdh erdj erdl erdm erfh erfj erfk erfm erhi erhj erhk erjk erkl erkm erlm))
theorem piece10965 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star7 P
    (fun erah _ => cyrabfmlkjdh P erab erah erbf erdh erdj erfm erjk erkl erlm)
    (fun _ ebbh => cybafgjikedcbh P ebaf ebah ebbc ebbh ebcd ebde ebek ebfg ebgj ebij ebik)
    (fun erch ebch => fork2_9 P
    (fun ercj => cyrbfklmdhcj P erbf erbj erch ercj erdh erdm erfk erkl erlm)
    (fun ebcj => piece10955 P ebab ebad ebaf ebaj ebak ebal ebbc ebbe ebcd ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebfg ebgh ebgj ebgk ebhi ebik ebil erab erbf erbh erbj erbl erch erde erdf erdh erdj erdl erdm erfg erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
    (fun _ ebdh => cybafgjikebcdh P ebaf ebah ebbc ebbe ebcd ebdh ebek ebfg ebgj ebij ebik)
    (fun ereh _ => cyrbhedfmlkj P erbh erbj erde erdf ereh erfm erjk erkl erlm)
    (fun _ ebfh => cybafhebcdgjik P ebaf ebak ebbc ebbe ebcd ebdg ebeh ebfh ebgj ebij ebik)
    (fun ergh _ => cyrbhgfdmlkj P erbh erbj erdf erdm erfg ergh erjk erkl erlm)
    (fun erhi ebhi => fork5_8 P
    (fun erfi => cyrbdjklmfih P erbd erbh erdj erfi erfm erhi erjk erkl erlm)
    (fun ebfi => piece10962 P ebab ebad ebaf ebah ebaj ebal ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebhi ebij ebik erab erbf erbh erbj erbl erde erdf erdh erdj erdl erdm erfg erfh erfj erfk erfm erhi erhj erhk erjk erkl erkm erlm))
    (fun _ ebhj => cybabcdgkilejh P ebab ebah ebbc ebcd ebdg ebej ebel ebgk ebhj ebik ebil)
    (fun _ ebhk => cybadgjilebckh P ebad ebah ebbc ebbe ebck ebdg ebel ebgj ebhk ebij ebil)
    (fun _ ebhl => cybadgjikebclh P ebad ebah ebbc ebbe ebcl ebdg ebek ebgj ebhl ebij ebik)
    (fun _ ebhm => cybadgjikebcmh P ebad ebah ebbc ebbe ebcm ebdg ebek ebgj ebhm ebij ebik)
theorem piece10973 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erch : P.r 2 7) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_5 P
    (fun ercf => cyrbhcfdjklm P erbh erbm ercf erch erdf erdj erjk erkl erlm)
    (fun ebcf => fork2_9 P
    (fun ercj => cyrbfklmdhcj P erbf erbj erch ercj erdh erdm erfk erkl erlm)
    (fun ebcj => piece10971 P ebab ebad ebaj ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdi ebef ebfg ebfi ebgh ebgk ebhi ebij ebik erab erbf erbh erbj erbl erch erde erdf erdh erdj erdl erdm erfh erfi erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece10994 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercf : P.r 2 5) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star7 P
    (fun erah _ => cyrabfmlkjdh P erab erah erbf erdh erdj erfm erjk erkl erlm)
    (fun _ ebbh => cybabhcdefgjik P ebab ebak ebbh ebcd ebch ebde ebef ebfg ebgj ebij ebik)
    (fun erch _ => cyrbhcfdmlkj P erbh erbj ercf erch erdf erdm erjk erkl erlm)
    (fun _ ebdh => cybabgfekijcdh P ebab ebah ebbg ebcd ebcj ebdh ebef ebek ebfg ebij ebik)
    (fun ereh _ => fork1_4 P
    (fun erbe => cyrbehdfjklm P erbe erbm erdf erdh ereh erfj erjk erkl erlm)
    (fun ebbe => piece10989 P ebab ebad ebaf ebaj ebak ebal ebbc ebbe ebcd ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebfg ebgh ebgj ebgk ebhi ebik ebil erab erbf erbh erbj erbl ercf erdf erdg erdh erdj erdl erdm ereh erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
    (fun _ ebfh => cybabgdekijcfh P ebab ebah ebbg ebcf ebcj ebde ebdg ebek ebfh ebij ebik)
    (fun ergh _ => cyrbhgdfmlkj P erbh erbj erdf erdg erfm ergh erjk erkl erlm)
    (fun erhi ebhi => fork5_8 P
    (fun erfi => cyrbdjklmfih P erbd erbh erdj erfi erfm erhi erjk erkl erlm)
    (fun ebfi => piece10992 P ebab ebad ebah ebaj ebal ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebfg ebfi ebgh ebhi ebij ebik erab erbf erbh erbj erbl ercf erdf erdg erdh erdj erdl erdm erfh erfj erfk erfm erhi erhj erhk erjk erkl erkm erlm))
    (fun _ ebhj => cybabgdekilcjh P ebab ebah ebbg ebcj ebcl ebde ebdg ebek ebhj ebik ebil)
    (fun _ ebhk => cybabgdelijckh P ebab ebah ebbg ebcj ebck ebde ebdg ebel ebhk ebij ebil)
    (fun _ ebhl => cybabgdekijclh P ebab ebah ebbg ebcj ebcl ebde ebdg ebek ebhl ebij ebik)
    (fun _ ebhm => cybabgdekijcmh P ebab ebah ebbg ebcj ebcm ebde ebdg ebek ebhm ebij ebik)
theorem piece11003 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erab : P.r 0 1) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (eref : P.r 4 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star7 P
    (fun erah _ => cyrabfmlkjdh P erab erah erbf erdh erdj erfm erjk erkl erlm)
    (fun _ ebbh => cybafgjikedcbh P ebaf ebah ebbc ebbh ebcd ebde ebek ebfg ebgj ebij ebik)
    (fun erch ebch => fork2_9 P
    (fun ercj => cyrbfklmdhcj P erbf erbj erch ercj erdh erdm erfk erkl erlm)
    (fun ebcj => piece10998 P ebab ebad ebaf ebaj ebak ebal ebbc ebbe ebcd ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebfg ebgh ebgj ebgk ebhi ebik ebil erab erbf erbh erbj erbl erch erdf erdg erdh erdj erdl erdm eref erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
    (fun _ ebdh => cybafgjikebcdh P ebaf ebah ebbc ebbe ebcd ebdh ebek ebfg ebgj ebij ebik)
    (fun ereh _ => cyrbhefdmlkj P erbh erbj erdf erdm eref ereh erjk erkl erlm)
    (fun _ ebfh => cybafhebcdgjik P ebaf ebak ebbc ebbe ebcd ebdg ebeh ebfh ebgj ebij ebik)
    (fun ergh _ => cyrbhgdfmlkj P erbh erbj erdf erdg erfm ergh erjk erkl erlm)
    (fun erhi ebhi => fork5_8 P
    (fun erfi => cyrbdjklmfih P erbd erbh erdj erfi erfm erhi erjk erkl erlm)
    (fun ebfi => piece11001 P ebab ebad ebaf ebah ebaj ebal ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebhi ebij ebik erab erbf erbh erbj erbl erdf erdg erdh erdj erdl erdm eref erfh erfj erfk erfm erhi erhj erhk erjk erkl erkm erlm))
    (fun _ ebhj => cybabcdgkilejh P ebab ebah ebbc ebcd ebdg ebej ebel ebgk ebhj ebik ebil)
    (fun _ ebhk => cybadgjilebckh P ebad ebah ebbc ebbe ebck ebdg ebel ebgj ebhk ebij ebil)
    (fun _ ebhl => cybadgjikebclh P ebad ebah ebbc ebbe ebcl ebdg ebek ebgj ebhl ebij ebik)
    (fun _ ebhm => cybadgjikebcmh P ebad ebah ebbc ebbe ebcm ebdg ebek ebgj ebhm ebij ebik)
theorem piece11011 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erch : P.r 2 7) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_5 P
    (fun ercf => cyrbhcfdjklm P erbh erbm ercf erch erdf erdj erjk erkl erlm)
    (fun ebcf => fork2_9 P
    (fun ercj => cyrbfklmdhcj P erbf erbj erch ercj erdh erdm erfk erkl erlm)
    (fun ebcj => piece11009 P ebab ebad ebah ebaj ebal ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebfg ebfi ebgh ebhi ebij ebik erab erbf erbh erbj erbl erch erdf erdg erdh erdj erdl erdm erfh erfi erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece11015 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (ereh : P.r 4 7) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_4 P
    (fun erbe => cyrbehdfjklm P erbe erbm erdf erdh ereh erfj erjk erkl erlm)
    (fun ebbe => fork4_9 P
    (fun erej => cyrbfklmdhej P erbf erbj erdh erdm ereh erej erfk erkl erlm)
    (fun ebej => piece11013 P ebab ebad ebaf ebah ebaj ebal ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebhi ebij ebik erab erbf erbh erbj erbl erdf erdg erdh erdj erdl erdm ereh erfh erfi erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece11030 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercf : P.r 2 5) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergh : P.r 6 7) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_6 P
    (fun erdg => cyrbfjklmdgh P erbf erbh erdg erdm erfj ergh erjk erkl erlm)
    (fun ebdg => fork1_6 P
    (fun erbg => cyrbghdfjklm P erbg erbm erdf erdh erfj ergh erjk erkl erlm)
    (fun ebbg => piece11028 P ebab ebad ebah ebaj ebal ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebfg ebfi ebgh ebhi ebij ebik erab erbf erbh erbj erbl ercf erdf erdh erdi erdj erdl erdm erfh erfj erfk erfm ergh erhj erhk erjk erkl erkm erlm))
theorem piece11038 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erch : P.r 2 7) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (eref : P.r 4 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_5 P
    (fun ercf => cyrbhcfdjklm P erbh erbm ercf erch erdf erdj erjk erkl erlm)
    (fun ebcf => fork2_9 P
    (fun ercj => cyrbfklmdhcj P erbf erbj erch ercj erdh erdm erfk erkl erlm)
    (fun ebcj => piece11036 P ebab ebad ebaj ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdi ebef ebfg ebfi ebgh ebgk ebhi ebij ebik erab erbf erbh erbj erbl erch erdf erdh erdi erdj erdl erdm eref erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece11049 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erch : P.r 2 7) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_5 P
    (fun ercf => cyrbhcfdjklm P erbh erbm ercf erch erdf erdj erjk erkl erlm)
    (fun ebcf => fork2_9 P
    (fun ercj => cyrbfklmdhcj P erbf erbj erch ercj erdh erdm erfk erkl erlm)
    (fun ebcj => piece11047 P ebab ebad ebah ebaj ebal ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebfg ebfi ebgh ebhi ebij ebik erab erbf erbh erbj erbl erch erdf erdh erdi erdj erdl erdm erfg erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece11053 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (ereh : P.r 4 7) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_4 P
    (fun erbe => cyrbehdfjklm P erbe erbm erdf erdh ereh erfj erjk erkl erlm)
    (fun ebbe => fork4_9 P
    (fun erej => cyrbfklmdhej P erbf erbj erdh erdm ereh erej erfk erkl erlm)
    (fun ebej => piece11051 P ebab ebad ebaf ebah ebaj ebal ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebhi ebij ebik erab erbf erbh erbj erbl erdf erdh erdi erdj erdl erdm ereh erfg erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece11075 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebik : P.b 8 10) (ebil : P.b 8 11) (erad : P.r 0 3) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (eref : P.r 4 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergh : P.r 6 7) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbfklmdhgj P erbf erbj erdh erdm erfk ergh ergj erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfjklmdgh P erbf erbh erdg erdm erfj ergh erjk erkl erlm)
    (fun ebdg => piece11073 P ebab ebad ebaf ebaj ebak ebal ebbc ebbe ebcd ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebfg ebgh ebgj ebgk ebhi ebik ebil erad erbc erbf erbh erbj erbl erdf erdh erdj erdl erdm eref erfh erfj erfk erfm ergh erhj erhk erjk erkl erkm erlm))
theorem piece11079 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (eref : P.r 4 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhi : P.r 7 8) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork5_8 P
    (fun erfi => cyrbdjklmfih P erbd erbh erdj erfi erfm erhi erjk erkl erlm)
    (fun ebfi => fork3_8 P
    (fun erdi => cyrbfjklmdih P erbf erbh erdi erdm erfj erhi erjk erkl erlm)
    (fun ebdi => piece11077 P ebab ebad ebaj ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdi ebef ebfg ebfi ebgh ebgk ebhi ebij ebik erad erbc erbf erbh erbj erbl erdf erdh erdj erdl erdm eref erfh erfj erfk erfm erhi erhj erhk erjk erkl erkm erlm))
theorem piece11089 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erad : P.r 0 3) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star7 P
    (fun erah _ => cyradfmlkjbh P erad erah erbh erbj erdf erfm erjk erkl erlm)
    (fun _ ebbh => cybabhcdefgjik P ebab ebak ebbh ebcd ebch ebde ebef ebfg ebgj ebij ebik)
    (fun erch _ => cyrbchdjklmf P erbc erbf erch erdh erdj erfm erjk erkl erlm)
    (fun _ ebdh => cybabgfekijcdh P ebab ebah ebbg ebcd ebcj ebdh ebef ebek ebfg ebij ebik)
    (fun ereh _ => fork1_4 P
    (fun erbe => cyrbehdfjklm P erbe erbm erdf erdh ereh erfj erjk erkl erlm)
    (fun ebbe => piece11084 P ebab ebad ebaf ebaj ebak ebal ebbc ebbe ebcd ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebfg ebgh ebgj ebgk ebhi ebik ebil erad erbc erbf erbh erbj erbl erdf erdh erdj erdl erdm ereh erfg erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
    (fun _ ebfh => cybabgdekijcfh P ebab ebah ebbg ebcf ebcj ebde ebdg ebek ebfh ebij ebik)
    (fun ergh _ => cyrbhgfdmlkj P erbh erbj erdf erdm erfg ergh erjk erkl erlm)
    (fun erhi ebhi => fork5_8 P
    (fun erfi => cyrbdjklmfih P erbd erbh erdj erfi erfm erhi erjk erkl erlm)
    (fun ebfi => piece11087 P ebab ebad ebah ebaj ebal ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebfg ebfi ebgh ebhi ebij ebik erad erbc erbf erbh erbj erbl erdf erdh erdj erdl erdm erfg erfh erfj erfk erfm erhi erhj erhk erjk erkl erkm erlm))
    (fun _ ebhj => cybabgdekilcjh P ebab ebah ebbg ebcj ebcl ebde ebdg ebek ebhj ebik ebil)
    (fun _ ebhk => cybabgdelijckh P ebab ebah ebbg ebcj ebck ebde ebdg ebel ebhk ebij ebil)
    (fun _ ebhl => cybabgdekijclh P ebab ebah ebbg ebcj ebcl ebde ebdg ebek ebhl ebij ebik)
    (fun _ ebhm => cybabgdekijcmh P ebab ebah ebbg ebcj ebcm ebde ebdg ebek ebhm ebij ebik)
theorem piece11099 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergh : P.r 6 7) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_6 P
    (fun erdg => cyrbfjklmdgh P erbf erbh erdg erdm erfj ergh erjk erkl erlm)
    (fun ebdg => fork1_6 P
    (fun erbg => cyrbghdfjklm P erbg erbm erdf erdh erfj ergh erjk erkl erlm)
    (fun ebbg => piece11097 P ebab ebad ebah ebaj ebal ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebfg ebfi ebgh ebhi ebij ebik erad erbc erbf erbh erbj erbl erdf erdh erdj erdl erdm erfh erfi erfj erfk erfm ergh erhj erhk erjk erkl erkm erlm))
theorem piece11110 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebik : P.b 8 10) (ebil : P.b 8 11) (eraf : P.r 0 5) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergh : P.r 6 7) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbfklmdhgj P erbf erbj erdh erdm erfk ergh ergj erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfjklmdgh P erbf erbh erdg erdm erfj ergh erjk erkl erlm)
    (fun ebdg => piece11108 P ebab ebad ebaf ebaj ebak ebal ebbc ebbe ebcd ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebfg ebgh ebgj ebgk ebhi ebik ebil eraf erbc erbf erbh erbj erbl erde erdf erdh erdj erdl erdm erfh erfj erfk erfm ergh erhj erhk erjk erkl erkm erlm))
theorem piece11114 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eraf : P.r 0 5) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhi : P.r 7 8) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork5_8 P
    (fun erfi => cyrbdjklmfih P erbd erbh erdj erfi erfm erhi erjk erkl erlm)
    (fun ebfi => fork3_8 P
    (fun erdi => cyrbfjklmdih P erbf erbh erdi erdm erfj erhi erjk erkl erlm)
    (fun ebdi => piece11112 P ebab ebad ebaj ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdi ebef ebfg ebfi ebgh ebgk ebhi ebij ebik eraf erbc erbf erbh erbj erbl erde erdf erdh erdj erdl erdm erfh erfj erfk erfm erhi erhj erhk erjk erkl erkm erlm))
theorem piece11124 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebik : P.b 8 10) (ebil : P.b 8 11) (erah : P.r 0 7) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyrafdjklmbh P eraf erah erbh erbm erdf erdj erjk erkl erlm)
    (fun ebaf => fork0_3 P
    (fun erad => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebad => piece11122 P ebab ebad ebaf ebaj ebak ebal ebbc ebbe ebcd ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebfg ebgh ebgj ebgk ebhi ebik ebil erah erbc erbf erbh erbj erbl erde erdf erdh erdj erdl erdm erfg erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece11151 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star7 P
    (fun erah _ => fork0_3 P
    (fun erad => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebad => piece11144 P ebab ebad ebaj ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdi ebef ebfg ebfi ebgh ebgk ebhi ebij ebik erah erbc erbf erbh erbj erbl erde erdf erdh erdj erdl erdm erfh erfi erfj erfk erfm erhj erhk erjk erkl erkm erlm))
    (fun _ ebbh => cybabhcdifgkej P ebab ebaj ebbh ebcd ebch ebdi ebej ebek ebfg ebfi ebgk)
    (fun erch _ => cyrbchdjklmf P erbc erbf erch erdh erdj erfm erjk erkl erlm)
    (fun _ ebdh => cybabehdckgfij P ebab ebaj ebbe ebcd ebck ebdh ebeh ebfg ebfi ebgk ebij)
    (fun ereh _ => cyrbhedfmlkj P erbh erbj erde erdf ereh erfm erjk erkl erlm)
    (fun _ ebfh => cybabchfelgkij P ebab ebaj ebbc ebch ebef ebel ebfh ebgk ebgl ebij ebik)
    (fun ergh ebgh => fork3_6 P
    (fun erdg => cyrbfjklmdgh P erbf erbh erdg erdm erfj ergh erjk erkl erlm)
    (fun ebdg => piece11149 P ebab ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebef ebeh ebej ebek ebel ebem ebfg ebfi ebgh ebhi ebij ebik erbc erbf erbh erbj erbl erde erdf erdh erdj erdl erdm erfh erfi erfj erfk erfm ergh erhj erhk erjk erkl erkm erlm))
    (fun erhi _ => cyrbhifdmlkj P erbh erbj erdf erdm erfi erhi erjk erkl erlm)
    (fun _ ebhj => cybabekgfidchj P ebab ebaj ebbe ebcd ebch ebdi ebek ebfg ebfi ebgk ebhj)
    (fun _ ebhk => cybabelgfidchk P ebab ebak ebbe ebcd ebch ebdi ebel ebfg ebfi ebgl ebhk)
    (fun _ ebhl => cybabekgfidchl P ebab ebal ebbe ebcd ebch ebdi ebek ebfg ebfi ebgk ebhl)
    (fun _ ebhm => cybabekgfidchm P ebab ebam ebbe ebcd ebch ebdi ebek ebfg ebfi ebgk ebhm)
theorem piece11168 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eraf : P.r 0 5) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star7 P
    (fun erah _ => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun _ ebbh => cybabhcdefgjik P ebab ebak ebbh ebcd ebch ebde ebef ebfg ebgj ebij ebik)
    (fun erch _ => cyrbchdjklmf P erbc erbf erch erdh erdj erfm erjk erkl erlm)
    (fun _ ebdh => cybabgfekijcdh P ebab ebah ebbg ebcd ebcj ebdh ebef ebek ebfg ebij ebik)
    (fun ereh _ => fork1_4 P
    (fun erbe => cyrbehdfjklm P erbe erbm erdf erdh ereh erfj erjk erkl erlm)
    (fun ebbe => piece11163 P ebab ebad ebaf ebaj ebak ebal ebbc ebbe ebcd ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebfg ebgh ebgj ebgk ebhi ebik ebil eraf erbc erbf erbh erbj erbl erdf erdg erdh erdj erdl erdm ereh erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
    (fun _ ebfh => cybabgdekijcfh P ebab ebah ebbg ebcf ebcj ebde ebdg ebek ebfh ebij ebik)
    (fun ergh _ => cyrbhgdfmlkj P erbh erbj erdf erdg erfm ergh erjk erkl erlm)
    (fun erhi ebhi => fork5_8 P
    (fun erfi => cyrbdjklmfih P erbd erbh erdj erfi erfm erhi erjk erkl erlm)
    (fun ebfi => piece11166 P ebab ebad ebah ebaj ebal ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebfg ebfi ebgh ebhi ebij ebik eraf erbc erbf erbh erbj erbl erdf erdg erdh erdj erdl erdm erfh erfj erfk erfm erhi erhj erhk erjk erkl erkm erlm))
    (fun _ ebhj => cybabgdekilcjh P ebab ebah ebbg ebcj ebcl ebde ebdg ebek ebhj ebik ebil)
    (fun _ ebhk => cybabgdelijckh P ebab ebah ebbg ebcj ebck ebde ebdg ebel ebhk ebij ebil)
    (fun _ ebhl => cybabgdekijclh P ebab ebah ebbg ebcj ebcl ebde ebdg ebek ebhl ebij ebik)
    (fun _ ebhm => cybabgdekijcmh P ebab ebah ebbg ebcj ebcm ebde ebdg ebek ebhm ebij ebik)
theorem piece11174 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebik : P.b 8 10) (ebil : P.b 8 11) (erah : P.r 0 7) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (eref : P.r 4 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyrafdjklmbh P eraf erah erbh erbm erdf erdj erjk erkl erlm)
    (fun ebaf => fork0_3 P
    (fun erad => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebad => piece11172 P ebab ebad ebaf ebaj ebak ebal ebbc ebbe ebcd ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebfg ebgh ebgj ebgk ebhi ebik ebil erah erbc erbf erbh erbj erbl erdf erdg erdh erdj erdl erdm eref erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece11190 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (ereh : P.r 4 7) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_4 P
    (fun erbe => cyrbehdfjklm P erbe erbm erdf erdh ereh erfj erjk erkl erlm)
    (fun ebbe => fork4_9 P
    (fun erej => cyrbfklmdhej P erbf erbj erdh erdm ereh erej erfk erkl erlm)
    (fun ebej => piece11188 P ebab ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebef ebeh ebej ebek ebel ebem ebfg ebfi ebgh ebhi ebij ebik erbc erbf erbh erbj erbl erdf erdg erdh erdj erdl erdm ereh erfh erfi erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece11206 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eraf : P.r 0 5) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergh : P.r 6 7) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_6 P
    (fun erdg => cyrbfjklmdgh P erbf erbh erdg erdm erfj ergh erjk erkl erlm)
    (fun ebdg => fork1_6 P
    (fun erbg => cyrbghdfjklm P erbg erbm erdf erdh erfj ergh erjk erkl erlm)
    (fun ebbg => piece11204 P ebab ebad ebah ebaj ebal ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebfg ebfi ebgh ebhi ebij ebik eraf erbc erbf erbh erbj erbl erdf erdh erdi erdj erdl erdm erfh erfj erfk erfm ergh erhj erhk erjk erkl erkm erlm))
theorem piece11216 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (eref : P.r 4 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star7 P
    (fun erah _ => fork0_3 P
    (fun erad => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebad => piece11211 P ebab ebad ebaj ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdi ebef ebfg ebfi ebgh ebgk ebhi ebij ebik erah erbc erbf erbh erbj erbl erdf erdh erdi erdj erdl erdm eref erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
    (fun _ ebbh => cybabhcdifgkej P ebab ebaj ebbh ebcd ebch ebdi ebej ebek ebfg ebfi ebgk)
    (fun erch _ => cyrbchdjklmf P erbc erbf erch erdh erdj erfm erjk erkl erlm)
    (fun _ ebdh => cybabehdckgfij P ebab ebaj ebbe ebcd ebck ebdh ebeh ebfg ebfi ebgk ebij)
    (fun ereh _ => cyrbhefdmlkj P erbh erbj erdf erdm eref ereh erjk erkl erlm)
    (fun _ ebfh => cybabchfelgkij P ebab ebaj ebbc ebch ebef ebel ebfh ebgk ebgl ebij ebik)
    (fun ergh ebgh => fork3_6 P
    (fun erdg => cyrbfjklmdgh P erbf erbh erdg erdm erfj ergh erjk erkl erlm)
    (fun ebdg => piece11214 P ebab ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebef ebeh ebej ebek ebel ebem ebfg ebfi ebgh ebhi ebij ebik erbc erbf erbh erbj erbl erdf erdh erdi erdj erdl erdm eref erfh erfj erfk erfm ergh erhj erhk erjk erkl erkm erlm))
    (fun erhi _ => cyrbhidfmlkj P erbh erbj erdf erdi erfm erhi erjk erkl erlm)
    (fun _ ebhj => cybabekgfidchj P ebab ebaj ebbe ebcd ebch ebdi ebek ebfg ebfi ebgk ebhj)
    (fun _ ebhk => cybabelgfidchk P ebab ebak ebbe ebcd ebch ebdi ebel ebfg ebfi ebgl ebhk)
    (fun _ ebhl => cybabekgfidchl P ebab ebal ebbe ebcd ebch ebdi ebek ebfg ebfi ebgk ebhl)
    (fun _ ebhm => cybabekgfidchm P ebab ebam ebbe ebcd ebch ebdi ebek ebfg ebfi ebgk ebhm)
theorem piece11226 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbc : P.r 1 2) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (ereh : P.r 4 7) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_4 P
    (fun erbe => cyrbehdfjklm P erbe erbm erdf erdh ereh erfj erjk erkl erlm)
    (fun ebbe => fork4_9 P
    (fun erej => cyrbfklmdhej P erbf erbj erdh erdm ereh erej erfk erkl erlm)
    (fun ebej => piece11224 P ebab ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebef ebeh ebej ebek ebel ebem ebfg ebfi ebgh ebhi ebij ebik erbc erbf erbh erbj erbl erdf erdh erdi erdj erdl erdm ereh erfg erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece11248 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebik : P.b 8 10) (ebil : P.b 8 11) (erad : P.r 0 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (ercf : P.r 2 5) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergh : P.r 6 7) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbfklmdhgj P erbf erbj erdh erdm erfk ergh ergj erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfjklmdgh P erbf erbh erdg erdm erfj ergh erjk erkl erlm)
    (fun ebdg => piece11246 P ebab ebad ebaf ebaj ebak ebal ebbc ebbe ebcd ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebfg ebgh ebgj ebgk ebhi ebik ebil erad erbe erbf erbh erbj erbl ercf erdf erdh erdj erdl erdm erfh erfj erfk erfm ergh erhj erhk erjk erkl erkm erlm))
theorem piece11252 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (ercf : P.r 2 5) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhi : P.r 7 8) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork5_8 P
    (fun erfi => cyrbdjklmfih P erbd erbh erdj erfi erfm erhi erjk erkl erlm)
    (fun ebfi => fork3_8 P
    (fun erdi => cyrbfjklmdih P erbf erbh erdi erdm erfj erhi erjk erkl erlm)
    (fun ebdi => piece11250 P ebab ebad ebaj ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdi ebef ebfg ebfi ebgh ebgk ebhi ebij ebik erad erbe erbf erbh erbj erbl ercf erdf erdh erdj erdl erdm erfh erfj erfk erfm erhi erhj erhk erjk erkl erkm erlm))
theorem piece11262 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erad : P.r 0 3) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star7 P
    (fun erah _ => cyradfmlkjbh P erad erah erbh erbj erdf erfm erjk erkl erlm)
    (fun _ ebbh => cybafgjikedcbh P ebaf ebah ebbc ebbh ebcd ebde ebek ebfg ebgj ebij ebik)
    (fun erch ebch => fork2_9 P
    (fun ercj => cyrbfklmdhcj P erbf erbj erch ercj erdh erdm erfk erkl erlm)
    (fun ebcj => piece11257 P ebab ebad ebaf ebaj ebak ebal ebbc ebbe ebcd ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebfg ebgh ebgj ebgk ebhi ebik ebil erad erbe erbf erbh erbj erbl erch erdf erdh erdj erdl erdm erfg erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
    (fun _ ebdh => cybafgjikebcdh P ebaf ebah ebbc ebbe ebcd ebdh ebek ebfg ebgj ebij ebik)
    (fun ereh _ => cyrbehdjklmf P erbe erbf erdh erdj ereh erfm erjk erkl erlm)
    (fun _ ebfh => cybafhebcdgjik P ebaf ebak ebbc ebbe ebcd ebdg ebeh ebfh ebgj ebij ebik)
    (fun ergh _ => cyrbhgfdmlkj P erbh erbj erdf erdm erfg ergh erjk erkl erlm)
    (fun erhi ebhi => fork5_8 P
    (fun erfi => cyrbdjklmfih P erbd erbh erdj erfi erfm erhi erjk erkl erlm)
    (fun ebfi => piece11260 P ebab ebad ebaf ebah ebaj ebal ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebhi ebij ebik erad erbe erbf erbh erbj erbl erdf erdh erdj erdl erdm erfg erfh erfj erfk erfm erhi erhj erhk erjk erkl erkm erlm))
    (fun _ ebhj => cybabcdgkilejh P ebab ebah ebbc ebcd ebdg ebej ebel ebgk ebhj ebik ebil)
    (fun _ ebhk => cybadgjilebckh P ebad ebah ebbc ebbe ebck ebdg ebel ebgj ebhk ebij ebil)
    (fun _ ebhl => cybadgjikebclh P ebad ebah ebbc ebbe ebcl ebdg ebek ebgj ebhl ebij ebik)
    (fun _ ebhm => cybadgjikebcmh P ebad ebah ebbc ebbe ebcm ebdg ebek ebgj ebhm ebij ebik)
theorem piece11268 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erch : P.r 2 7) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_5 P
    (fun ercf => cyrbhcfdjklm P erbh erbm ercf erch erdf erdj erjk erkl erlm)
    (fun ebcf => fork2_9 P
    (fun ercj => cyrbfklmdhcj P erbf erbj erch ercj erdh erdm erfk erkl erlm)
    (fun ebcj => piece11266 P ebab ebad ebaj ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdi ebef ebfg ebfi ebgh ebgk ebhi ebij ebik erad erbe erbf erbh erbj erbl erch erdf erdh erdj erdl erdm erfh erfi erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece11280 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebik : P.b 8 10) (ebil : P.b 8 11) (eraf : P.r 0 5) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergh : P.r 6 7) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_9 P
    (fun ergj => cyrbfklmdhgj P erbf erbj erdh erdm erfk ergh ergj erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfjklmdgh P erbf erbh erdg erdm erfj ergh erjk erkl erlm)
    (fun ebdg => piece11278 P ebab ebad ebaf ebaj ebak ebal ebbc ebbe ebcd ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebfg ebgh ebgj ebgk ebhi ebik ebil eraf erbe erbf erbh erbj erbl ercd erdf erdh erdj erdl erdm erfh erfj erfk erfm ergh erhj erhk erjk erkl erkm erlm))
theorem piece11284 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eraf : P.r 0 5) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhi : P.r 7 8) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork5_8 P
    (fun erfi => cyrbdjklmfih P erbd erbh erdj erfi erfm erhi erjk erkl erlm)
    (fun ebfi => fork3_8 P
    (fun erdi => cyrbfjklmdih P erbf erbh erdi erdm erfj erhi erjk erkl erlm)
    (fun ebdi => piece11282 P ebab ebad ebaj ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdi ebef ebfg ebfi ebgh ebgk ebhi ebij ebik eraf erbe erbf erbh erbj erbl ercd erdf erdh erdj erdl erdm erfh erfj erfk erfm erhi erhj erhk erjk erkl erkm erlm))
theorem piece11291 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebik : P.b 8 10) (ebil : P.b 8 11) (erah : P.r 0 7) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyrafdjklmbh P eraf erah erbh erbm erdf erdj erjk erkl erlm)
    (fun ebaf => fork0_3 P
    (fun erad => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebad => piece11289 P ebab ebad ebaf ebaj ebak ebal ebbc ebbe ebcd ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebfg ebgh ebgj ebgk ebhi ebik ebil erah erbe erbf erbh erbj erbl ercd erdf erdh erdj erdl erdm erfg erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece11304 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star7 P
    (fun erah _ => fork0_3 P
    (fun erad => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebad => piece11299 P ebab ebad ebaj ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdi ebef ebfg ebfi ebgh ebgk ebhi ebij ebik erah erbe erbf erbh erbj erbl ercd erdf erdh erdj erdl erdm erfh erfi erfj erfk erfm erhj erhk erjk erkl erkm erlm))
    (fun _ ebbh => cybabhcdifgkej P ebab ebaj ebbh ebcd ebch ebdi ebej ebek ebfg ebfi ebgk)
    (fun erch _ => cyrbhcdfmlkj P erbh erbj ercd erch erdf erfm erjk erkl erlm)
    (fun _ ebdh => cybabehdckgfij P ebab ebaj ebbe ebcd ebck ebdh ebeh ebfg ebfi ebgk ebij)
    (fun ereh _ => cyrbehdjklmf P erbe erbf erdh erdj ereh erfm erjk erkl erlm)
    (fun _ ebfh => cybabchfelgkij P ebab ebaj ebbc ebch ebef ebel ebfh ebgk ebgl ebij ebik)
    (fun ergh ebgh => fork3_6 P
    (fun erdg => cyrbfjklmdgh P erbf erbh erdg erdm erfj ergh erjk erkl erlm)
    (fun ebdg => piece11302 P ebab ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebef ebeh ebej ebek ebel ebem ebfg ebfi ebgh ebhi ebij ebik erbe erbf erbh erbj erbl ercd erdf erdh erdj erdl erdm erfh erfi erfj erfk erfm ergh erhj erhk erjk erkl erkm erlm))
    (fun erhi _ => cyrbhifdmlkj P erbh erbj erdf erdm erfi erhi erjk erkl erlm)
    (fun _ ebhj => cybabekgfidchj P ebab ebaj ebbe ebcd ebch ebdi ebek ebfg ebfi ebgk ebhj)
    (fun _ ebhk => cybabelgfidchk P ebab ebak ebbe ebcd ebch ebdi ebel ebfg ebfi ebgl ebhk)
    (fun _ ebhl => cybabekgfidchl P ebab ebal ebbe ebcd ebch ebdi ebek ebfg ebfi ebgk ebhl)
    (fun _ ebhm => cybabekgfidchm P ebab ebam ebbe ebcd ebch ebdi ebek ebfg ebfi ebgk ebhm)
theorem piece11316 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eraf : P.r 0 5) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star7 P
    (fun erah _ => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun _ ebbh => cybafgjikedcbh P ebaf ebah ebbc ebbh ebcd ebde ebek ebfg ebgj ebij ebik)
    (fun erch ebch => fork2_9 P
    (fun ercj => cyrbfklmdhcj P erbf erbj erch ercj erdh erdm erfk erkl erlm)
    (fun ebcj => piece11311 P ebab ebad ebaf ebaj ebak ebal ebbc ebbe ebcd ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebfg ebgh ebgj ebgk ebhi ebik ebil eraf erbe erbf erbh erbj erbl erch erdf erdg erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
    (fun _ ebdh => cybafgjikebcdh P ebaf ebah ebbc ebbe ebcd ebdh ebek ebfg ebgj ebij ebik)
    (fun ereh _ => cyrbehdjklmf P erbe erbf erdh erdj ereh erfm erjk erkl erlm)
    (fun _ ebfh => cybafhebcdgjik P ebaf ebak ebbc ebbe ebcd ebdg ebeh ebfh ebgj ebij ebik)
    (fun ergh _ => cyrbhgdfmlkj P erbh erbj erdf erdg erfm ergh erjk erkl erlm)
    (fun erhi ebhi => fork5_8 P
    (fun erfi => cyrbdjklmfih P erbd erbh erdj erfi erfm erhi erjk erkl erlm)
    (fun ebfi => piece11314 P ebab ebad ebaf ebah ebaj ebal ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebhi ebij ebik eraf erbe erbf erbh erbj erbl erdf erdg erdh erdj erdl erdm erfh erfj erfk erfm erhi erhj erhk erjk erkl erkm erlm))
    (fun _ ebhj => cybabcdgkilejh P ebab ebah ebbc ebcd ebdg ebej ebel ebgk ebhj ebik ebil)
    (fun _ ebhk => cybadgjilebckh P ebad ebah ebbc ebbe ebck ebdg ebel ebgj ebhk ebij ebil)
    (fun _ ebhl => cybadgjikebclh P ebad ebah ebbc ebbe ebcl ebdg ebek ebgj ebhl ebij ebik)
    (fun _ ebhm => cybadgjikebcmh P ebad ebah ebbc ebbe ebcm ebdg ebek ebgj ebhm ebij ebik)
theorem piece11322 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebik : P.b 8 10) (ebil : P.b 8 11) (erah : P.r 0 7) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercf : P.r 2 5) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyrafdjklmbh P eraf erah erbh erbm erdf erdj erjk erkl erlm)
    (fun ebaf => fork0_3 P
    (fun erad => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebad => piece11320 P ebab ebad ebaf ebaj ebak ebal ebbc ebbe ebcd ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebfg ebgh ebgj ebgk ebhi ebik ebil erah erbe erbf erbh erbj erbl ercf erdf erdg erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece11333 (ebab : P.b 0 1) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erah : P.r 0 7) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_3 P
    (fun erad => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebad => fork0_5 P
    (fun eraf => cyrafdjklmbh P eraf erah erbh erbm erdf erdj erjk erkl erlm)
    (fun ebaf => piece11331 P ebab ebad ebaf ebah ebaj ebal ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebhi ebij ebik erah erbe erbf erbh erbj erbl erdf erdg erdh erdj erdl erdm erfh erfi erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece11337 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erch : P.r 2 7) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbfklmdhcj P erbf erbj erch ercj erdh erdm erfk erkl erlm)
    (fun ebcj => fork2_5 P
    (fun ercf => cyrbhcfdjklm P erbh erbm ercf erch erdf erdj erjk erkl erlm)
    (fun ebcf => piece11335 P ebab ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebef ebeh ebej ebek ebel ebem ebfg ebfi ebgh ebhi ebij ebik erbe erbf erbh erbj erbl erch erdf erdg erdh erdj erdl erdm erfh erfi erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece11350 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eraf : P.r 0 5) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erch : P.r 2 7) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_5 P
    (fun ercf => cyrbhcfdjklm P erbh erbm ercf erch erdf erdj erjk erkl erlm)
    (fun ebcf => fork2_9 P
    (fun ercj => cyrbfklmdhcj P erbf erbj erch ercj erdh erdm erfk erkl erlm)
    (fun ebcj => piece11348 P ebab ebad ebaj ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdi ebef ebfg ebfi ebgh ebgk ebhi ebij ebik eraf erbe erbf erbh erbj erbl erch erdf erdh erdi erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece11363 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercf : P.r 2 5) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star7 P
    (fun erah _ => fork0_3 P
    (fun erad => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebad => piece11358 P ebab ebad ebaj ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdi ebef ebfg ebfi ebgh ebgk ebhi ebij ebik erah erbe erbf erbh erbj erbl ercf erdf erdh erdi erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
    (fun _ ebbh => cybabhcdifgkej P ebab ebaj ebbh ebcd ebch ebdi ebej ebek ebfg ebfi ebgk)
    (fun erch _ => cyrbhcfdmlkj P erbh erbj ercf erch erdf erdm erjk erkl erlm)
    (fun _ ebdh => cybabehdckgfij P ebab ebaj ebbe ebcd ebck ebdh ebeh ebfg ebfi ebgk ebij)
    (fun ereh _ => cyrbehdjklmf P erbe erbf erdh erdj ereh erfm erjk erkl erlm)
    (fun _ ebfh => cybabchfelgkij P ebab ebaj ebbc ebch ebef ebel ebfh ebgk ebgl ebij ebik)
    (fun ergh ebgh => fork3_6 P
    (fun erdg => cyrbfjklmdgh P erbf erbh erdg erdm erfj ergh erjk erkl erlm)
    (fun ebdg => piece11361 P ebab ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebef ebeh ebej ebek ebel ebem ebfg ebfi ebgh ebhi ebij ebik erbe erbf erbh erbj erbl ercf erdf erdh erdi erdj erdl erdm erfh erfj erfk erfm ergh erhj erhk erjk erkl erkm erlm))
    (fun erhi _ => cyrbhidfmlkj P erbh erbj erdf erdi erfm erhi erjk erkl erlm)
    (fun _ ebhj => cybabekgfidchj P ebab ebaj ebbe ebcd ebch ebdi ebek ebfg ebfi ebgk ebhj)
    (fun _ ebhk => cybabelgfidchk P ebab ebak ebbe ebcd ebch ebdi ebel ebfg ebfi ebgl ebhk)
    (fun _ ebhl => cybabekgfidchl P ebab ebal ebbe ebcd ebch ebdi ebek ebfg ebfi ebgk ebhl)
    (fun _ ebhm => cybabekgfidchm P ebab ebam ebbe ebcd ebch ebdi ebek ebfg ebfi ebgk ebhm)
theorem piece11369 (ebab : P.b 0 1) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erah : P.r 0 7) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_3 P
    (fun erad => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebad => fork0_5 P
    (fun eraf => cyrafdjklmbh P eraf erah erbh erbm erdf erdj erjk erkl erlm)
    (fun ebaf => piece11367 P ebab ebad ebaf ebah ebaj ebal ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebhi ebij ebik erah erbe erbf erbh erbj erbl erdf erdh erdi erdj erdl erdm erfg erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece11373 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erch : P.r 2 7) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbfklmdhcj P erbf erbj erch ercj erdh erdm erfk erkl erlm)
    (fun ebcj => fork2_5 P
    (fun ercf => cyrbhcfdjklm P erbh erbm ercf erch erdf erdj erjk erkl erlm)
    (fun ebcf => piece11371 P ebab ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebef ebeh ebej ebek ebel ebem ebfg ebfi ebgh ebhi ebij ebik erbe erbf erbh erbj erbl erch erdf erdh erdi erdj erdl erdm erfg erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece11394 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erad : P.r 0 3) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercf : P.r 2 5) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star7 P
    (fun erah _ => cyradfmlkjbh P erad erah erbh erbj erdf erfm erjk erkl erlm)
    (fun _ ebbh => cybabhcdefgjik P ebab ebak ebbh ebcd ebch ebde ebef ebfg ebgj ebij ebik)
    (fun erch _ => cyrbhcfdmlkj P erbh erbj ercf erch erdf erdm erjk erkl erlm)
    (fun _ ebdh => cybabgfekijcdh P ebab ebah ebbg ebcd ebcj ebdh ebef ebek ebfg ebij ebik)
    (fun ereh _ => fork1_4 P
    (fun erbe => cyrbehdfjklm P erbe erbm erdf erdh ereh erfj erjk erkl erlm)
    (fun ebbe => piece11389 P ebab ebad ebaf ebaj ebak ebal ebbc ebbe ebcd ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebfg ebgh ebgj ebgk ebhi ebik ebil erad erbf erbg erbh erbj erbl ercf erdf erdh erdj erdl erdm ereh erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
    (fun _ ebfh => cybabgdekijcfh P ebab ebah ebbg ebcf ebcj ebde ebdg ebek ebfh ebij ebik)
    (fun ergh _ => cyrbfmlkjdhg P erbf erbg erdh erdj erfm ergh erjk erkl erlm)
    (fun erhi ebhi => fork5_8 P
    (fun erfi => cyrbdjklmfih P erbd erbh erdj erfi erfm erhi erjk erkl erlm)
    (fun ebfi => piece11392 P ebab ebad ebah ebaj ebal ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebfg ebfi ebgh ebhi ebij ebik erad erbf erbg erbh erbj erbl ercf erdf erdh erdj erdl erdm erfh erfj erfk erfm erhi erhj erhk erjk erkl erkm erlm))
    (fun _ ebhj => cybabgdekilcjh P ebab ebah ebbg ebcj ebcl ebde ebdg ebek ebhj ebik ebil)
    (fun _ ebhk => cybabgdelijckh P ebab ebah ebbg ebcj ebck ebde ebdg ebel ebhk ebij ebil)
    (fun _ ebhl => cybabgdekijclh P ebab ebah ebbg ebcj ebcl ebde ebdg ebek ebhl ebij ebik)
    (fun _ ebhm => cybabgdekijcmh P ebab ebah ebbg ebcj ebcm ebde ebdg ebek ebhm ebij ebik)
theorem piece11403 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (erad : P.r 0 3) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (eref : P.r 4 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star7 P
    (fun erah _ => cyradfmlkjbh P erad erah erbh erbj erdf erfm erjk erkl erlm)
    (fun _ ebbh => cybafgjikedcbh P ebaf ebah ebbc ebbh ebcd ebde ebek ebfg ebgj ebij ebik)
    (fun erch ebch => fork2_9 P
    (fun ercj => cyrbfklmdhcj P erbf erbj erch ercj erdh erdm erfk erkl erlm)
    (fun ebcj => piece11398 P ebab ebad ebaf ebaj ebak ebal ebbc ebbe ebcd ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebfg ebgh ebgj ebgk ebhi ebik ebil erad erbf erbg erbh erbj erbl erch erdf erdh erdj erdl erdm eref erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
    (fun _ ebdh => cybafgjikebcdh P ebaf ebah ebbc ebbe ebcd ebdh ebek ebfg ebgj ebij ebik)
    (fun ereh _ => cyrbhefdmlkj P erbh erbj erdf erdm eref ereh erjk erkl erlm)
    (fun _ ebfh => cybafhebcdgjik P ebaf ebak ebbc ebbe ebcd ebdg ebeh ebfh ebgj ebij ebik)
    (fun ergh _ => cyrbfmlkjdhg P erbf erbg erdh erdj erfm ergh erjk erkl erlm)
    (fun erhi ebhi => fork5_8 P
    (fun erfi => cyrbdjklmfih P erbd erbh erdj erfi erfm erhi erjk erkl erlm)
    (fun ebfi => piece11401 P ebab ebad ebaf ebah ebaj ebal ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebhi ebij ebik erad erbf erbg erbh erbj erbl erdf erdh erdj erdl erdm eref erfh erfj erfk erfm erhi erhj erhk erjk erkl erkm erlm))
    (fun _ ebhj => cybabcdgkilejh P ebab ebah ebbc ebcd ebdg ebej ebel ebgk ebhj ebik ebil)
    (fun _ ebhk => cybadgjilebckh P ebad ebah ebbc ebbe ebck ebdg ebel ebgj ebhk ebij ebil)
    (fun _ ebhl => cybadgjikebclh P ebad ebah ebbc ebbe ebcl ebdg ebek ebgj ebhl ebij ebik)
    (fun _ ebhm => cybadgjikebcmh P ebad ebah ebbc ebbe ebcm ebdg ebek ebgj ebhm ebij ebik)
theorem piece11410 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erch : P.r 2 7) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_5 P
    (fun ercf => cyrbhcfdjklm P erbh erbm ercf erch erdf erdj erjk erkl erlm)
    (fun ebcf => fork2_9 P
    (fun ercj => cyrbfklmdhcj P erbf erbj erch ercj erdh erdm erfk erkl erlm)
    (fun ebcj => piece11408 P ebab ebad ebah ebaj ebal ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebfg ebfi ebgh ebhi ebij ebik erad erbf erbg erbh erbj erbl erch erdf erdh erdj erdl erdm erfh erfi erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece11414 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (ereh : P.r 4 7) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_4 P
    (fun erbe => cyrbehdfjklm P erbe erbm erdf erdh ereh erfj erjk erkl erlm)
    (fun ebbe => fork4_9 P
    (fun erej => cyrbfklmdhej P erbf erbj erdh erdm ereh erej erfk erkl erlm)
    (fun ebej => piece11412 P ebab ebad ebaf ebah ebaj ebal ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebhi ebij ebik erad erbf erbg erbh erbj erbl erdf erdh erdj erdl erdm ereh erfh erfi erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece11425 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eraf : P.r 0 5) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star7 P
    (fun erah _ => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun _ ebbh => cybabhcdefgjik P ebab ebak ebbh ebcd ebch ebde ebef ebfg ebgj ebij ebik)
    (fun erch _ => cyrbhcdfmlkj P erbh erbj ercd erch erdf erfm erjk erkl erlm)
    (fun _ ebdh => cybabgfekijcdh P ebab ebah ebbg ebcd ebcj ebdh ebef ebek ebfg ebij ebik)
    (fun ereh _ => fork1_4 P
    (fun erbe => cyrbehdfjklm P erbe erbm erdf erdh ereh erfj erjk erkl erlm)
    (fun ebbe => piece11420 P ebab ebad ebaf ebaj ebak ebal ebbc ebbe ebcd ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebfg ebgh ebgj ebgk ebhi ebik ebil eraf erbf erbg erbh erbj erbl ercd erdf erdh erdj erdl erdm ereh erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
    (fun _ ebfh => cybabgdekijcfh P ebab ebah ebbg ebcf ebcj ebde ebdg ebek ebfh ebij ebik)
    (fun ergh _ => cyrbfmlkjdhg P erbf erbg erdh erdj erfm ergh erjk erkl erlm)
    (fun erhi ebhi => fork5_8 P
    (fun erfi => cyrbdjklmfih P erbd erbh erdj erfi erfm erhi erjk erkl erlm)
    (fun ebfi => piece11423 P ebab ebad ebah ebaj ebal ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebfg ebfi ebgh ebhi ebij ebik eraf erbf erbg erbh erbj erbl ercd erdf erdh erdj erdl erdm erfh erfj erfk erfm erhi erhj erhk erjk erkl erkm erlm))
    (fun _ ebhj => cybabgdekilcjh P ebab ebah ebbg ebcj ebcl ebde ebdg ebek ebhj ebik ebil)
    (fun _ ebhk => cybabgdelijckh P ebab ebah ebbg ebcj ebck ebde ebdg ebel ebhk ebij ebil)
    (fun _ ebhl => cybabgdekijclh P ebab ebah ebbg ebcj ebcl ebde ebdg ebek ebhl ebij ebik)
    (fun _ ebhm => cybabgdekijcmh P ebab ebah ebbg ebcj ebcm ebde ebdg ebek ebhm ebij ebik)
theorem piece11431 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebik : P.b 8 10) (ebil : P.b 8 11) (erah : P.r 0 7) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (eref : P.r 4 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyrafdjklmbh P eraf erah erbh erbm erdf erdj erjk erkl erlm)
    (fun ebaf => fork0_3 P
    (fun erad => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebad => piece11429 P ebab ebad ebaf ebaj ebak ebal ebbc ebbe ebcd ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebfg ebgh ebgj ebgk ebhi ebik ebil erah erbf erbg erbh erbj erbl ercd erdf erdh erdj erdl erdm eref erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece11445 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (ereh : P.r 4 7) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_4 P
    (fun erbe => cyrbehdfjklm P erbe erbm erdf erdh ereh erfj erjk erkl erlm)
    (fun ebbe => fork4_9 P
    (fun erej => cyrbfklmdhej P erbf erbj erdh erdm ereh erej erfk erkl erlm)
    (fun ebej => piece11443 P ebab ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebef ebeh ebej ebek ebel ebem ebfg ebfi ebgh ebhi ebij ebik erbf erbg erbh erbj erbl ercd erdf erdh erdj erdl erdm ereh erfh erfi erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece11457 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebil : P.b 8 11) (eraf : P.r 0 5) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star7 P
    (fun erah _ => cyrafdmlkjbh P eraf erah erbh erbj erdf erdm erjk erkl erlm)
    (fun _ ebbh => cybafgjikedcbh P ebaf ebah ebbc ebbh ebcd ebde ebek ebfg ebgj ebij ebik)
    (fun erch ebch => fork2_9 P
    (fun ercj => cyrbfklmdhcj P erbf erbj erch ercj erdh erdm erfk erkl erlm)
    (fun ebcj => piece11452 P ebab ebad ebaf ebaj ebak ebal ebbc ebbe ebcd ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebfg ebgh ebgj ebgk ebhi ebik ebil eraf erbf erbg erbh erbj erbl erch erde erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
    (fun _ ebdh => cybafgjikebcdh P ebaf ebah ebbc ebbe ebcd ebdh ebek ebfg ebgj ebij ebik)
    (fun ereh _ => cyrbhedfmlkj P erbh erbj erde erdf ereh erfm erjk erkl erlm)
    (fun _ ebfh => cybafhebcdgjik P ebaf ebak ebbc ebbe ebcd ebdg ebeh ebfh ebgj ebij ebik)
    (fun ergh _ => cyrbfmlkjdhg P erbf erbg erdh erdj erfm ergh erjk erkl erlm)
    (fun erhi ebhi => fork5_8 P
    (fun erfi => cyrbdjklmfih P erbd erbh erdj erfi erfm erhi erjk erkl erlm)
    (fun ebfi => piece11455 P ebab ebad ebaf ebah ebaj ebal ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebhi ebij ebik eraf erbf erbg erbh erbj erbl erde erdf erdh erdj erdl erdm erfh erfj erfk erfm erhi erhj erhk erjk erkl erkm erlm))
    (fun _ ebhj => cybabcdgkilejh P ebab ebah ebbc ebcd ebdg ebej ebel ebgk ebhj ebik ebil)
    (fun _ ebhk => cybadgjilebckh P ebad ebah ebbc ebbe ebck ebdg ebel ebgj ebhk ebij ebil)
    (fun _ ebhl => cybadgjikebclh P ebad ebah ebbc ebbe ebcl ebdg ebek ebgj ebhl ebij ebik)
    (fun _ ebhm => cybadgjikebcmh P ebad ebah ebbc ebbe ebcm ebdg ebek ebgj ebhm ebij ebik)
theorem piece11463 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebik : P.b 8 10) (ebil : P.b 8 11) (erah : P.r 0 7) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercf : P.r 2 5) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_5 P
    (fun eraf => cyrafdjklmbh P eraf erah erbh erbm erdf erdj erjk erkl erlm)
    (fun ebaf => fork0_3 P
    (fun erad => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebad => piece11461 P ebab ebad ebaf ebaj ebak ebal ebbc ebbe ebcd ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebfg ebgh ebgj ebgk ebhi ebik ebil erah erbf erbg erbh erbj erbl ercf erde erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece11473 (ebab : P.b 0 1) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erah : P.r 0 7) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_3 P
    (fun erad => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebad => fork0_5 P
    (fun eraf => cyrafdjklmbh P eraf erah erbh erbm erdf erdj erjk erkl erlm)
    (fun ebaf => piece11471 P ebab ebad ebaf ebah ebaj ebal ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebhi ebij ebik erah erbf erbg erbh erbj erbl erde erdf erdh erdj erdl erdm erfh erfi erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece11477 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erch : P.r 2 7) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbfklmdhcj P erbf erbj erch ercj erdh erdm erfk erkl erlm)
    (fun ebcj => fork2_5 P
    (fun ercf => cyrbhcfdjklm P erbh erbm ercf erch erdf erdj erjk erkl erlm)
    (fun ebcf => piece11475 P ebab ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebef ebeh ebej ebek ebel ebem ebfg ebfi ebgh ebhi ebij ebik erbf erbg erbh erbj erbl erch erde erdf erdh erdj erdl erdm erfh erfi erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece11487 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eraf : P.r 0 5) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erch : P.r 2 7) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_5 P
    (fun ercf => cyrbhcfdjklm P erbh erbm ercf erch erdf erdj erjk erkl erlm)
    (fun ebcf => fork2_9 P
    (fun ercj => cyrbfklmdhcj P erbf erbj erch ercj erdh erdm erfk erkl erlm)
    (fun ebcj => piece11485 P ebab ebad ebah ebaj ebal ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebfg ebfi ebgh ebhi ebij ebik eraf erbf erbg erbh erbj erbl erch erdf erdh erdi erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece11491 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eraf : P.r 0 5) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (ereh : P.r 4 7) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_4 P
    (fun erbe => cyrbehdfjklm P erbe erbm erdf erdh ereh erfj erjk erkl erlm)
    (fun ebbe => fork4_9 P
    (fun erej => cyrbfklmdhej P erbf erbj erdh erdm ereh erej erfk erkl erlm)
    (fun ebej => piece11489 P ebab ebad ebaf ebah ebaj ebal ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebhi ebij ebik eraf erbf erbg erbh erbj erbl erdf erdh erdi erdj erdl erdm ereh erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece11502 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercf : P.r 2 5) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (ereh : P.r 4 7) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_4 P
    (fun erbe => cyrbehdfjklm P erbe erbm erdf erdh ereh erfj erjk erkl erlm)
    (fun ebbe => fork4_9 P
    (fun erej => cyrbfklmdhej P erbf erbj erdh erdm ereh erej erfk erkl erlm)
    (fun ebej => piece11500 P ebab ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebef ebeh ebej ebek ebel ebem ebfg ebfi ebgh ebhi ebij ebik erbf erbg erbh erbj erbl ercf erdf erdh erdi erdj erdl erdm ereh erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece11509 (ebab : P.b 0 1) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erah : P.r 0 7) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (eref : P.r 4 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_3 P
    (fun erad => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebad => fork0_5 P
    (fun eraf => cyrafdjklmbh P eraf erah erbh erbm erdf erdj erjk erkl erlm)
    (fun ebaf => piece11507 P ebab ebad ebaf ebah ebaj ebal ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebhi ebij ebik erah erbf erbg erbh erbj erbl erdf erdh erdi erdj erdl erdm eref erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece11513 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erch : P.r 2 7) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (eref : P.r 4 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbfklmdhcj P erbf erbj erch ercj erdh erdm erfk erkl erlm)
    (fun ebcj => fork2_5 P
    (fun ercf => cyrbhcfdjklm P erbh erbm ercf erch erdf erdj erjk erkl erlm)
    (fun ebcf => piece11511 P ebab ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebef ebeh ebej ebek ebel ebem ebfg ebfi ebgh ebhi ebij ebik erbf erbg erbh erbj erbl erch erdf erdh erdi erdj erdl erdm eref erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece11533 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercf : P.r 2 5) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergh : P.r 6 7) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_6 P
    (fun erdg => cyrbfjklmdgh P erbf erbh erdg erdm erfj ergh erjk erkl erlm)
    (fun ebdg => fork1_6 P
    (fun erbg => cyrbghdfjklm P erbg erbm erdf erdh erfj ergh erjk erkl erlm)
    (fun ebbg => piece11531 P ebab ebad ebah ebaj ebal ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebfg ebfi ebgh ebhi ebij ebik erad erbf erbh erbi erbj erbl ercf erdf erdh erdj erdl erdm erfh erfj erfk erfm ergh erhj erhk erjk erkl erkm erlm))
theorem piece11540 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erch : P.r 2 7) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (eref : P.r 4 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_5 P
    (fun ercf => cyrbhcfdjklm P erbh erbm ercf erch erdf erdj erjk erkl erlm)
    (fun ebcf => fork2_9 P
    (fun ercj => cyrbfklmdhcj P erbf erbj erch ercj erdh erdm erfk erkl erlm)
    (fun ebcj => piece11538 P ebab ebad ebaj ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdi ebef ebfg ebfi ebgh ebgk ebhi ebij ebik erad erbf erbh erbi erbj erbl erch erdf erdh erdj erdl erdm eref erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece11551 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erch : P.r 2 7) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_5 P
    (fun ercf => cyrbhcfdjklm P erbh erbm ercf erch erdf erdj erjk erkl erlm)
    (fun ebcf => fork2_9 P
    (fun ercj => cyrbfklmdhcj P erbf erbj erch ercj erdh erdm erfk erkl erlm)
    (fun ebcj => piece11549 P ebab ebad ebah ebaj ebal ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebfg ebfi ebgh ebhi ebij ebik erad erbf erbh erbi erbj erbl erch erdf erdh erdj erdl erdm erfg erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece11555 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erad : P.r 0 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (ereh : P.r 4 7) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_4 P
    (fun erbe => cyrbehdfjklm P erbe erbm erdf erdh ereh erfj erjk erkl erlm)
    (fun ebbe => fork4_9 P
    (fun erej => cyrbfklmdhej P erbf erbj erdh erdm ereh erej erfk erkl erlm)
    (fun ebej => piece11553 P ebab ebad ebaf ebah ebaj ebal ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebhi ebij ebik erad erbf erbh erbi erbj erbl erdf erdh erdj erdl erdm ereh erfg erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece11569 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eraf : P.r 0 5) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergh : P.r 6 7) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_6 P
    (fun erdg => cyrbfjklmdgh P erbf erbh erdg erdm erfj ergh erjk erkl erlm)
    (fun ebdg => fork1_6 P
    (fun erbg => cyrbghdfjklm P erbg erbm erdf erdh erfj ergh erjk erkl erlm)
    (fun ebbg => piece11567 P ebab ebad ebah ebaj ebal ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebfg ebfi ebgh ebhi ebij ebik eraf erbf erbh erbi erbj erbl ercd erdf erdh erdj erdl erdm erfh erfj erfk erfm ergh erhj erhk erjk erkl erkm erlm))
theorem piece11579 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (eref : P.r 4 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star7 P
    (fun erah _ => fork0_3 P
    (fun erad => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebad => piece11574 P ebab ebad ebaj ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdi ebef ebfg ebfi ebgh ebgk ebhi ebij ebik erah erbf erbh erbi erbj erbl ercd erdf erdh erdj erdl erdm eref erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
    (fun _ ebbh => cybabhcdifgkej P ebab ebaj ebbh ebcd ebch ebdi ebej ebek ebfg ebfi ebgk)
    (fun erch _ => cyrbhcdfmlkj P erbh erbj ercd erch erdf erfm erjk erkl erlm)
    (fun _ ebdh => cybabehdckgfij P ebab ebaj ebbe ebcd ebck ebdh ebeh ebfg ebfi ebgk ebij)
    (fun ereh _ => cyrbhefdmlkj P erbh erbj erdf erdm eref ereh erjk erkl erlm)
    (fun _ ebfh => cybabchfelgkij P ebab ebaj ebbc ebch ebef ebel ebfh ebgk ebgl ebij ebik)
    (fun ergh ebgh => fork3_6 P
    (fun erdg => cyrbfjklmdgh P erbf erbh erdg erdm erfj ergh erjk erkl erlm)
    (fun ebdg => piece11577 P ebab ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebef ebeh ebej ebek ebel ebem ebfg ebfi ebgh ebhi ebij ebik erbf erbh erbi erbj erbl ercd erdf erdh erdj erdl erdm eref erfh erfj erfk erfm ergh erhj erhk erjk erkl erkm erlm))
    (fun erhi _ => cyrbfmlkjdhi P erbf erbi erdh erdj erfm erhi erjk erkl erlm)
    (fun _ ebhj => cybabekgfidchj P ebab ebaj ebbe ebcd ebch ebdi ebek ebfg ebfi ebgk ebhj)
    (fun _ ebhk => cybabelgfidchk P ebab ebak ebbe ebcd ebch ebdi ebel ebfg ebfi ebgl ebhk)
    (fun _ ebhl => cybabekgfidchl P ebab ebal ebbe ebcd ebch ebdi ebek ebfg ebfi ebgk ebhl)
    (fun _ ebhm => cybabekgfidchm P ebab ebam ebbe ebcd ebch ebdi ebek ebfg ebfi ebgk ebhm)
theorem piece11589 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (ereh : P.r 4 7) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_4 P
    (fun erbe => cyrbehdfjklm P erbe erbm erdf erdh ereh erfj erjk erkl erlm)
    (fun ebbe => fork4_9 P
    (fun erej => cyrbfklmdhej P erbf erbj erdh erdm ereh erej erfk erkl erlm)
    (fun ebej => piece11587 P ebab ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebef ebeh ebej ebek ebel ebem ebfg ebfi ebgh ebhi ebij ebik erbf erbh erbi erbj erbl ercd erdf erdh erdj erdl erdm ereh erfg erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece11601 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eraf : P.r 0 5) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erch : P.r 2 7) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_5 P
    (fun ercf => cyrbhcfdjklm P erbh erbm ercf erch erdf erdj erjk erkl erlm)
    (fun ebcf => fork2_9 P
    (fun ercj => cyrbfklmdhcj P erbf erbj erch ercj erdh erdm erfk erkl erlm)
    (fun ebcj => piece11599 P ebab ebad ebaj ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdi ebef ebfg ebfi ebgh ebgk ebhi ebij ebik eraf erbf erbh erbi erbj erbl erch erde erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece11614 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercf : P.r 2 5) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  star7 P
    (fun erah _ => fork0_3 P
    (fun erad => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebad => piece11609 P ebab ebad ebaj ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdi ebef ebfg ebfi ebgh ebgk ebhi ebij ebik erah erbf erbh erbi erbj erbl ercf erde erdf erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
    (fun _ ebbh => cybabhcdifgkej P ebab ebaj ebbh ebcd ebch ebdi ebej ebek ebfg ebfi ebgk)
    (fun erch _ => cyrbhcfdmlkj P erbh erbj ercf erch erdf erdm erjk erkl erlm)
    (fun _ ebdh => cybabehdckgfij P ebab ebaj ebbe ebcd ebck ebdh ebeh ebfg ebfi ebgk ebij)
    (fun ereh _ => cyrbhedfmlkj P erbh erbj erde erdf ereh erfm erjk erkl erlm)
    (fun _ ebfh => cybabchfelgkij P ebab ebaj ebbc ebch ebef ebel ebfh ebgk ebgl ebij ebik)
    (fun ergh ebgh => fork3_6 P
    (fun erdg => cyrbfjklmdgh P erbf erbh erdg erdm erfj ergh erjk erkl erlm)
    (fun ebdg => piece11612 P ebab ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebef ebeh ebej ebek ebel ebem ebfg ebfi ebgh ebhi ebij ebik erbf erbh erbi erbj erbl ercf erde erdf erdh erdj erdl erdm erfh erfj erfk erfm ergh erhj erhk erjk erkl erkm erlm))
    (fun erhi _ => cyrbfmlkjdhi P erbf erbi erdh erdj erfm erhi erjk erkl erlm)
    (fun _ ebhj => cybabekgfidchj P ebab ebaj ebbe ebcd ebch ebdi ebek ebfg ebfi ebgk ebhj)
    (fun _ ebhk => cybabelgfidchk P ebab ebak ebbe ebcd ebch ebdi ebel ebfg ebfi ebgl ebhk)
    (fun _ ebhl => cybabekgfidchl P ebab ebal ebbe ebcd ebch ebdi ebek ebfg ebfi ebgk ebhl)
    (fun _ ebhm => cybabekgfidchm P ebab ebam ebbe ebcd ebch ebdi ebek ebfg ebfi ebgk ebhm)
theorem piece11620 (ebab : P.b 0 1) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erah : P.r 0 7) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_3 P
    (fun erad => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebad => fork0_5 P
    (fun eraf => cyrafdjklmbh P eraf erah erbh erbm erdf erdj erjk erkl erlm)
    (fun ebaf => piece11618 P ebab ebad ebaf ebah ebaj ebal ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebhi ebij ebik erah erbf erbh erbi erbj erbl erde erdf erdh erdj erdl erdm erfg erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece11624 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erch : P.r 2 7) (erde : P.r 3 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfg : P.r 5 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbfklmdhcj P erbf erbj erch ercj erdh erdm erfk erkl erlm)
    (fun ebcj => fork2_5 P
    (fun ercf => cyrbhcfdjklm P erbh erbm ercf erch erdf erdj erjk erkl erlm)
    (fun ebcf => piece11622 P ebab ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebef ebeh ebej ebek ebel ebem ebfg ebfi ebgh ebhi ebij ebik erbf erbh erbi erbj erbl erch erde erdf erdh erdj erdl erdm erfg erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece11635 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eraf : P.r 0 5) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erch : P.r 2 7) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_5 P
    (fun ercf => cyrbhcfdjklm P erbh erbm ercf erch erdf erdj erjk erkl erlm)
    (fun ebcf => fork2_9 P
    (fun ercj => cyrbfklmdhcj P erbf erbj erch ercj erdh erdm erfk erkl erlm)
    (fun ebcj => piece11633 P ebab ebad ebah ebaj ebal ebbc ebbg ebcd ebcf ebch ebcj ebck ebcl ebcm ebde ebdg ebef ebek ebfg ebfi ebgh ebhi ebij ebik eraf erbf erbh erbi erbj erbl erch erdf erdg erdh erdj erdl erdm erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece11639 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eraf : P.r 0 5) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (ereh : P.r 4 7) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_4 P
    (fun erbe => cyrbehdfjklm P erbe erbm erdf erdh ereh erfj erjk erkl erlm)
    (fun ebbe => fork4_9 P
    (fun erej => cyrbfklmdhej P erbf erbj erdh erdm ereh erej erfk erkl erlm)
    (fun ebej => piece11637 P ebab ebad ebaf ebah ebaj ebal ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebhi ebij ebik eraf erbf erbh erbi erbj erbl erdf erdg erdh erdj erdl erdm ereh erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece11649 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercf : P.r 2 5) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (ereh : P.r 4 7) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_4 P
    (fun erbe => cyrbehdfjklm P erbe erbm erdf erdh ereh erfj erjk erkl erlm)
    (fun ebbe => fork4_9 P
    (fun erej => cyrbfklmdhej P erbf erbj erdh erdm ereh erej erfk erkl erlm)
    (fun ebej => piece11647 P ebab ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebef ebeh ebej ebek ebel ebem ebfg ebfi ebgh ebhi ebij ebik erbf erbh erbi erbj erbl ercf erdf erdg erdh erdj erdl erdm ereh erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece11656 (ebab : P.b 0 1) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erah : P.r 0 7) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (eref : P.r 4 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_3 P
    (fun erad => cyradfjklmbh P erad erah erbh erbm erdf erfj erjk erkl erlm)
    (fun ebad => fork0_5 P
    (fun eraf => cyrafdjklmbh P eraf erah erbh erbm erdf erdj erjk erkl erlm)
    (fun ebaf => piece11654 P ebab ebad ebaf ebah ebaj ebal ebbc ebbe ebcd ebck ebcl ebcm ebde ebdg ebef ebeh ebej ebek ebfg ebfi ebgh ebhi ebij ebik erah erbf erbh erbi erbj erbl erdf erdg erdh erdj erdl erdm eref erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece11660 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erch : P.r 2 7) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (eref : P.r 4 5) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbfklmdhcj P erbf erbj erch ercj erdh erdm erfk erkl erlm)
    (fun ebcj => fork2_5 P
    (fun ercf => cyrbhcfdjklm P erbh erbm ercf erch erdf erdj erjk erkl erlm)
    (fun ebcf => piece11658 P ebab ebaj ebak ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebde ebdg ebef ebeh ebej ebek ebel ebem ebfg ebfi ebgh ebhi ebij ebik erbf erbh erbi erbj erbl erch erdf erdg erdh erdj erdl erdm eref erfh erfj erfk erfm erhj erhk erjk erkl erkm erlm))
theorem piece11704 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjl : P.b 9 11) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdj : P.r 3 9) (erel : P.r 4 11) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhk : P.r 7 10) (erhl : P.r 7 11) (erhm : P.r 7 12) (eril : P.r 8 11) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork3_6 P
    (fun erdg => cyrbdglhmkjf P erbd erbf erdg erfj ergl erhl erhm erjk erkm)
    (fun ebdg => fork0_3 P
    (fun erad => cyradbfjkmhl P erad eral erbd erbf erfj erhl erhm erjk erkm)
    (fun ebad => piece11702 P ebab ebad ebaf ebbc ebcd ebcf ebch ebcj ebck ebcm ebde ebdg ebef ebeh ebej ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik ebjl eral erbd erbf erbh erbj erbk erbm ercl erdf erdj erel erfj erfk erfl erfm ergl erhk erhl erhm eril erjk erjm erkm))
theorem piece11741 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork4_9 P
    (fun erej => cyrbdhkmflej P erbd erbj erdh erej erel erfl erfm erhk erkm)
    (fun ebej => fork6_9 P
    (fun ergj => cyrbdhkmflgj P erbd erbj erdh erfl erfm ergj ergl erhk erkm)
    (fun ebgj => piece11739 P ebab ebad ebaf ebbc ebcd ebcf ebch ebcj ebck ebcm ebde ebdg ebef ebeh ebej ebfg ebfi ebgh ebgj ebgk ebhi ebhl ebij ebik eral erbd erbf erbh erbj erbk erbm ercl erdf erdh erdj erdl erdm erel erfh erfk erfl erfm ergl erhj erhk eril erjk erjm erkm))
theorem piece11773 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (eril : P.r 8 11) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork2_7 P
    (fun erch => cyrbfjkmdlch P erbf erbh erch ercl erdl erdm erfj erjk erkm)
    (fun ebch => fork4_7 P
    (fun ereh => cyrbfjkmdleh P erbf erbh erdl erdm ereh erel erfj erjk erkm)
    (fun ebeh => piece11771 P ebab ebad ebaf ebbc ebcd ebcf ebch ebcj ebck ebcm ebde ebdg ebef ebeh ebej ebfg ebfi ebfl ebgh ebgj ebgk ebhi ebij ebik eral erbd erbf erbm ercl erdf erdh erdl erdm erel erfh erfj erfm ergl erhj erhk erhm eril erjk erjm erkm))
theorem piece11806 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eral : P.r 0 11) (erbf : P.r 1 5) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergl : P.r 6 11) (erhj : P.r 7 9) (eril : P.r 8 11) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork2_7 P
    (fun erch => cyrblchdfjkm P erbl erbm erch ercl erdf erdh erfj erjk erkm)
    (fun ebch => fork4_7 P
    (fun ereh => cyrblehdfjkm P erbl erbm erdf erdh ereh erel erfj erjk erkm)
    (fun ebeh => piece11804 P ebab ebad ebaf ebah ebaj ebak ebam ebcd ebcf ebch ebcj ebck ebcm ebde ebdi ebef ebeh ebej ebfg ebgh ebgj ebgk ebhi ebij ebik ebim eral erbf erbl erbm ercl erdf erdm erel erfh ergl erhj eril erjk erkm))
theorem piece11830 (ebab : P.b 0 1) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbe : P.b 1 4) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eral : P.r 0 11) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdl : P.r 3 11) (erdm : P.r 3 12) (erel : P.r 4 11) (erfh : P.r 5 7) (ergl : P.r 6 11) (erhj : P.r 7 9) (eril : P.r 8 11) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  fork2_5 P
    (fun ercf => cyrbfcldmkjh P erbf erbh ercf ercl erdl erdm erhj erjk erkm)
    (fun ebcf => fork0_5 P
    (fun eraf => cyrafbhjkmdl P eraf eral erbf erbh erdl erdm erhj erjk erkm)
    (fun ebaf => piece11828 P ebab ebaf ebah ebaj ebak ebam ebbe ebbi ebcd ebcf ebch ebcj ebck ebcm ebef ebeh ebej ebfg ebgh ebgj ebgk ebhi ebij ebik ebim eral erbf erbm ercl erdf erdl erdm erel erfh ergl erhj eril erjk erkm))
theorem piece11866 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebdl : P.b 3 11) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erac : P.r 0 2) (erae : P.r 0 4) (erag : P.r 0 6) (erai : P.r 0 8) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (erce : P.r 2 4) (ercg : P.r 2 6) (ercl : P.r 2 11) (erdf : P.r 3 5) (ereg : P.r 4 6) (erei : P.r 4 8) (erfl : P.r 5 11) (ergi : P.r 6 8) (ergl : P.r 6 11) (eril : P.r 8 11) : False :=
  fork0_7 P
    (fun erah => cyracegilfbh P erac erah erbf erbh erce ereg erfl ergi eril)
    (fun ebah => fork2_7 P
    (fun erch => cyrachbflige P erac erae erbf erbh erch ereg erfl ergi eril)
    (fun ebch => piece11864 P ebab ebad ebah ebaj ebak ebam ebbc ebbl ebcd ebch ebcj ebde ebdi ebdl ebef ebeh ebej ebek ebfg ebgh ebgj ebgk ebhi ebij ebik erac erae erag erai erbd erbf erbh erbj erbk erbm erce ercg ercl erdf ereg erei erfl ergi ergl eril))
theorem piece11900 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebdl : P.b 3 11) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erac : P.r 0 2) (erae : P.r 0 4) (erag : P.r 0 6) (erai : P.r 0 8) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (erce : P.r 2 4) (ercg : P.r 2 6) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (ereg : P.r 4 6) (erei : P.r 4 8) (erfh : P.r 5 7) (ergi : P.r 6 8) (ergl : P.r 6 11) (erhl : P.r 7 11) (eril : P.r 8 11) : False :=
  fork2_9 P
    (fun ercj => cyracjbhlige P erac erae erbh erbj ercj ereg ergi erhl eril)
    (fun ebcj => fork4_9 P
    (fun erej => cyracgilhbje P erac erae erbh erbj ercg erej ergi erhl eril)
    (fun ebej => piece11898 P ebab ebad ebaf ebaj ebak ebam ebbc ebbe ebbl ebcd ebcf ebcj ebde ebdi ebdl ebef ebej ebek ebfg ebfi ebfl ebgh ebgj ebgk ebhi ebij ebik erac erae erag erai erbd erbf erbh erbj erbk erbm erce ercg ercl erdf erdh ereg erei erfh ergi ergl erhl eril))
theorem piece11933 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbg : P.b 1 6) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erac : P.r 0 2) (erae : P.r 0 4) (erag : P.r 0 6) (erai : P.r 0 8) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (erce : P.r 2 4) (ercg : P.r 2 6) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdj : P.r 3 9) (ereg : P.r 4 6) (erei : P.r 4 8) (erel : P.r 4 11) (erfh : P.r 5 7) (ergi : P.r 6 8) (ergl : P.r 6 11) (erhj : P.r 7 9) (eril : P.r 8 11) (erjl : P.r 9 11) : False :=
  fork2_7 P
    (fun erch => cyrachbjlige P erac erae erbh erbj erch ereg ergi eril erjl)
    (fun ebch => fork2_5 P
    (fun ercf => cyracfbjlige P erac erae erbf erbj ercf ereg ergi eril erjl)
    (fun ebcf => piece11931 P ebab ebad ebaf ebaj ebak ebam ebbc ebbe ebbg ebbl ebcd ebcf ebch ebde ebdg ebdi ebef ebeh ebek ebfg ebfi ebfl ebgh ebgk ebgm ebhi ebhl ebij ebik ebim erac erae erag erai erbd erbf erbh erbj erbk erbm erce ercg ercl erdf erdj ereg erei erel erfh ergi ergl erhj eril erjl))
theorem piece11956 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjl : P.b 9 11) (erab : P.r 0 1) (erac : P.r 0 2) (erae : P.r 0 4) (erag : P.r 0 6) (erai : P.r 0 8) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork4_9 P
    (fun erej => cyrabmkhfdje P erab erae erbm erdf erdj erej erfh erhk erkm)
    (fun ebej => fork5_8 P
    (fun erfi => cyrabdhjkmfi P erab erai erbd erdh erfi erfm erhj erjk erkm)
    (fun ebfi => piece11954 P ebab ebaj ebbc ebbl ebcd ebde ebef ebej ebfg ebfi ebgh ebhi ebhl ebij ebjl erab erac erag erai erbd erbf erdf erdh erdm erfh erfj erfm erhj erhk erhm erjk erjm erkm))
theorem piece11977 (ebab : P.b 0 1) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjl : P.b 9 11) (erac : P.r 0 2) (erag : P.r 0 6) (erai : P.r 0 8) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork3_6 P
    (fun erdg => cyracbfhjkdg P erac erag erbc erbf erdg erdk erfh erhj erjk)
    (fun ebdg => fork0_3 P
    (fun erad => cyracbmkjhfd P erac erad erbc erbm erdf erfh erhj erjk erkm)
    (fun ebad => piece11975 P ebab ebad ebbc ebbl ebcd ebde ebdg ebef ebeh ebfg ebgh ebgj ebhi ebij ebjl erac erai erbc erbd erbf erbm erdf erdh erdk erdm erfh erfj erfm erhj erhk erhm erjk erjm erkm))
theorem piece11997 (ebab : P.b 0 1) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjl : P.b 9 11) (erac : P.r 0 2) (erag : P.r 0 6) (erai : P.r 0 8) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbk : P.r 1 10) (erce : P.r 2 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  fork5_8 P
    (fun erfi => cyracebdhjfi P erac erai erbd erbe erce erdh erfi erfj erhj)
    (fun ebfi => fork0_3 P
    (fun erad => cyracebkjhfd P erac erad erbe erbk erce erdf erfh erhj erjk)
    (fun ebad => piece11995 P ebab ebad ebbc ebbe ebcd ebcj ebde ebef ebfg ebfi ebgh ebhi ebhl ebij ebjl erac erag erai erbd erbe erbf erce erdf erdh erdj erdk erfh erfj erfk erhj erhk erjk erjm))
theorem piece12018 (ebab : P.b 0 1) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjl : P.b 9 11) (erac : P.r 0 2) (erae : P.r 0 4) (erai : P.r 0 8) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbj : P.r 1 9) (erce : P.r 2 4) (ercg : P.r 2 6) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (ereg : P.r 4 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhm : P.r 7 12) : False :=
  fork4_7 P
    (fun ereh => cyracgbjfdhe P erac erae erbg erbj ercg erdf erdh ereh erfj)
    (fun ebeh => fork5_8 P
    (fun erfi => cyracegbdhfi P erac erai erbd erbg erce erdh ereg erfh erfi)
    (fun ebfi => piece12016 P ebab ebbc ebbg ebcd ebcj ebde ebef ebeh ebfg ebfi ebgh ebhi ebhl ebij ebjl erac erai erbd erbf erbg erbj erce erdf erdh erdj ereg erfh erfj erhj erhk erhm))
theorem piece12039 (ebab : P.b 0 1) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjl : P.b 9 11) (erac : P.r 0 2) (erae : P.r 0 4) (erag : P.r 0 6) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erce : P.r 2 4) (ercg : P.r 2 6) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (ereg : P.r 4 6) (erei : P.r 4 8) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfm : P.r 5 12) (ergi : P.r 6 8) : False :=
  fork2_9 P
    (fun ercj => cyracjdfbige P erac erae erbf erbi ercj erdf erdj ereg ergi)
    (fun ebcj => fork4_7 P
    (fun ereh => cyracgibfdhe P erac erae erbf erbi ercg erdf erdh ereh ergi)
    (fun ebeh => piece12037 P ebab ebbc ebbi ebcd ebcj ebde ebef ebeh ebfg ebfl ebgh ebhi ebhl ebij ebjl erac erag erbd erbf erbh erbi erce erdf erdh ereg erei erfh erfj erfk erfm ergi))
theorem piece12059 (ebab : P.b 0 1) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdl : P.b 3 11) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (erac : P.r 0 2) (erae : P.r 0 4) (erag : P.r 0 6) (erai : P.r 0 8) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbl : P.r 1 11) (erce : P.r 2 4) (ercg : P.r 2 6) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (ereg : P.r 4 6) (erei : P.r 4 8) (ergi : P.r 6 8) (ergl : P.r 6 11) (eril : P.r 8 11) : False :=
  fork4_7 P
    (fun ereh => cyracgilbdhe P erac erae erbd erbl ercg erdh ereh ergi eril)
    (fun ebeh => fork0_3 P
    (fun erad => cyracegilbfd P erac erad erbf erbl erce erdf ereg ergi eril)
    (fun ebad => piece12057 P ebab ebad ebbc ebbl ebcd ebcj ebde ebdl ebef ebeh ebfg ebfl ebgh ebgj ebhi ebij erac erag erai erbd erbf erbl erce erdf erdh erdj erdk erdm ereg erei ergi ergl eril))
theorem piece12118 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjm : P.b 9 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdj : P.r 3 9) (erem : P.r 4 12) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhk : P.r 7 10) (erhl : P.r 7 11) (erhm : P.r 7 12) (erim : P.r 8 12) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) : False :=
  fork3_6 P
    (fun erdg => cyrbdgmhlkjf P erbd erbf erdg erfj ergm erhl erhm erjk erkl)
    (fun ebdg => fork0_3 P
    (fun erad => cyradbfjklhm P erad eram erbd erbf erfj erhl erhm erjk erkl)
    (fun ebad => piece12116 P ebab ebad ebaf ebbc ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebef ebeh ebej ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik ebjm eram erbd erbf erbh erbj erbk erbl ercm erdf erdj erem erfj erfk erfl erfm ergm erhk erhl erhm erim erjk erjl erkl))
theorem piece12161 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erem : P.r 4 12) (erfh : P.r 5 7) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhk : P.r 7 10) (erhl : P.r 7 11) (erim : P.r 8 12) (erjk : P.r 9 10) (erjl : P.r 9 11) (erjm : P.r 9 12) (erkl : P.r 10 11) : False :=
  fork3_6 P
    (fun erdg => cyrbdgmjlkhf P erbd erbf erdg erfh ergm erhk erjl erjm erkl)
    (fun ebdg => fork0_3 P
    (fun erad => cyradbfhkljm P erad eram erbd erbf erfh erhk erjl erjm erkl)
    (fun ebad => piece12159 P ebab ebad ebaf ebbc ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebef ebeh ebej ebfg ebfi ebgh ebgj ebgk ebhi ebhm ebij ebik eram erbd erbf erbh erbj erbk erbl ercm erdf erdh erem erfh erfk erfl erfm ergm erhk erhl erim erjk erjl erjm erkl))
theorem piece12207 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (ebjm : P.b 9 12) (erac : P.r 0 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erce : P.r 2 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erei : P.r 4 8) (ergi : P.r 6 8) (erim : P.r 8 12) : False :=
  fork0_6 P
    (fun erag => fork1_6 P
    (fun erbg => cyraceimdfbg P erac erag erbf erbg erce erdf erdm erei erim)
    (fun ebbg => piece12204 P ebab ebad ebbc ebbe ebbg ebcd ebcf ebch ebcj ebde ebef ebej ebfg ebfi ebgh ebgj ebhi ebhm ebij ebjm erac erag erbd erbf erbm erce erdf erdh erdj erdk erdm erei ergi erim))
    (fun ebag => cybagfcbedihmj P ebag ebaj ebbc ebbe ebcf ebde ebdi ebfg ebhi ebhm ebjm)
theorem piece12248 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erem : P.r 4 12) (erfh : P.r 5 7) (erfk : P.r 5 10) (ergm : P.r 6 12) (erhk : P.r 7 10) (erhl : P.r 7 11) (erhm : P.r 7 12) (erim : P.r 8 12) (erjk : P.r 9 10) (erjl : P.r 9 11) (erjm : P.r 9 12) (erkl : P.r 10 11) : False :=
  fork3_6 P
    (fun erdg => cyrbdgmjlkhf P erbd erbf erdg erfh ergm erhk erjl erjm erkl)
    (fun ebdg => fork0_3 P
    (fun erad => cyradbfhkljm P erad eram erbd erbf erfh erhk erjl erjm erkl)
    (fun ebad => piece12246 P ebab ebad ebaf ebbc ebcd ebcf ebch ebcj ebck ebcl ebde ebdg ebef ebeh ebej ebfg ebfi ebfm ebgh ebgj ebgk ebhi ebij ebik eram erbd erbf erbh erbj erbk erbl ercm erdf erdh erem erfh erfk ergm erhk erhl erhm erim erjk erjl erjm erkl))
theorem piece12281 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebah : P.b 0 7) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjm : P.b 9 12) (erac : P.r 0 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erce : P.r 2 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erei : P.r 4 8) (ergi : P.r 6 8) (erim : P.r 8 12) : False :=
  fork0_6 P
    (fun erag => fork1_6 P
    (fun erbg => cyraceimdfbg P erac erag erbf erbg erce erdf erdm erei erim)
    (fun ebbg => piece12278 P ebab ebad ebbc ebbe ebbg ebcd ebcf ebch ebcj ebde ebef ebeh ebfg ebfm ebgh ebgj ebhi ebij ebjm erac erag erbd erbf erbm erce erdf erdh erdj erdk erdm erei ergi erim))
    (fun ebag => cybagfmjcbedih P ebag ebah ebbc ebbe ebcj ebde ebdi ebfg ebfm ebhi ebjm)
theorem piece12317 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (erac : P.r 0 2) (erag : P.r 0 6) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbj : P.r 1 9) (erbm : P.r 1 12) (erce : P.r 2 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdm : P.r 3 12) (erei : P.r 4 8) (ergi : P.r 6 8) (erim : P.r 8 12) : False :=
  fork1_6 P
    (fun erbg => cyraceimdfbg P erac erag erbf erbg erce erdf erdm erei erim)
    (fun ebbg => fork3_6 P
    (fun erdg => cyraceimbfdg P erac erag erbf erbm erce erdf erdg erei erim)
    (fun ebdg => piece12315 P ebab ebad ebbc ebbe ebbg ebcd ebcf ebcj ebde ebdg ebef ebej ebfg ebfm ebgh ebhi ebhm ebij erac eram erbd erbf erbj erbm erce erdf erdh erdj erdk erdm erei ergi erim))
theorem piece12358 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erem : P.r 4 12) (erfh : P.r 5 7) (erfk : P.r 5 10) (ergm : P.r 6 12) (erhk : P.r 7 10) (erhl : P.r 7 11) (erhm : P.r 7 12) (erim : P.r 8 12) (erjk : P.r 9 10) (erjl : P.r 9 11) (erjm : P.r 9 12) (erkl : P.r 10 11) : False :=
  fork3_8 P
    (fun erdi => cyrbdimjlkhf P erbd erbf erdi erfh erhk erim erjl erjm erkl)
    (fun ebdi => fork0_3 P
    (fun erad => cyradbfhkljm P erad eram erbd erbf erfh erhk erjl erjm erkl)
    (fun ebad => piece12356 P ebab ebad ebaf ebbc ebcd ebcf ebch ebcj ebck ebcl ebde ebdi ebdm ebef ebeh ebej ebfg ebgh ebgj ebgk ebhi ebij ebik eram erbd erbf erbh erbj erbk erbl ercm erdf erdh erem erfh erfk ergm erhk erhl erhm erim erjk erjl erjm erkl))
theorem piece12392 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebah : P.b 0 7) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjm : P.b 9 12) (erac : P.r 0 2) (erai : P.r 0 8) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erce : P.r 2 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erei : P.r 4 8) (erem : P.r 4 12) (erfm : P.r 5 12) (ergi : P.r 6 8) (erim : P.r 8 12) : False :=
  fork6_9 P
    (fun ergj => cyracembdjgi P erac erai erbd erbm erce erdj erem ergi ergj)
    (fun ebgj => fork0_6 P
    (fun erag => piece12389 P ebab ebad ebbc ebbe ebcd ebcf ebch ebcj ebde ebdm ebef ebeh ebej ebfg ebfi ebgh ebgj ebhi ebij ebjm erac erag erbd erbf erbm erce erdf erdh erdj erdk erei erfm ergi erim)
    (fun ebag => cybagfcbedmjih P ebag ebah ebbc ebbe ebcf ebde ebdm ebfg ebhi ebij ebjm))
theorem piece12430 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (erac : P.r 0 2) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbj : P.r 1 9) (erbm : P.r 1 12) (erce : P.r 2 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erei : P.r 4 8) (erfm : P.r 5 12) (ergi : P.r 6 8) (erim : P.r 8 12) : False :=
  fork0_6 P
    (fun erag => fork1_6 P
    (fun erbg => cyraceimfdbg P erac erag erbd erbg erce erdf erei erfm erim)
    (fun ebbg => piece12427 P ebab ebad ebbc ebbe ebbg ebcd ebcf ebch ebcj ebde ebdm ebef ebeh ebej ebfg ebfi ebgh ebhi ebhm ebij erac eram erbd erbf erbj erbm erce erdf erdh erdj erdk erfm ergi erim))
    (fun ebag => cybagfcbedmhij P ebag ebaj ebbc ebbe ebcf ebde ebdm ebfg ebhi ebhm ebij)
theorem piece12493 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erab : P.r 0 1) (erac : P.r 0 2) (erae : P.r 0 4) (erai : P.r 0 8) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erce : P.r 2 4) (erci : P.r 2 8) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (ereg : P.r 4 6) (erei : P.r 4 8) (erem : P.r 4 12) (ergi : P.r 6 8) (ergm : P.r 6 12) (erim : P.r 8 12) : False :=
  fork9_12 P
    (fun erjm => cyrabdjmcegi P erab erai erbd erce ercm erdj ereg ergi erjm)
    (fun ebjm => fork10_12 P
    (fun erkm => cyrabdkmcegi P erab erai erbd erce ercm erdk ereg ergi erkm)
    (fun ebkm => piece12491 P ebab ebad ebaf ebak ebbc ebcd ebcf ebch ebde ebdg ebdi ebdm ebef ebeh ebej ebfg ebfi ebgh ebgj ebgk ebhi ebij ebik ebjm ebkm erab erac erae erbd erbf erbm erci ercm erdf erdh erdj erdk ereg erei erem ergi ergm erim))
theorem piece12543 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (ercm : P.r 2 12) (erdf : P.r 3 5) (erem : P.r 4 12) (erfh : P.r 5 7) (ergm : P.r 6 12) (erhk : P.r 7 10) (erim : P.r 8 12) (erjl : P.r 9 11) (erjm : P.r 9 12) (erkl : P.r 10 11) : False :=
  fork1_8 P
    (fun erbi => cyrbdfhkljmi P erbd erbi erdf erfh erhk erim erjl erjm erkl)
    (fun ebbi => fork0_3 P
    (fun erad => cyradbfhkljm P erad eram erbd erbf erfh erhk erjl erjm erkl)
    (fun ebad => piece12541 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebbi ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebeh ebej ebfg ebgh ebgj ebgk ebhi ebij ebik eram erbd erbf ercm erdf erem erfh ergm erhk erim erjl erjm erkl))
theorem piece12585 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjm : P.b 9 12) (erac : P.r 0 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erce : P.r 2 4) (erdf : P.r 3 5) (erdm : P.r 3 12) (erei : P.r 4 8) (erfm : P.r 5 12) (ergi : P.r 6 8) (erim : P.r 8 12) : False :=
  fork0_6 P
    (fun erag => fork1_6 P
    (fun erbg => cyraceimdfbg P erac erag erbf erbg erce erdf erdm erei erim)
    (fun ebbg => piece12582 P ebab ebad ebaj ebbc ebbg ebbi ebbm ebcd ebcf ebch ebcj ebde ebef ebeh ebej ebfg ebfi ebgh ebgj ebhi ebij ebjm erac erag erbd erbf erbh erbj erbk erce erdf erdm erei erfm ergi erim))
    (fun ebag => cybagfcbmjedih P ebag ebah ebbc ebbm ebcf ebde ebdi ebej ebfg ebhi ebjm)
theorem piece12620 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebah : P.b 0 7) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (erac : P.r 0 2) (erag : P.r 0 6) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erce : P.r 2 4) (erdf : P.r 3 5) (erdm : P.r 3 12) (erei : P.r 4 8) (erfm : P.r 5 12) (ergi : P.r 6 8) (erim : P.r 8 12) : False :=
  fork1_6 P
    (fun erbg => cyraceimdfbg P erac erag erbf erbg erce erdf erdm erei erim)
    (fun ebbg => fork3_6 P
    (fun erdg => cyraceimfbdg P erac erag erbd erbf erce erdg erei erfm erim)
    (fun ebdg => piece12618 P ebab ebad ebah ebbc ebbg ebbi ebbm ebcd ebcf ebch ebcj ebde ebdg ebef ebeh ebej ebfg ebfi ebgh ebhi ebhm ebij erac eram erbd erbf erbh erbj erbk erce erdf erdm erfm ergi erim))
theorem piece12677 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbg : P.b 1 6) (ebbi : P.b 1 8) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfi : P.b 5 8) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erac : P.r 0 2) (erai : P.r 0 8) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erce : P.r 2 4) (ercg : P.r 2 6) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdm : P.r 3 12) (erei : P.r 4 8) (erem : P.r 4 12) (ergi : P.r 6 8) (ergm : P.r 6 12) (erim : P.r 8 12) : False :=
  fork4_6 P
    (fun ereg => fork0_4 P
    (fun erae => piece12673 P ebab ebaf ebbc ebbe ebbg ebbi ebbm ebcd ebcf ebch ebcj ebck ebde ebef ebeh ebej ebek ebfi ebfm ebgh ebgj ebgk ebhi ebij ebik erac erae erai erbd erbf erbh erbj erbk erce ercg ercm erdf erdm ereg erei erem ergi ergm erim)
    (fun ebae => cybabmfckijghe P ebab ebae ebbm ebcf ebck ebeh ebfm ebgh ebgj ebij ebik))
    (fun ebeg => cybafmbgekijch P ebaf ebah ebbg ebbm ebch ebcj ebeg ebek ebfm ebij ebik)
theorem piece12737 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebbi : P.b 1 8) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erac : P.r 0 2) (erae : P.r 0 4) (erag : P.r 0 6) (erai : P.r 0 8) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erce : P.r 2 4) (ercg : P.r 2 6) (ercm : P.r 2 12) (erdf : P.r 3 5) (ereg : P.r 4 6) (erei : P.r 4 8) (erem : P.r 4 12) (erfm : P.r 5 12) (ergi : P.r 6 8) (ergm : P.r 6 12) (erim : P.r 8 12) : False :=
  fork4_7 P
    (fun ereh => cyracgehbdfm P erac eram erbd erbh ercg erdf ereg ereh erfm)
    (fun ebeh => fork2_7 P
    (fun erch => cyraegchbdfm P erae eram erbd erbh ercg erch erdf ereg erfm)
    (fun ebch => piece12735 P ebab ebad ebbc ebbg ebbi ebbm ebcd ebch ebcj ebde ebdi ebdm ebef ebeh ebej ebek ebfg ebgh ebgj ebgk ebhi ebij ebik erac erae erag erai erbd erbf erbh erbj erbk erce ercg ercm erdf ereg erei erem erfm ergi ergm erim))
theorem piece12781 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbg : P.b 1 6) (ebbi : P.b 1 8) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erac : P.r 0 2) (erae : P.r 0 4) (erag : P.r 0 6) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erce : P.r 2 4) (ercg : P.r 2 6) (erci : P.r 2 8) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (ereg : P.r 4 6) (erei : P.r 4 8) (erfh : P.r 5 7) (ergi : P.r 6 8) (ergm : P.r 6 12) (erhm : P.r 7 12) (erim : P.r 8 12) : False :=
  fork2_9 P
    (fun ercj => cyraecjbdfhm P erae eram erbd erbj erce ercj erdf erfh erhm)
    (fun ebcj => fork4_9 P
    (fun erej => cyracejbdfhm P erac eram erbd erbj erce erdf erej erfh erhm)
    (fun ebej => piece12779 P ebab ebad ebaf ebbc ebbe ebbg ebbi ebbm ebcd ebcf ebcj ebde ebdi ebdm ebef ebej ebek ebfg ebfi ebfm ebgh ebgj ebgk ebhi ebij ebik erac erae erag erbd erbf erbh erbj erbk erce ercg erci ercm erdf erdh ereg erei erfh ergi ergm erhm erim))
theorem piece12828 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbg : P.b 1 6) (ebbi : P.b 1 8) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (ebik : P.b 8 10) (erac : P.r 0 2) (erae : P.r 0 4) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erce : P.r 2 4) (ercg : P.r 2 6) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (ereg : P.r 4 6) (erei : P.r 4 8) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergi : P.r 6 8) (erhj : P.r 7 9) (erim : P.r 8 12) (erjm : P.r 9 12) : False :=
  fork2_7 P
    (fun erch => cyraechbdfjm P erae eram erbd erbh erce erch erdf erfj erjm)
    (fun ebch => fork2_5 P
    (fun ercf => cyraecfbdhjm P erae eram erbd erbf erce ercf erdh erhj erjm)
    (fun ebcf => piece12826 P ebab ebad ebaf ebaj ebbc ebbe ebbg ebbi ebbm ebcd ebcf ebch ebde ebdg ebdi ebdm ebef ebeh ebek ebfg ebfi ebfm ebgh ebgk ebhi ebhm ebij ebik erac erae erbd erbf erbh erbj erbk erce ercg ercm erdf erdj ereg erei erem erfh ergi erhj erim erjm))
theorem piece12876 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjm : P.b 9 12) (erac : P.r 0 2) (erae : P.r 0 4) (erag : P.r 0 6) (erai : P.r 0 8) (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbl : P.r 1 11) (erce : P.r 2 4) (ercg : P.r 2 6) (erci : P.r 2 8) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (ereg : P.r 4 6) (erei : P.r 4 8) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergi : P.r 6 8) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  fork3_8 P
    (fun erdi => cyraidkjhfbl P erai eral erbf erbl erdi erdk erfh erhj erjk)
    (fun ebdi => fork3_6 P
    (fun erdg => cyragdkjhfbl P erag eral erbf erbl erdg erdk erfh erhj erjk)
    (fun ebdg => piece12874 P ebab ebaj ebak ebbc ebbm ebcd ebcf ebde ebdg ebdi ebef ebeh ebej ebek ebfg ebfi ebgh ebgj ebgk ebhi ebhm ebij ebik ebjm erac erae erai eral eram erbd erbf erbl erce ercg erci ercm erdf erdh erdk ereg erei erem erfh erfj erfk ergi ergm erhj erhk erim erjk))
theorem piece12914 (ebab : P.b 0 1) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbi : P.b 1 8) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjm : P.b 9 12) (erac : P.r 0 2) (erae : P.r 0 4) (erai : P.r 0 8) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erce : P.r 2 4) (ercg : P.r 2 6) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdl : P.r 3 11) (ereg : P.r 4 6) (erei : P.r 4 8) (erem : P.r 4 12) (ergi : P.r 6 8) (ergl : P.r 6 11) (ergm : P.r 6 12) (eril : P.r 8 11) (erim : P.r 8 12) (erlm : P.r 11 12) : False :=
  fork5_8 P
    (fun erfi => cyracegldbfi P erac erai erbd erbf erce erdl ereg erfi ergl)
    (fun ebfi => fork0_5 P
    (fun eraf => cyrafbdlcegi P eraf erai erbd erbf erce ercl erdl ereg ergi)
    (fun ebaf => piece12912 P ebab ebaf ebah ebaj ebak ebbc ebbe ebbi ebbl ebcd ebcf ebch ebcj ebde ebdm ebef ebeh ebej ebfg ebfi ebfm ebgh ebgj ebgk ebhi ebhm ebij ebik ebjm erac erae eram erbd erbf erbh erbj erbk erce ercg ercl ercm erdl ereg erei erem ergi ergl ergm eril erim erlm))
theorem piece12947 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbi : P.b 1 8) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebdi : P.b 3 8) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjm : P.b 9 12) (erac : P.r 0 2) (erae : P.r 0 4) (erag : P.r 0 6) (erai : P.r 0 8) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erce : P.r 2 4) (ercg : P.r 2 6) (ercl : P.r 2 11) (erdf : P.r 3 5) (ereg : P.r 4 6) (erei : P.r 4 8) (erel : P.r 4 11) (erfl : P.r 5 11) (ergi : P.r 6 8) (ergl : P.r 6 11) (eril : P.r 8 11) (erim : P.r 8 12) : False :=
  fork0_7 P
    (fun erah => cyrageclfdbh P erag erah erbd erbh erce ercl erdf ereg erfl)
    (fun ebah => fork2_7 P
    (fun erch => cyraegchbdfl P erae eral erbd erbh ercg erch erdf ereg erfl)
    (fun ebch => piece12945 P ebab ebad ebah ebaj ebak ebbc ebbe ebbi ebbl ebcd ebch ebcj ebde ebdg ebdi ebdm ebef ebeh ebej ebfg ebfm ebgh ebgj ebgk ebhi ebhm ebij ebik ebjm erac erae erai erbd erbf erbh erbj erbk erce ercg ercl erdf ereg erei erel erfl ergi ergl eril erim))
theorem piece12978 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbi : P.b 1 8) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjm : P.b 9 12) (erac : P.r 0 2) (erae : P.r 0 4) (erag : P.r 0 6) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbj : P.r 1 9) (erbk : P.r 1 10) (erce : P.r 2 4) (ercg : P.r 2 6) (erci : P.r 2 8) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (ereg : P.r 4 6) (erei : P.r 4 8) (erel : P.r 4 11) (erfh : P.r 5 7) (ergi : P.r 6 8) (ergl : P.r 6 11) (ergm : P.r 6 12) (erhl : P.r 7 11) : False :=
  fork2_9 P
    (fun ercj => cyraecjbdfhl P erae eral erbd erbj erce ercj erdf erfh erhl)
    (fun ebcj => fork4_9 P
    (fun erej => cyracejbdfhl P erac eral erbd erbj erce erdf erej erfh erhl)
    (fun ebej => piece12976 P ebab ebad ebaf ebaj ebak ebbc ebbe ebbi ebbl ebcd ebcf ebcj ebde ebdi ebdm ebef ebej ebek ebfg ebfi ebgh ebgj ebgk ebhi ebhm ebij ebik ebjm erac erae erag erbd erbf erbj erbk erce ercg erci ercl erdf erdh ereg erei erel erfh ergi ergl ergm erhl))
theorem piece13011 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebbg : P.b 1 6) (ebbi : P.b 1 8) (ebbl : P.b 1 11) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjm : P.b 9 12) (erac : P.r 0 2) (erae : P.r 0 4) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbk : P.r 1 10) (erce : P.r 2 4) (ercg : P.r 2 6) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (ereg : P.r 4 6) (erei : P.r 4 8) (erel : P.r 4 11) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erjl : P.r 9 11) : False :=
  fork2_7 P
    (fun erch => cyraechbdfjl P erae eral erbd erbh erce erch erdf erfj erjl)
    (fun ebch => fork2_5 P
    (fun ercf => cyraecfbdhjl P erae eral erbd erbf erce ercf erdh erhj erjl)
    (fun ebcf => piece13009 P ebab ebad ebaf ebak ebbc ebbe ebbg ebbi ebbl ebbm ebcd ebcf ebch ebde ebdi ebdm ebef ebeh ebek ebfg ebfm ebgh ebgk ebhi ebhm ebij ebik ebjm erac erae erbd erbf erbh erbk erce ercg ercl erdf erdh ereg erei erel erem erfh erfj erhj erjl))
theorem piece13032 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebhm : P.b 7 12) (ebij : P.b 8 9) (ebjl : P.b 9 11) (erab : P.r 0 1) (erac : P.r 0 2) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erce : P.r 2 4) (ercg : P.r 2 6) (erci : P.r 2 8) (ereg : P.r 4 6) (erei : P.r 4 8) (erem : P.r 4 12) (ergi : P.r 6 8) (ergl : P.r 6 11) (eril : P.r 8 11) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrabjemligc P erab erac erbj ercg erej erem ergi eril erlm)
    (fun ebej => fork5_8 P
    (fun erfi => cyrabficeglm P erab eram erbf erce erci ereg erfi ergl erlm)
    (fun ebfi => piece13030 P ebab ebaj ebbc ebbl ebcd ebde ebef ebej ebfg ebfi ebgh ebhi ebhl ebhm ebij ebjl erab eram erbd erbf erbh erbj erbk erce ercg erci ereg erei ergi ergl eril erlm))
theorem piece13046 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebij : P.b 8 9) (ebik : P.b 8 10) (erac : P.r 0 2) (erad : P.r 0 3) (erae : P.r 0 4) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erce : P.r 2 4) (ercg : P.r 2 6) (ercl : P.r 2 11) (ercm : P.r 2 12) (ereg : P.r 4 6) (erei : P.r 4 8) (erel : P.r 4 11) (erem : P.r 4 12) (ergi : P.r 6 8) (ergl : P.r 6 11) (ergm : P.r 6 12) (eril : P.r 8 11) (erim : P.r 8 12) (erlm : P.r 11 12) : False :=
  fork2_7 P
    (fun erch => cyradbhclige P erad erae erbd erbh erch ercl ereg ergi eril)
    (fun ebch => fork4_7 P
    (fun ereh => cyracgilehbd P erac erad erbd erbh ercg ereh erel ergi eril)
    (fun ebeh => piece13044 P ebab ebad ebaj ebbc ebcd ebch ebef ebeh ebfg ebgh ebgj ebgk ebij ebik erac erad erae eram erbd erbf erce ercg ercl ercm ereg erei erem ergi ergl ergm eril erim erlm))
theorem piece13062 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebij : P.b 8 9) (ebik : P.b 8 10) (erac : P.r 0 2) (erae : P.r 0 4) (eraf : P.r 0 5) (eral : P.r 0 11) (erbd : P.r 1 3) (erbh : P.r 1 7) (erbj : P.r 1 9) (erce : P.r 2 4) (ercg : P.r 2 6) (erci : P.r 2 8) (ercl : P.r 2 11) (erdf : P.r 3 5) (ereg : P.r 4 6) (erei : P.r 4 8) (erel : P.r 4 11) (ergi : P.r 6 8) (ergl : P.r 6 11) (eril : P.r 8 11) (erim : P.r 8 12) : False :=
  fork6_9 P
    (fun ergj => cyraceigjbdf P erac eraf erbd erbj erce erdf erei ergi ergj)
    (fun ebgj => fork2_7 P
    (fun erch => cyraegichbdf P erae eraf erbd erbh erch erci erdf ereg ergi)
    (fun ebch => piece13060 P ebab ebaf ebaj ebbc ebcd ebch ebde ebef ebgh ebgj ebgk ebij ebik erac erae eraf eral erbd erbh erce ercg ercl erdf ereg erei erel ergi ergl eril erim))
theorem piece13083 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erac : P.r 0 2) (erae : P.r 0 4) (eraj : P.r 0 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erce : P.r 2 4) (ercg : P.r 2 6) (erci : P.r 2 8) (erdf : P.r 3 5) (erdh : P.r 3 7) (ereg : P.r 4 6) (erei : P.r 4 8) (erel : P.r 4 11) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) : False :=
  fork3_8 P
    (fun erdi => cyraecidbfhj P erae eraj erbd erbf erce erci erdi erfh erhj)
    (fun ebdi => fork4_7 P
    (fun ereh => cyracgehbdfj P erac eraj erbd erbh ercg erdf ereg ereh erfj)
    (fun ebeh => piece13081 P ebab ebaj ebak ebbc ebcd ebde ebdi ebef ebeh ebfg ebgh ebgk ebhi ebij ebik erac erae eraj erbd erbf erbh erce ercg erdf erdh ereg erei erel erem erfh erfj erhj))
theorem piece13094 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erac : P.r 0 2) (erae : P.r 0 4) (erak : P.r 0 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erce : P.r 2 4) (ercg : P.r 2 6) (erci : P.r 2 8) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) : False :=
  fork6_9 P
    (fun ergj => cyracgjbdfhk P erac erak erbd erbj ercg erdf erfh ergj erhk)
    (fun ebgj => fork2_7 P
    (fun erch => cyraechbdfjk P erae erak erbd erbh erce erch erdf erfj erjk)
    (fun ebch => piece13092 P ebab ebaj ebak ebbc ebcd ebch ebck ebde ebef ebfg ebgh ebgj ebhi ebij ebik erac erae erak erbd erbf erbh erce ercg erci ercl ercm erdf erdh erfh erfj erhj erjk))
theorem piece13135 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebbi : P.b 1 8) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjm : P.b 9 12) (ebkm : P.b 10 12) (erac : P.r 0 2) (erae : P.r 0 4) (erag : P.r 0 6) (erai : P.r 0 8) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erdl : P.r 3 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) : False :=
  fork1_4 P
    (fun erbe => cyracldfhjbe P erac erae erbe erbj ercl erdf erdl erfh erhj)
    (fun ebbe => fork4_7 P
    (fun ereh => cyracljfdbhe P erac erae erbd erbh ercl erdf ereh erfj erjl)
    (fun ebeh => piece13133 P ebab ebad ebaf ebah ebaj ebak ebbc ebbe ebbg ebbi ebbm ebcd ebck ebde ebdg ebef ebeh ebfg ebfi ebgh ebgj ebhi ebhm ebij ebik ebjm ebkm erac erae erag erai eram erbd erbf erbk erbl ercl erdf erdh erdk erdl erfh erfj erfk erhj erhk erjk erjl erkl))
theorem piece13158 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (ebjm : P.b 9 12) (erab : P.r 0 1) (erac : P.r 0 2) (erae : P.r 0 4) (erag : P.r 0 6) (erai : P.r 0 8) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) : False :=
  fork4_9 P
    (fun erej => cyrablkhfdje P erab erae erbl erdf erdj erej erfh erhk erkl)
    (fun ebej => fork5_8 P
    (fun erfi => cyrabdhjklfi P erab erai erbd erdh erfi erfl erhj erjk erkl)
    (fun ebfi => piece13156 P ebab ebaj ebbc ebbm ebcd ebde ebef ebej ebfg ebfi ebgh ebhi ebhm ebij ebjm erab erac erag erai erbd erbf erdf erdh erdl erfh erfj erfl erhj erhk erhl erjk erjl erkl))
theorem piece13173 (ebab : P.b 0 1) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjm : P.b 9 12) (erac : P.r 0 2) (erag : P.r 0 6) (erai : P.r 0 8) (erbc : P.r 1 2) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erdl : P.r 3 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) : False :=
  fork3_6 P
    (fun erdg => cyracbfhjkdg P erac erag erbc erbf erdg erdk erfh erhj erjk)
    (fun ebdg => fork0_3 P
    (fun erad => cyracblkjhfd P erac erad erbc erbl erdf erfh erhj erjk erkl)
    (fun ebad => piece13171 P ebab ebad ebbc ebbm ebcd ebde ebdg ebef ebeh ebfg ebgh ebgj ebhi ebij ebjm erac erai erbc erbd erbf erbl erdf erdh erdk erdl erfh erfj erfl erhj erhk erhl erjk erjl erkl))
theorem piece13184 (ebab : P.b 0 1) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (ebjm : P.b 9 12) (erac : P.r 0 2) (erag : P.r 0 6) (erai : P.r 0 8) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbf : P.r 1 5) (erbk : P.r 1 10) (erce : P.r 2 4) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erjl : P.r 9 11) : False :=
  fork5_8 P
    (fun erfi => cyracebdhjfi P erac erai erbd erbe erce erdh erfi erfj erhj)
    (fun ebfi => fork0_3 P
    (fun erad => cyracebkjhfd P erac erad erbe erbk erce erdf erfh erhj erjk)
    (fun ebad => piece13182 P ebab ebad ebbc ebbe ebcd ebcj ebde ebef ebfg ebfi ebgh ebhi ebhm ebij ebjm erac erag erai erbd erbe erbf erce erdf erdh erdj erdk erfh erfj erfk erhj erhk erjk erjl))
theorem piece13195 (ebab : P.b 0 1) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (ebjm : P.b 9 12) (erac : P.r 0 2) (erae : P.r 0 4) (erai : P.r 0 8) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbj : P.r 1 9) (erce : P.r 2 4) (ercg : P.r 2 6) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (ereg : P.r 4 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) : False :=
  fork4_7 P
    (fun ereh => cyracgbjfdhe P erac erae erbg erbj ercg erdf erdh ereh erfj)
    (fun ebeh => fork5_8 P
    (fun erfi => cyracegbdhfi P erac erai erbd erbg erce erdh ereg erfh erfi)
    (fun ebfi => piece13193 P ebab ebbc ebbg ebcd ebcj ebde ebef ebeh ebfg ebfi ebgh ebhi ebhm ebij ebjm erac erai erbd erbf erbg erbj erce erdf erdh erdj ereg erfh erfj erhj erhk erhl))
theorem piece13206 (ebab : P.b 0 1) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (ebjm : P.b 9 12) (erac : P.r 0 2) (erae : P.r 0 4) (erag : P.r 0 6) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erce : P.r 2 4) (ercg : P.r 2 6) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (ereg : P.r 4 6) (erei : P.r 4 8) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (ergi : P.r 6 8) : False :=
  fork2_9 P
    (fun ercj => cyracjdfbige P erac erae erbf erbi ercj erdf erdj ereg ergi)
    (fun ebcj => fork4_7 P
    (fun ereh => cyracgibfdhe P erac erae erbf erbi ercg erdf erdh ereh ergi)
    (fun ebeh => piece13204 P ebab ebbc ebbi ebcd ebcj ebde ebef ebeh ebfg ebfm ebgh ebhi ebhm ebij ebjm erac erag erbd erbf erbh erbi erce erdf erdh ereg erei erfh erfj erfk erfl ergi))
theorem piece13217 (ebab : P.b 0 1) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (erac : P.r 0 2) (erae : P.r 0 4) (erag : P.r 0 6) (erai : P.r 0 8) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbm : P.r 1 12) (erce : P.r 2 4) (ercg : P.r 2 6) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (ereg : P.r 4 6) (erei : P.r 4 8) (ergi : P.r 6 8) (ergm : P.r 6 12) (erim : P.r 8 12) : False :=
  fork4_7 P
    (fun ereh => cyracgimbdhe P erac erae erbd erbm ercg erdh ereh ergi erim)
    (fun ebeh => fork0_3 P
    (fun erad => cyracegimbfd P erac erad erbf erbm erce erdf ereg ergi erim)
    (fun ebad => piece13215 P ebab ebad ebbc ebbm ebcd ebcj ebde ebdm ebef ebeh ebfg ebfm ebgh ebgj ebhi ebij erac erag erai erbd erbf erbm erce erdf erdh erdj erdk erdl ereg erei ergi ergm erim))
theorem piece13473 (ebab : P.b 0 1) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebci : P.b 2 8) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebhj : P.b 7 9) (ebhk : P.b 7 10) (ebij : P.b 8 9) (eram : P.r 0 12) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (ercm : P.r 2 12) (erdg : P.r 3 6) (erdi : P.r 3 8) (ereg : P.r 4 6) (erei : P.r 4 8) (erej : P.r 4 9) (erfm : P.r 5 12) (ergi : P.r 6 8) (erhm : P.r 7 12) (erik : P.r 8 10) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork2_6 P
    (fun ercg => cyrbdiejkmcg P erbd erbg ercg ercm erdi erei erej erjk erkm)
    (fun ebcg => fork2_4 P
    (fun erce => cyrbdgikjmce P erbd erbe erce ercm erdg ergi erik erjk erjm)
    (fun ebce => piece13471 P ebab ebbc ebcd ebce ebcg ebci ebcj ebck ebde ebef ebfg ebfi ebgh ebgm ebhi ebhj ebhk ebij eram erbd erbe erbg ercm erdg erdi ereg erei erej erfm ergi erhm erik erjk erjm erkm))
theorem piece13512 (ebab : P.b 0 1) (ebbc : P.b 1 2) (ebbf : P.b 1 5) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebci : P.b 2 8) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdf : P.b 3 5) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfi : P.b 5 8) (ebhi : P.b 7 8) (ebhj : P.b 7 9) (ebhk : P.b 7 10) (ebij : P.b 8 9) (eram : P.r 0 12) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (ercm : P.r 2 12) (erdg : P.r 3 6) (erdi : P.r 3 8) (ereg : P.r 4 6) (erei : P.r 4 8) (erej : P.r 4 9) (erfm : P.r 5 12) (ergi : P.r 6 8) (erhm : P.r 7 12) (erik : P.r 8 10) (erjk : P.r 9 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  fork2_6 P
    (fun ercg => cyrbdiejkmcg P erbd erbg ercg ercm erdi erei erej erjk erkm)
    (fun ebcg => fork2_4 P
    (fun erce => cyrbdgikjmce P erbd erbe erce ercm erdg ergi erik erjk erjm)
    (fun ebce => piece13510 P ebab ebbc ebbf ebbm ebcd ebce ebcg ebci ebcj ebck ebde ebdf ebef ebeh ebfi ebhi ebhj ebhk ebij eram erbd erbe erbg ercm erdi ereg erei erej erfm ergi erhm erik erjk erjm erkm))
theorem piece13733 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdm : P.r 3 12) (erek : P.r 4 10) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork6_12 P
    (fun ergm => fork6_9 P
    (fun ergj => cyrbdfhklmgj P erbd erbj erdf erfh ergj ergm erhk erkl erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfhjkldgm P erbf erbm erdg erdl erfh ergm erhj erjk erkl)
    (fun ebdg => star1 P
    (fun erab _ => fork0_11 P
    (fun eral => cyrabmkjhfdl P erab eral erbm erdf erdl erfh erhj erjk erkm)
    (fun ebal => fork0_3 P
    (fun erad => cyrablmkjhfd P erab erad erbl erdf erfh erhj erjk erkm erlm)
    (fun ebad => fork0_7 P
    (fun erah => cyrablmkjfdh P erab erah erbl erdf erdh erfj erjk erkm erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyrablmkjhdf P erab eraf erbl erdf erdh erhj erjk erkm erlm)
    (fun ebaf => star3 P
    (fun erad _ => cyrablmkjhfd P erab erad erbl erdf erfh erhj erjk erkm erlm)
    (fun _ ebbd => cybadbckgfehij P ebad ebaj ebbc ebbd ebck ebef ebeh ebfg ebgk ebhi ebij)
    (fun ercd ebcd => star5 P
    (fun eraf _ => cyrabhjkmldf P erab eraf erbh erdf erdl erhj erjk erkm erlm)
    (fun _ ebbf => cybafbcdehgjil P ebaf ebal ebbc ebbf ebcd ebde ebeh ebgh ebgj ebij ebil)
    (fun ercf _ => cyrbfcdhjkml P erbf erbl ercd ercf erdh erhj erjk erkm erlm)
    (fun _ ebdf => cybafdcbehgjil P ebaf ebal ebbc ebbe ebcd ebdf ebeh ebgh ebgj ebij ebil)
    (fun eref _ => cyrbdhjlmkef P erbd erbf erdh eref erek erhj erjl erkm erlm)
    (fun erfg _ => cyrbfgmdlkjh P erbf erbh erdl erdm erfg ergm erhj erjk erkl)
    (fun _ ebfh => cybafhebcdgjil P ebaf ebal ebbc ebbe ebcd ebdg ebeh ebfh ebgj ebij ebil)
    (fun erfi _ => cyrbdhjlmkif P erbd erbf erdh erfi erhj erik erjl erkm erlm)
    (fun _ ebfj => cybafjebcdghil P ebaf ebal ebbc ebbe ebcd ebdg ebej ebfj ebgh ebhi ebil)
    (fun _ ebfk => cybajihgdcbefk P ebaj ebak ebbc ebbe ebcd ebdg ebef ebfk ebgh ebhi ebij)
    (fun _ ebfl => cybaflebcdghij P ebaf ebaj ebbc ebbe ebcd ebdg ebel ebfl ebgh ebhi ebij)
    (fun _ ebfm => cybafmcbedgjih P ebaf ebah ebbc ebbe ebcm ebde ebdg ebfm ebgj ebhi ebij))
    (fun erde _ => cyrbdekmljhf P erbd erbf erde erek erfh erhj erjl erkm erlm)
    (fun _ ebdf => cybafdcbehgjil P ebaf ebal ebbc ebbe ebcd ebdf ebeh ebgh ebgj ebij ebil)
    (fun erdg _ => cyrbdgmfhjkl P erbd erbl erdg erfh erfm ergm erhj erjk erkl)
    (fun _ ebdh => cybahdcbefgjil P ebah ebal ebbc ebbe ebcd ebdh ebef ebfg ebgj ebij ebil)
    (fun erdi _ => cyrbdikmljhf P erbd erbf erdi erfh erhj erik erjl erkm erlm)
    (fun _ ebdj => cybajdcbefghil P ebaj ebal ebbc ebbe ebcd ebdj ebef ebfg ebgh ebhi ebil)
    (fun _ ebdk => cybajihgfebcdk P ebaj ebak ebbc ebbe ebcd ebdk ebef ebfg ebgh ebhi ebij)
    (fun _ ebdl => cybajihgfebcdl P ebaj ebal ebbc ebbe ebcd ebdl ebef ebfg ebgh ebhi ebij)
    (fun _ ebdm => cybajihgfebcdm P ebaj ebam ebbc ebbe ebcd ebdm ebef ebfg ebgh ebhi ebij))))))
    (fun erbc _ => fork2_11 P
    (fun ercl => cyrbcldfhjkm P erbc erbm ercl erdf erdl erfh erhj erjk erkm)
    (fun ebcl => fork2_9 P
    (fun ercj => cyrbcjdfhkml P erbc erbl ercj erdf erdj erfh erhk erkm erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbchdfjkml P erbc erbl erch erdf erdh erfj erjk erkm erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbcfdhjkml P erbc erbl ercf erdf erdh erhj erjk erkm erlm)
    (fun ebcf => star3 P
    (fun erad ebad => star5 P
    (fun eraf _ => cyradhjkmlbf P erad eraf erbf erbl erdh erhj erjk erkm erlm)
    (fun _ ebbf => cybabfclijghed P ebab ebad ebbf ebcf ebcl ebde ebeh ebgh ebgj ebij ebil)
    (fun ercf _ => cyrbcfdlmkjh P erbc erbh ercf erdf erdl erhj erjk erkm erlm)
    (fun _ ebdf => cybabehgjilcfd P ebab ebad ebbe ebcf ebcl ebdf ebeh ebgh ebgj ebij ebil)
    (fun eref _ => cyrbdhjlmkef P erbd erbf erdh eref erek erhj erjl erkm erlm)
    (fun erfg _ => cyrbfgmdlkjh P erbf erbh erdl erdm erfg ergm erhj erjk erkl)
    (fun _ ebfh => cybabehfclijgd P ebab ebad ebbe ebcf ebcl ebdg ebeh ebfh ebgj ebij ebil)
    (fun erfi _ => cyrbdhjlmkif P erbd erbf erdh erfi erhj erik erjl erkm erlm)
    (fun _ ebfj => cybabedghilcfj P ebab ebaj ebbe ebcf ebcl ebde ebdg ebfj ebgh ebhi ebil)
    (fun _ ebfk => cybabedghijcfk P ebab ebak ebbe ebcf ebcj ebde ebdg ebfk ebgh ebhi ebij)
    (fun _ ebfl => cybabelfcjihgd P ebab ebad ebbe ebcf ebcj ebdg ebel ebfl ebgh ebhi ebij)
    (fun _ ebfm => cybabedgjihcfm P ebab ebam ebbe ebcf ebch ebde ebdg ebfm ebgj ebhi ebij))
    (fun _ ebbd => cybabdclihgfej P ebab ebaj ebbd ebcd ebcl ebef ebej ebfg ebgh ebhi ebil)
    (fun ercd _ => cyrbcdfhjkml P erbc erbl ercd erdf erfh erhj erjk erkm erlm)
    (fun erde _ => cyrbdekmljhf P erbd erbf erde erek erfh erhj erjl erkm erlm)
    (fun _ ebdf => cybabefdclihgj P ebab ebaj ebbe ebcd ebcl ebdf ebef ebgh ebgj ebhi ebil)
    (fun erdg _ => cyrbdgmfhjkl P erbd erbl erdg erfh erfm ergm erhj erjk erkl)
    (fun _ ebdh => cybabehdclifgj P ebab ebaj ebbe ebcd ebcl ebdh ebeh ebfg ebfi ebgj ebil)
    (fun erdi _ => cyrbdikmljhf P erbd erbf erdi erfh erhj erik erjl erkm erlm)
    (fun _ ebdj => cybabefghilcdj P ebab ebaj ebbe ebcd ebcl ebdj ebef ebfg ebgh ebhi ebil)
    (fun _ ebdk => cybabefghijcdk P ebab ebak ebbe ebcd ebcj ebdk ebef ebfg ebgh ebhi ebij)
    (fun _ ebdl => cybabeldchifgj P ebab ebaj ebbe ebcd ebch ebdl ebel ebfg ebfi ebgj ebhi)
    (fun _ ebdm => cybabefgjihcdm P ebab ebam ebbe ebcd ebch ebdm ebef ebfg ebgj ebhi ebij))))))
    (fun _ ebbd => cybajghifebdck P ebaj ebak ebbd ebbe ebcd ebck ebef ebfi ebgh ebgj ebhi)
    (fun erbe _ => cyrbdfhjlmke P erbd erbe erdf erek erfh erhj erjl erkm erlm)
    (fun _ ebbf => cybabfedcmihgj P ebab ebaj ebbf ebcd ebcm ebde ebef ebgh ebgj ebhi ebim)
    (fun erbg _ => cyrbdfhjklmg P erbd erbg erdf erfh ergm erhj erjk erkl erlm)
    (fun _ ebbh => cybabhedcmifgj P ebab ebaj ebbh ebcd ebcm ebde ebeh ebfg ebfi ebgj ebim)
    (fun erbi _ => cyrbdfhjlmki P erbd erbi erdf erfh erhj erik erjl erkm erlm)
    (fun _ ebbj => cybajbefihgdck P ebaj ebak ebbe ebbj ebcd ebck ebdg ebef ebfi ebgh ebhi)
    (fun _ ebbk => cybajehifgdcbk P ebaj ebak ebbc ebbk ebcd ebdg ebeh ebej ebfg ebfi ebhi)
    (fun _ ebbl => cybabledcmifgj P ebab ebaj ebbl ebcd ebcm ebde ebel ebfg ebfi ebgj ebim)
    (fun _ ebbm => cybajefihgdcbm P ebaj ebam ebbc ebbm ebcd ebdg ebef ebej ebfi ebgh ebhi))))
    (fun ebgm => fork0_11 P
    (fun eral => fork0_7 P
    (fun erah => cyrahbdfjkml P erah eral erbd erbh erdf erfj erjk erkm erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyrafbdhjkml P eraf eral erbd erbf erdh erhj erjk erkm erlm)
    (fun ebaf => fork0_3 P
    (fun erad => cyradbfhjkml P erad eral erbd erbf erfh erhj erjk erkm erlm)
    (fun ebad => star1 P
    (fun erab _ => cyrabdfhjkml P erab eral erbd erdf erfh erhj erjk erkm erlm)
    (fun erbc ebbc => fork2_11 P
    (fun ercl => cyrbclmkjhfd P erbc erbd ercl erdf erfh erhj erjk erkm erlm)
    (fun ebcl => fork2_7 P
    (fun erch => cyrbchdfjkml P erbc erbl erch erdf erdh erfj erjk erkm erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbcfdhjkml P erbc erbl ercf erdf erdh erhj erjk erkm erlm)
    (fun ebcf => fork2_9 P
    (fun ercj => cyrbcjdfhkml P erbc erbl ercj erdf erdj erfh erhk erkm erlm)
    (fun ebcj => star3 P
    (fun erad _ => cyradbmkjhfl P erad eral erbd erbm erfh erfl erhj erjk erkm)
    (fun _ ebbd => cybadbcjimghef P ebad ebaf ebbc ebbd ebcj ebef ebeh ebgh ebgm ebij ebim)
    (fun ercd _ => cyrbcdfhjkml P erbc erbl ercd erdf erfh erhj erjk erkm erlm)
    (fun erde _ => cyrbdekmljhf P erbd erbf erde erek erfh erhj erjl erkm erlm)
    (fun _ ebdf => cybabehgmijcfd P ebab ebad ebbe ebcf ebcj ebdf ebeh ebgh ebgm ebij ebim)
    (fun erdg ebdg => star5 P
    (fun eraf _ => cyrafbhjkmdl P eraf eral erbf erbh erdl erdm erhj erjk erkm)
    (fun _ ebbf => cybabfcjimghed P ebab ebad ebbf ebcf ebcj ebde ebeh ebgh ebgm ebij ebim)
    (fun ercf _ => cyrbcfdlmkjh P erbc erbh ercf erdf erdl erhj erjk erkm erlm)
    (fun _ ebdf => cybabehgmijcdf P ebab ebaf ebbe ebcd ebcj ebdf ebeh ebgh ebgm ebij ebim)
    (fun eref _ => cyrbdhjlmkef P erbd erbf erdh eref erek erhj erjl erkm erlm)
    (fun erfg _ => cyrbfgdhjkml P erbf erbl erdg erdh erfg erhj erjk erkm erlm)
    (fun _ ebfh => cybabedgmijchf P ebab ebaf ebbe ebch ebcj ebde ebdg ebfh ebgm ebij ebim)
    (fun erfi _ => cyrbdhjlmkif P erbd erbf erdh erfi erhj erik erjl erkm erlm)
    (fun _ ebfj => cybabedghilcfj P ebab ebaj ebbe ebcf ebcl ebde ebdg ebfj ebgh ebhi ebil)
    (fun _ ebfk => cybabedghijcfk P ebab ebak ebbe ebcf ebcj ebde ebdg ebfk ebgh ebhi ebij)
    (fun _ ebfl => cybabedghijclf P ebab ebaf ebbe ebcj ebcl ebde ebdg ebfl ebgh ebhi ebij)
    (fun _ ebfm => cybabedghijcmf P ebab ebaf ebbe ebcj ebcm ebde ebdg ebfm ebgh ebhi ebij))
    (fun _ ebdh => cybabefgmijchd P ebab ebad ebbe ebch ebcj ebdh ebef ebfg ebgm ebij ebim)
    (fun erdi _ => cyrbdikmljhf P erbd erbf erdi erfh erhj erik erjl erkm erlm)
    (fun _ ebdj => cybabefghilcjd P ebab ebad ebbe ebcj ebcl ebdj ebef ebfg ebgh ebhi ebil)
    (fun _ ebdk => cybabefghijcdk P ebab ebak ebbe ebcd ebcj ebdk ebef ebfg ebgh ebhi ebij)
    (fun _ ebdl => cybabefghijcld P ebab ebad ebbe ebcj ebcl ebdl ebef ebfg ebgh ebhi ebij)
    (fun _ ebdm => cybabefghijcmd P ebab ebad ebbe ebcj ebcm ebdm ebef ebfg ebgh ebhi ebij))))))
    (fun _ ebbd => cybabdckgfejih P ebab ebah ebbd ebcd ebck ebef ebej ebfg ebgk ebhi ebij)
    (fun erbe _ => cyrbdfhjlmke P erbd erbe erdf erek erfh erhj erjl erkm erlm)
    (fun _ ebbf => cybabfedckghij P ebab ebaj ebbf ebcd ebck ebde ebef ebgh ebgk ebhi ebij)
    (fun erbg _ => fork6_11 P
    (fun ergl => cyrbdfhjkmlg P erbd erbg erdf erfh ergl erhj erjk erkm erlm)
    (fun ebgl => fork3_6 P
    (fun erdg => cyrbfhjkmldg P erbf erbg erdg erdl erfh erhj erjk erkm erlm)
    (fun ebdg => fork6_9 P
    (fun ergj => cyrbgjdfhkml P erbg erbl erdf erdj erfh ergj erhk erkm erlm)
    (fun ebgj => star3 P
    (fun erad _ => cyradbmkjhfl P erad eral erbd erbm erfh erfl erhj erjk erkm)
    (fun _ ebbd => cybadbckgjihef P ebad ebaf ebbc ebbd ebck ebef ebeh ebgj ebgk ebhi ebij)
    (fun ercd ebcd => star5 P
    (fun eraf _ => cyrafbhjkmdl P eraf eral erbf erbh erdl erdm erhj erjk erkm)
    (fun _ ebbf => cybafbcdehglij P ebaf ebaj ebbc ebbf ebcd ebde ebeh ebgh ebgl ebij ebil)
    (fun ercf _ => cyrbfcdhjkml P erbf erbl ercd ercf erdh erhj erjk erkm erlm)
    (fun _ ebdf => cybafdcbehglij P ebaf ebaj ebbc ebbe ebcd ebdf ebeh ebgh ebgl ebij ebil)
    (fun eref _ => cyrbdhjlmkef P erbd erbf erdh eref erek erhj erjl erkm erlm)
    (fun erfg _ => cyrbgfdlmkjh P erbg erbh erdf erdl erfg erhj erjk erkm erlm)
    (fun _ ebfh => cybafhebcdglij P ebaf ebaj ebbc ebbe ebcd ebdg ebeh ebfh ebgl ebij ebil)
    (fun erfi _ => cyrbdhjlmkif P erbd erbf erdh erfi erhj erik erjl erkm erlm)
    (fun _ ebfj => cybafjebcdglih P ebaf ebah ebbc ebbe ebcd ebdg ebej ebfj ebgl ebhi ebil)
    (fun _ ebfk => cybahijgdcbefk P ebah ebak ebbc ebbe ebcd ebdg ebef ebfk ebgj ebhi ebij)
    (fun _ ebfl => cybaflebcdgjih P ebaf ebah ebbc ebbe ebcd ebdg ebel ebfl ebgj ebhi ebij)
    (fun _ ebfm => cybafmcbedgjih P ebaf ebah ebbc ebbe ebcm ebde ebdg ebfm ebgj ebhi ebij))
    (fun erde _ => cyrbdekmljhf P erbd erbf erde erek erfh erhj erjl erkm erlm)
    (fun _ ebdf => cybafdcbehglij P ebaf ebaj ebbc ebbe ebcd ebdf ebeh ebgh ebgl ebij ebil)
    (fun erdg _ => cyrbgdfhjkml P erbg erbl erdf erdg erfh erhj erjk erkm erlm)
    (fun _ ebdh => cybahdcbefglij P ebah ebaj ebbc ebbe ebcd ebdh ebef ebfg ebgl ebij ebil)
    (fun erdi _ => cyrbdikmljhf P erbd erbf erdi erfh erhj erik erjl erkm erlm)
    (fun _ ebdj => cybahilgfebcdj P ebah ebaj ebbc ebbe ebcd ebdj ebef ebfg ebgl ebhi ebil)
    (fun _ ebdk => cybahijgfebcdk P ebah ebak ebbc ebbe ebcd ebdk ebef ebfg ebgj ebhi ebij)
    (fun _ ebdl => cybadlebckghif P ebad ebaf ebbc ebbe ebck ebdl ebel ebfi ebgh ebgk ebhi)
    (fun _ ebdm => cybadmcbefgjih P ebad ebah ebbc ebbe ebcm ebdm ebef ebfg ebgj ebhi ebij)))))
    (fun _ ebbh => cybabhedckgfij P ebab ebaj ebbh ebcd ebck ebde ebeh ebfg ebfi ebgk ebij)
    (fun erbi _ => cyrbdfhjlmki P erbd erbi erdf erfh erhj erik erjl erkm erlm)
    (fun _ ebbj => cybajbcdefghim P ebaj ebam ebbc ebbj ebcd ebde ebef ebfg ebgh ebhi ebim)
    (fun _ ebbk => cybajihgfedcbk P ebaj ebak ebbc ebbk ebcd ebde ebef ebfg ebgh ebhi ebij)
    (fun _ ebbl => cybabledckgfih P ebab ebah ebbl ebcd ebck ebde ebel ebfg ebfi ebgk ebhi)
    (fun _ ebbm => cybabmcdefghij P ebab ebaj ebbm ebcd ebcm ebde ebef ebfg ebgh ebhi ebij)))))
    (fun ebal => piece13731 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcm ebde ebdi ebef ebeh ebej ebem ebfg ebfi ebgh ebgk ebgm ebhi ebij ebil ebim erbd erbf erbh erbj erbl erbm erdf erdh erdj erdl erdm erek erfh erfj erfl erhj erhk erik erjk erjl erkm erlm))
theorem piece14258 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erek : P.r 4 10) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork4_9 P
    (fun erej => cyrbdfhlmkej P erbd erbj erdf erej erek erfh erhl erkm erlm)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbdfjlmkeh P erbd erbh erdf ereh erek erfj erjl erkm erlm)
    (fun ebeh => fork1_4 P
    (fun erbe => cyrbekdfhjlm P erbe erbm erdf erdk erek erfh erhj erjl erlm)
    (fun ebbe => fork0_7 P
    (fun erah => cyrahbdfjklm P erah eram erbd erbh erdf erfj erjk erkl erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyrafbdhjklm P eraf eram erbd erbf erdh erhj erjk erkl erlm)
    (fun ebaf => fork0_3 P
    (fun erad => cyradbfhjklm P erad eram erbd erbf erfh erhj erjk erkl erlm)
    (fun ebad => fork2_11 P
    (fun ercl => fork2_7 P
    (fun erch => cyrbdfjkmlch P erbd erbh erch ercl erdf erfj erjk erkm erlm)
    (fun ebch => fork2_9 P
    (fun ercj => cyrbdfhkmlcj P erbd erbj ercj ercl erdf erfh erhk erkm erlm)
    (fun ebcj => fork2_5 P
    (fun ercf => cyrbdhjkmlcf P erbd erbf ercf ercl erdh erhj erjk erkm erlm)
    (fun ebcf => star1 P
    (fun erab _ => cyrabdfhjklm P erab eram erbd erdf erfh erhj erjk erkl erlm)
    (fun erbc _ => cyrbclmkjhfd P erbc erbd ercl erdf erfh erhj erjk erkm erlm)
    (fun _ ebbd => cybabdcjikghef P ebab ebaf ebbd ebcd ebcj ebef ebeh ebgh ebgk ebij ebik)
    (fun erbe _ => cyrbdfhjlmke P erbd erbe erdf erek erfh erhj erjl erkm erlm)
    (fun _ ebbf => cybabfcjikghed P ebab ebad ebbf ebcf ebcj ebde ebeh ebgh ebgk ebij ebik)
    (fun erbg _ => fork6_9 P
    (fun ergj => cyrbgjdfhkml P erbg erbl erdf erdj erfh ergj erhk erkm erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfhjkmldg P erbf erbg erdg erdl erfh erhj erjk erkm erlm)
    (fun ebdg => star3 P
    (fun erad _ => cyradblkjhfm P erad eram erbd erbl erfh erfm erhj erjk erkl)
    (fun _ ebbd => cybadbcjikghef P ebad ebaf ebbc ebbd ebcj ebef ebeh ebgh ebgk ebij ebik)
    (fun ercd _ => cyrbdclfhjkm P erbd erbm ercd ercl erfh erfl erhj erjk erkm)
    (fun erde _ => cyrbdekfhjlm P erbd erbm erde erek erfh erfk erhj erjl erlm)
    (fun _ ebdf => cybabehgkijcfd P ebab ebad ebbe ebcf ebcj ebdf ebeh ebgh ebgk ebij ebik)
    (fun erdg _ => cyrbgdfhjkml P erbg erbl erdf erdg erfh erhj erjk erkm erlm)
    (fun _ ebdh => cybabefgkijchd P ebab ebad ebbe ebch ebcj ebdh ebef ebfg ebgk ebij ebik)
    (fun erdi _ => star5 P
    (fun eraf _ => cyrafbhjkldm P eraf eram erbf erbh erdl erdm erhj erjk erkl)
    (fun _ ebbf => cybadehgkijcbf P ebad ebaf ebbc ebbf ebcj ebde ebeh ebgh ebgk ebij ebik)
    (fun ercf _ => cyrbfcldmkjh P erbf erbh ercf ercl erdl erdm erhj erjk erkm)
    (fun _ ebdf => cybabehgkijcdf P ebab ebaf ebbe ebcd ebcj ebdf ebeh ebgh ebgk ebij ebik)
    (fun eref _ => cyrbfekdmljh P erbf erbh erdk erdm eref erek erhj erjl erlm)
    (fun erfg _ => cyrbgfdlmkjh P erbg erbh erdf erdl erfg erhj erjk erkm erlm)
    (fun _ ebfh => cybabedgkijchf P ebab ebaf ebbe ebch ebcj ebde ebdg ebfh ebgk ebij ebik)
    (fun erfi _ => cyrbfidhjkml P erbf erbl erdh erdi erfi erhj erjk erkm erlm)
    (fun _ ebfj => cybabedgkihcjf P ebab ebaf ebbe ebch ebcj ebde ebdg ebfj ebgk ebhi ebik)
    (fun _ ebfk => cybabehijgdckf P ebab ebaf ebbe ebcd ebck ebdg ebeh ebfk ebgj ebhi ebij)
    (fun _ ebfl => cybabedgjihcfl P ebab ebal ebbe ebcf ebch ebde ebdg ebfl ebgj ebhi ebij)
    (fun _ ebfm => cybafmcbedgjih P ebaf ebah ebbc ebbe ebcm ebde ebdg ebfm ebgj ebhi ebij))
    (fun _ ebdj => cybabefgkihcjd P ebab ebad ebbe ebch ebcj ebdj ebef ebfg ebgk ebhi ebik)
    (fun _ ebdk => cybabehijgfckd P ebab ebad ebbe ebcf ebck ebdk ebeh ebfg ebgj ebhi ebij)
    (fun _ ebdl => cybabefgjihcdl P ebab ebal ebbe ebcd ebch ebdl ebef ebfg ebgj ebhi ebij)
    (fun _ ebdm => cybadmcbefgjih P ebad ebah ebbc ebbe ebcm ebdm ebef ebfg ebgj ebhi ebij))))
    (fun _ ebbh => cybabhcjikgfed P ebab ebad ebbh ebch ebcj ebde ebef ebfg ebgk ebij ebik)
    (fun erbi _ => star3 P
    (fun erad _ => cyradblkjhfm P erad eram erbd erbl erfh erfm erhj erjk erkl)
    (fun _ ebbd => cybadbcjikghef P ebad ebaf ebbc ebbd ebcj ebef ebeh ebgh ebgk ebij ebik)
    (fun ercd _ => cyrbdclfhjkm P erbd erbm ercd ercl erfh erfl erhj erjk erkm)
    (fun erde _ => cyrbdekfhjlm P erbd erbm erde erek erfh erfk erhj erjl erlm)
    (fun _ ebdf => cybabehgkijcfd P ebab ebad ebbe ebcf ebcj ebdf ebeh ebgh ebgk ebij ebik)
    (fun erdg ebdg => star5 P
    (fun eraf _ => cyrafbhjkldm P eraf eram erbf erbh erdl erdm erhj erjk erkl)
    (fun _ ebbf => cybabfcdehgkij P ebab ebaj ebbf ebcd ebcf ebde ebeh ebgh ebgk ebij ebik)
    (fun ercf _ => cyrbfcldmkjh P erbf erbh ercf ercl erdl erdm erhj erjk erkm)
    (fun _ ebdf => cybabehgkijcdf P ebab ebaf ebbe ebcd ebcj ebdf ebeh ebgh ebgk ebij ebik)
    (fun eref _ => cyrbfekdmljh P erbf erbh erdk erdm eref erek erhj erjl erlm)
    (fun erfg _ => cyrbfgdhjkml P erbf erbl erdg erdh erfg erhj erjk erkm erlm)
    (fun _ ebfh => cybabedgkijchf P ebab ebaf ebbe ebch ebcj ebde ebdg ebfh ebgk ebij ebik)
    (fun erfi _ => cyrbhjkmldfi P erbh erbi erdf erdl erfi erhj erjk erkm erlm)
    (fun _ ebfj => cybajfcbedghik P ebaj ebak ebbc ebbe ebcf ebde ebdg ebfj ebgh ebhi ebik)
    (fun _ ebfk => cybadghijebcfk P ebad ebak ebbc ebbe ebcf ebdg ebej ebfk ebgh ebhi ebij)
    (fun _ ebfl => cybabedghijcfl P ebab ebal ebbe ebcf ebcj ebde ebdg ebfl ebgh ebhi ebij)
    (fun _ ebfm => cybafmcbedghij P ebaf ebaj ebbc ebbe ebcm ebde ebdg ebfm ebgh ebhi ebij))
    (fun _ ebdh => cybabefgkijchd P ebab ebad ebbe ebch ebcj ebdh ebef ebfg ebgk ebij ebik)
    (fun erdi _ => cyrbidfhjkml P erbi erbl erdf erdi erfh erhj erjk erkm erlm)
    (fun _ ebdj => cybabefghikcjd P ebab ebad ebbe ebcj ebck ebdj ebef ebfg ebgh ebhi ebik)
    (fun _ ebdk => cybabejihgfckd P ebab ebad ebbe ebcf ebck ebdk ebej ebfg ebgh ebhi ebij)
    (fun _ ebdl => cybabefghijcdl P ebab ebal ebbe ebcd ebcj ebdl ebef ebfg ebgh ebhi ebij)
    (fun _ ebdm => cybadmcbefghij P ebad ebaj ebbc ebbe ebcm ebdm ebef ebfg ebgh ebhi ebij))
    (fun _ ebbj => cybabjckihgfed P ebab ebad ebbj ebcj ebck ebde ebef ebfg ebgh ebhi ebik)
    (fun _ ebbk => cybabkcfghijed P ebab ebad ebbk ebcf ebck ebde ebej ebfg ebgh ebhi ebij)
    (fun _ ebbl => cybadefghijcbl P ebad ebal ebbc ebbl ebcj ebde ebef ebfg ebgh ebhi ebij)
    (fun _ ebbm => cybabmcdefghij P ebab ebaj ebbm ebcd ebcm ebde ebef ebfg ebgh ebhi ebij)))))
    (fun ebcl => piece14251 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebbe ebcd ebck ebcl ebcm ebde ebef ebeh ebej ebel ebem ebfg ebgh ebgk ebhi ebij ebik ebim eram erbd erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erek erfh erfj erfk erfl erfm erhj erhk erjk erjl erkl erkm erlm)))))))
theorem piece14467 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erek : P.r 4 10) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork2_9 P
    (fun ercj => cyrbdfhklmcj P erbd erbj ercj ercm erdf erfh erhk erkl erlm)
    (fun ebcj => fork4_9 P
    (fun erej => cyrbdfhlmkej P erbd erbj erdf erej erek erfh erhl erkm erlm)
    (fun ebej => fork2_7 P
    (fun erch => cyrbdfjklmch P erbd erbh erch ercm erdf erfj erjk erkl erlm)
    (fun ebch => fork4_7 P
    (fun ereh => cyrbdfjlmkeh P erbd erbh erdf ereh erek erfj erjl erkm erlm)
    (fun ebeh => fork2_5 P
    (fun ercf => cyrbdhjklmcf P erbd erbf ercf ercm erdh erhj erjk erkl erlm)
    (fun ebcf => fork1_4 P
    (fun erbe => cyrbekdfhjlm P erbe erbm erdf erdk erek erfh erhj erjl erlm)
    (fun ebbe => fork0_11 P
    (fun eral => fork0_7 P
    (fun erah => cyrahbdfjkml P erah eral erbd erbh erdf erfj erjk erkm erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyrafbdhjkml P eraf eral erbd erbf erdh erhj erjk erkm erlm)
    (fun ebaf => fork0_3 P
    (fun erad => cyradbfhjkml P erad eral erbd erbf erfh erhj erjk erkm erlm)
    (fun ebad => star1 P
    (fun erab _ => cyrabdfhjkml P erab eral erbd erdf erfh erhj erjk erkm erlm)
    (fun erbc _ => cyrbcmlkjhfd P erbc erbd ercm erdf erfh erhj erjk erkl erlm)
    (fun _ ebbd => cybabdcjikghef P ebab ebaf ebbd ebcd ebcj ebef ebeh ebgh ebgk ebij ebik)
    (fun erbe _ => cyrbdfhjlmke P erbd erbe erdf erek erfh erhj erjl erkm erlm)
    (fun _ ebbf => cybabfcjikghed P ebab ebad ebbf ebcf ebcj ebde ebeh ebgh ebgk ebij ebik)
    (fun erbg _ => fork6_9 P
    (fun ergj => cyrbgjdfhkml P erbg erbl erdf erdj erfh ergj erhk erkm erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfhjkmldg P erbf erbg erdg erdl erfh erhj erjk erkm erlm)
    (fun ebdg => star3 P
    (fun erad _ => cyradbmkjhfl P erad eral erbd erbm erfh erfl erhj erjk erkm)
    (fun _ ebbd => cybadbcjikghef P ebad ebaf ebbc ebbd ebcj ebef ebeh ebgh ebgk ebij ebik)
    (fun ercd _ => cyrbdcmfhjkl P erbd erbl ercd ercm erfh erfm erhj erjk erkl)
    (fun erde _ => cyrbdekfhjlm P erbd erbm erde erek erfh erfk erhj erjl erlm)
    (fun _ ebdf => cybabehgkijcfd P ebab ebad ebbe ebcf ebcj ebdf ebeh ebgh ebgk ebij ebik)
    (fun erdg _ => cyrbgdfhjkml P erbg erbl erdf erdg erfh erhj erjk erkm erlm)
    (fun _ ebdh => cybabefgkijchd P ebab ebad ebbe ebch ebcj ebdh ebef ebfg ebgk ebij ebik)
    (fun erdi _ => star5 P
    (fun eraf _ => cyrafbhjkmdl P eraf eral erbf erbh erdl erdm erhj erjk erkm)
    (fun _ ebbf => cybadehgkijcbf P ebad ebaf ebbc ebbf ebcj ebde ebeh ebgh ebgk ebij ebik)
    (fun ercf _ => cyrbfcmdlkjh P erbf erbh ercf ercm erdl erdm erhj erjk erkl)
    (fun _ ebdf => cybabehgkijcdf P ebab ebaf ebbe ebcd ebcj ebdf ebeh ebgh ebgk ebij ebik)
    (fun eref _ => cyrbfekdmljh P erbf erbh erdk erdm eref erek erhj erjl erlm)
    (fun erfg _ => cyrbgfdlmkjh P erbg erbh erdf erdl erfg erhj erjk erkm erlm)
    (fun _ ebfh => cybabedgkijchf P ebab ebaf ebbe ebch ebcj ebde ebdg ebfh ebgk ebij ebik)
    (fun erfi _ => cyrbfidhjkml P erbf erbl erdh erdi erfi erhj erjk erkm erlm)
    (fun _ ebfj => cybabedgkihcjf P ebab ebaf ebbe ebch ebcj ebde ebdg ebfj ebgk ebhi ebik)
    (fun _ ebfk => cybabehijgdckf P ebab ebaf ebbe ebcd ebck ebdg ebeh ebfk ebgj ebhi ebij)
    (fun _ ebfl => cybaflcbedgjih P ebaf ebah ebbc ebbe ebcl ebde ebdg ebfl ebgj ebhi ebij)
    (fun _ ebfm => cybabchijgdemf P ebab ebaf ebbc ebch ebde ebdg ebem ebfm ebgj ebhi ebij))
    (fun _ ebdj => cybabefgkihcjd P ebab ebad ebbe ebch ebcj ebdj ebef ebfg ebgk ebhi ebik)
    (fun _ ebdk => cybabehijgfckd P ebab ebad ebbe ebcf ebck ebdk ebeh ebfg ebgj ebhi ebij)
    (fun _ ebdl => cybadlcbefgjih P ebad ebah ebbc ebbe ebcl ebdl ebef ebfg ebgj ebhi ebij)
    (fun _ ebdm => cybabchijgfemd P ebab ebad ebbc ebch ebdm ebef ebem ebfg ebgj ebhi ebij))))
    (fun _ ebbh => cybabhcjikgfed P ebab ebad ebbh ebch ebcj ebde ebef ebfg ebgk ebij ebik)
    (fun erbi _ => star3 P
    (fun erad _ => cyradbmkjhfl P erad eral erbd erbm erfh erfl erhj erjk erkm)
    (fun _ ebbd => cybadbcjikghef P ebad ebaf ebbc ebbd ebcj ebef ebeh ebgh ebgk ebij ebik)
    (fun ercd _ => cyrbdcmfhjkl P erbd erbl ercd ercm erfh erfm erhj erjk erkl)
    (fun erde _ => cyrbdekfhjlm P erbd erbm erde erek erfh erfk erhj erjl erlm)
    (fun _ ebdf => cybabehgkijcfd P ebab ebad ebbe ebcf ebcj ebdf ebeh ebgh ebgk ebij ebik)
    (fun erdg ebdg => star5 P
    (fun eraf _ => cyrafbhjkmdl P eraf eral erbf erbh erdl erdm erhj erjk erkm)
    (fun _ ebbf => cybabfcdehgkij P ebab ebaj ebbf ebcd ebcf ebde ebeh ebgh ebgk ebij ebik)
    (fun ercf _ => cyrbfcmdlkjh P erbf erbh ercf ercm erdl erdm erhj erjk erkl)
    (fun _ ebdf => cybabehgkijcdf P ebab ebaf ebbe ebcd ebcj ebdf ebeh ebgh ebgk ebij ebik)
    (fun eref _ => cyrbfekdmljh P erbf erbh erdk erdm eref erek erhj erjl erlm)
    (fun erfg _ => cyrbfgdhjkml P erbf erbl erdg erdh erfg erhj erjk erkm erlm)
    (fun _ ebfh => cybabedgkijchf P ebab ebaf ebbe ebch ebcj ebde ebdg ebfh ebgk ebij ebik)
    (fun erfi _ => cyrbhjkmldfi P erbh erbi erdf erdl erfi erhj erjk erkm erlm)
    (fun _ ebfj => cybajfcbedghik P ebaj ebak ebbc ebbe ebcf ebde ebdg ebfj ebgh ebhi ebik)
    (fun _ ebfk => cybadghijebcfk P ebad ebak ebbc ebbe ebcf ebdg ebej ebfk ebgh ebhi ebij)
    (fun _ ebfl => cybaflcbedghij P ebaf ebaj ebbc ebbe ebcl ebde ebdg ebfl ebgh ebhi ebij)
    (fun _ ebfm => cybabedghijcfm P ebab ebam ebbe ebcf ebcj ebde ebdg ebfm ebgh ebhi ebij))
    (fun _ ebdh => cybabefgkijchd P ebab ebad ebbe ebch ebcj ebdh ebef ebfg ebgk ebij ebik)
    (fun erdi _ => cyrbidfhjkml P erbi erbl erdf erdi erfh erhj erjk erkm erlm)
    (fun _ ebdj => cybabefghikcjd P ebab ebad ebbe ebcj ebck ebdj ebef ebfg ebgh ebhi ebik)
    (fun _ ebdk => cybabejihgfckd P ebab ebad ebbe ebcf ebck ebdk ebej ebfg ebgh ebhi ebij)
    (fun _ ebdl => cybadlcbefghij P ebad ebaj ebbc ebbe ebcl ebdl ebef ebfg ebgh ebhi ebij)
    (fun _ ebdm => cybabcjihgfemd P ebab ebad ebbc ebcj ebdm ebef ebem ebfg ebgh ebhi ebij))
    (fun _ ebbj => cybabjckihgfed P ebab ebad ebbj ebcj ebck ebde ebef ebfg ebgh ebhi ebik)
    (fun _ ebbk => cybabkcfghijed P ebab ebad ebbk ebcf ebck ebde ebej ebfg ebgh ebhi ebij)
    (fun _ ebbl => cybablcdefghij P ebab ebaj ebbl ebcd ebcl ebde ebef ebfg ebgh ebhi ebij)
    (fun _ ebbm => cybabmefghijcd P ebab ebad ebbm ebcd ebcj ebef ebem ebfg ebgh ebhi ebij)))))
    (fun ebal => piece14460 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebeh ebej ebel ebem ebfg ebgh ebgk ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm ercm erdf erdh erdj erdk erdl erdm erek erfh erfj erfk erfl erfm erhj erhk erjk erjl erkl erkm erlm)))))))
theorem piece14619 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erek : P.r 4 10) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork1_6 P
    (fun erbg => cyrbgmdfhjkl P erbg erbl erdf erdm erfh ergm erhj erjk erkl)
    (fun ebbg => fork3_6 P
    (fun erdg => cyrbfhjkldgm P erbf erbm erdg erdl erfh ergm erhj erjk erkl)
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
    (fun erde _ => cyrbdekfhjlm P erbd erbm erde erek erfh erfk erhj erjl erlm)
    (fun _ ebdf => cybabehgjikcfd P ebab ebad ebbe ebcf ebck ebdf ebeh ebgh ebgj ebij ebik)
    (fun erdg _ => cyrbdgmfhjkl P erbd erbl erdg erfh erfm ergm erhj erjk erkl)
    (fun _ ebdh => cybabefgjikchd P ebab ebad ebbe ebch ebck ebdh ebef ebfg ebgj ebij ebik)
    (fun erdi _ => star5 P
    (fun eraf _ => cyrafbhjkmdl P eraf eral erbf erbh erdl erdm erhj erjk erkm)
    (fun _ ebbf => cybadehgjikcbf P ebad ebaf ebbc ebbf ebck ebde ebeh ebgh ebgj ebij ebik)
    (fun ercf _ => cyrbcfdlmkjh P erbc erbh ercf erdf erdl erhj erjk erkm erlm)
    (fun _ ebdf => cybabehgjikcdf P ebab ebaf ebbe ebcd ebck ebdf ebeh ebgh ebgj ebij ebik)
    (fun eref _ => cyrbfekdmljh P erbf erbh erdk erdm eref erek erhj erjl erlm)
    (fun erfg _ => cyrbfgmdlkjh P erbf erbh erdl erdm erfg ergm erhj erjk erkl)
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
    (fun _ ebbd => cybabdckghijef P ebab ebaf ebbd ebcd ebck ebef ebej ebgh ebgk ebhi ebij)
    (fun erbe _ => cyrbdfhjlmke P erbd erbe erdf erek erfh erhj erjl erkm erlm)
    (fun _ ebbf => cybafbcdehgjik P ebaf ebak ebbc ebbf ebcd ebde ebeh ebgh ebgj ebij ebik)
    (fun erbg _ => cyrbdfhjklmg P erbd erbg erdf erfh ergm erhj erjk erkl erlm)
    (fun _ ebbh => cybabhemijgkcd P ebab ebad ebbh ebcd ebck ebeh ebem ebgj ebgk ebij ebim)
    (fun erbi _ => fork8_11 P
    (fun eril => cyrbdfhjkmli P erbd erbi erdf erfh erhj eril erjk erkm erlm)
    (fun ebil => fork5_8 P
    (fun erfi => cyrbdhjkmlfi P erbd erbi erdh erfi erfl erhj erjk erkm erlm)
    (fun ebfi => star3 P
    (fun erad _ => cyradbmkjhfl P erad eral erbd erbm erfh erfl erhj erjk erkm)
    (fun _ ebbd => cybadbckghijef P ebad ebaf ebbc ebbd ebck ebef ebej ebgh ebgk ebhi ebij)
    (fun ercd ebcd => star5 P
    (fun eraf _ => cyrafbhjkmdl P eraf eral erbf erbh erdl erdm erhj erjk erkm)
    (fun _ ebbf => cybafbcdelijgh P ebaf ebah ebbc ebbf ebcd ebde ebel ebgh ebgj ebij ebil)
    (fun ercf _ => cyrbfcdhjkml P erbf erbl ercd ercf erdh erhj erjk erkm erlm)
    (fun _ ebdf => cybafdcbelijgh P ebaf ebah ebbc ebbe ebcd ebdf ebel ebgh ebgj ebij ebil)
    (fun eref _ => cyrbfekdmljh P erbf erbh erdk erdm eref erek erhj erjl erlm)
    (fun erfg _ => cyrbfgmdlkjh P erbf erbh erdl erdm erfg ergm erhj erjk erkl)
    (fun _ ebfh => cybabcdgjilehf P ebab ebaf ebbc ebcd ebdg ebeh ebel ebfh ebgj ebij ebil)
    (fun erfi _ => cyrbhjkmldfi P erbh erbi erdf erdl erfi erhj erjk erkm erlm)
    (fun _ ebfj => cybabcdghilejf P ebab ebaf ebbc ebcd ebdg ebej ebel ebfj ebgh ebhi ebil)
    (fun _ ebfk => cybadghijebckf P ebad ebaf ebbc ebbe ebck ebdg ebej ebfk ebgh ebhi ebij)
    (fun _ ebfl => cybaflebcdghij P ebaf ebaj ebbc ebbe ebcd ebdg ebel ebfl ebgh ebhi ebij)
    (fun _ ebfm => cybadgjihebcmf P ebad ebaf ebbc ebbe ebcm ebdg ebeh ebfm ebgj ebhi ebij))
    (fun erde _ => cyrbdekfhjlm P erbd erbm erde erek erfh erfk erhj erjl erlm)
    (fun _ ebdf => cybafdcbehgjik P ebaf ebak ebbc ebbe ebcd ebdf ebeh ebgh ebgj ebij ebik)
    (fun erdg _ => cyrbdgmfhjkl P erbd erbl erdg erfh erfm ergm erhj erjk erkl)
    (fun _ ebdh => cybahdcbefgjik P ebah ebak ebbc ebbe ebcd ebdh ebef ebfg ebgj ebij ebik)
    (fun erdi _ => cyrbidfhjkml P erbi erbl erdf erdi erfh erhj erjk erkm erlm)
    (fun _ ebdj => cybajdcbefghik P ebaj ebak ebbc ebbe ebcd ebdj ebef ebfg ebgh ebhi ebik)
    (fun _ ebdk => cybafghijebcdk P ebaf ebak ebbc ebbe ebcd ebdk ebej ebfg ebgh ebhi ebij)
    (fun _ ebdl => cybadlebckgfih P ebad ebah ebbc ebbe ebck ebdl ebel ebfg ebfi ebgk ebhi)
    (fun _ ebdm => cybahijgfebcdm P ebah ebam ebbc ebbe ebcd ebdm ebef ebfg ebgj ebhi ebij))))
    (fun _ ebbj => cybabjemihgkcd P ebab ebad ebbj ebcd ebck ebej ebem ebgh ebgk ebhi ebim)
    (fun _ ebbk => cybabkcdejihgf P ebab ebaf ebbk ebcd ebck ebde ebej ebfg ebgh ebhi ebij)
    (fun _ ebbl => cybabledckghij P ebab ebaj ebbl ebcd ebck ebde ebel ebgh ebgk ebhi ebij)
    (fun _ ebbm => cybabmcdehijgf P ebab ebaf ebbm ebcd ebcm ebde ebeh ebfg ebgj ebhi ebij)))))
    (fun ebal => piece14616 P ebab ebaj ebak ebal ebam ebbc ebbe ebbg ebcd ebck ebcm ebde ebdg ebef ebeh ebej ebel ebem ebfg ebgh ebgj ebgk ebgl ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erek erfh erfj erfk erfl erfm ergm erhj erhk erjk erjl erkl erkm erlm)))
theorem piece14717 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erek : P.r 4 10) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork3_8 P
    (fun erdi => cyrbfhjkldim P erbf erbm erdi erdl erfh erhj erim erjk erkl)
    (fun ebdi => fork5_8 P
    (fun erfi => cyrbdhjklfim P erbd erbm erdh erfi erfl erhj erim erjk erkl)
    (fun ebfi => fork0_11 P
    (fun eral => fork0_7 P
    (fun erah => cyrahbdfjkml P erah eral erbd erbh erdf erfj erjk erkm erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyrafbdhjkml P eraf eral erbd erbf erdh erhj erjk erkm erlm)
    (fun ebaf => fork0_3 P
    (fun erad => cyradbfhjkml P erad eral erbd erbf erfh erhj erjk erkm erlm)
    (fun ebad => star1 P
    (fun erab _ => cyrabdfhjkml P erab eral erbd erdf erfh erhj erjk erkm erlm)
    (fun erbc ebbc => fork2_11 P
    (fun ercl => cyrbclmkjhfd P erbc erbd ercl erdf erfh erhj erjk erkm erlm)
    (fun ebcl => fork2_7 P
    (fun erch => cyrbchdfjkml P erbc erbl erch erdf erdh erfj erjk erkm erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbcfdhjkml P erbc erbl ercf erdf erdh erhj erjk erkm erlm)
    (fun ebcf => fork2_9 P
    (fun ercj => cyrbcjdfhkml P erbc erbl ercj erdf erdj erfh erhk erkm erlm)
    (fun ebcj => star3 P
    (fun erad _ => cyradbmkjhfl P erad eral erbd erbm erfh erfl erhj erjk erkm)
    (fun _ ebbd => cybadbcjikghef P ebad ebaf ebbc ebbd ebcj ebef ebeh ebgh ebgk ebij ebik)
    (fun ercd _ => cyrbcdfhjkml P erbc erbl ercd erdf erfh erhj erjk erkm erlm)
    (fun erde _ => cyrbdekfhjlm P erbd erbm erde erek erfh erfk erhj erjl erlm)
    (fun _ ebdf => cybabehgkijcfd P ebab ebad ebbe ebcf ebcj ebdf ebeh ebgh ebgk ebij ebik)
    (fun erdg ebdg => star5 P
    (fun eraf _ => cyrafbhjkmdl P eraf eral erbf erbh erdl erdm erhj erjk erkm)
    (fun _ ebbf => cybabfcjikghed P ebab ebad ebbf ebcf ebcj ebde ebeh ebgh ebgk ebij ebik)
    (fun ercf _ => cyrbcfdlmkjh P erbc erbh ercf erdf erdl erhj erjk erkm erlm)
    (fun _ ebdf => cybabehgkijcdf P ebab ebaf ebbe ebcd ebcj ebdf ebeh ebgh ebgk ebij ebik)
    (fun eref _ => cyrbfekdmljh P erbf erbh erdk erdm eref erek erhj erjl erlm)
    (fun erfg _ => cyrbfgdhjkml P erbf erbl erdg erdh erfg erhj erjk erkm erlm)
    (fun _ ebfh => cybabedgkijchf P ebab ebaf ebbe ebch ebcj ebde ebdg ebfh ebgk ebij ebik)
    (fun erfi _ => cyrbfimdlkjh P erbf erbh erdl erdm erfi erhj erim erjk erkl)
    (fun _ ebfj => cybabedghikcfj P ebab ebaj ebbe ebcf ebck ebde ebdg ebfj ebgh ebhi ebik)
    (fun _ ebfk => cybabejihgdcfk P ebab ebak ebbe ebcd ebcf ebdg ebej ebfk ebgh ebhi ebij)
    (fun _ ebfl => cybabedghijclf P ebab ebaf ebbe ebcj ebcl ebde ebdg ebfl ebgh ebhi ebij)
    (fun _ ebfm => cybabedghijcfm P ebab ebam ebbe ebcf ebcj ebde ebdg ebfm ebgh ebhi ebij))
    (fun _ ebdh => cybabefgkijchd P ebab ebad ebbe ebch ebcj ebdh ebef ebfg ebgk ebij ebik)
    (fun erdi _ => cyrbdimfhjkl P erbd erbl erdi erfh erfm erhj erim erjk erkl)
    (fun _ ebdj => cybabefghikcjd P ebab ebad ebbe ebcj ebck ebdj ebef ebfg ebgh ebhi ebik)
    (fun _ ebdk => cybabefghijckd P ebab ebad ebbe ebcj ebck ebdk ebef ebfg ebgh ebhi ebij)
    (fun _ ebdl => cybabefghijcld P ebab ebad ebbe ebcj ebcl ebdl ebef ebfg ebgh ebhi ebij)
    (fun _ ebdm => cybabefghijcmd P ebab ebad ebbe ebcj ebcm ebdm ebef ebfg ebgh ebhi ebij))))))
    (fun _ ebbd => cybabdckgfejih P ebab ebah ebbd ebcd ebck ebef ebej ebfg ebgk ebhi ebij)
    (fun erbe _ => cyrbdfhjlmke P erbd erbe erdf erek erfh erhj erjl erkm erlm)
    (fun _ ebbf => cybabfejihgkcd P ebab ebad ebbf ebcd ebck ebef ebej ebgh ebgk ebhi ebij)
    (fun erbg _ => fork3_6 P
    (fun erdg => cyrbfhjkmldg P erbf erbg erdg erdl erfh erhj erjk erkm erlm)
    (fun ebdg => fork6_9 P
    (fun ergj => cyrbgjdfhkml P erbg erbl erdf erdj erfh ergj erhk erkm erlm)
    (fun ebgj => star3 P
    (fun erad _ => cyradbmkjhfl P erad eral erbd erbm erfh erfl erhj erjk erkm)
    (fun _ ebbd => cybadbckgjihef P ebad ebaf ebbc ebbd ebck ebef ebeh ebgj ebgk ebhi ebij)
    (fun ercd ebcd => star5 P
    (fun eraf _ => cyrafbhjkmdl P eraf eral erbf erbh erdl erdm erhj erjk erkm)
    (fun _ ebbf => cybafbcdejikgh P ebaf ebah ebbc ebbf ebcd ebde ebej ebgh ebgk ebij ebik)
    (fun ercf _ => cyrbfcdhjkml P erbf erbl ercd ercf erdh erhj erjk erkm erlm)
    (fun _ ebdf => cybafdcbejikgh P ebaf ebah ebbc ebbe ebcd ebdf ebej ebgh ebgk ebij ebik)
    (fun eref _ => cyrbfekdmljh P erbf erbh erdk erdm eref erek erhj erjl erlm)
    (fun erfg _ => cyrbgfdlmkjh P erbg erbh erdf erdl erfg erhj erjk erkm erlm)
    (fun _ ebfh => cybabcdgkijehf P ebab ebaf ebbc ebcd ebdg ebeh ebej ebfh ebgk ebij ebik)
    (fun erfi _ => cyrbfimdlkjh P erbf erbh erdl erdm erfi erhj erim erjk erkl)
    (fun _ ebfj => cybabcdgkihejf P ebab ebaf ebbc ebcd ebdg ebeh ebej ebfj ebgk ebhi ebik)
    (fun _ ebfk => cybadghijebckf P ebad ebaf ebbc ebbe ebck ebdg ebej ebfk ebgh ebhi ebij)
    (fun _ ebfl => cybaflebcdgjih P ebaf ebah ebbc ebbe ebcd ebdg ebel ebfl ebgj ebhi ebij)
    (fun _ ebfm => cybadgjihebcmf P ebad ebaf ebbc ebbe ebcm ebdg ebeh ebfm ebgj ebhi ebij))
    (fun erde _ => cyrbdekfhjlm P erbd erbm erde erek erfh erfk erhj erjl erlm)
    (fun _ ebdf => cybafdcbehgkij P ebaf ebaj ebbc ebbe ebcd ebdf ebeh ebgh ebgk ebij ebik)
    (fun erdg _ => cyrbgdfhjkml P erbg erbl erdf erdg erfh erhj erjk erkm erlm)
    (fun _ ebdh => cybahdcbefgkij P ebah ebaj ebbc ebbe ebcd ebdh ebef ebfg ebgk ebij ebik)
    (fun erdi _ => cyrbdimfhjkl P erbd erbl erdi erfh erfm erhj erim erjk erkl)
    (fun _ ebdj => cybahikgfebcdj P ebah ebaj ebbc ebbe ebcd ebdj ebef ebfg ebgk ebhi ebik)
    (fun _ ebdk => cybafgjihebcdk P ebaf ebak ebbc ebbe ebcd ebdk ebeh ebfg ebgj ebhi ebij)
    (fun _ ebdl => cybadlebckghif P ebad ebaf ebbc ebbe ebck ebdl ebel ebfi ebgh ebgk ebhi)
    (fun _ ebdm => cybahijgfebcdm P ebah ebam ebbc ebbe ebcd ebdm ebef ebfg ebgj ebhi ebij))))
    (fun _ ebbh => cybabhejifgkcd P ebab ebad ebbh ebcd ebck ebeh ebej ebfg ebfi ebgk ebij)
    (fun erbi _ => cyrbdfhjklmi P erbd erbi erdf erfh erhj erim erjk erkl erlm)
    (fun _ ebbj => cybajbcdefghik P ebaj ebak ebbc ebbj ebcd ebde ebef ebfg ebgh ebhi ebik)
    (fun _ ebbk => cybabkcdejihgf P ebab ebaf ebbk ebcd ebck ebde ebej ebfg ebgh ebhi ebij)
    (fun _ ebbl => cybabledckgfih P ebab ebah ebbl ebcd ebck ebde ebel ebfg ebfi ebgk ebhi)
    (fun _ ebbm => cybabmcdejihgf P ebab ebaf ebbm ebcd ebcm ebde ebej ebfg ebgh ebhi ebij)))))
    (fun ebal => piece14714 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcm ebde ebdi ebef ebeh ebej ebem ebfg ebfi ebgh ebgk ebgm ebhi ebij ebik erbd erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erek erfh erfj erfk erfl erfm erhj erhk erim erjk erjl erkl erkm erlm)))
theorem piece15088 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebel : P.b 4 11) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebim : P.b 8 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdm : P.r 3 12) (erek : P.r 4 10) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfm : P.r 5 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erjk : P.r 9 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  fork0_11 P
    (fun eral => fork0_7 P
    (fun erah => cyrahbdfjkml P erah eral erbd erbh erdf erfj erjk erkm erlm)
    (fun ebah => fork0_5 P
    (fun eraf => cyrafbdhjkml P eraf eral erbd erbf erdh erhj erjk erkm erlm)
    (fun ebaf => fork0_3 P
    (fun erad => cyradbfhjkml P erad eral erbd erbf erfh erhj erjk erkm erlm)
    (fun ebad => fork2_11 P
    (fun ercl => fork2_7 P
    (fun erch => cyrbdfjkmlch P erbd erbh erch ercl erdf erfj erjk erkm erlm)
    (fun ebch => fork2_9 P
    (fun ercj => cyrbdfhkmlcj P erbd erbj ercj ercl erdf erfh erhk erkm erlm)
    (fun ebcj => fork2_5 P
    (fun ercf => cyrbdhjkmlcf P erbd erbf ercf ercl erdh erhj erjk erkm erlm)
    (fun ebcf => star1 P
    (fun erab _ => cyrabdfhjkml P erab eral erbd erdf erfh erhj erjk erkm erlm)
    (fun erbc _ => cyrbclmkjhfd P erbc erbd ercl erdf erfh erhj erjk erkm erlm)
    (fun _ ebbd => cybabdcjikghef P ebab ebaf ebbd ebcd ebcj ebef ebeh ebgh ebgk ebij ebik)
    (fun erbe _ => cyrbdfhjlmke P erbd erbe erdf erek erfh erhj erjl erkm erlm)
    (fun _ ebbf => cybabfcjikghed P ebab ebad ebbf ebcf ebcj ebde ebeh ebgh ebgk ebij ebik)
    (fun erbg _ => fork6_9 P
    (fun ergj => cyrbgjdfhkml P erbg erbl erdf erdj erfh ergj erhk erkm erlm)
    (fun ebgj => fork3_6 P
    (fun erdg => cyrbfhjkmldg P erbf erbg erdg erdl erfh erhj erjk erkm erlm)
    (fun ebdg => star3 P
    (fun erad _ => cyradbfhjkml P erad eral erbd erbf erfh erhj erjk erkm erlm)
    (fun _ ebbd => cybadbcjikghef P ebad ebaf ebbc ebbd ebcj ebef ebeh ebgh ebgk ebij ebik)
    (fun ercd _ => cyrbdclmkjhf P erbd erbf ercd ercl erfh erhj erjk erkm erlm)
    (fun erde _ => cyrbdekfhjlm P erbd erbm erde erek erfh erfk erhj erjl erlm)
    (fun _ ebdf => cybabehgkijcfd P ebab ebad ebbe ebcf ebcj ebdf ebeh ebgh ebgk ebij ebik)
    (fun erdg _ => cyrbgdfhjkml P erbg erbl erdf erdg erfh erhj erjk erkm erlm)
    (fun _ ebdh => cybabefgkijchd P ebab ebad ebbe ebch ebcj ebdh ebef ebfg ebgk ebij ebik)
    (fun erdi _ => star5 P
    (fun eraf _ => cyrafbdhjkml P eraf eral erbd erbf erdh erhj erjk erkm erlm)
    (fun _ ebbf => cybadehgkijcbf P ebad ebaf ebbc ebbf ebcj ebde ebeh ebgh ebgk ebij ebik)
    (fun ercf _ => cyrbdhjkmlcf P erbd erbf ercf ercl erdh erhj erjk erkm erlm)
    (fun _ ebdf => cybabehgkijcdf P ebab ebaf ebbe ebcd ebcj ebdf ebeh ebgh ebgk ebij ebik)
    (fun eref _ => cyrbfekdmljh P erbf erbh erdk erdm eref erek erhj erjl erlm)
    (fun erfg _ => cyrbgfdlmkjh P erbg erbh erdf erdl erfg erhj erjk erkm erlm)
    (fun _ ebfh => cybabedgkijchf P ebab ebaf ebbe ebch ebcj ebde ebdg ebfh ebgk ebij ebik)
    (fun erfi _ => cyrbfidhjkml P erbf erbl erdh erdi erfi erhj erjk erkm erlm)
    (fun _ ebfj => cybabedgkihcjf P ebab ebaf ebbe ebch ebcj ebde ebdg ebfj ebgk ebhi ebik)
    (fun _ ebfk => cybabehijgdckf P ebab ebaf ebbe ebcd ebck ebdg ebeh ebfk ebgj ebhi ebij)
    (fun _ ebfl => cybabchijgdelf P ebab ebaf ebbc ebch ebde ebdg ebel ebfl ebgj ebhi ebij)
    (fun _ ebfm => cybabedgjihcmf P ebab ebaf ebbe ebch ebcm ebde ebdg ebfm ebgj ebhi ebij))
    (fun _ ebdj => cybabefgkihcjd P ebab ebad ebbe ebch ebcj ebdj ebef ebfg ebgk ebhi ebik)
    (fun _ ebdk => cybabehijgfckd P ebab ebad ebbe ebcf ebck ebdk ebeh ebfg ebgj ebhi ebij)
    (fun _ ebdl => cybabchijgfeld P ebab ebad ebbc ebch ebdl ebef ebel ebfg ebgj ebhi ebij)
    (fun _ ebdm => cybabefgjihcmd P ebab ebad ebbe ebch ebcm ebdm ebef ebfg ebgj ebhi ebij))))
    (fun _ ebbh => cybabhcjikgfed P ebab ebad ebbh ebch ebcj ebde ebef ebfg ebgk ebij ebik)
    (fun erbi _ => star3 P
    (fun erad _ => cyradbfhjkml P erad eral erbd erbf erfh erhj erjk erkm erlm)
    (fun _ ebbd => cybadbcjikghef P ebad ebaf ebbc ebbd ebcj ebef ebeh ebgh ebgk ebij ebik)
    (fun ercd _ => cyrbdclmkjhf P erbd erbf ercd ercl erfh erhj erjk erkm erlm)
    (fun erde _ => cyrbdekfhjlm P erbd erbm erde erek erfh erfk erhj erjl erlm)
    (fun _ ebdf => cybabehgkijcfd P ebab ebad ebbe ebcf ebcj ebdf ebeh ebgh ebgk ebij ebik)
    (fun erdg ebdg => star5 P
    (fun eraf _ => cyrafbdhjkml P eraf eral erbd erbf erdh erhj erjk erkm erlm)
    (fun _ ebbf => cybabfcdehgkij P ebab ebaj ebbf ebcd ebcf ebde ebeh ebgh ebgk ebij ebik)
    (fun ercf _ => cyrbdhjkmlcf P erbd erbf ercf ercl erdh erhj erjk erkm erlm)
    (fun _ ebdf => cybabehgkijcdf P ebab ebaf ebbe ebcd ebcj ebdf ebeh ebgh ebgk ebij ebik)
    (fun eref _ => cyrbfekdmljh P erbf erbh erdk erdm eref erek erhj erjl erlm)
    (fun erfg _ => cyrbfgdhjkml P erbf erbl erdg erdh erfg erhj erjk erkm erlm)
    (fun _ ebfh => cybabedgkijchf P ebab ebaf ebbe ebch ebcj ebde ebdg ebfh ebgk ebij ebik)
    (fun erfi _ => cyrbhjkmldfi P erbh erbi erdf erdl erfi erhj erjk erkm erlm)
    (fun _ ebfj => cybajfcbedghik P ebaj ebak ebbc ebbe ebcf ebde ebdg ebfj ebgh ebhi ebik)
    (fun _ ebfk => cybadghijebcfk P ebad ebak ebbc ebbe ebcf ebdg ebej ebfk ebgh ebhi ebij)
    (fun _ ebfl => cybabcjihgdelf P ebab ebaf ebbc ebcj ebde ebdg ebel ebfl ebgh ebhi ebij)
    (fun _ ebfm => cybabedghijcmf P ebab ebaf ebbe ebcj ebcm ebde ebdg ebfm ebgh ebhi ebij))
    (fun _ ebdh => cybabefgkijchd P ebab ebad ebbe ebch ebcj ebdh ebef ebfg ebgk ebij ebik)
    (fun erdi _ => cyrbidfhjkml P erbi erbl erdf erdi erfh erhj erjk erkm erlm)
    (fun _ ebdj => cybabefghikcjd P ebab ebad ebbe ebcj ebck ebdj ebef ebfg ebgh ebhi ebik)
    (fun _ ebdk => cybabejihgfckd P ebab ebad ebbe ebcf ebck ebdk ebej ebfg ebgh ebhi ebij)
    (fun _ ebdl => cybabcjihgfeld P ebab ebad ebbc ebcj ebdl ebef ebel ebfg ebgh ebhi ebij)
    (fun _ ebdm => cybabefghijcmd P ebab ebad ebbe ebcj ebcm ebdm ebef ebfg ebgh ebhi ebij))
    (fun _ ebbj => cybabjckihgfed P ebab ebad ebbj ebcj ebck ebde ebef ebfg ebgh ebhi ebik)
    (fun _ ebbk => cybabkcfghijed P ebab ebad ebbk ebcf ebck ebde ebej ebfg ebgh ebhi ebij)
    (fun _ ebbl => cybablefghijcd P ebab ebad ebbl ebcd ebcj ebef ebel ebfg ebgh ebhi ebij)
    (fun _ ebbm => cybabmcjihgfed P ebab ebad ebbm ebcj ebcm ebde ebef ebfg ebgh ebhi ebij)))))
    (fun ebcl => piece14796 P ebab ebad ebaf ebah ebaj ebak ebbc ebbe ebcd ebck ebcl ebcm ebde ebef ebeh ebej ebel ebem ebfg ebgh ebgk ebhi ebij ebik ebim eral erbd erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erek erfh erfj erfk erfl erfm erhj erhk erjk erjl erkl erkm erlm)))))
    (fun ebal => fork2_11 P
    (fun ercl => fork2_9 P
    (fun ercj => cyrbdfhkmlcj P erbd erbj ercj ercl erdf erfh erhk erkm erlm)
    (fun ebcj => fork2_7 P
    (fun erch => cyrbdfjkmlch P erbd erbh erch ercl erdf erfj erjk erkm erlm)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbdhjkmlcf P erbd erbf ercf ercl erdh erhj erjk erkm erlm)
    (fun ebcf => piece14857 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebcf ebch ebcj ebck ebcm ebde ebef ebeh ebej ebel ebem ebfg ebgh ebgk ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm ercl erdf erdh erdj erdk erdl erdm erek erfh erfj erfk erfl erfm erhj erhk erjk erjl erkl erkm erlm))))
    (fun ebcl => piece15086 P ebab ebaj ebak ebal ebam ebbc ebbe ebcd ebck ebcl ebcm ebde ebef ebeh ebej ebel ebem ebfg ebgh ebgk ebgm ebhi ebij ebik ebim erbd erbf erbh erbj erbl erbm erdf erdh erdj erdk erdl erdm erek erfh erfj erfk erfl erfm erhj erhk erhl erjk erjl erkl erkm erlm))
theorem piece15833 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebdk : P.b 3 10) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  fork1_10 P
    (fun erbk => fork2_10 P
    (fun erck => fork4_10 P
    (fun erek => fork5_10 P
    (fun erfk => fork7_10 P
    (fun erhk => fork9_10 P
    (fun erjk => fork2_9 P
    (fun ercj => fork5_9 P
    (fun erfj => fork2_5 P
    (fun ercf => fork1_7 P
    (fun erbh => fork4_7 P
    (fun ereh => fork1_4 P
    (fun erbe => fork8_10 P
    (fun erik => fork1_12 P
    (fun erbm => piece15706 P ebab ebaj ebak ebbc ebcd ebde ebdk ebef ebfg ebgh ebgk ebhi ebij erbe erbh erbk erbm ercf ercj erck ereh erfj erfk erhk erik erjk)
    (fun ebbm => fork5_12 P
    (fun erfm => fork9_12 P
    (fun erjm => fork0_12 P
    (fun eram => fork8_12 P
    (fun erim => fork1_9 P
    (fun erbj => cyrbehkimfcj P erbe erbj ercf ercj ereh erfm erhk erik erim)
    (fun ebbj => fork0_7 P
    (fun erah => cyrahbekcfjm P erah eram erbe erbh ercf erck erek erfj erjm)
    (fun ebah => cybahijbcdefgk P ebah ebak ebbc ebbj ebcd ebde ebef ebfg ebgk ebhi ebij)))
    (fun ebim => cybajimbcdefgk P ebaj ebak ebbc ebbm ebcd ebde ebef ebfg ebgk ebij ebim))
    (fun ebam => cybajihgfedcbm P ebaj ebam ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi ebij))
    (fun ebjm => cybabmjihgfedk P ebab ebak ebbm ebde ebdk ebef ebfg ebgh ebhi ebij ebjm))
    (fun ebfm => cybabmfedkghij P ebab ebaj ebbm ebde ebdk ebef ebfm ebgh ebgk ebhi ebij)))
    (fun ebik => fork1_9 P
    (fun erbj => fork4_9 P
    (fun erej => fork7_9 P
    (fun erhj => fork2_7 P
    (fun erch => fork5_7 P
    (fun erfh => piece15811 P ebab ebaj ebak ebbc ebcd ebde ebdk ebef ebfg ebgh ebgk ebhi ebij ebik erbe erbh erbj erbk ercf erch ercj erck ereh erej erek erfh erfj erfk erhj erhk erjk)
    (fun ebfh => cybabcdefhgkij P ebab ebaj ebbc ebcd ebde ebef ebfh ebgh ebgk ebij ebik))
    (fun ebch => cybabchgfedkij P ebab ebaj ebbc ebch ebde ebdk ebef ebfg ebgh ebij ebik))
    (fun ebhj => cybabcdefgkihj P ebab ebaj ebbc ebcd ebde ebef ebfg ebgk ebhi ebhj ebik))
    (fun ebej => cybabcdkihgfej P ebab ebaj ebbc ebcd ebdk ebef ebej ebfg ebgh ebhi ebik))
    (fun ebbj => cybajbcdefghik P ebaj ebak ebbc ebbj ebcd ebde ebef ebfg ebgh ebhi ebik)))
    (fun ebbe => cybajihgfebcdk P ebaj ebak ebbc ebbe ebcd ebdk ebef ebfg ebgh ebhi ebij))
    (fun ebeh => cybabcdkgfehij P ebab ebaj ebbc ebcd ebdk ebef ebeh ebfg ebgk ebhi ebij))
    (fun ebbh => cybajihbcdefgk P ebaj ebak ebbc ebbh ebcd ebde ebef ebfg ebgk ebhi ebij))
    (fun ebcf => cybabcfedkghij P ebab ebaj ebbc ebcf ebde ebdk ebef ebgh ebgk ebhi ebij))
    (fun ebfj => cybabcdefjihgk P ebab ebak ebbc ebcd ebde ebef ebfj ebgh ebgk ebhi ebij))
    (fun ebcj => cybabcjihgfedk P ebab ebak ebbc ebcj ebde ebdk ebef ebfg ebgh ebhi ebij))
    (fun ebjk => cybabcdefghijk P ebab ebak ebbc ebcd ebde ebef ebfg ebgh ebhi ebij ebjk))
    (fun ebhk => cybabcdefgkhij P ebab ebaj ebbc ebcd ebde ebef ebfg ebgk ebhi ebhk ebij))
    (fun ebfk => cybabcdefkghij P ebab ebaj ebbc ebcd ebde ebef ebfk ebgh ebgk ebhi ebij))
    (fun ebek => cybabcdkefghij P ebab ebaj ebbc ebcd ebdk ebef ebek ebfg ebgh ebhi ebij))
    (fun ebck => cybabckdefghij P ebab ebaj ebbc ebck ebde ebdk ebef ebfg ebgh ebhi ebij))
    (fun ebbk => cybajihgfedcbk P ebaj ebak ebbc ebbk ebcd ebde ebef ebfg ebgh ebhi ebij)
end WildCycles.Ring.G10
