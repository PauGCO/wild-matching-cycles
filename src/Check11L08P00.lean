import Check11L02P00
import Check11L03P00
import Check11L05P00
import Check11L06P00
import Check11L07P00
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Ring.G11
variable (P : Panel 11)
theorem piece1469 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork0_7 P
    (fun erah => cyrahbdfjlkn P erah eran erbd erbh erdf erfj erjl erkl erkn)
    (fun ebah => fork0_5 P
    (fun eraf => cyrafbdhjlkn P eraf eran erbd erbf erdh erhj erjl erkl erkn)
    (fun ebaf => piece1467 P ebab ebad ebaf ebah ebaj ebbc ebbg ebcd ebcl ebde ebdg ebef ebel ebfg ebgh ebgj ebgn ebhi ebij ebil ebjk erbd erbf erbh erbj erbk erbl erbn erdf erdh erdk erfh erfj erfk ergl erhj erhk erjl erjn erkl erkn erln))
theorem piece1662 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdj : P.b 3 9) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdl : P.r 3 11) (erdn : P.r 3 13) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (ergn : P.r 6 13) (erik : P.r 8 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork6_9 P
    (fun ergj => cyrbgjldfikn P erbg erbn erdf erdl erfi ergj erik erjl erkn)
    (fun ebgj => fork0_13 P
    (fun eran => piece1606 P ebab ebbc ebbj ebcd ebcl ebde ebef ebel ebfg ebgh ebgj ebhi ebij ebjk ebjn eran erbd erbf erbg erbi erbk erbl erbn erdf erdg erdn erfi erfk ergi ergk ergl ergn erik erjl erkl erln)
    (fun eban => piece1660 P ebab ebak eban ebbc ebbj ebcd ebcl ebde ebdj ebef ebel ebfg ebfj ebgh ebgj ebhi ebhl ebij ebjk erbd erbf erbg erbi erbk erbl erbn erdf erdg erdl erdn erfi erfk ergi ergk ergl ergn erik erjl erkl erln))
theorem piece1791 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdi : P.r 3 8) (erdl : P.r 3 11) (erdn : P.r 3 13) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (ergn : P.r 6 13) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork0_3 P
    (fun erad => cyradfigklbn P erad eran erbl erbn erdf erfi ergi ergk erkl)
    (fun ebad => fork0_6 P
    (fun erag => cyragbfikldn P erag eran erbf erbg erdl erdn erfi erik erkl)
    (fun ebag => piece1789 P ebab ebad ebag ebai ebak ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebhi ebhl ebij ebjk ebjl eran erbd erbf erbg erbi erbk erbn erdf erdg erdi erdl erdn erfi erfk ergi ergk ergl ergn erik eril erin erkl erkn))
theorem piece1844 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbn : P.r 1 13) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdk : P.r 3 10) (erdn : P.r 3 13) (erfi : P.r 5 8) (erfk : P.r 5 10) (erfl : P.r 5 11) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (ergn : P.r 6 13) (erik : P.r 8 10) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork2_10 P
    (fun erck => cyrbdfiglnck P erbd erbk erck ercn erdf erfi ergi ergl erln)
    (fun ebck => fork2_8 P
    (fun erci => cyrbdfkglnci P erbd erbi erci ercn erdf erfk ergk ergl erln)
    (fun ebci => piece1842 P ebab ebak ebal eban ebbc ebcd ebci ebck ebcl ebde ebef ebel ebgh ebhi ebhl ebij ebjk ebjl erbd erbf erbg erbi erbk erbn ercn erdf erdg erdk erdn erfi erfk erfl ergi ergk ergl ergn erik erkl erkn erln))
theorem piece1924 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdn : P.r 3 13) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (erik : P.r 8 10) (erkl : P.r 10 11) : False :=
  fork2_13 P
    (fun ercn => fork7_13 P
    (fun erhn => piece1921 P ebab ebak ebbc ebcd ebde ebef ebel ebfg ebgh ebgn ebhi ebij ebjk eran erbd erbf erbg erbi erbk ercn erdf erdg erdn erfi erfk ergi ergk ergl erhn erik erkl)
    (fun ebhn => cybabcdefgnhijk P ebab ebak ebbc ebcd ebde ebef ebfg ebgn ebhi ebhn ebij ebjk))
    (fun ebcn => cybabcngfelhijk P ebab ebak ebbc ebcn ebef ebel ebfg ebgn ebhi ebhl ebij ebjk)
theorem piece1982 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebin : P.b 8 13) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdi : P.r 3 8) (erdn : P.r 3 13) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (ergn : P.r 6 13) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  fork4_13 P
    (fun eren => fork7_13 P
    (fun erhn => piece1979 P ebab ebak ebal ebbc ebcd ebde ebef ebel ebfg ebgh ebhi ebhl ebij ebin ebjk eran erbd erbf erbg erbi erbk ercn erdf erdg erdi erdn eren erfi erfk ergi ergk ergl ergn erhn erik eril erkl)
    (fun ebhn => cybabcdefghnijk P ebab ebak ebbc ebcd ebde ebef ebfg ebgh ebhn ebij ebin ebjk))
    (fun eben => cybabclhgfenijk P ebab ebak ebbc ebcl ebef eben ebfg ebgh ebhl ebij ebin ebjk)
theorem piece2016 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdn : P.b 3 13) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdi : P.r 3 8) (eren : P.r 4 13) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (ergn : P.r 6 13) (erhn : P.r 7 13) (erik : P.r 8 10) (eril : P.r 8 11) (erjn : P.r 9 13) (erkl : P.r 10 11) : False :=
  fork3_9 P
    (fun erdj => cyrbdjnglkif P erbd erbf erdj erfi ergl ergn erik erjn erkl)
    (fun ebdj => fork5_9 P
    (fun erfj => cyrbfjngdikl P erbf erbl erdg erdi erfj ergn erik erjn erkl)
    (fun ebfj => piece2014 P ebab ebak ebbc ebcd ebcl ebde ebdj ebdn ebef ebel ebfg ebfj ebgh ebhi ebhl ebij ebjk eran erbd erbf erbg erbi erbk ercn erdf erdg eren erfi erfk ergi ergk ergl ergn erhn erik eril erjn erkl))
theorem piece2052 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdi : P.r 3 8) (erfi : P.r 5 8) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfn : P.r 5 13) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  fork6_13 P
    (fun ergn => fork0_13 P
    (fun eran => piece2050 P ebab ebak ebal ebbc ebbn ebcd ebcl ebde ebef ebel ebfg ebgh ebhi ebij ebjk ebjl eran erbd erbf erbg erbi erbk erdf erdg erdi erfi erfk erfl erfn ergi ergk ergl ergn erik eril erkl)
    (fun eban => cybakjihgfedcbn P ebak eban ebbc ebbn ebcd ebde ebef ebfg ebgh ebhi ebij ebjk))
    (fun ebgn => cybakjihgnbcdel P ebak ebal ebbc ebbn ebcd ebde ebel ebgh ebgn ebhi ebij ebjk)
theorem piece2140 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdj : P.b 3 9) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebhj : P.b 7 9) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfn : P.r 5 13) (erhk : P.r 7 10) (erhl : P.r 7 11) (eril : P.r 8 11) (erin : P.r 8 13) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork1_8 P
    (fun erbi => fork8_10 P
    (fun erik => piece2136 P ebab ebad ebaf ebah ebai ebaj ebal ebbc ebbj ebcd ebcl ebde ebdj ebef ebel ebfg ebgh ebgl ebhi ebhj ebij ebjk ebjn erbd erbf erbh erbi erbk erbl erbn erdf erdh erdi erdn erfh erfi erfn erhk erhl erik eril erin erjl erkl erkn erln)
    (fun ebik => cybakihgfedjbcl P ebak ebal ebbc ebbj ebcl ebde ebdj ebef ebfg ebgh ebhi ebik))
    (fun ebbi => cybahibcdelgfjk P ebah ebak ebbc ebbi ebcd ebde ebel ebfg ebfj ebgl ebhi ebjk)
theorem piece2216 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebin : P.b 8 13) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbk : P.r 1 10) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhk : P.r 7 10) (eril : P.r 8 11) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork7_9 P
    (fun erhj => fork1_9 P
    (fun erbj => piece2212 P ebab ebad ebaf ebah ebaj ebal ebbc ebcd ebcl ebde ebdi ebef ebel ebfg ebgh ebgl ebhi ebij ebin ebjk erbd erbf erbh erbj erbk erbl erdf erdh erdj erdk erdl erfh erfj erfk erhj erhk eril erjl erjn erkl erkn erln)
    (fun ebbj => cybafelghidcbjk P ebaf ebak ebbc ebbj ebcd ebdi ebef ebel ebgh ebgl ebhi ebjk))
    (fun ebhj => cybabclgfedihjk P ebab ebak ebbc ebcl ebde ebdi ebef ebfg ebgl ebhi ebhj ebjk)
theorem piece2379 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfk : P.r 5 10) (erfn : P.r 5 13) (ergn : P.r 6 13) (erhl : P.r 7 11) (eril : P.r 8 11) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork6_9 P
    (fun ergj => cyrbdhfkljgn P erbd erbn erdh erfh erfk ergj ergn erjl erkl)
    (fun ebgj => fork6_8 P
    (fun ergi => cyrbdhfklign P erbd erbn erdh erfh erfk ergi ergn eril erkl)
    (fun ebgi => piece2377 P ebab ebak ebal eban ebbc ebcd ebcl ebcn ebde ebef ebel eben ebfg ebgh ebgi ebgj ebhi ebjk erbd erbf erbh erbk erbl erbn erdf erdh erdk erdl erdn erfh erfk erfn ergn erhl eril erjl erkl erkn erln))
theorem piece2588 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebai : P.b 0 8) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdl : P.r 3 11) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfn : P.r 5 13) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork0_7 P
    (fun erah => cyrahbfikldn P erah eran erbf erbh erdl erdn erfi erik erkl)
    (fun ebah => fork2_13 P
    (fun ercn => piece2525 P ebab ebad ebaf ebah ebai ebak ebal ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebgl ebhi ebij ebjk ebjl eran erbd erbf erbh erbi erbk erbn ercn erdf erdh erdi erdn erfh erfi erfn erhk erhl erik eril erin erkl erkn)
    (fun ebcn => piece2586 P ebab ebad ebaf ebah ebai ebak ebbc ebcd ebcl ebcn ebde ebef ebel ebfg ebgh ebgl ebhi ebij ebjk ebjl erbd erbf erbh erbi erbk erbn erdf erdh erdn erfh erfi erfn erhk erhl erik eril erin erkl))
theorem piece2659 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbn : P.r 1 13) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfn : P.r 5 13) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork2_8 P
    (fun erci => cyrbdfhklnci P erbd erbi erci ercn erdf erfh erhk erkl erln)
    (fun ebci => fork2_7 P
    (fun erch => cyrbdfiklnch P erbd erbh erch ercn erdf erfi erik erkl erln)
    (fun ebch => piece2657 P ebab ebak ebal eban ebbc ebcd ebcf ebch ebci ebck ebcl ebde ebef ebel ebfg ebgh ebgl ebij ebjk ebjl erbd erbf erbh erbi erbk erbn erdf erdh erdk erdn erfh erfi erfn erhk erhl erik eril erin erkl erkn erln))
theorem piece2737 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebin : P.b 8 13) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfi : P.r 5 8) (erhk : P.r 7 10) (erhl : P.r 7 11) (erhn : P.r 7 13) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  fork4_13 P
    (fun eren => fork9_13 P
    (fun erjn => piece2734 P ebab ebak ebbc ebcd ebde ebef ebfg ebgh ebgl ebhi ebij ebin ebjk eran erbd erbf erbh erbi erbk ercn erdf erdh erdn eren erfh erfi erhk erhl erhn erik eril erjn erkl)
    (fun ebjn => cybabcdefghinjk P ebab ebak ebbc ebcd ebde ebef ebfg ebgh ebhi ebin ebjk ebjn))
    (fun eben => cybabcdenihgljk P ebab ebak ebbc ebcd ebde eben ebgh ebgl ebhi ebin ebjk ebjl)
theorem piece2767 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebhn : P.b 7 13) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfi : P.r 5 8) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  fork8_13 P
    (fun erin => fork0_13 P
    (fun eran => piece2764 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebfg ebgh ebgl ebhi ebhn ebij ebjk ebjl eran erbd erbf erbh erbi erbk erdf erdh erdn erfh erfi erhk erhl erik eril erin erkl)
    (fun eban => cybabcdefgljihn P ebab eban ebbc ebcd ebde ebef ebfg ebgl ebhi ebhn ebij ebjl))
    (fun ebin => cybabcdefghnijk P ebab ebak ebbc ebcd ebde ebef ebfg ebgh ebhn ebij ebin ebjk)
theorem piece2817 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfn : P.b 5 13) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfk : P.r 5 10) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  fork8_13 P
    (fun erin => fork0_13 P
    (fun eran => piece2814 P ebab ebak ebal ebbc ebcd ebde ebef ebel ebfg ebfn ebgh ebgl ebhi ebij ebjk eran erbd erbf erbh erbi erbk erdf erdh erdn erfh erfi erfk erhk erhl erik eril erin erkl)
    (fun eban => cybakjihglcdefn P ebak eban ebcd ebcl ebde ebef ebfn ebgh ebgl ebhi ebij ebjk))
    (fun ebin => cybabcdelgfnijk P ebab ebak ebbc ebcd ebde ebel ebfg ebfn ebgl ebij ebin ebjk)
theorem piece2844 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdn : P.b 3 13) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (eren : P.r 4 13) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergn : P.r 6 13) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) : False :=
  fork9_13 P
    (fun erjn => fork3_9 P
    (fun erdj => cyrbdjnilkhf P erbd erbf erdj erfh erhk eril erin erjn erkl)
    (fun ebdj => piece2842 P ebab ebak ebbc ebcd ebdj ebdn ebef ebel ebfg ebgh ebgl ebhi ebij ebjk eran erbd erbf erbh erbi erbk erbl ercn erdf erdh erdi eren erfh erfi erfk ergn erhk erhl erik eril erin erjn erkl))
    (fun ebjn => cybabcdnjihgfel P ebab ebal ebbc ebcd ebdn ebef ebel ebfg ebgh ebhi ebij ebjn)
theorem piece2874 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdh : P.r 3 7) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfk : P.r 5 10) (erhk : P.r 7 10) (erhl : P.r 7 11) (erhn : P.r 7 13) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  fork8_13 P
    (fun erin => fork0_13 P
    (fun eran => piece2872 P ebab ebak ebal ebbc ebbn ebcd ebcl ebde ebef ebel ebfg ebgh ebgl ebhi ebij ebjk ebjl eran erbd erbf erbh erbi erbk erdf erdh erfh erfi erfk erhk erhl erhn erik eril erin erkl)
    (fun eban => cybakjihgfedcbn P ebak eban ebbc ebbn ebcd ebde ebef ebfg ebgh ebhi ebij ebjk))
    (fun ebin => cybakjinbcdefgl P ebak ebal ebbc ebbn ebcd ebde ebef ebfg ebgl ebij ebin ebjk)
theorem piece2977 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfn : P.r 5 13) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erhn : P.r 7 13) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork2_13 P
    (fun ercn => piece2962 P ebab ebad ebaf ebah ebak ebal ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebgl ebhi ebij ebil ebjk eran erbd erbf erbh erbj erbk erbn ercn erdf erdh erdj erdn erfh erfj erfk erfn erhj erhk erhl erhn erjl erjn erkl erkn)
    (fun ebcn => fork11_13 P
    (fun erln => piece2975 P ebab ebad ebaf ebah ebaj ebbc ebcd ebcl ebcn ebde ebef ebel ebfg ebgh ebgl ebhi ebij erbd erbf erbh erbj erbn erdf erdh erfh erfn erhj erhk erjl erkl erkn erln)
    (fun ebln => cybabcnlefghijk P ebab ebak ebbc ebcn ebef ebel ebfg ebgh ebhi ebij ebjk ebln))
theorem piece3069 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) (ebkn : P.b 10 13) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erfh : P.r 5 7) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) : False :=
  fork4_13 P
    (fun eren => fork6_13 P
    (fun ergn => piece3066 P ebab ebak ebbc ebcd ebcl ebde ebef ebfg ebgh ebgl ebhi ebij ebil ebjk ebkn eran erbd erbf erbh erbj erbk ercn erdf erdh erdk eren erfh erfk ergn erhj erhk erjl erjn erkl)
    (fun ebgn => cybabcdefgnkjil P ebab ebal ebbc ebcd ebde ebef ebfg ebgn ebij ebil ebjk ebkn))
    (fun eben => cybabcdenkjihgl P ebab ebal ebbc ebcd ebde eben ebgh ebgl ebhi ebij ebjk ebkn)
theorem piece3097 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjl : P.r 9 11) (erkl : P.r 10 11) : False :=
  fork10_13 P
    (fun erkn => fork2_13 P
    (fun ercn => piece3094 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebhi ebij ebil ebjk ebjn erbd erbf erbh erbj erbk ercn erdf erdh erdn erfh erfj erhj erhk erjl erkl erkn)
    (fun ebcn => cybakjncdefghil P ebak ebal ebcd ebcn ebde ebef ebfg ebgh ebhi ebil ebjk ebjn))
    (fun ebkn => cybabcdefghijnk P ebab ebak ebbc ebcd ebde ebef ebfg ebgh ebhi ebij ebjn ebkn)
theorem piece3125 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebhn : P.b 7 13) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) : False :=
  fork10_13 P
    (fun erkn => fork0_13 P
    (fun eran => piece3121 P ebab ebak ebbc ebcd ebde ebef ebel ebfg ebgh ebgl ebhi ebhn ebij ebil ebjk eran erbd erbf erbh erbj erbk erdf erdh erdn erfh erfj erhj erhk erhl erjl erjn erkl erkn)
    (fun eban => cybakjilcdefghn P ebak eban ebcd ebcl ebde ebef ebfg ebgh ebhn ebij ebil ebjk))
    (fun ebkn => cybabcdefglihnk P ebab ebak ebbc ebcd ebde ebef ebfg ebgl ebhi ebhn ebil ebkn)
theorem piece3152 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfn : P.b 5 13) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erjl : P.r 9 11) (erkl : P.r 10 11) : False :=
  fork9_13 P
    (fun erjn => fork10_13 P
    (fun erkn => piece3149 P ebab ebak ebbc ebcd ebcl ebde ebef ebel ebfg ebfn ebgh ebgl ebhi ebij ebjk erbd erbf erbh erbj erbk erdf erdh erdn erfh erfj erhj erhk erhl erjl erjn erkl erkn)
    (fun ebkn => cybabcdelihgfnk P ebab ebak ebbc ebcd ebde ebel ebfg ebfn ebgh ebhi ebil ebkn))
    (fun ebjn => cybabcdefnjihgl P ebab ebal ebbc ebcd ebde ebef ebfn ebgh ebgl ebhi ebij ebjn)
theorem piece3180 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdn : P.b 3 13) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (eren : P.r 4 13) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergn : P.r 6 13) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork8_13 P
    (fun erin => fork3_8 P
    (fun erdi => cyrbdinkljhf P erbd erbf erdi erfh erhj erin erjl erkl erkn)
    (fun ebdi => piece3178 P ebab ebak ebbc ebcd ebdi ebdn ebef ebel ebfg ebgh ebgl ebhi ebij ebjk eran erbd erbf erbh erbj erbk ercn erdf erdh eren erfh erfj ergn erhj erhk erhl erin erjl erjn erkl erkn))
    (fun ebin => cybabclgfednijk P ebab ebak ebbc ebcl ebde ebdn ebef ebfg ebgl ebij ebin ebjk)
theorem piece3213 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdh : P.r 3 7) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork0_13 P
    (fun eran => fork2_13 P
    (fun ercn => piece3211 P ebab ebak ebal ebbc ebbn ebcd ebcl ebde ebef ebfg ebgh ebgl ebhi ebij ebil ebjk eran erbd erbf erbh erbj erbk ercn erdf erdh erfh erfj erhj erhk erhl erjl erjn erkl erkn)
    (fun ebcn => cybabncdefghijk P ebab ebak ebbn ebcd ebcn ebde ebef ebfg ebgh ebhi ebij ebjk))
    (fun eban => cybakjihgfedcbn P ebak eban ebbc ebbn ebcd ebde ebef ebfg ebgh ebhi ebij ebjk)
theorem piece3612 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdj : P.b 3 9) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdg : P.r 3 6) (erdi : P.r 3 8) (erdn : P.r 3 13) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (ergi : P.r 6 8) (ergl : P.r 6 11) (ergn : P.r 6 13) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erjl : P.r 9 11) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork0_13 P
    (fun eran => fork0_6 P
    (fun erag => cyragbdiekln P erag eran erbd erbg erdi erei erek erkl erln)
    (fun ebag => piece3572 P ebab ebag ebal ebbc ebbj ebcd ebcl ebde ebdj ebef ebej ebfg ebfl ebgh ebgj ebhi ebhl ebij ebjk ebjn eran erbd erbe erbg erbi erbk erbl erbn erdg erdi ereg erei erek ergi ergn erik eril erin erjl erkl erln))
    (fun eban => fork2_13 P
    (fun ercn => piece3595 P ebab ebak eban ebbc ebcd ebcl ebdj ebef ebej ebfg ebfl ebgh ebgj ebhi ebhl ebij erbd erbg erbi erbk erbn ercn erdg erdi ereg erei erek ergn erik eril erkl erln)
    (fun ebcn => piece3610 P ebab ebak eban ebbc ebcd ebcl ebcn ebde ebdj ebef ebej ebfg ebfl ebgh ebgj ebhi ebhl ebij ebjk erbd erbe erbk erbl erbn erdg erdi erdn ereg erei erek ergi ergl ergn erik eril erin erjl erkl erln))
theorem piece3706 (ebab : P.b 0 1) (ebag : P.b 0 6) (ebai : P.b 0 8) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (eran : P.r 0 13) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbn : P.r 1 13) (erdg : P.r 3 6) (erdi : P.r 3 8) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdn : P.r 3 13) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (erel : P.r 4 11) (eren : P.r 4 13) (ergi : P.r 6 8) (ergn : P.r 6 13) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork0_4 P
    (fun erae => cyraebgikldn P erae eran erbe erbg erdl erdn ergi erik erkl)
    (fun ebae => fork0_3 P
    (fun erad => cyradbgiklen P erad eran erbd erbg erel eren ergi erik erkl)
    (fun ebad => piece3704 P ebab ebad ebae ebag ebai ebak ebal ebbc ebcd ebcl ebde ebef ebfg ebfl ebgh ebhi ebhl ebij ebjk ebjl eran erbd erbe erbg erbi erbk erbn erdg erdi erdk ereg erei erek erel ergi ergn erik eril erin erkl erkn))
theorem piece3786 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdg : P.r 3 6) (erdi : P.r 3 8) (erdk : P.r 3 10) (erdn : P.r 3 13) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (erel : P.r 4 11) (eren : P.r 4 13) (ergi : P.r 6 8) (ergl : P.r 6 11) (ergn : P.r 6 13) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork2_13 P
    (fun ercn => fork2_10 P
    (fun erck => cyrbdgeilnck P erbd erbk erck ercn erdg ereg erei eril erln)
    (fun ebck => piece3752 P ebab ebak ebal eban ebbc ebcd ebck ebcl ebef ebfg ebfl ebgh ebhi ebhl ebij ebjk ebjl erbd erbe erbg erbi erbk erbn ercn erdg erdi erdk ereg erei erek erel ergi ergn erik eril erin erkl erkn erln))
    (fun ebcn => piece3785 P ebab ebak eban ebbc ebcd ebcl ebcn ebef ebfg ebfl ebgh ebhi ebhl ebij ebjk ebjl erbd erbe erbg erbi erbk erbl erbn erdg erdi erdn ereg erei erek eren ergi ergl ergn erik eril erin erkl erln)
theorem piece3860 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (ebkn : P.b 10 13) (eran : P.r 0 13) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erdg : P.r 3 6) (erdi : P.r 3 8) (ereg : P.r 4 6) (erei : P.r 4 8) (erel : P.r 4 11) (eren : P.r 4 13) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergn : P.r 6 13) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) : False :=
  fork2_13 P
    (fun ercn => fork5_13 P
    (fun erfn => piece3857 P ebab ebak ebbc ebcd ebde ebef ebfg ebfl ebgh ebhi ebhl ebij ebjk ebjl ebkn eran erbd erbe erbg erbi erbk ercn erdg erdi ereg erei erel eren erfn ergi ergk ergn erik eril erin erkl)
    (fun ebfn => cybabcdefnkjihl P ebab ebal ebbc ebcd ebde ebef ebfn ebhi ebhl ebij ebjk ebkn))
    (fun ebcn => cybakncdefghijl P ebak ebal ebcd ebcn ebde ebef ebfg ebgh ebhi ebij ebjl ebkn)
theorem piece3889 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebin : P.b 8 13) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdg : P.r 3 6) (erdi : P.r 3 8) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (erel : P.r 4 11) (eren : P.r 4 13) (erfn : P.r 5 13) (ergi : P.r 6 8) (ergl : P.r 6 11) (ergn : P.r 6 13) (erhn : P.r 7 13) (erik : P.r 8 10) (eril : P.r 8 11) (erjn : P.r 9 13) (erkl : P.r 10 11) : False :=
  fork1_9 P
    (fun erbj => cyrbdgiklenj P erbd erbj erdg erel eren ergi erik erjn erkl)
    (fun ebbj => fork3_9 P
    (fun erdj => cyrbdjnglkie P erbd erbe erdj erei ergl ergn erik erjn erkl)
    (fun ebdj => piece3887 P ebab ebak ebal ebbc ebbj ebcd ebcl ebde ebdj ebef ebfg ebfl ebgh ebhi ebij ebin ebjk eran erbd erbe erbg erbi erbk ercn erdg erdi ereg erei erek erfn ergi ergn erhn erik eril erjn erkl))
theorem piece3923 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebdj : P.b 3 9) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdg : P.r 3 6) (erdi : P.r 3 8) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (erel : P.r 4 11) (eren : P.r 4 13) (erfn : P.r 5 13) (ergi : P.r 6 8) (erhn : P.r 7 13) (erik : P.r 8 10) (eril : P.r 8 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork4_9 P
    (fun erej => cyrbdgilknje P erbd erbe erdg erej ergi eril erjn erkl erkn)
    (fun ebej => fork8_13 P
    (fun erin => piece3920 P ebab ebak ebbc ebcd ebde ebdj ebef ebfg ebgh ebgn ebhi ebhl ebij ebjk eran erbd erbe erbg erbi erbk ercn erdg erdi ereg erei erek erel eren erfn ergi erhn erik eril erin erkl)
    (fun ebin => cybabcdjefgnihl P ebab ebal ebbc ebcd ebdj ebef ebej ebfg ebgn ebhi ebhl ebin))
theorem piece3960 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (eran : P.r 0 13) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdg : P.r 3 6) (erdi : P.r 3 8) (erdl : P.r 3 11) (erdn : P.r 3 13) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (erel : P.r 4 11) (eren : P.r 4 13) (ergi : P.r 6 8) (ergk : P.r 6 10) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  fork5_13 P
    (fun erfn => fork7_13 P
    (fun erhn => piece3958 P ebab ebak ebal ebbc ebbn ebcd ebcl ebde ebef ebfg ebgh ebhi ebij ebjk ebjl eran erbd erbe erbg erbi erbk ercn erdg erdi erdl erdn ereg erei erek erel eren erfn ergi ergk erhn erik eril erkl)
    (fun ebhn => cybabnhgfedcljk P ebab ebak ebbn ebcd ebcl ebde ebef ebfg ebgh ebhn ebjk ebjl))
    (fun ebfn => cybabnfedclhijk P ebab ebak ebbn ebcd ebcl ebde ebef ebfn ebhi ebhl ebij ebjk)
theorem piece4255 (ebab : P.b 0 1) (ebah : P.b 0 7) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork0_9 P
    (fun eraj => cyrajbdfhkln P eraj eran erbd erbj erdf erfh erhk erkl erln)
    (fun ebaj => fork0_5 P
    (fun eraf => cyrafbdhjlkn P eraf eran erbd erbf erdh erhj erjl erkl erkn)
    (fun ebaf => piece4253 P ebab ebaf ebah ebaj ebal ebbc ebbe ebcd ebcl ebde ebef ebeh ebej eben ebfg ebgh ebgl ebhi ebij ebil ebjk eran erbd erbf erbh erbj erbk erbl erbn erdf erdh erdj erdk erel erfh erfj erfk erhj erhk erjl erjn erkl erkn erln))
end WildCycles.Ring.G11
