import Check11L02P00
import Check11L04P00
import Check11L05P00
import Check11L06P00
import Check11L08P00
import Check11L09P00
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Ring.G11
variable (P : Panel 11)
theorem piece1532 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork6_9 P
    (fun ergj => cyrbdfhknlgj P erbd erbj erdf erfh ergj ergl erhk erkn erln)
    (fun ebgj => fork0_13 P
    (fun eran => piece1471 P ebab ebbc ebbg ebcd ebcl ebde ebdg ebef ebel ebfg ebgh ebgj ebgn ebhi ebij ebil ebjk eran erbd erbf erbh erbj erbk erbl erbn erdf erdh erdk erfh erfj erfk ergl erhj erhk erjl erjn erkl erkn erln)
    (fun eban => piece1530 P ebab ebak eban ebbc ebbg ebcd ebcl ebde ebdg ebef ebel ebfg ebgh ebgj ebgk ebhi ebij ebil erbd erbf erbh erbj erbk erbn erdf erdh erdk erdn erfh erfj erfk erhj erhk erjl erkl erkn erln))
theorem piece1668 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdl : P.r 3 11) (erdn : P.r 3 13) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergk : P.r 6 10) (ergl : P.r 6 11) (ergn : P.r 6 13) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork8_10 P
    (fun erik => fork6_8 P
    (fun ergi => piece1664 P ebab ebak ebbc ebbj ebcd ebcl ebde ebef ebel ebfg ebgh ebhi ebhl ebij ebjk ebjn erbd erbf erbg erbi erbk erbl erbn erdf erdg erdl erdn erfi erfk ergi ergk ergl ergn erik erjl erkl erkn erln)
    (fun ebgi => cybakjbcdefgihl P ebak ebal ebbc ebbj ebcd ebde ebef ebfg ebgi ebhi ebhl ebjk))
    (fun ebik => cybakijbcdefghl P ebak ebal ebbc ebbj ebcd ebde ebef ebfg ebgh ebhl ebij ebik)
theorem piece1900 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdi : P.r 3 8) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdn : P.r 3 13) (erfi : P.r 5 8) (erfk : P.r 5 10) (erfl : P.r 5 11) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (ergn : P.r 6 13) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork0_13 P
    (fun eran => fork0_8 P
    (fun erai => cyraidfkglbn P erai eran erbl erbn erdf erdi erfk ergk ergl)
    (fun ebai => piece1791 P ebab ebai ebak ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebhi ebhl ebij ebjk ebjl eran erbd erbf erbg erbi erbk erbl erbn erdf erdg erdi erdl erdn erfi erfk ergi ergk ergl ergn erik eril erin erkl erkn))
    (fun eban => piece1899 P ebab ebak ebal eban ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebhi ebhl ebij ebjk ebjl erbd erbf erbg erbi erbk erbl erbn erdf erdg erdk erdl erdn erfi erfk erfl ergi ergk ergl ergn erik erin erkl erkn)
theorem piece2022 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdn : P.b 3 13) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdi : P.r 3 8) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (ergn : P.r 6 13) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  fork2_13 P
    (fun ercn => fork4_13 P
    (fun eren => piece2018 P ebab ebak ebal ebbc ebcd ebcl ebde ebdn ebef ebel ebfg ebgh ebhi ebhl ebij ebjk ebjl eran erbd erbf erbg erbi erbk erbl ercn erdf erdg erdi eren erfi erfk ergi ergk ergl ergn erik eril erkl)
    (fun eben => cybabcdnefghijk P ebab ebak ebbc ebcd ebdn ebef eben ebfg ebgh ebhi ebij ebjk))
    (fun ebcn => cybabcndefghijk P ebab ebak ebbc ebcn ebde ebdn ebef ebfg ebgh ebhi ebij ebjk)
theorem piece2145 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdj : P.b 3 9) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfn : P.r 5 13) (erhk : P.r 7 10) (erhl : P.r 7 11) (eril : P.r 8 11) (erin : P.r 8 13) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork5_9 P
    (fun erfj => cyrbdinkhljf P erbd erbf erdi erfj erhk erhl erin erjl erkn)
    (fun ebfj => fork7_9 P
    (fun erhj => cyrbdinkfljh P erbd erbh erdi erfk erfl erhj erin erjl erkn)
    (fun ebhj => piece2143 P ebab ebad ebaf ebah ebai ebaj ebak ebal ebbc ebcd ebcl ebde ebdj ebef ebel ebfg ebfj ebgh ebgl ebhi ebhj ebij ebjk ebjn erbd erbf erbh erbk erbl erbn erdf erdh erdi erdn erfh erfl erfn erhk erhl eril erin erjl erkl erkn erln))
theorem piece2222 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebin : P.b 8 13) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbk : P.r 1 10) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erdl : P.r 3 11) (erfh : P.r 5 7) (erfk : P.r 5 10) (eril : P.r 8 11) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork3_8 P
    (fun erdi => cyrbdiljnkfh P erbd erbh erdi erfh erfk eril erjl erjn erkn)
    (fun ebdi => fork7_10 P
    (fun erhk => piece2219 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebcd ebcl ebde ebdi ebef ebel ebfg ebgh ebgl ebhi ebij ebin ebjk erbd erbf erbh erbk erbl erdf erdh erdk erdl erfh erfk erhk eril erjl erjn erkl erkn erln)
    (fun ebhk => cybabclgfedihkj P ebab ebaj ebbc ebcl ebde ebdi ebef ebfg ebgl ebhi ebhk ebjk))
theorem piece2408 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfn : P.r 5 13) (erhl : P.r 7 11) (erhn : P.r 7 13) (eril : P.r 8 11) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork4_13 P
    (fun eren => fork4_9 P
    (fun erej => cyrbdhfkljen P erbd erbn erdh erej eren erfh erfk erjl erkl)
    (fun ebej => piece2345 P ebab ebak ebal eban ebbc ebcd ebcl ebcn ebde ebef ebej ebel ebfg ebgh ebgl ebhi ebij ebjk erbd erbf erbh erbk erbl erbn erdf erdh erdk erdl erdn eren erfh erfk erfl erhl erhn eril erjl erkl erkn erln))
    (fun eben => piece2407 P ebab ebak ebal eban ebbc ebcd ebcl ebcn ebde ebef ebel eben ebfg ebgh ebgl ebhi ebij ebjk erbd erbf erbh erbk erbl erbn erdf erdh erdk erdl erdn erfh erfk erfn erhl erhn eril erjl erkl erkn erln)
theorem piece2706 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfn : P.r 5 13) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork2_13 P
    (fun ercn => piece2661 P ebab ebak ebal eban ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebgl ebij ebjk ebjl erbd erbf erbh erbi erbk erbn ercn erdf erdh erdk erdn erfh erfi erfn erhk erhl erik eril erin erkl erkn erln)
    (fun ebcn => fork4_13 P
    (fun eren => piece2690 P ebab ebak ebal eban ebbc ebcd ebcl ebcn ebde ebef ebel ebfg ebgh ebgl ebij ebjk ebjl erbd erbf erbh erbi erbk erdf erdh erdn eren erfh erfi erhk erhl erik eril erin erkl erkn erln)
    (fun eben => piece2704 P ebab ebak ebbc ebcd ebcl ebcn ebde ebef ebel eben ebfg ebgh ebgl ebjk ebjl erbd erbf erbh erbl erbn erdf erdl erdn erfh erfi erhk erik eril erkl erln))
theorem piece2848 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdn : P.b 3 13) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfk : P.r 5 10) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) : False :=
  fork0_13 P
    (fun eran => fork2_13 P
    (fun ercn => piece2846 P ebab ebak ebal ebbc ebcd ebcl ebde ebdn ebef ebel ebfg ebgh ebgl ebhi ebij ebjk eran erbd erbf erbh erbi erbk erbl ercn erdf erdh erdi erfh erfi erfk erhk erhl erik eril erin erkl)
    (fun ebcn => cybabcndefghijk P ebab ebak ebbc ebcn ebde ebdn ebef ebfg ebgh ebhi ebij ebjk))
    (fun eban => cybakjihgfelcdn P ebak eban ebcd ebcl ebdn ebef ebel ebfg ebgh ebhi ebij ebjk)
theorem piece2981 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfn : P.r 5 13) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erhn : P.r 7 13) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork0_7 P
    (fun erah => cyrahdfjlkbn P erah eran erbk erbn erdf erdh erfj erjl erkl)
    (fun ebah => fork0_5 P
    (fun eraf => cyrafdhjlkbn P eraf eran erbk erbn erdf erdh erhj erjl erkl)
    (fun ebaf => piece2979 P ebab ebaf ebah ebak ebal ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebgl ebhi ebij ebil ebjk eran erbd erbf erbh erbj erbk erbn erdf erdh erdj erdl erdn erfh erfj erfk erfn erhj erhk erhl erhn erjl erjn erkl erkn))
theorem piece3184 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdn : P.b 3 13) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdh : P.r 3 7) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork0_13 P
    (fun eran => fork2_13 P
    (fun ercn => piece3182 P ebab ebak ebbc ebcd ebcl ebde ebdn ebef ebel ebfg ebgh ebgl ebhi ebij ebil ebjk eran erbd erbf erbh erbj erbk ercn erdf erdh erfh erfj erhj erhk erhl erjl erjn erkl erkn)
    (fun ebcn => cybabcndefghijk P ebab ebak ebbc ebcn ebde ebdn ebef ebfg ebgh ebhi ebij ebjk))
    (fun eban => cybakjihgfelcdn P ebak eban ebcd ebcl ebdn ebef ebel ebfg ebgh ebhi ebij ebjk)
theorem piece3617 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdg : P.r 3 6) (erdi : P.r 3 8) (erdl : P.r 3 11) (erdn : P.r 3 13) (ereg : P.r 4 6) (erek : P.r 4 10) (erel : P.r 4 11) (ergi : P.r 6 8) (ergl : P.r 6 11) (ergn : P.r 6 13) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork4_8 P
    (fun erei => fork6_9 P
    (fun ergj => cyrbdiekngjl P erbd erbl erdi erei erek ergj ergn erjl erkn)
    (fun ebgj => piece3614 P ebab ebak ebal ebbc ebbj ebcd ebcl ebde ebef ebfg ebfl ebgh ebgj ebhi ebhl ebij ebjk ebjn erbd erbe erbg erbi erbk erbl erbn erdg erdi erdl erdn ereg erei erek erel ergi ergl ergn erik eril erin erjl erkl erkn erln))
    (fun ebei => cybakjbcdeihgfl P ebak ebal ebbc ebbj ebcd ebde ebei ebfg ebfl ebgh ebhi ebjk)
theorem piece3788 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdg : P.r 3 6) (erdi : P.r 3 8) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdn : P.r 3 13) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (erel : P.r 4 11) (eren : P.r 4 13) (ergi : P.r 6 8) (ergl : P.r 6 11) (ergn : P.r 6 13) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork0_13 P
    (fun eran => piece3708 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebfg ebfl ebgh ebhi ebhl ebij ebjk ebjl eran erbd erbe erbg erbi erbk erbl erbn erdg erdi erdk erdl erdn ereg erei erek erel eren ergi ergn erik eril erin erkl erkn)
    (fun eban => fork11_13 P
    (fun erln => piece3786 P ebab ebak ebal eban ebbc ebcd ebcl ebef ebfg ebfl ebgh ebhi ebhl ebij ebjk ebjl erbd erbe erbg erbi erbk erbl erbn erdg erdi erdk erdn ereg erei erek erel eren ergi ergl ergn erik eril erin erkl erkn erln)
    (fun ebln => cybabcdefghijln P ebab eban ebbc ebcd ebde ebef ebfg ebgh ebhi ebij ebjl ebln))
theorem piece3895 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebin : P.b 8 13) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (eran : P.r 0 13) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erdg : P.r 3 6) (erdi : P.r 3 8) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (erel : P.r 4 11) (eren : P.r 4 13) (ergi : P.r 6 8) (ergl : P.r 6 11) (ergn : P.r 6 13) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  fork2_13 P
    (fun ercn => fork5_13 P
    (fun erfn => piece3891 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebfg ebfl ebgh ebhi ebij ebin ebjk eran erbd erbe erbg erbi erbk ercn erdg erdi ereg erei erek erel eren erfn ergi ergl ergn erik eril erkl)
    (fun ebfn => cybabcdefnihljk P ebab ebak ebbc ebcd ebde ebef ebfn ebhi ebhl ebin ebjk ebjl))
    (fun ebcn => cybakjincdefghl P ebak ebal ebcd ebcn ebde ebef ebfg ebgh ebhl ebij ebin ebjk)
theorem piece3928 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (ercn : P.r 2 13) (erdg : P.r 3 6) (erdi : P.r 3 8) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (erel : P.r 4 11) (eren : P.r 4 13) (erfn : P.r 5 13) (ergi : P.r 6 8) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  fork7_13 P
    (fun erhn => fork9_13 P
    (fun erjn => piece3926 P ebab ebak ebal ebbc ebcd ebde ebef ebfg ebfl ebgh ebgn ebhi ebhl ebij ebjk eran erbd erbe erbg erbi erbk erbl ercn erdg erdi ereg erei erek erel eren erfn ergi erhn erik eril erjn erkl)
    (fun ebjn => cybabcdefgnjihl P ebab ebal ebbc ebcd ebde ebef ebfg ebgn ebhi ebhl ebij ebjn))
    (fun ebhn => cybabcdefgnhijk P ebab ebak ebbc ebcd ebde ebef ebfg ebgn ebhi ebhn ebij ebjk)
theorem piece3964 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erdg : P.r 3 6) (erdi : P.r 3 8) (erdl : P.r 3 11) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (erel : P.r 4 11) (ergi : P.r 6 8) (ergk : P.r 6 10) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  fork3_13 P
    (fun erdn => fork4_13 P
    (fun eren => piece3962 P ebab ebak ebal ebbc ebbn ebcd ebcl ebde ebef ebfg ebgh ebhi ebhl ebij ebjk ebjl erbd erbe erbg erbi erbk erdg erdi erdl erdn ereg erei erek erel eren ergi ergk erik eril erkl)
    (fun eben => cybakjihgfenbcl P ebak ebal ebbc ebbn ebcl ebef eben ebfg ebgh ebhi ebij ebjk))
    (fun ebdn => cybabndclfghijk P ebab ebak ebbn ebcd ebcl ebdn ebfg ebfl ebgh ebhi ebij ebjk)
theorem piece4287 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdn : P.r 3 13) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork4_10 P
    (fun erek => cyrbdfhjnlek P erbd erbk erdf erek erel erfh erhj erjn erln)
    (fun ebek => fork4_9 P
    (fun erej => cyrbdfhknlej P erbd erbj erdf erej erel erfh erhk erkn erln)
    (fun ebej => piece4285 P ebab ebak ebal ebbc ebbe ebcd ebcl ebde ebef ebeh ebej ebek eben ebfg ebgh ebgl ebhi ebij ebil ebjk erbd erbf erbh erbj erbk erbl erbn erdf erdh erdj erdk erdn erel erfh erfj erfk erhj erhk erjl erjn erkl erkn erln))
end WildCycles.Ring.G11
