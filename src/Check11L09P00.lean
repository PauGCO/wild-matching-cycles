import Check11L03P00
import Check11L04P00
import Check11L05P00
import Check11L08P00
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Ring.G11
variable (P : Panel 11)
theorem piece1471 (ebab : P.b 0 1) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork0_3 P
    (fun erad => cyradbfhjlkn P erad eran erbd erbf erfh erhj erjl erkl erkn)
    (fun ebad => fork0_9 P
    (fun eraj => cyrajbdfhkln P eraj eran erbd erbj erdf erfh erhk erkl erln)
    (fun ebaj => piece1469 P ebab ebad ebaj ebbc ebbg ebcd ebcl ebde ebdg ebef ebel ebfg ebgh ebgj ebgn ebhi ebij ebil ebjk eran erbd erbf erbh erbj erbk erbl erbn erdf erdh erdk erfh erfj erfk ergl erhj erhk erjl erjn erkl erkn erln))
theorem piece1664 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdl : P.r 3 11) (erdn : P.r 3 13) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (ergn : P.r 6 13) (erik : P.r 8 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork3_9 P
    (fun erdj => cyrbfigkndjl P erbf erbl erdj erdn erfi ergi ergk erjl erkn)
    (fun ebdj => fork5_9 P
    (fun erfj => cyrbfjldgikn P erbf erbn erdg erdl erfj ergi erik erjl erkn)
    (fun ebfj => piece1662 P ebab ebak ebbc ebbj ebcd ebcl ebde ebdj ebef ebel ebfg ebfj ebgh ebhi ebhl ebij ebjk ebjn erbd erbf erbg erbi erbk erbl erbn erdf erdg erdl erdn erfi erfk ergi ergk ergl ergn erik erjl erkl erkn erln))
theorem piece1899 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdn : P.r 3 13) (erfi : P.r 5 8) (erfk : P.r 5 10) (erfl : P.r 5 11) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (ergn : P.r 6 13) (erik : P.r 8 10) (erin : P.r 8 13) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork11_13 P
    (fun erln => fork2_13 P
    (fun ercn => piece1844 P ebab ebak ebal eban ebbc ebcd ebcl ebde ebef ebel ebgh ebhi ebhl ebij ebjk ebjl erbd erbf erbg erbi erbk erbn ercn erdf erdg erdk erdn erfi erfk erfl ergi ergk ergl ergn erik erkl erkn erln)
    (fun ebcn => piece1897 P ebab ebak eban ebbc ebcd ebcl ebcn ebde ebef ebel ebgh ebhi ebhl ebij ebjk ebjl erbd erbf erbg erbi erbk erbl erbn erdf erdg erdl erdn erfi erfk ergi ergk ergl erik erin erkl erln))
    (fun ebln => cybabcdefghijln P ebab eban ebbc ebcd ebde ebef ebfg ebgh ebhi ebij ebjl ebln)
theorem piece1986 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebin : P.b 8 13) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdi : P.r 3 8) (erdn : P.r 3 13) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (ergn : P.r 6 13) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  fork0_13 P
    (fun eran => fork2_13 P
    (fun ercn => piece1982 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebhi ebhl ebij ebin ebjk eran erbd erbf erbg erbi erbk ercn erdf erdg erdi erdn erfi erfk ergi ergk ergl ergn erik eril erkl)
    (fun ebcn => cybabcnihgfeljk P ebab ebak ebbc ebcn ebef ebel ebfg ebgh ebhi ebin ebjk ebjl))
    (fun eban => cybakjlcdefghin P ebak eban ebcd ebcl ebde ebef ebfg ebgh ebhi ebin ebjk ebjl)
theorem piece2018 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdn : P.b 3 13) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdi : P.r 3 8) (eren : P.r 4 13) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (ergn : P.r 6 13) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  fork7_13 P
    (fun erhn => fork9_13 P
    (fun erjn => piece2016 P ebab ebak ebbc ebcd ebcl ebde ebdn ebef ebel ebfg ebgh ebhi ebhl ebij ebjk eran erbd erbf erbg erbi erbk erbl ercn erdf erdg erdi eren erfi erfk ergi ergk ergl ergn erhn erik eril erjn erkl)
    (fun ebjn => cybabcdnjihgfel P ebab ebal ebbc ebcd ebdn ebef ebel ebfg ebgh ebhi ebij ebjn))
    (fun ebhn => cybabcdnhgfeljk P ebab ebak ebbc ebcd ebdn ebef ebel ebfg ebgh ebhn ebjk ebjl)
theorem piece2143 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdj : P.b 3 9) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebhj : P.b 7 9) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfl : P.r 5 11) (erfn : P.r 5 13) (erhk : P.r 7 10) (erhl : P.r 7 11) (eril : P.r 8 11) (erin : P.r 8 13) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork1_9 P
    (fun erbj => cyrbdinkhflj P erbd erbj erdi erfh erfl erhk erin erjl erkn)
    (fun ebbj => fork5_8 P
    (fun erfi => piece2140 P ebab ebad ebaf ebah ebai ebaj ebak ebal ebbc ebbj ebcd ebcl ebde ebdj ebef ebel ebfg ebfj ebgh ebgl ebhi ebhj ebij ebjk ebjn erbd erbf erbh erbk erbl erbn erdf erdh erdi erdn erfh erfi erfn erhk erhl eril erin erjl erkl erkn erln)
    (fun ebfi => cybahifgledcbjk P ebah ebak ebbc ebbj ebcd ebde ebel ebfg ebfi ebgl ebhi ebjk))
theorem piece2219 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebin : P.b 8 13) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbk : P.r 1 10) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erdl : P.r 3 11) (erfh : P.r 5 7) (erfk : P.r 5 10) (erhk : P.r 7 10) (eril : P.r 8 11) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork3_9 P
    (fun erdj => fork5_9 P
    (fun erfj => piece2216 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebcd ebcl ebde ebdi ebef ebel ebfg ebgh ebgl ebhi ebij ebin ebjk erbd erbf erbh erbk erbl erdf erdh erdj erdk erdl erfh erfj erfk erhk eril erjl erjn erkl erkn erln)
    (fun ebfj => cybabclghidefjk P ebab ebak ebbc ebcl ebde ebdi ebef ebfj ebgh ebgl ebhi ebjk))
    (fun ebdj => cybabclefghidjk P ebab ebak ebbc ebcl ebdi ebdj ebef ebel ebfg ebgh ebhi ebjk)
theorem piece2407 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfk : P.r 5 10) (erfn : P.r 5 13) (erhl : P.r 7 11) (erhn : P.r 7 13) (eril : P.r 8 11) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork6_13 P
    (fun ergn => piece2379 P ebab ebak ebal eban ebbc ebcd ebcl ebcn ebde ebef ebel eben ebfg ebgh ebhi ebjk erbd erbf erbh erbk erbl erbn erdf erdh erdk erdl erdn erfh erfk erfn ergn erhl eril erjl erkl erkn erln)
    (fun ebgn => fork8_13 P
    (fun erin => piece2396 P ebab ebak ebal ebbc ebcd ebcl ebcn ebde ebef ebel eben ebfg ebgh ebgl ebgn ebhi ebij ebjk erbd erbf erbh erbk erbl erbn erdf erdh erdl erdn erfh erfk eril erin erjl erkn erln)
    (fun ebin => piece2405 P ebab ebak eban ebbc ebcd ebcl ebcn ebde ebef ebel eben ebfg ebgh ebgn ebhi ebij ebin ebjk erbd erbf erbk erbn erdf erdh erdk erdn erfh erhn eril erjl erkl erkn erln))
theorem piece2590 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdl : P.r 3 11) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfn : P.r 5 13) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork0_3 P
    (fun erad => cyradfhkilbn P erad eran erbl erbn erdf erfh erhk erik eril)
    (fun ebad => fork0_8 P
    (fun erai => cyraibfhkldn P erai eran erbf erbi erdl erdn erfh erhk erkl)
    (fun ebai => piece2588 P ebab ebad ebaf ebai ebak ebal ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebgl ebhi ebij ebjk ebjl eran erbd erbf erbh erbi erbk erbn erdf erdh erdi erdl erdn erfh erfi erfn erhk erhl erik eril erin erkl erkn))
theorem piece2661 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbn : P.r 1 13) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfn : P.r 5 13) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork2_10 P
    (fun erck => cyrbdfhlinck P erbd erbk erck ercn erdf erfh erhl eril erin)
    (fun ebck => fork2_5 P
    (fun ercf => cyrbdhkilncf P erbd erbf ercf ercn erdh erhk erik eril erln)
    (fun ebcf => piece2659 P ebab ebak ebal eban ebbc ebcd ebcf ebck ebcl ebde ebef ebel ebfg ebgh ebgl ebij ebjk ebjl erbd erbf erbh erbi erbk erbn ercn erdf erdh erdk erdn erfh erfi erfn erhk erhl erik eril erin erkl erkn erln))
theorem piece2739 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebin : P.b 8 13) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfi : P.r 5 8) (erhk : P.r 7 10) (erhl : P.r 7 11) (erhn : P.r 7 13) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  fork0_13 P
    (fun eran => fork2_13 P
    (fun ercn => piece2737 P ebab ebak ebbc ebcd ebde ebef ebfg ebgh ebgl ebhi ebij ebin ebjk ebjl eran erbd erbf erbh erbi erbk ercn erdf erdh erdn erfh erfi erhk erhl erhn erik eril erkl)
    (fun ebcn => cybabcnihgfeljk P ebab ebak ebbc ebcn ebef ebel ebfg ebgh ebhi ebin ebjk ebjl))
    (fun eban => cybakjlcdefghin P ebak eban ebcd ebcl ebde ebef ebfg ebgh ebhi ebin ebjk ebjl)
theorem piece2846 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdn : P.b 3 13) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfk : P.r 5 10) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) : False :=
  fork4_13 P
    (fun eren => fork6_13 P
    (fun ergn => piece2844 P ebab ebak ebal ebbc ebcd ebdn ebef ebel ebfg ebgh ebgl ebhi ebij ebjk eran erbd erbf erbh erbi erbk erbl ercn erdf erdh erdi eren erfh erfi erfk ergn erhk erhl erik eril erin erkl)
    (fun ebgn => cybabclednghijk P ebab ebak ebbc ebcl ebde ebdn ebel ebgh ebgn ebhi ebij ebjk))
    (fun eben => cybabcdnefghijk P ebab ebak ebbc ebcd ebdn ebef eben ebfg ebgh ebhi ebij ebjk)
theorem piece2979 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfn : P.r 5 13) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erhn : P.r 7 13) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork0_3 P
    (fun erad => cyradfhjlkbn P erad eran erbk erbn erdf erfh erhj erjl erkl)
    (fun ebad => fork0_9 P
    (fun eraj => cyrajbfhkldn P eraj eran erbf erbj erdl erdn erfh erhk erkl)
    (fun ebaj => piece2977 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebgl ebhi ebij ebil ebjk eran erbd erbf erbh erbj erbk erbn erdf erdh erdj erdn erfh erfj erfk erfn erhj erhk erhl erhn erjl erjn erkl erkn))
theorem piece3072 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) (ebkn : P.b 10 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erfh : P.r 5 7) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) : False :=
  fork0_13 P
    (fun eran => fork2_13 P
    (fun ercn => piece3069 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebfg ebgh ebgl ebhi ebij ebil ebjk ebkn eran erbd erbf erbh erbj erbk ercn erdf erdh erdk erfh erfk erhj erhk erjl erjn erkl)
    (fun ebcn => cybabcnkjihgfel P ebab ebal ebbc ebcn ebef ebel ebfg ebgh ebhi ebij ebjk ebkn))
    (fun eban => cybabcdefghijkn P ebab eban ebbc ebcd ebde ebef ebfg ebgh ebhi ebij ebjk ebkn)
theorem piece3182 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdn : P.b 3 13) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork4_13 P
    (fun eren => fork6_13 P
    (fun ergn => piece3180 P ebab ebak ebbc ebcd ebcl ebde ebdn ebef ebel ebfg ebgh ebgl ebhi ebij ebjk eran erbd erbf erbh erbj erbk ercn erdf erdh eren erfh erfj ergn erhj erhk erhl erjl erjn erkl erkn)
    (fun ebgn => cybabcdngfelijk P ebab ebak ebbc ebcd ebdn ebef ebel ebfg ebgn ebij ebil ebjk))
    (fun eben => cybabcdnefghijk P ebab ebak ebbc ebcd ebdn ebef eben ebfg ebgh ebhi ebij ebjk)
theorem piece3216 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdh : P.r 3 7) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erjl : P.r 9 11) (erkl : P.r 10 11) : False :=
  fork9_13 P
    (fun erjn => fork10_13 P
    (fun erkn => piece3213 P ebab ebak ebal ebbc ebbn ebcd ebcl ebde ebef ebfg ebgh ebgl ebhi ebij ebil ebjk erbd erbf erbh erbj erbk erdf erdh erfh erfj erhj erhk erhl erjl erjn erkl erkn)
    (fun ebkn => cybaknbcdefghil P ebak ebal ebbc ebbn ebcd ebde ebef ebfg ebgh ebhi ebil ebkn))
    (fun ebjn => cybabnjihgfedcl P ebab ebal ebbn ebcd ebcl ebde ebef ebfg ebgh ebhi ebij ebjn)
theorem piece3614 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdg : P.r 3 6) (erdi : P.r 3 8) (erdl : P.r 3 11) (erdn : P.r 3 13) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (erel : P.r 4 11) (ergi : P.r 6 8) (ergl : P.r 6 11) (ergn : P.r 6 13) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork3_9 P
    (fun erdj => cyrbdjlegikn P erbd erbn erdj ereg erel ergi erik erjl erkn)
    (fun ebdj => fork4_9 P
    (fun erej => cyrbejldgikn P erbe erbn erdg erdl erej ergi erik erjl erkn)
    (fun ebej => piece3612 P ebab ebak ebal ebbc ebbj ebcd ebcl ebde ebdj ebef ebej ebfg ebfl ebgh ebgj ebhi ebhl ebij ebjk ebjn erbd erbe erbg erbi erbk erbl erbn erdg erdi erdn ereg erei erek ergi ergl ergn erik eril erin erjl erkl erln))
theorem piece3708 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (eran : P.r 0 13) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdg : P.r 3 6) (erdi : P.r 3 8) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdn : P.r 3 13) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (erel : P.r 4 11) (eren : P.r 4 13) (ergi : P.r 6 8) (ergn : P.r 6 13) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork0_8 P
    (fun erai => cyraidgeklbn P erai eran erbl erbn erdg erdi ereg erek erkl)
    (fun ebai => fork0_6 P
    (fun erag => cyragdieklbn P erag eran erbl erbn erdg erdi erei erek erkl)
    (fun ebag => piece3706 P ebab ebag ebai ebak ebal ebbc ebcd ebcl ebde ebef ebfg ebfl ebgh ebhi ebhl ebij ebjk ebjl eran erbd erbe erbg erbi erbk erbn erdg erdi erdk erdl erdn ereg erei erek erel eren ergi ergn erik eril erin erkl erkn))
theorem piece3862 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (ebkn : P.b 10 13) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erdg : P.r 3 6) (erdi : P.r 3 8) (ereg : P.r 4 6) (erei : P.r 4 8) (erel : P.r 4 11) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergn : P.r 6 13) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) : False :=
  fork4_13 P
    (fun eren => fork0_13 P
    (fun eran => piece3860 P ebab ebak ebal ebbc ebcd ebde ebef ebfg ebfl ebgh ebhi ebhl ebij ebjk ebjl ebkn eran erbd erbe erbg erbi erbk erdg erdi ereg erei erel eren ergi ergk ergn erik eril erin erkl)
    (fun eban => cybabcdefghijkn P ebab eban ebbc ebcd ebde ebef ebfg ebgh ebhi ebij ebjk ebkn))
    (fun eben => cybabcljihgfenk P ebab ebak ebbc ebcl ebef eben ebfg ebgh ebhi ebij ebjl ebkn)
theorem piece3891 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebin : P.b 8 13) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdg : P.r 3 6) (erdi : P.r 3 8) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (erel : P.r 4 11) (eren : P.r 4 13) (erfn : P.r 5 13) (ergi : P.r 6 8) (ergl : P.r 6 11) (ergn : P.r 6 13) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  fork7_13 P
    (fun erhn => fork9_13 P
    (fun erjn => piece3889 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebfg ebfl ebgh ebhi ebij ebin ebjk eran erbd erbe erbg erbi erbk ercn erdg erdi ereg erei erek erel eren erfn ergi ergl ergn erhn erik eril erjn erkl)
    (fun ebjn => cybabcdefghinjk P ebab ebak ebbc ebcd ebde ebef ebfg ebgh ebhi ebin ebjk ebjn))
    (fun ebhn => cybabcdefghnijk P ebab ebak ebbc ebcd ebde ebef ebfg ebgh ebhn ebij ebin ebjk)
theorem piece3926 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (ercn : P.r 2 13) (erdg : P.r 3 6) (erdi : P.r 3 8) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (erel : P.r 4 11) (eren : P.r 4 13) (erfn : P.r 5 13) (ergi : P.r 6 8) (erhn : P.r 7 13) (erik : P.r 8 10) (eril : P.r 8 11) (erjn : P.r 9 13) (erkl : P.r 10 11) : False :=
  fork3_9 P
    (fun erdj => cyrbdjnegikl P erbd erbl erdj ereg eren ergi erik erjn erkl)
    (fun ebdj => fork10_13 P
    (fun erkn => piece3923 P ebab ebak ebal ebbc ebcd ebde ebdj ebef ebfg ebgh ebgn ebhi ebhl ebij ebjk eran erbd erbe erbg erbi erbk ercn erdg erdi ereg erei erek erel eren erfn ergi erhn erik eril erjn erkl erkn)
    (fun ebkn => cybabcdjihlfgnk P ebab ebak ebbc ebcd ebdj ebfg ebfl ebgn ebhi ebhl ebij ebkn))
theorem piece3962 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erdg : P.r 3 6) (erdi : P.r 3 8) (erdl : P.r 3 11) (erdn : P.r 3 13) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (erel : P.r 4 11) (eren : P.r 4 13) (ergi : P.r 6 8) (ergk : P.r 6 10) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  fork0_13 P
    (fun eran => fork2_13 P
    (fun ercn => piece3960 P ebab ebak ebal ebbc ebbn ebcd ebcl ebde ebef ebfg ebgh ebhi ebhl ebij ebjk ebjl eran erbd erbe erbg erbi erbk ercn erdg erdi erdl erdn ereg erei erek erel eren ergi ergk erik eril erkl)
    (fun ebcn => cybabncdefghijk P ebab ebak ebbn ebcd ebcn ebde ebef ebfg ebgh ebhi ebij ebjk))
    (fun eban => cybakjihgfedcbn P ebak eban ebbc ebbn ebcd ebde ebef ebfg ebgh ebhi ebij ebjk)
theorem piece4285 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdn : P.r 3 13) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork0_13 P
    (fun eran => fork0_7 P
    (fun erah => cyrahbdfjlkn P erah eran erbd erbh erdf erfj erjl erkl erkn)
    (fun ebah => piece4255 P ebab ebah ebal ebbc ebbe ebcd ebcl ebde ebef ebeh ebej eben ebfg ebgh ebgl ebhi ebij ebil ebjk eran erbd erbf erbh erbj erbk erbl erbn erdf erdh erdj erdk erel erfh erfj erfk erhj erhk erjl erjn erkl erkn erln))
    (fun eban => piece4284 P ebab ebak eban ebbc ebbe ebcd ebcl ebef ebeh ebej ebek eben ebfg ebgh ebgl ebhi ebij ebil erbd erbf erbh erbj erbk erbn erdf erdh erdk erdn erfh erfj erfk erhj erhk erjl erkl erkn erln)
end WildCycles.Ring.G11
