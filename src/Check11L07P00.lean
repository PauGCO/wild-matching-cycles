import Check11L00P00
import Check11L02P00
import Check11L03P00
import Check11L04P00
import Check11L05P00
import Check11L06P00
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Ring.G11
variable (P : Panel 11)
theorem piece1467 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork2_13 P
    (fun ercn => fork2_9 P
    (fun ercj => cyrbdfhklncj P erbd erbj ercj ercn erdf erfh erhk erkl erln)
    (fun ebcj => piece1460 P ebab ebad ebaf ebah ebaj ebbc ebbg ebcd ebcj ebcl ebde ebdg ebef ebel ebgh ebgj ebgn ebhi ebij ebil ebjk erbd erbf erbh erbj erbk erbl erbn ercn erdf erdh erdk erfh erfj erfk ergl erhj erhk erjl erjn erkl erkn erln))
    (fun ebcn => fork3_12 P
    (fun erdm => piece363 P ebab ebaj ebcd ebcn ebde ebef ebfg ebgh ebhi ebij erbd erbf erbk erdf erdm erfh erhj erjl erkl erkn erln)
    (fun ebdm => piece1465 P ebab ebah ebbc ebcd ebcl ebcn ebde ebdm ebef ebel ebfg ebgj ebhi ebij erbd erdf erfh erhj erjl erkl erkn))
theorem piece1606 (ebab : P.b 0 1) (ebbc : P.b 1 2) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjn : P.b 9 13) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdn : P.r 3 13) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (ergn : P.r 6 13) (erik : P.r 8 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork0_3 P
    (fun erad => cyradbfigkln P erad eran erbd erbf erfi ergi ergk erkl erln)
    (fun ebad => fork0_8 P
    (fun erai => cyraibdfkgln P erai eran erbd erbi erdf erfk ergk ergl erln)
    (fun ebai => piece1604 P ebab ebad ebai ebbc ebbj ebcd ebcl ebde ebef ebel ebfg ebgh ebgj ebhi ebij ebjk ebjn eran erbd erbf erbg erbi erbk erbl erbn erdf erdg erdn erfi erfk ergi ergk ergl ergn erik erjl erkl erln))
theorem piece1789 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebag : P.b 0 6) (ebai : P.b 0 8) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdi : P.r 3 8) (erdl : P.r 3 11) (erdn : P.r 3 13) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (ergn : P.r 6 13) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork0_5 P
    (fun eraf => cyrafbgikldn P eraf eran erbf erbg erdl erdn ergi erik erkl)
    (fun ebaf => fork2_13 P
    (fun ercn => piece1731 P ebab ebad ebaf ebag ebai ebak ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebhi ebhl ebij ebjk ebjl eran erbd erbf erbg erbi erbk erbn ercn erdf erdg erdn erfi erfk ergi ergk ergl ergn erik eril erkl erkn)
    (fun ebcn => piece1787 P ebab ebad ebaf ebag ebai ebak ebbc ebcd ebcl ebcn ebde ebef ebel ebfg ebgh ebhi ebhl ebij ebjk ebjl erbd erbf erbg erbi erbk erbn erdf erdg erdi erdn erfi erfk ergi ergk ergl erik erin erkl))
theorem piece1842 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebci : P.b 2 8) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbn : P.r 1 13) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdk : P.r 3 10) (erdn : P.r 3 13) (erfi : P.r 5 8) (erfk : P.r 5 10) (erfl : P.r 5 11) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (ergn : P.r 6 13) (erik : P.r 8 10) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork2_6 P
    (fun ercg => cyrbdfiklncg P erbd erbg ercg ercn erdf erfi erik erkl erln)
    (fun ebcg => fork4_13 P
    (fun eren => piece1820 P ebab ebak ebal eban ebbc ebcd ebcg ebci ebck ebcl ebde ebef ebel ebgh ebhi ebhl ebij ebjk ebjl erbd erbf erbg erbi erbk erbn erdf erdg erdk erdn eren erfi erfk erfl ergi ergk ergl ergn erik erkl erkn erln)
    (fun eben => piece1840 P ebab ebak ebal eban ebbc ebcd ebcg ebck ebde ebef ebel eben ebgh ebhi ebhl ebij ebjk ebjl erbd erbf erbg erbi erbk erdf erdg erdn erfi erfk erfl ergi ergk ergl ergn erik erkl erkn erln))
theorem piece1921 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdn : P.r 3 13) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (erhn : P.r 7 13) (erik : P.r 8 10) (erkl : P.r 10 11) : False :=
  fork11_13 P
    (fun erln => fork2_10 P
    (fun erck => cyrbdfiglnck P erbd erbk erck ercn erdf erfi ergi ergl erln)
    (fun ebck => piece1919 P ebab ebak ebbc ebcd ebck ebde ebef ebfg ebgh ebgn ebhi ebij ebjk eran erbd erbf erbg erbi erbk ercn erdf erdg erdn erfi erfk ergi ergk ergl erhn erik erkl erln))
    (fun ebln => cybabcdelnghijk P ebab ebak ebbc ebcd ebde ebel ebgh ebgn ebhi ebij ebjk ebln)
theorem piece1953 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (ebkn : P.b 10 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdn : P.r 3 13) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) : False :=
  fork6_13 P
    (fun ergn => fork0_13 P
    (fun eran => piece1951 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebfg ebgh ebhi ebij ebjk ebjl ebkn eran erbd erbf erbg erbi erbk erdf erdg erdn erfi erfk ergi ergk ergl ergn erik eril erin erkl)
    (fun eban => cybabcdefghijkn P ebab eban ebbc ebcd ebde ebef ebfg ebgh ebhi ebij ebjk ebkn))
    (fun ebgn => cybabcdeljihgnk P ebab ebak ebbc ebcd ebde ebel ebgh ebgn ebhi ebij ebjl ebkn)
theorem piece1979 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebin : P.b 8 13) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdi : P.r 3 8) (erdn : P.r 3 13) (eren : P.r 4 13) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (ergn : P.r 6 13) (erhn : P.r 7 13) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  fork9_13 P
    (fun erjn => fork3_9 P
    (fun erdj => cyrbdjnglkif P erbd erbf erdj erfi ergl ergn erik erjn erkl)
    (fun ebdj => piece1977 P ebab ebak ebal ebbc ebcd ebde ebdj ebef ebel ebfg ebgh ebhi ebhl ebij ebin ebjk eran erbd erbf erbg erbi erbk ercn erdf erdg erdi erdn eren erfi erfk ergi ergk ergl ergn erhn erik eril erjn erkl))
    (fun ebjn => cybabcdefghinjk P ebab ebak ebbc ebcd ebde ebef ebfg ebgh ebhi ebin ebjk ebjn)
theorem piece2014 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdj : P.b 3 9) (ebdn : P.b 3 13) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdg : P.r 3 6) (eren : P.r 4 13) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (ergn : P.r 6 13) (erhn : P.r 7 13) (erik : P.r 8 10) (eril : P.r 8 11) (erjn : P.r 9 13) (erkl : P.r 10 11) : False :=
  fork8_13 P
    (fun erin => fork10_13 P
    (fun erkn => piece2010 P ebab ebak ebbc ebcd ebdj ebdn ebef ebel ebfg ebfj ebgh ebhi ebij ebjk eran erbd erbf erbg erbi erbk ercn erdf erdg eren erfi erfk ergi ergk ergl ergn erhn erik eril erin erjn erkl erkn)
    (fun ebkn => cybabclhijfednk P ebab ebak ebbc ebcl ebde ebdn ebef ebfj ebhi ebhl ebij ebkn))
    (fun ebin => cybabcdnihlefjk P ebab ebak ebbc ebcd ebdn ebef ebel ebfj ebhi ebhl ebin ebjk)
theorem piece2050 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdi : P.r 3 8) (erfi : P.r 5 8) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfn : P.r 5 13) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (ergn : P.r 6 13) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  fork2_13 P
    (fun ercn => fork4_13 P
    (fun eren => piece2046 P ebab ebak ebal ebbc ebbn ebcd ebcl ebde ebef ebel ebfg ebgh ebhi ebij ebjk ebjl eran erbd erbf erbg erbi erbk ercn erdf erdg erdi eren erfi erfk erfl erfn ergi ergk ergl ergn erik eril erkl)
    (fun eben => cybakjihgfenbcl P ebak ebal ebbc ebbn ebcl ebef eben ebfg ebgh ebhi ebij ebjk))
    (fun ebcn => cybabncdefghijk P ebab ebak ebbn ebcd ebcn ebde ebef ebfg ebgh ebhi ebij ebjk)
theorem piece2136 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdj : P.b 3 9) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebhj : P.b 7 9) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfn : P.r 5 13) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork2_13 P
    (fun ercn => fork2_5 P
    (fun ercf => cyrbdhkilncf P erbd erbf ercf ercn erdh erhk erik eril erln)
    (fun ebcf => piece2122 P ebab ebad ebaf ebai ebal ebbc ebbj ebcd ebcf ebcl ebde ebdj ebef ebel ebfg ebgh ebgl ebhi ebhj ebij ebjk ebjn erbd erbf erbh erbi erbk erbl erbn ercn erdf erdh erdi erdn erfh erfi erfn erhk erhl erik eril erin erjl erkl erkn erln))
    (fun ebcn => piece2135 P ebab ebad ebah ebaj ebal ebbc ebbj ebcd ebcl ebcn ebde ebdj ebef ebel ebfg ebgh ebgl ebhi ebhj ebij ebjn erbd erbf erbh erbl erbn erdf erdh erfh erfn erhk erik eril erjl erkn erln)
theorem piece2212 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebin : P.b 8 13) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork1_8 P
    (fun erbi => cyrbildfhjnk P erbi erbk erdf erdl erfh erhj eril erjn erkn)
    (fun ebbi => fork2_13 P
    (fun ercn => piece2199 P ebab ebad ebaf ebah ebal ebbc ebbi ebcd ebcl ebde ebdi ebef ebel ebfg ebgh ebgl ebhi ebij ebin ebjk erbd erbf erbh erbj erbk erbl ercn erdf erdh erdj erdk erfh erfj erfk erhj erhk eril erjl erjn erkl erkn erln)
    (fun ebcn => piece2210 P ebab ebad ebah ebaj ebal ebbc ebbi ebcd ebcl ebcn ebde ebdi ebef ebel ebfg ebgh ebgl ebhi ebij ebin erbd erbf erbh erbj erbk erdf erdh erfh erfk erhj erhk erjl erkl erkn erln))
theorem piece2300 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erfh : P.r 5 7) (erfk : P.r 5 10) (erfn : P.r 5 13) (erhl : P.r 7 11) (erhn : P.r 7 13) (eril : P.r 8 11) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork8_13 P
    (fun erin => fork2_10 P
    (fun erck => cyrbdfhlinck P erbd erbk erck ercn erdf erfh erhl eril erin)
    (fun ebck => piece2267 P ebab ebak eban ebbc ebcd ebck ebcl ebde ebef ebel ebfg ebgh ebgl ebhi ebij ebjk erbd erbf erbh erbl erbn ercn erdf erdh erdk erfh erfk erfn erhl eril erin erjl erkl erkn erln))
    (fun ebin => piece2299 P ebab ebak ebal eban ebbc ebcd ebcj ebcl ebde ebef ebel ebfg ebgh ebgl ebhi ebin ebjk erbd erbf erbh erbk erbl ercn erdf erdh erdk erfh erfk erhl erhn eril erjl erkl erkn erln)
theorem piece2377 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgi : P.b 6 8) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfk : P.r 5 10) (erfn : P.r 5 13) (ergn : P.r 6 13) (erhl : P.r 7 11) (eril : P.r 8 11) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork8_13 P
    (fun erin => piece2367 P ebab ebak ebal eban ebbc ebcd ebcl ebcn ebde ebef ebel eben ebfg ebgh ebgi ebhi ebjk erbd erbf erbh erbk erbl erbn erdf erdh erdl erdn erfh erfk erfn ergn erhl eril erin erjl erkl erkn erln)
    (fun ebin => fork9_13 P
    (fun erjn => piece2375 P ebab ebak eban ebbc ebcd ebcl ebde ebef ebel eben ebfg ebgh ebgj ebhi ebin ebjk erbd erbf erbk erdf erdh erdk erfh ergn erhl eril erjl erjn erkl erkn erln)
    (fun ebjn => cybabcdefghinjk P ebab ebak ebbc ebcd ebde ebef ebfg ebgh ebhi ebin ebjk ebjn))
theorem piece2525 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebai : P.b 0 8) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbn : P.r 1 13) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfn : P.r 5 13) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork2_5 P
    (fun ercf => cyrbdhklincf P erbd erbf ercf ercn erdh erhk eril erin erkl)
    (fun ebcf => fork2_10 P
    (fun erck => cyrbdfhlinck P erbd erbk erck ercn erdf erfh erhl eril erin)
    (fun ebck => piece2523 P ebab ebad ebaf ebah ebai ebak ebal ebbc ebcd ebcf ebck ebcl ebde ebef ebel ebfg ebgh ebgl ebhi ebij ebjk ebjl eran erbd erbf erbh erbi erbn ercn erdf erdh erdi erdn erfh erfi erfn erhk erhl erik eril erin erkl erkn))
theorem piece2657 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebci : P.b 2 8) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfn : P.r 5 13) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork4_13 P
    (fun eren => piece2616 P ebab ebak ebal eban ebbc ebcd ebcf ebci ebck ebcl ebde ebef ebel ebfg ebgh ebgl ebij ebjl erbd erbf erbh erbi erbk erbn erdf erdh erdk eren erfh erfi erfn erhk erhl erik eril erin erkl erln)
    (fun eben => fork6_13 P
    (fun ergn => piece2635 P ebab ebak ebal eban ebbc ebcd ebch ebci ebck ebde ebef ebel eben ebfg ebgh ebij ebjl erbd erbf erbh erbi erbk erbn erdf erdh erdk erdn erfh erfi ergn erhk erhl erik eril erin erkl erln)
    (fun ebgn => piece2655 P ebab ebak ebal eban ebbc ebcd ebch ebci ebck ebcl ebde ebef eben ebfg ebgh ebgl ebgn ebij ebjk ebjl erbd erbf erbh erbk erbn erdf erdh erfh erfi erhk erhl erik eril erin erkl erkn erln))
theorem piece2734 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebin : P.b 8 13) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdn : P.r 3 13) (eren : P.r 4 13) (erfh : P.r 5 7) (erfi : P.r 5 8) (erhk : P.r 7 10) (erhl : P.r 7 11) (erhn : P.r 7 13) (erik : P.r 8 10) (eril : P.r 8 11) (erjn : P.r 9 13) (erkl : P.r 10 11) : False :=
  fork11_13 P
    (fun erln => fork2_10 P
    (fun erck => cyrbdfilhnck P erbd erbk erck ercn erdf erfi erhl erhn eril)
    (fun ebck => piece2732 P ebab ebak ebbc ebcd ebck ebde ebef ebfg ebgh ebhi ebij ebin ebjk eran erbd erbf erbh erbi erbk ercn erdf erdh erdn eren erfh erfi erhk erhl erhn erik eril erjn erkl erln))
    (fun ebln => cybabcdefglnijk P ebab ebak ebbc ebcd ebde ebef ebfg ebgl ebij ebin ebjk ebln)
theorem piece2764 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebhn : P.b 7 13) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfi : P.r 5 8) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) : False :=
  fork2_13 P
    (fun ercn => fork4_13 P
    (fun eren => piece2760 P ebab ebak ebbc ebcd ebde ebef ebfg ebgh ebhi ebhn ebij ebjk ebjl eran erbd erbf erbh erbi erbk ercn erdf erdh erdn eren erfh erfi erhk erhl erik eril erin erkl)
    (fun eben => cybabclgfenhijk P ebab ebak ebbc ebcl ebef eben ebfg ebgl ebhi ebhn ebij ebjk))
    (fun ebcn => cybakjihncdefgl P ebak ebal ebcd ebcn ebde ebef ebfg ebgl ebhi ebhn ebij ebjk)
theorem piece2789 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (ebkn : P.b 10 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfk : P.r 5 10) (erhk : P.r 7 10) (erhl : P.r 7 11) (erhn : P.r 7 13) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  fork8_13 P
    (fun erin => fork0_13 P
    (fun eran => piece2786 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebhi ebij ebjk ebjl ebkn eran erbd erbf erbh erbi erbk erdf erdh erdn erfh erfi erfk erhk erhl erhn erik eril erin erkl)
    (fun eban => cybabcdefghijkn P ebab eban ebbc ebcd ebde ebef ebfg ebgh ebhi ebij ebjk ebkn))
    (fun ebin => cybabcdefgljink P ebab ebak ebbc ebcd ebde ebef ebfg ebgl ebij ebin ebjl ebkn)
theorem piece2814 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfn : P.b 5 13) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfk : P.r 5 10) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) : False :=
  fork2_13 P
    (fun ercn => fork4_13 P
    (fun eren => piece2811 P ebab ebak ebal ebbc ebcd ebde ebef ebfn ebgh ebgl ebhi ebij ebjk eran erbd erbf erbh erbi erbk ercn erdf erdh erdn eren erfh erfi erfk erhk erhl erik eril erin erkl)
    (fun eben => cybabcdenfghijk P ebab ebak ebbc ebcd ebde eben ebfg ebfn ebgh ebhi ebij ebjk))
    (fun ebcn => cybabcnfelghijk P ebab ebak ebbc ebcn ebef ebel ebfn ebgh ebgl ebhi ebij ebjk)
theorem piece2842 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdj : P.b 3 9) (ebdn : P.b 3 13) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (eren : P.r 4 13) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergn : P.r 6 13) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erjn : P.r 9 13) (erkl : P.r 10 11) : False :=
  fork7_9 P
    (fun erhj => cyrbhjnidfkl P erbh erbl erdf erdi erfk erhj erin erjn erkl)
    (fun ebhj => fork5_13 P
    (fun erfn => piece2839 P ebab ebak ebbc ebcd ebdj ebdn ebef ebel ebfg ebgh ebhi ebhj ebij ebjk eran erbd erbf erbh erbi erbk ercn erdf erdh eren erfh erfi erfn ergn erhk erhl erik eril erin erkl)
    (fun ebfn => cybabcdnfelghjk P ebab ebak ebbc ebcd ebdn ebef ebel ebfn ebgh ebgl ebhj ebjk))
theorem piece2872 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdh : P.r 3 7) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfk : P.r 5 10) (erhk : P.r 7 10) (erhl : P.r 7 11) (erhn : P.r 7 13) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) : False :=
  fork2_13 P
    (fun ercn => fork4_13 P
    (fun eren => piece2869 P ebab ebak ebal ebbc ebbn ebcd ebde ebef ebel ebfg ebgh ebgl ebhi ebij ebjk ebjl eran erbd erbf erbh erbi erbk ercn erdf erdh eren erfh erfi erfk erhk erhl erhn erik eril erin erkl)
    (fun eben => cybabnedclghijk P ebab ebak ebbn ebcd ebcl ebde eben ebgh ebgl ebhi ebij ebjk))
    (fun ebcn => cybabncdefghijk P ebab ebak ebbn ebcd ebcn ebde ebef ebfg ebgh ebhi ebij ebjk)
theorem piece2962 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbn : P.r 1 13) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfn : P.r 5 13) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erhn : P.r 7 13) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork2_7 P
    (fun erch => cyrbdfjlknch P erbd erbh erch ercn erdf erfj erjl erkl erkn)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbdhjlkncf P erbd erbf ercf ercn erdh erhj erjl erkl erkn)
    (fun ebcf => piece2960 P ebab ebad ebaf ebah ebak ebal ebbc ebcd ebcf ebch ebcl ebde ebef ebel ebfg ebgh ebgl ebhi ebij ebil ebjk eran erbd erbf erbh erbj erbk erbn ercn erdf erdh erdj erdn erfh erfj erfk erfn erhj erhk erhl erhn erjl erjn erkl erkn))
theorem piece3066 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) (ebkn : P.b 10 13) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (eren : P.r 4 13) (erfh : P.r 5 7) (erfk : P.r 5 10) (ergn : P.r 6 13) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) : False :=
  fork11_13 P
    (fun erln => fork0_7 P
    (fun erah => cyrahbdfkljn P erah eran erbd erbh erdf erfk erjl erjn erkl)
    (fun ebah => piece3063 P ebab ebah ebbc ebcd ebcl ebde ebef ebfg ebgh ebgl ebhi ebij ebjk ebkn eran erbd erbf erbh erbj erbk ercn erdf erdh erdk eren erfh erfk ergn erhj erhk erjl erjn erkl erln))
    (fun ebln => cybabcdefghilnk P ebab ebak ebbc ebcd ebde ebef ebfg ebgh ebhi ebil ebkn ebln)
theorem piece3094 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork4_13 P
    (fun eren => fork6_13 P
    (fun ergn => piece3091 P ebab ebak ebal ebbc ebcd ebde ebef ebfg ebgh ebhi ebij ebjk ebjn erbd erbf erbh erbj erbk ercn erdf erdh erdn eren erfh erfj ergn erhj erhk erjl erkl erkn)
    (fun ebgn => cybabcdelihgnjk P ebab ebak ebbc ebcd ebde ebel ebgh ebgn ebhi ebil ebjk ebjn))
    (fun eben => cybabclihgfenjk P ebab ebak ebbc ebcl ebef eben ebfg ebgh ebhi ebil ebjk ebjn)
theorem piece3121 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebhn : P.b 7 13) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork2_13 P
    (fun ercn => fork4_13 P
    (fun eren => piece3117 P ebab ebak ebbc ebcd ebde ebef ebfg ebgh ebhi ebhn ebij ebil ebjk eran erbd erbf erbh erbj erbk ercn erdf erdh erdn eren erfh erfj erhj erhk erhl erjl erjn erkl erkn)
    (fun eben => cybabcdenhglijk P ebab ebak ebbc ebcd ebde eben ebgh ebgl ebhn ebij ebil ebjk))
    (fun ebcn => cybabcnhgfelijk P ebab ebak ebbc ebcn ebef ebel ebfg ebgh ebhn ebij ebil ebjk)
theorem piece3149 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfn : P.b 5 13) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork0_13 P
    (fun eran => fork2_13 P
    (fun ercn => piece3147 P ebab ebak ebbc ebcd ebde ebef ebel ebfg ebfn ebgh ebgl ebhi ebij ebjk eran erbd erbf erbh erbj erbk ercn erdf erdh erdn erfh erfj erhj erhk erhl erjl erjn erkl erkn)
    (fun ebcn => cybabcnfelghijk P ebab ebak ebbc ebcn ebef ebel ebfn ebgh ebgl ebhi ebij ebjk))
    (fun eban => cybakjihglcdefn P ebak eban ebcd ebcl ebde ebef ebfn ebgh ebgl ebhi ebij ebjk)
theorem piece3178 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdi : P.b 3 8) (ebdn : P.b 3 13) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (eren : P.r 4 13) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergn : P.r 6 13) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erin : P.r 8 13) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork8_10 P
    (fun erik => cyrbdfhljnik P erbd erbk erdf erfh erhl erik erin erjl erjn)
    (fun ebik => fork5_13 P
    (fun erfn => piece3175 P ebab ebak ebbc ebcd ebdi ebdn ebef ebel ebfg ebgh ebhi ebij ebik ebjk eran erbd erbf erbh erbj erbk ercn erdf erdh eren erfh erfj erfn ergn erhj erhk erjl erkl erkn)
    (fun ebfn => cybabcdnfelghik P ebab ebak ebbc ebcd ebdn ebef ebel ebfn ebgh ebgl ebhi ebik))
theorem piece3211 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork4_13 P
    (fun eren => fork6_13 P
    (fun ergn => piece3209 P ebab ebak ebal ebbc ebbn ebcd ebcl ebde ebef ebfg ebgh ebgl ebhi ebij ebil ebjk eran erbd erbf erbh erbj erbk ercn erdf erdh eren erfh erfj ergn erhj erhk erhl erjl erjn erkl erkn)
    (fun ebgn => cybabngfedclijk P ebab ebak ebbn ebcd ebcl ebde ebef ebfg ebgn ebij ebil ebjk))
    (fun eben => cybabnedclghijk P ebab ebak ebbn ebcd ebcl ebde eben ebgh ebgl ebhi ebij ebjk)
theorem piece3572 (ebab : P.b 0 1) (ebag : P.b 0 6) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdj : P.b 3 9) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjn : P.b 9 13) (eran : P.r 0 13) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdg : P.r 3 6) (erdi : P.r 3 8) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (ergi : P.r 6 8) (ergn : P.r 6 13) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erjl : P.r 9 11) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork0_8 P
    (fun erai => cyraibdgekln P erai eran erbd erbi erdg ereg erek erkl erln)
    (fun ebai => fork0_4 P
    (fun erae => cyraebdgikln P erae eran erbd erbe erdg ergi erik erkl erln)
    (fun ebae => piece3570 P ebab ebae ebag ebai ebal ebbc ebbj ebcd ebcl ebde ebdj ebef ebej ebfg ebfl ebgh ebgj ebhi ebhl ebij ebjk ebjn eran erbd erbe erbg erbi erbk erbl erbn erdg erdi ereg erei erek ergi ergn erik eril erin erjl erkl erln))
theorem piece3704 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebae : P.b 0 4) (ebag : P.b 0 6) (ebai : P.b 0 8) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (eran : P.r 0 13) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbn : P.r 1 13) (erdg : P.r 3 6) (erdi : P.r 3 8) (erdk : P.r 3 10) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (erel : P.r 4 11) (ergi : P.r 6 8) (ergn : P.r 6 13) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork2_13 P
    (fun ercn => fork2_8 P
    (fun erci => cyrbdgelknci P erbd erbi erci ercn erdg ereg erel erkl erkn)
    (fun ebci => piece3680 P ebab ebad ebae ebag ebai ebak ebal ebbc ebcd ebci ebcl ebde ebef ebfg ebfl ebgh ebhi ebhl ebij ebjk ebjl eran erbd erbe erbg erbi erbk erbn ercn erdg erdi erdk ereg erei erek erel ergi ergn erik eril erin erkl erkn))
    (fun ebcn => fork11_13 P
    (fun erln => piece3701 P ebab ebae ebai ebak ebbc ebcd ebcl ebcn ebef ebfg ebgh ebhi ebhl ebij ebjk ebjl erbd erbe erbg erbi erbn erdg erdi erdk ereg erei erek erel ergi erik erin erkl erln)
    (fun ebln => cybabcnljihgfed P ebab ebad ebbc ebcn ebde ebef ebfg ebgh ebhi ebij ebjl ebln))
theorem piece3752 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbn : P.r 1 13) (ercn : P.r 2 13) (erdg : P.r 3 6) (erdi : P.r 3 8) (erdk : P.r 3 10) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (erel : P.r 4 11) (ergi : P.r 6 8) (ergn : P.r 6 13) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork2_8 P
    (fun erci => cyrbdgeklnci P erbd erbi erci ercn erdg ereg erek erkl erln)
    (fun ebci => fork2_6 P
    (fun ercg => cyrbdieklncg P erbd erbg ercg ercn erdi erei erek erkl erln)
    (fun ebcg => piece3750 P ebab ebak ebal eban ebbc ebcd ebcg ebci ebck ebcl ebef ebfg ebfl ebgh ebhi ebhl ebij ebjk ebjl erbd erbe erbg erbi erbk erbn ercn erdg erdi erdk ereg erei erek erel ergi ergn erik eril erin erkl erkn erln))
theorem piece3808 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erdg : P.r 3 6) (erdi : P.r 3 8) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (ergi : P.r 6 8) (ergn : P.r 6 13) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork0_13 P
    (fun eran => fork5_13 P
    (fun erfn => piece3805 P ebab ebak ebbc ebcd ebcl ebde ebef eben ebfg ebfl ebgh ebhi ebhl ebij ebjk ebjl eran erbd erbe erbg erbi erbk erdg erdi ereg erei erek erfn ergi ergn erik eril erkl erkn)
    (fun ebfn => cybabcdenfghijk P ebab ebak ebbc ebcd ebde eben ebfg ebfn ebgh ebhi ebij ebjk))
    (fun eban => cybakjihgflcden P ebak eban ebcd ebcl ebde eben ebfg ebfl ebgh ebhi ebij ebjk)
theorem piece3830 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdn : P.b 3 13) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erdg : P.r 3 6) (erdi : P.r 3 8) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (ergi : P.r 6 8) (ergn : P.r 6 13) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork0_13 P
    (fun eran => fork2_13 P
    (fun ercn => piece3827 P ebab ebak ebbc ebcd ebcl ebde ebdn ebef ebfg ebfl ebgh ebhi ebhl ebij ebjk eran erbd erbe erbg erbi erbk ercn erdg erdi ereg erei erek ergi ergn erik eril erkl erkn)
    (fun ebcn => cybabcndefghijk P ebab ebak ebbc ebcn ebde ebdn ebef ebfg ebgh ebhi ebij ebjk))
    (fun eban => cybabcljihgfedn P ebab eban ebbc ebcl ebde ebdn ebef ebfg ebgh ebhi ebij ebjl)
theorem piece3857 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (ebkn : P.b 10 13) (eran : P.r 0 13) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdg : P.r 3 6) (erdi : P.r 3 8) (ereg : P.r 4 6) (erei : P.r 4 8) (erel : P.r 4 11) (eren : P.r 4 13) (erfn : P.r 5 13) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergn : P.r 6 13) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) : False :=
  fork7_13 P
    (fun erhn => fork9_13 P
    (fun erjn => piece3854 P ebab ebak ebbc ebcd ebde ebef ebfg ebgh ebhi ebhl ebij ebjk ebkn eran erbd erbe erbg erbi erbk ercn erdg erdi ereg erei erel eren erfn ergi ergk ergn erhn erik eril erin erjn erkl)
    (fun ebjn => cybabcdefghijnk P ebab ebak ebbc ebcd ebde ebef ebfg ebgh ebhi ebij ebjn ebkn))
    (fun ebhn => cybabcdefljihnk P ebab ebak ebbc ebcd ebde ebef ebfl ebhi ebhn ebij ebjl ebkn)
theorem piece3887 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdj : P.b 3 9) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebin : P.b 8 13) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdg : P.r 3 6) (erdi : P.r 3 8) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (erfn : P.r 5 13) (ergi : P.r 6 8) (ergn : P.r 6 13) (erhn : P.r 7 13) (erik : P.r 8 10) (eril : P.r 8 11) (erjn : P.r 9 13) (erkl : P.r 10 11) : False :=
  fork10_13 P
    (fun erkn => fork4_9 P
    (fun erej => cyrbdgilknje P erbd erbe erdg erej ergi eril erjn erkl erkn)
    (fun ebej => piece3884 P ebab ebal ebbc ebcd ebde ebdj ebef ebej ebfg ebgh ebhi ebij ebin ebjk eran erbd erbe erbg erbi erbk ercn erdg erdi ereg erei erek erfn ergi ergn erhn erik eril erkl))
    (fun ebkn => cybabjdclfghink P ebab ebak ebbj ebcd ebcl ebdj ebfg ebfl ebgh ebhi ebin ebkn)
theorem piece3920 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebdj : P.b 3 9) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdg : P.r 3 6) (erdi : P.r 3 8) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (erel : P.r 4 11) (eren : P.r 4 13) (erfn : P.r 5 13) (ergi : P.r 6 8) (erhn : P.r 7 13) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) : False :=
  fork5_10 P
    (fun erfk => cyrbdgelinfk P erbd erbk erdg ereg erel erfk erfn eril erin)
    (fun ebfk => fork11_13 P
    (fun erln => piece3917 P ebab ebbc ebde ebef ebfk ebgh ebgn ebhi ebij ebjk eran erbd erbe erbg erbi erbk ercn erdg erdi ereg erei erek eren erfn ergi erhn erik eril erkl erln)
    (fun ebln => cybabcdjihlngfk P ebab ebak ebbc ebcd ebdj ebfg ebfk ebgn ebhi ebhl ebij ebln))
theorem piece3958 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (eran : P.r 0 13) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdg : P.r 3 6) (erdi : P.r 3 8) (erdl : P.r 3 11) (erdn : P.r 3 13) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (erel : P.r 4 11) (eren : P.r 4 13) (erfn : P.r 5 13) (ergi : P.r 6 8) (ergk : P.r 6 10) (erhn : P.r 7 13) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  fork5_10 P
    (fun erfk => cyrbdgilenfk P erbd erbk erdg erel eren erfk erfn ergi eril)
    (fun ebfk => fork7_10 P
    (fun erhk => cyrbdgilenhk P erbd erbk erdg erel eren ergi erhk erhn eril)
    (fun ebhk => piece3956 P ebab ebak ebal ebbc ebbn ebcd ebcl ebde ebef ebfg ebfk ebgh ebhi ebhk ebij ebjk ebjl eran erbd erbe erbg erbi erbk ercn erdg erdi erdl erdn ereg erei erek erel eren erfn ergi ergk erhn erik eril erkl))
theorem piece4253 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork0_3 P
    (fun erad => cyradbfhjlkn P erad eran erbd erbf erfh erhj erjl erkl erkn)
    (fun ebad => fork0_4 P
    (fun erae => cyraelbdfhjn P erae eran erbd erbl erdf erel erfh erhj erjn)
    (fun ebae => piece4251 P ebab ebad ebae ebaf ebah ebaj ebal ebbc ebbe ebcd ebcl ebde ebef ebeh ebej eben ebfg ebgh ebgl ebhi ebij ebil ebjk erbd erbf erbh erbj erbk erbn erdf erdh erdj erdk erfh erfj erfk erhj erhk erjl erkl erkn erln))
end WildCycles.Ring.G11
