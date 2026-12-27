import Check11L00P00
import Check11L01P00
import Check11L02P00
import Check11L03P00
import Check11L04P00
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Ring.G11
variable (P : Panel 11)
theorem piece1458 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork4_13 P
    (fun eren => piece1454 P ebab ebad ebaf ebah ebaj ebbc ebcd ebcf ebch ebcj ebcl ebde ebdg ebef ebgh ebgj ebgn ebhi ebij ebil ebjk erbd erbf erbh erbj erbk erbl erbn erdf erdh erdk eren erfh erfj erfk ergl erhj erhk erjl erjn erkl erkn erln)
    (fun eben => fork3_12 P
    (fun erdm => piece180 P ebab ebad ebbg ebcf ebcj ebde eben ebgh ebhi ebij erbd erbf erbh erdm erfh erfk erhj erjl erkl erkn erln)
    (fun ebdm => piece1456 P ebab ebad ebaf ebbg ebcd ebcf ebch ebcj ebdm ebef ebel eben ebgh ebgn ebhi ebij ebil erbd erbf erdh erhj erjl erkl erkn))
theorem piece1602 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdn : P.r 3 13) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork2_13 P
    (fun ercn => fork2_8 P
    (fun erci => cyrbdfkglnci P erbd erbi erci ercn erdf erfk ergk ergl erln)
    (fun ebci => piece1600 P ebab ebad ebaf ebai ebbc ebbj ebcd ebci ebcl ebde ebef ebel ebgh ebgj ebhi ebij ebjk ebjn erbd erbf erbg erbi erbk erbn ercn erdf erdg erdn erfi erfk ergi ergk ergl erik erkl erln))
    (fun ebcn => fork3_12 P
    (fun erdm => piece324 P ebab ebaj ebcd ebcn ebde ebef ebfg ebgh ebhi ebij erbd erbf erbn erdf erdm erfi ergi ergk erkl erln)
    (fun ebdm => piece328 P ebab ebaj ebbc ebcd ebcl ebcn ebde ebdm ebef ebel ebfg ebgh ebhi ebij erbd erdf erfi ergi ergk erkl erln))
theorem piece1632 (ebab : P.b 0 1) (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebdj : P.b 3 9) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdn : P.r 3 13) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (ergn : P.r 6 13) (erik : P.r 8 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork2_10 P
    (fun erck => cyrbdfiglnck P erbd erbk erck ercn erdf erfi ergi ergl erln)
    (fun ebck => fork2_8 P
    (fun erci => cyrbdfkglnci P erbd erbi erci ercn erdf erfk ergk ergl erln)
    (fun ebci => piece1630 P ebab ebak eban ebbc ebbj ebcd ebci ebck ebde ebdj ebef ebel ebfg ebfj ebgh ebgj ebhi ebhl ebij erbd erbf erbg erbi erbl ercn erdf erdg erdn erfi erfk ergi ergk ergl ergn erik erjl erkl erln))
theorem piece1729 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebag : P.b 0 6) (ebai : P.b 0 8) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebci : P.b 2 8) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbn : P.r 1 13) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdn : P.r 3 13) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork2_6 P
    (fun ercg => cyrbdfilkncg P erbd erbg ercg ercn erdf erfi eril erkl erkn)
    (fun ebcg => fork2_5 P
    (fun ercf => cyrbdgilkncf P erbd erbf ercf ercn erdg ergi eril erkl erkn)
    (fun ebcf => piece1727 P ebab ebad ebaf ebag ebai ebak ebbc ebcd ebcf ebcg ebci ebck ebcl ebde ebef ebel ebfg ebgh ebhi ebhl ebij ebjk ebjl eran erbd erbf erbg erbi erbn erdf erdg erdn erfi erfk ergi ergk ergl erik eril erkl erkn))
theorem piece1787 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebag : P.b 0 6) (ebai : P.b 0 8) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdi : P.r 3 8) (erdn : P.r 3 13) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (erik : P.r 8 10) (erin : P.r 8 13) (erkl : P.r 10 11) : False :=
  fork11_13 P
    (fun erln => fork4_13 P
    (fun eren => piece1765 P ebab ebad ebaf ebag ebak ebbc ebcd ebcl ebcn ebde ebel ebgh ebhi ebhl ebij ebjk ebjl erbd erbf erbg erbi erbk erbn erdf erdg erdi erdn eren erfi erfk ergi ergk ergl erik erkl erln)
    (fun eben => piece1785 P ebab ebag ebai ebak ebbc ebcd ebcl ebcn ebde ebef ebel eben ebgh ebhi ebhl ebij ebjk ebjl erbd erbf erbg erbi erbn erdf erdg erfi erfk ergi ergk ergl erik erin erkl erln))
    (fun ebln => cybabcnlefghijk P ebab ebak ebbc ebcn ebef ebel ebfg ebgh ebhi ebij ebjk ebln)
theorem piece1818 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcg : P.b 2 6) (ebci : P.b 2 8) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebei : P.b 4 8) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdk : P.r 3 10) (erdn : P.r 3 13) (eren : P.r 4 13) (erfi : P.r 5 8) (erfk : P.r 5 10) (erfl : P.r 5 11) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (ergn : P.r 6 13) (erik : P.r 8 10) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork4_6 P
    (fun ereg => cyrbdfiklneg P erbd erbg erdf ereg eren erfi erik erkl erln)
    (fun ebeg => fork1_4 P
    (fun erbe => cyrbdfigklne P erbd erbe erdf eren erfi ergi ergk erkl erln)
    (fun ebbe => piece1816 P ebab ebak ebal eban ebbc ebbe ebcd ebcg ebci ebck ebcl ebde ebef ebeg ebei ebek ebel ebgh ebhi ebhl ebij ebjk ebjl erbd erbf erbg erbi erbk erbn erdf erdg erdk erdn erfi erfk erfl ergi ergk ergl ergn erik erkl erkn erln))
theorem piece1897 (ebab : P.b 0 1) (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdl : P.r 3 11) (erdn : P.r 3 13) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (erik : P.r 8 10) (erin : P.r 8 13) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork4_13 P
    (fun eren => fork4_10 P
    (fun erek => cyrbdfiglnek P erbd erbk erdf erek eren erfi ergi ergl erln)
    (fun ebek => piece1867 P ebab ebak eban ebbc ebcd ebcl ebcn ebde ebef ebek ebgh ebhi ebhl ebij ebjk ebjl erbd erbf erbg erbi erdf erdg erdn eren erfi erfk ergi ergk ergl erik erin erkl erln))
    (fun eben => piece1896 P ebab ebak eban ebbc ebcd ebcl ebcn ebde ebef ebel eben ebgh ebhi ebhl ebij ebjk ebjl erbd erbf erbg erbk erbl erbn erdf erdg erdl erdn erfi ergi ergk ergl erik erkl erln)
theorem piece1917 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdn : P.r 3 13) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (erhn : P.r 7 13) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork1_7 P
    (fun erbh => cyrbdfigklnh P erbd erbh erdf erfi ergi ergk erhn erkl erln)
    (fun ebbh => fork5_7 P
    (fun erfh => cyrbdgiklnhf P erbd erbf erdg erfh ergi erhn erik erkl erln)
    (fun ebfh => piece1915 P ebab ebai ebak ebbc ebbh ebcd ebck ebde ebef ebfg ebfh ebgh ebgn ebhi ebhk ebij ebjk eran erbd erbf erbg erbi ercn erdf erdg erdn erfi erfk ergi ergk ergl erik erkl erln))
theorem piece1947 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (ebkn : P.b 10 13) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdn : P.r 3 13) (eren : P.r 4 13) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (ergn : P.r 6 13) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) : False :=
  fork7_13 P
    (fun erhn => fork2_10 P
    (fun erck => cyrbdfilgnck P erbd erbk erck ercn erdf erfi ergl ergn eril)
    (fun ebck => piece1945 P ebab ebak ebbc ebcd ebck ebde ebef ebfg ebgh ebhi ebij ebjk ebjl ebkn eran erbd erbf erbg erbi ercn erdf erdg erdn eren erfi erfk ergi ergk ergl ergn erhn erik eril erin erkl))
    (fun ebhn => cybabcdefghnkjl P ebab ebal ebbc ebcd ebde ebef ebfg ebgh ebhn ebjk ebjl ebkn)
theorem piece1974 (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebin : P.b 8 13) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdn : P.r 3 13) (eren : P.r 4 13) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (erhn : P.r 7 13) (erik : P.r 8 10) (eril : P.r 8 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork6_9 P
    (fun ergj => cyrbdfilknjg P erbd erbg erdf erfi ergj eril erjn erkl erkn)
    (fun ebgj => fork11_13 P
    (fun erln => piece1971 P ebab ebbc ebcd ebde ebef ebfg ebgh ebhi ebij ebin ebjk eran erbd erbf erbg erbi erbk ercn erdf erdg erdn eren erfi erfk ergi ergk ergl erhn erik erkl erln)
    (fun ebln => cybabcdefjghinl P ebab ebal ebbc ebcd ebde ebef ebfj ebgh ebgj ebhi ebin ebln))
theorem piece2008 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdj : P.b 3 9) (ebdn : P.b 3 13) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdg : P.r 3 6) (eren : P.r 4 13) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (erik : P.r 8 10) (erin : P.r 8 13) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork11_13 P
    (fun erln => fork1_4 P
    (fun erbe => cyrbdfigklne P erbd erbe erdf eren erfi ergi ergk erkl erln)
    (fun ebbe => piece2005 P ebab ebak ebbc ebbe ebcd ebdj ebdn ebef ebfg ebgh ebhi ebhk ebij ebjk eran erbd erbf erbg erbi erbk ercn erdf erdg eren erfi erfk ergi ergk ergl erik erin erkl erkn erln))
    (fun ebln => cybabcdnlefjghk P ebab ebak ebbc ebcd ebdn ebef ebel ebfj ebgh ebgj ebhk ebln)
theorem piece2044 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdi : P.r 3 8) (eren : P.r 4 13) (erfi : P.r 5 8) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfn : P.r 5 13) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (ergn : P.r 6 13) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  fork2_10 P
    (fun erck => cyrbdfilgnck P erbd erbk erck ercn erdf erfi ergl ergn eril)
    (fun ebck => fork4_8 P
    (fun erei => cyrbdfklgnei P erbd erbi erdf erei eren erfk ergl ergn erkl)
    (fun ebei => piece2042 P ebab ebak ebal ebbc ebbn ebcd ebck ebcl ebde ebef ebei ebel ebfg ebgh ebhi ebhk ebij ebjk ebjl eran erbd erbf erbg ercn erdf erdg erdi eren erfi erfl erfn ergi ergk erik erkl))
theorem piece2120 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebai : P.b 0 8) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdj : P.b 3 9) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebhj : P.b 7 9) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbl : P.r 1 11) (erbn : P.r 1 13) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfn : P.r 5 13) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork2_9 P
    (fun ercj => cyrbdfhkncjl P erbd erbl ercj ercn erdf erfh erhk erjl erkn)
    (fun ebcj => fork2_8 P
    (fun erci => cyrbdfhklnci P erbd erbi erci ercn erdf erfh erhk erkl erln)
    (fun ebci => piece2118 P ebab ebad ebaf ebai ebal ebbc ebbj ebcd ebcf ebch ebci ebcj ebck ebcl ebde ebdj ebef ebel ebfg ebgh ebgl ebhi ebhj ebij ebjk ebjn erbd erbf erbh erbi erbl erbn erdf erdh erdi erdn erfh erfi erfn erhk erik eril erjl erkl erkn erln))
theorem piece2197 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebin : P.b 8 13) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork2_10 P
    (fun erck => cyrbdfhjlnck P erbd erbk erck ercn erdf erfh erhj erjl erln)
    (fun ebck => fork2_9 P
    (fun ercj => cyrbdfhklncj P erbd erbj ercj ercn erdf erfh erhk erkl erln)
    (fun ebcj => piece2195 P ebab ebad ebaf ebah ebal ebbc ebbi ebcd ebcf ebch ebcj ebck ebcl ebde ebdi ebef ebel ebfg ebgh ebgl ebhi ebij ebin ebjk erbd erbf erbh erbj erbk erbl erdf erdh erdj erdk erfh erfj erfk erhj erhk eril erjl erjn erkl erkn erln))
theorem piece2265 (ebab : P.b 0 1) (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erfh : P.r 5 7) (erfk : P.r 5 10) (erfn : P.r 5 13) (erhl : P.r 7 11) (eril : P.r 8 11) (erin : P.r 8 13) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork7_10 P
    (fun erhk => fork5_8 P
    (fun erfi => piece2261 P ebab ebak eban ebbc ebcd ebch ebck ebcl ebde ebef ebel ebfg ebfj ebgh ebgl ebhi erbd erbf erbh erbl erbn erdf erdh erfh erfi erfk erfn erhk erhl eril erin erjl erkl erkn erln)
    (fun ebfi => cybabcdelghifjk P ebab ebak ebbc ebcd ebde ebel ebfi ebfj ebgh ebgl ebhi ebjk))
    (fun ebhk => cybabcdelgfjihk P ebab ebak ebbc ebcd ebde ebel ebfg ebfj ebgl ebhi ebhk ebij)
theorem piece2296 (ebab : P.b 0 1) (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbk : P.r 1 10) (erbl : P.r 1 11) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erfh : P.r 5 7) (erfk : P.r 5 10) (erhk : P.r 7 10) (erhl : P.r 7 11) (erhn : P.r 7 13) (eril : P.r 8 11) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork2_10 P
    (fun erck => cyrbdfhljnck P erbd erbk erck ercn erdf erfh erhl erjl erjn)
    (fun ebck => fork2_7 P
    (fun erch => cyrbdfkljnch P erbd erbh erch ercn erdf erfk erjl erjn erkl)
    (fun ebch => piece2294 P ebab ebak eban ebbc ebcd ebch ebck ebcl ebde ebef ebel ebfg ebgh ebgl ebhi ebjk erbd erbf erbk erbl erdf erdh erdk erfh erfk erhk erhn eril erjl erjn erkl erkn erln))
theorem piece2323 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbk : P.r 1 10) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdl : P.r 3 11) (erdn : P.r 3 13) (eren : P.r 4 13) (erfh : P.r 5 7) (erfk : P.r 5 10) (erfl : P.r 5 11) (eril : P.r 8 11) (erin : P.r 8 13) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork4_7 P
    (fun ereh => cyrbdfklineh P erbd erbh erdf ereh eren erfk eril erin erkl)
    (fun ebeh => fork1_9 P
    (fun erbj => cyrbdhfknilj P erbd erbj erdh erfh erfk eril erin erjl erkn)
    (fun ebbj => piece2321 P ebab ebak ebal eban ebbc ebbj ebcd ebcl ebcn ebde ebef ebeh ebek ebfg ebgh ebgl ebhi ebij ebjk erbd erbf erbh erbk erbn erdf erdh erdl erdn erfh erfk erfl eril erin erjl erln))
theorem piece2344 (ebab : P.b 0 1) (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebin : P.b 8 13) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbk : P.r 1 10) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (eren : P.r 4 13) (erfh : P.r 5 7) (erfk : P.r 5 10) (erhl : P.r 7 11) (erhn : P.r 7 13) (eril : P.r 8 11) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork9_13 P
    (fun erjn => fork7_10 P
    (fun erhk => piece2341 P ebab ebak eban ebbc ebcd ebcl ebcn ebef ebel ebfg ebgh ebgl ebhi ebin ebjk erbd erbf erbh erbk erbl erdf erdh erdk eren erfh erfk erhk erhl erhn eril erjl erjn erkl erkn erln)
    (fun ebhk => cybabclgfejkhin P ebab eban ebbc ebcl ebef ebej ebfg ebgl ebhi ebhk ebin ebjk))
    (fun ebjn => cybabcdefghinjk P ebab ebak ebbc ebcd ebde ebef ebfg ebgh ebhi ebin ebjk ebjn)
theorem piece2365 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebel : P.b 4 11) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgi : P.b 6 8) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdl : P.r 3 11) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfk : P.r 5 10) (erfn : P.r 5 13) (eril : P.r 8 11) (erin : P.r 8 13) (erjl : P.r 9 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork1_9 P
    (fun erbj => cyrbdhfknilj P erbd erbj erdh erfh erfk eril erin erjl erkn)
    (fun ebbj => fork7_10 P
    (fun erhk => piece2362 P ebab ebak ebal eban ebbc ebbj ebcd ebcl ebcn ebde ebdg ebef ebel eben ebfg ebgh ebgk ebhi ebjk erbd erbf erbh erbk erbl erbn erdf erdh erdl erdn erfh erfn erhk eril erin erjl erkn erln)
    (fun ebhk => cybabjkhigfedcl P ebab ebal ebbj ebcd ebcl ebde ebef ebfg ebgi ebhi ebhk ebjk))
theorem piece2521 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebai : P.b 0 8) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebci : P.b 2 8) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfn : P.r 5 13) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork4_13 P
    (fun eren => fork4_8 P
    (fun erei => cyrbdfhlknei P erbd erbi erdf erei eren erfh erhl erkl erkn)
    (fun ebei => piece2498 P ebab ebaf ebai ebak ebbc ebcd ebch ebci ebck ebcl ebde ebef ebei ebfg ebgh ebgl ebhi ebij ebjk ebjl eran erbd erbf erbh erbi erbn erdf erdh erdi erdn eren erfh erfi erhk erhl erik eril erin erkl erkn))
    (fun eben => piece2520 P ebab ebad ebaf ebah ebai ebal ebbc ebcd ebcf ebch ebci ebck ebcl ebde ebef ebel eben ebfg ebgh ebgl ebhi ebij ebjk ebjl erbd erbf erbh erbi erdf erdh erdn erfh erfi erfn erhk erik eril erkl)
theorem piece2586 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebai : P.b 0 8) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfn : P.r 5 13) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) : False :=
  fork11_13 P
    (fun erln => fork4_13 P
    (fun eren => piece2556 P ebab ebad ebaf ebbc ebcd ebcl ebcn ebde ebel ebfg ebgh ebgl ebij ebjk ebjl erbd erbf erbh erbi erbk erdf erdn eren erfh erfi erhk erhl erik eril erin erkl erln)
    (fun eben => piece2584 P ebab ebad ebah ebai ebak ebbc ebcd ebcl ebcn ebde ebef ebel eben ebfg ebgh ebgl ebij ebjk ebjl erbd erbf erbh erbi erbk erbn erdf erdh erfh erfi erfn erhk erhl erik eril erin erkl erln))
    (fun ebln => cybabcnlefghijk P ebab ebak ebbc ebcn ebef ebel ebfg ebgh ebhi ebij ebjk ebln)
theorem piece2614 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebci : P.b 2 8) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebei : P.b 4 8) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebij : P.b 8 9) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (eren : P.r 4 13) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfn : P.r 5 13) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork4_7 P
    (fun ereh => cyrbdfiklneh P erbd erbh erdf ereh eren erfi erik erkl erln)
    (fun ebeh => fork1_4 P
    (fun erbe => cyrbdfhkilne P erbd erbe erdf eren erfh erhk erik eril erln)
    (fun ebbe => piece2612 P ebab ebak ebal eban ebbc ebbe ebcd ebcf ebci ebck ebcl ebde ebef ebeh ebei ebek ebel ebfg ebgh ebgl ebij ebjl erbd erbf erbh erbi erbk erbn erdf erdh erdk erfh erfi erfn erhk erhl erik eril erin erkl erln))
theorem piece2690 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdn : P.r 3 13) (eren : P.r 4 13) (erfh : P.r 5 7) (erfi : P.r 5 8) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork4_10 P
    (fun erek => cyrbdfhlinek P erbd erbk erdf erek eren erfh erhl eril erin)
    (fun ebek => fork4_8 P
    (fun erei => cyrbdfhklnei P erbd erbi erdf erei eren erfh erhk erkl erln)
    (fun ebei => piece2688 P ebab ebak ebal eban ebbc ebcd ebcl ebcn ebde ebef ebei ebek ebel ebfg ebgh ebgl ebij ebjk ebjl erbd erbf erbh erbi erbk erdf erdh erdn erfh erfi erhk erhl erik eril erin erkl erkn erln))
theorem piece2730 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebin : P.b 8 13) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdn : P.r 3 13) (eren : P.r 4 13) (erfh : P.r 5 7) (erfi : P.r 5 8) (erhk : P.r 7 10) (erhl : P.r 7 11) (erhn : P.r 7 13) (erik : P.r 8 10) (eril : P.r 8 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork3_9 P
    (fun erdj => cyrbdjnlikhf P erbd erbf erdj erfh erhk erik eril erjn erln)
    (fun ebdj => fork7_9 P
    (fun erhj => cyrbdfiklnjh P erbd erbh erdf erfi erhj erik erjn erkl erln)
    (fun ebhj => piece2728 P ebab ebaf ebak ebbc ebcd ebck ebde ebdj ebef ebek ebfg ebgh ebhi ebhj ebij ebin ebjk eran erbd erbf erbh erbi erbk ercn erdf erdn eren erfh erfi erhk erhl erhn erik eril erkl erln))
theorem piece2757 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (ebhn : P.b 7 13) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdn : P.r 3 13) (eren : P.r 4 13) (erfh : P.r 5 7) (erfi : P.r 5 8) (ergn : P.r 6 13) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork6_10 P
    (fun ergk => cyrbdfhlingk P erbd erbk erdf erfh ergk ergn erhl eril erin)
    (fun ebgk => fork6_8 P
    (fun ergi => cyrbdfhklngi P erbd erbi erdf erfh ergi ergn erhk erkl erln)
    (fun ebgi => piece2755 P ebab ebak ebbc ebcd ebde ebef ebfg ebgi ebgk ebhi ebhn ebjk eran erbd erbf erbh erbi ercn erdf erdh erdn eren erfh erfi erhk erik eril erkl erln))
theorem piece2784 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (ebkn : P.b 10 13) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdn : P.r 3 13) (eren : P.r 4 13) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfk : P.r 5 10) (erhk : P.r 7 10) (erhl : P.r 7 11) (erhn : P.r 7 13) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) : False :=
  fork6_13 P
    (fun ergn => fork2_10 P
    (fun erck => cyrbdfhlinck P erbd erbk erck ercn erdf erfh erhl eril erin)
    (fun ebck => piece2782 P ebab ebak ebbc ebcd ebck ebde ebef ebfg ebgh ebhi ebij ebjk ebjl ebkn eran erbd erbf erbh erbi ercn erdf erdh erdn eren erfh erfi erfk ergn erhk erhl erhn erik eril erkl))
    (fun ebgn => cybabcdeljihgnk P ebab ebak ebbc ebcd ebde ebel ebgh ebgn ebhi ebij ebjl ebkn)
theorem piece2809 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfn : P.b 5 13) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdn : P.r 3 13) (eren : P.r 4 13) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergn : P.r 6 13) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erjn : P.r 9 13) (erkl : P.r 10 11) : False :=
  fork7_9 P
    (fun erhj => cyrbdfklinjh P erbd erbh erdf erfk erhj eril erin erjn erkl)
    (fun ebhj => fork11_13 P
    (fun erln => piece2806 P ebab ebbc ebcd ebde ebef ebfn ebgh ebhi ebij ebjk eran erbd erbf erbh erbi erbk ercn erdf erdh erdn eren erfh erfi ergn erhk erhl erik eril erin erkl erln)
    (fun ebln => cybabcdefnlghjk P ebab ebak ebbc ebcd ebde ebef ebfn ebgh ebgl ebhj ebjk ebln))
theorem piece2836 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdj : P.b 3 9) (ebdn : P.b 3 13) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (eren : P.r 4 13) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfn : P.r 5 13) (ergn : P.r 6 13) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork6_8 P
    (fun ergi => cyrbdfhklngi P erbd erbi erdf erfh ergi ergn erhk erkl erln)
    (fun ebgi => fork1_4 P
    (fun erbe => cyrbdfhkilne P erbd erbe erdf eren erfh erhk erik eril erln)
    (fun ebbe => piece2834 P ebab ebak ebbc ebbe ebcd ebdj ebdn ebef ebfg ebgh ebgi ebgk ebhi ebij ebjk eran erbd erbf erbh erbi erbk ercn erdf erdh eren erfh erfi erfn erhk erhl erik eril erin erkl erln))
theorem piece2867 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (eren : P.r 4 13) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergn : P.r 6 13) (erhk : P.r 7 10) (erhl : P.r 7 11) (erhn : P.r 7 13) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) : False :=
  fork2_10 P
    (fun erck => cyrbdfhlinck P erbd erbk erck ercn erdf erfh erhl eril erin)
    (fun ebck => fork4_8 P
    (fun erei => cyrbdfklhnei P erbd erbi erdf erei eren erfk erhl erhn erkl)
    (fun ebei => piece2865 P ebab ebak ebal ebbc ebbn ebcd ebck ebde ebef ebei ebfg ebgh ebgk ebgl ebhi ebij ebjk ebjl eran erbd erbf erbh erbi ercn erdf erdh eren erfh erfi erfk ergn erhk erhl erhn erik eril erin erkl))
theorem piece2958 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfn : P.r 5 13) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erhn : P.r 7 13) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork4_13 P
    (fun eren => fork4_7 P
    (fun ereh => cyrbdfjlkneh P erbd erbh erdf ereh eren erfj erjl erkl erkn)
    (fun ebeh => piece2935 P ebab ebaf ebah ebak ebal ebbc ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebeh ebfg ebgh ebgl ebhi ebij ebil ebjk eran erbd erbf erbh erbj erbk erbn erdf erdh erdj erdn eren erfh erfj erfk erfn erhj erhk erhl erhn erjl erjn erkl erkn))
    (fun eben => fork6_13 P
    (fun ergn => piece2942 P ebab ebad ebaf ebcd ebcf ebcj ebcl ebde ebef ebel eben ebgh ebhi ebij erbd erbf erbh erdf erdh erfh erfn ergn erhj erjl erkl erkn)
    (fun ebgn => piece2956 P ebab ebad ebaf ebah ebal ebbc ebcf ebch ebcj ebcl ebde ebef ebel eben ebfg ebgh ebgl ebgn ebhi ebij ebil erbd erbf erbh erdf erdh erdj erdn erfh erfj erhj erhn erjl erkl erkn))
theorem piece3037 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhn : P.r 7 13) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork2_13 P
    (fun ercn => fork2_7 P
    (fun erch => cyrbdfjlknch P erbd erbh erch ercn erdf erfj erjl erkl erkn)
    (fun ebch => piece3002 P ebab ebak ebal eban ebbc ebcd ebch ebcl ebde ebef ebfg ebgh ebgl ebhi ebij ebil erbd erbf erbh erbj erbk erbn ercn erdf erdh erdj erfh erfj erhj erhk erhn erjl erkl erkn erln))
    (fun ebcn => piece3036 P ebab ebak ebal eban ebbc ebcd ebcl ebcn ebde ebef ebfg ebgh ebgl ebhi ebij ebil erbd erbf erbh erbj erbk erbn erdf erdh erdk erdn erfh erfj erhj erhk erhn erjl erkl erkn erln)
theorem piece3061 (ebab : P.b 0 1) (ebah : P.b 0 7) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkn : P.b 10 13) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (eren : P.r 4 13) (erfh : P.r 5 7) (ergn : P.r 6 13) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork0_5 P
    (fun eraf => cyrafbdhkljn P eraf eran erbd erbf erdh erhk erjl erjn erkl)
    (fun ebaf => fork0_3 P
    (fun erad => cyradbfhkljn P erad eran erbd erbf erfh erhk erjl erjn erkl)
    (fun ebad => piece3059 P ebab ebad ebaf ebah ebbc ebcd ebch ebcl ebde ebef ebeh ebfg ebgh ebgl ebhi ebij ebjk ebkn eran erbd erbf erbj erbk ercn erdf erdk eren erfh ergn erhj erhk erjl erjn erkl erln))
theorem piece3089 (ebab : P.b 0 1) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdn : P.r 3 13) (eren : P.r 4 13) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergn : P.r 6 13) (erhj : P.r 7 9) (erhk : P.r 7 10) (erin : P.r 8 13) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork8_10 P
    (fun erik => cyrbdfhjlnik P erbd erbk erdf erfh erhj erik erin erjl erln)
    (fun ebik => fork0_13 P
    (fun eran => piece3087 P ebab ebbc ebcd ebde ebef ebfg ebgh ebij ebik ebjk ebjn eran erbd erbf erbh erbj erbk ercn erdf erdh erdn eren erfh erfj ergn erhj erhk erjl erkl erkn erln)
    (fun eban => cybabcdefghikjn P ebab eban ebbc ebcd ebde ebef ebfg ebgh ebhi ebik ebjk ebjn))
theorem piece3115 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhn : P.b 7 13) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdn : P.r 3 13) (eren : P.r 4 13) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergn : P.r 6 13) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erin : P.r 8 13) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork8_10 P
    (fun erik => cyrbdfhljnik P erbd erbk erdf erfh erhl erik erin erjl erjn)
    (fun ebik => fork11_13 P
    (fun erln => piece3112 P ebab ebbc ebcd ebde ebef ebfg ebgh ebhn ebij ebik ebjk eran erbd erbf erbh erbj erbk ercn erdf erdh erdn eren erfh erfj ergn erhj erhk erjl erkl erkn erln)
    (fun ebln => cybabcdefghnlik P ebab ebak ebbc ebcd ebde ebef ebfg ebgh ebhn ebik ebil ebln))
theorem piece3145 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfn : P.b 5 13) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdn : P.r 3 13) (eren : P.r 4 13) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergn : P.r 6 13) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork8_13 P
    (fun erin => fork8_10 P
    (fun erik => cyrbdfhljnik P erbd erbk erdf erfh erhl erik erin erjl erjn)
    (fun ebik => piece3143 P ebab ebak ebbc ebcd ebde ebef ebfn ebgh ebgl ebhi ebij ebik ebjk eran erbd erbf erbh erbj erbk ercn erdf erdh erdn eren erfh erfj ergn erhj erhk erjl erkl erkn))
    (fun ebin => cybabcdelgfnijk P ebab ebak ebbc ebcd ebde ebel ebfg ebfn ebgl ebij ebin ebjk)
theorem piece3172 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdi : P.b 3 8) (ebdn : P.b 3 13) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (eren : P.r 4 13) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfn : P.r 5 13) (ergn : P.r 6 13) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork6_9 P
    (fun ergj => cyrbdfhklngj P erbd erbj erdf erfh ergj ergn erhk erkl erln)
    (fun ebgj => fork1_4 P
    (fun erbe => cyrbdfhjlkne P erbd erbe erdf eren erfh erhj erjl erkl erkn)
    (fun ebbe => piece3170 P ebab ebak ebbc ebbe ebcd ebdi ebdn ebef ebfg ebgh ebgj ebgk ebhi ebij ebik ebjk eran erbd erbf erbh erbj erbk ercn erdf erdh eren erfh erfj erfn erhj erhk erjl erkl erkn erln))
theorem piece3207 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (eren : P.r 4 13) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergn : P.r 6 13) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erin : P.r 8 13) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork3_13 P
    (fun erdn => fork8_10 P
    (fun erik => cyrbdfhljnik P erbd erbk erdf erfh erhl erik erin erjl erjn)
    (fun ebik => piece3204 P ebab ebak ebbc ebbn ebcd ebcl ebde ebef ebfg ebgh ebhi ebij ebik ebjk eran erbd erbf erbh erbj erbk ercn erdf erdh erdn eren erfh erfj ergn erhj erhk erjl erkl erkn))
    (fun ebdn => cybabndclihgfek P ebab ebak ebbn ebcd ebcl ebdn ebef ebek ebfg ebgh ebhi ebil)
theorem piece3568 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebae : P.b 0 4) (ebag : P.b 0 6) (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdj : P.b 3 9) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbn : P.r 1 13) (erdg : P.r 3 6) (erdi : P.r 3 8) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (ergi : P.r 6 8) (ergn : P.r 6 13) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork2_13 P
    (fun ercn => fork2_6 P
    (fun ercg => cyrbdieklncg P erbd erbg ercg ercn erdi erei erek erkl erln)
    (fun ebcg => piece3558 P ebab ebad ebae ebag ebai ebal ebbc ebbj ebcd ebcg ebcl ebdj ebef ebfg ebfl ebgh ebgj ebhi ebhl ebij ebjk ebjn erbd erbe erbg erbi erbk erbn ercn erdg erdi ereg erei erek ergi ergn erik eril erkl erln))
    (fun ebcn => fork6_12 P
    (fun ergm => piece3562 P ebab ebaj ebcd ebcn ebde ebef ebfg ebgh ebhi ebij erbd erbg erbn erdg erdi erei erek ergm erkl erln)
    (fun ebgm => piece3566 P ebab ebaj ebal ebbc ebcd ebcl ebcn ebde ebef ebej ebfg ebgm ebhi ebhl ebij erbd erdg ereg erei erik erkl erln))
theorem piece3678 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebae : P.b 0 4) (ebag : P.b 0 6) (ebai : P.b 0 8) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcg : P.b 2 6) (ebci : P.b 2 8) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (eran : P.r 0 13) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbn : P.r 1 13) (ercn : P.r 2 13) (erdg : P.r 3 6) (erdi : P.r 3 8) (erdk : P.r 3 10) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (erel : P.r 4 11) (ergi : P.r 6 8) (ergn : P.r 6 13) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork2_4 P
    (fun erce => cyrbdgilknce P erbd erbe erce ercn erdg ergi eril erkl erkn)
    (fun ebce => fork5_13 P
    (fun erfn => piece3654 P ebab ebae ebak ebbc ebcd ebce ebcg ebde ebef ebfg ebgh ebhi ebij ebjk eran erbd erbe erbk erdg ereg erei erel erfn ergi ergn erik eril erin erkl erkn)
    (fun ebfn => piece3676 P ebab ebad ebae ebag ebai ebak ebal ebbc ebce ebcg ebci ebck ebcl ebde ebef ebfg ebfl ebfn ebgh ebhi ebhl ebij ebjk ebjl erbd erbe erbg erbi erbn erdg erdi erdk ereg erei erek erel ergi ergn erik erin erkl))
theorem piece3730 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcg : P.b 2 6) (ebci : P.b 2 8) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbn : P.r 1 13) (erdg : P.r 3 6) (erdi : P.r 3 8) (erdk : P.r 3 10) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (erel : P.r 4 11) (erfn : P.r 5 13) (ergi : P.r 6 8) (ergn : P.r 6 13) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork5_10 P
    (fun erfk => cyrbdgeilnfk P erbd erbk erdg ereg erei erfk erfn eril erln)
    (fun ebfk => fork5_8 P
    (fun erfi => cyrbdgeklnfi P erbd erbi erdg ereg erek erfi erfn erkl erln)
    (fun ebfi => piece3728 P ebab ebak ebal eban ebbc ebcd ebcg ebci ebck ebcl ebef ebfg ebfi ebfk ebfl ebgh ebhi ebhl ebij ebjk ebjl erbd erbe erbg erbi erbk erbn erdg erdi erdk ereg erei erek erel erfn ergi ergn erik eril erkl erkn erln))
theorem piece3785 (ebab : P.b 0 1) (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdg : P.r 3 6) (erdi : P.r 3 8) (erdn : P.r 3 13) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (eren : P.r 4 13) (ergi : P.r 6 8) (ergl : P.r 6 11) (ergn : P.r 6 13) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork5_13 P
    (fun erfn => fork5_10 P
    (fun erfk => cyrbdgeilnfk P erbd erbk erdg ereg erei erfk erfn eril erln)
    (fun ebfk => piece3777 P ebab ebak eban ebbc ebcd ebcl ebcn ebef ebfg ebfk ebfl ebgh ebhi ebhl ebij ebjk ebjl erbd erbe erbg erbi erbl erdg erdi ereg erei erek eren erfn ergi ergn erik erin erkl erln))
    (fun ebfn => fork1_12 P
    (fun erbm => piece3781 P ebab ebak ebbc ebcn ebfg ebfl ebhi ebhl ebij ebjk erbd erbl erbm erdg erdi erdn ereg erei erek ergn erik erkl erln)
    (fun ebbm => piece3783 P ebab ebak ebbm ebcl ebcn ebfg ebfl ebfn ebgh ebhi ebhl ebij ebjk erbd erbn erdi erei erek ergl erkl))
theorem piece3803 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (eran : P.r 0 13) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erdg : P.r 3 6) (erdi : P.r 3 8) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (erfn : P.r 5 13) (ergi : P.r 6 8) (ergn : P.r 6 13) (erhn : P.r 7 13) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork7_10 P
    (fun erhk => cyrbdgeilnhk P erbd erbk erdg ereg erei erhk erhn eril erln)
    (fun ebhk => fork5_8 P
    (fun erfi => cyrbdgeklnfi P erbd erbi erdg ereg erek erfi erfn erkl erln)
    (fun ebfi => piece3801 P ebab ebak ebbc ebcd ebde ebef eben ebfg ebfi ebgh ebhi ebhk ebhl ebij ebjk ebjl eran erbd erbe erbg erbk erdg erdi ereg erei erek erfn ergi ergn erik eril erkl erkn erln))
theorem piece3825 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebdn : P.b 3 13) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdg : P.r 3 6) (erdi : P.r 3 8) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (ergi : P.r 6 8) (ergn : P.r 6 13) (erhn : P.r 7 13) (erik : P.r 8 10) (eril : P.r 8 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork11_13 P
    (fun erln => fork7_10 P
    (fun erhk => cyrbdgeilnhk P erbd erbk erdg ereg erei erhk erhn eril erln)
    (fun ebhk => piece3822 P ebab ebak ebbc ebde ebdn ebfg ebgh ebhi ebhk ebij ebjk eran erbd erbe erbg erbi ercn erdg erdi ereg erei erek ergi ergn erik erjn erkl erkn erln))
    (fun ebln => cybabcdnlfghijk P ebab ebak ebbc ebcd ebdn ebfg ebfl ebgh ebhi ebij ebjk ebln)
theorem piece3852 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebci : P.b 2 8) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfk : P.b 5 10) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkn : P.b 10 13) (eran : P.r 0 13) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (ercn : P.r 2 13) (erdg : P.r 3 6) (erdi : P.r 3 8) (ereg : P.r 4 6) (erei : P.r 4 8) (erel : P.r 4 11) (eren : P.r 4 13) (erfn : P.r 5 13) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergn : P.r 6 13) (erhn : P.r 7 13) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erjn : P.r 9 13) (erkl : P.r 10 11) : False :=
  fork5_8 P
    (fun erfi => cyrbdgklenfi P erbd erbi erdg erel eren erfi erfn ergk erkl)
    (fun ebfi => fork2_6 P
    (fun ercg => cyrbdiklencg P erbd erbg ercg ercn erdi erel eren erik erkl)
    (fun ebcg => piece3850 P ebab ebak ebbc ebcd ebcg ebci ebde ebef ebfg ebfi ebfk ebgh ebhi ebhl ebij ebjk ebkn eran erbd erbe erbg ercn erdg erdi ereg erei erel eren erfn ergi ergk ergn erhn erik eril erin erjn erkl))
theorem piece3881 (ebab : P.b 0 1) (ebbc : P.b 1 2) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfk : P.b 5 10) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebin : P.b 8 13) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdg : P.r 3 6) (erdi : P.r 3 8) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (erfn : P.r 5 13) (ergi : P.r 6 8) (ergn : P.r 6 13) (erhn : P.r 7 13) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork7_10 P
    (fun erhk => cyrbdgeilnhk P erbd erbk erdg ereg erei erhk erhn eril erln)
    (fun ebhk => fork2_10 P
    (fun erck => cyrbdgeilnck P erbd erbk erck ercn erdg ereg erei eril erln)
    (fun ebck => piece3879 P ebab ebbc ebck ebde ebef ebfg ebfk ebgh ebhi ebhk ebij ebin ebjk eran erbd erbe erbg erbi ercn erdg erdi ereg erei erek erfn ergi ergn erhn erik erkl erln))
theorem piece3915 (ebab : P.b 0 1) (ebbc : P.b 1 2) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfk : P.b 5 10) (ebgh : P.b 6 7) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (ercn : P.r 2 13) (erdg : P.r 3 6) (erdi : P.r 3 8) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (eren : P.r 4 13) (erfn : P.r 5 13) (ergi : P.r 6 8) (erhn : P.r 7 13) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork5_8 P
    (fun erfi => cyrbdgeklnfi P erbd erbi erdg ereg erek erfi erfn erkl erln)
    (fun ebfi => fork3_5 P
    (fun erdf => cyrbdfnlkige P erbd erbe erdf ereg erfn ergi erik erkl erln)
    (fun ebdf => piece3913 P ebab ebbc ebck ebde ebdf ebef ebfi ebfk ebgh ebgn ebhi ebhk ebij ebjk eran erbd erbe erbg erbi ercn erdg erdi ereg erei erek eren ergi erhn erik erkl erln))
theorem piece3954 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebfk : P.b 5 10) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (eran : P.r 0 13) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (ercn : P.r 2 13) (erdg : P.r 3 6) (erdi : P.r 3 8) (erdl : P.r 3 11) (erdn : P.r 3 13) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (eren : P.r 4 13) (erfn : P.r 5 13) (ergi : P.r 6 8) (erhn : P.r 7 13) (erik : P.r 8 10) (erkl : P.r 10 11) : False :=
  fork3_5 P
    (fun erdf => cyrbenfdlkig P erbe erbg erdf erdl eren erfn ergi erik erkl)
    (fun ebdf => fork10_13 P
    (fun erkn => piece3951 P ebab ebak ebbc ebbn ebcd ebck ebde ebdf ebef ebfg ebfi ebfk ebgh ebhi ebhk ebij ebjk ebjl eran erbd erbe erbg erbi ercn erdg erdi erdn ereg erei erek ergi erhn erik erkl erkn)
    (fun ebkn => cybabnkjihgfdcl P ebab ebal ebbn ebcd ebcl ebdf ebfg ebgh ebhi ebij ebjk ebkn))
theorem piece4247 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebae : P.b 0 4) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebeh : P.b 4 7) (ebej : P.b 4 9) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbn : P.r 1 13) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork2_7 P
    (fun erch => cyrbdfjlknch P erbd erbh erch ercn erdf erfj erjl erkl erkn)
    (fun ebch => fork2_9 P
    (fun ercj => cyrbdfhklncj P erbd erbj ercj ercn erdf erfh erhk erkl erln)
    (fun ebcj => piece4245 P ebab ebad ebae ebaf ebah ebaj ebal ebbc ebbe ebcd ebch ebcj ebcl ebde ebeh ebej eben ebfg ebgh ebgl ebhi ebij ebil ebjk erbd erbf erbh erbj erbk erbn ercn erdf erdh erdj erdk erfh erfj erfk erhj erhk erjl erkl erkn erln))
theorem piece5282 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebdl : P.b 3 11) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  fork1_11 P
    (fun erbl => fork2_11 P
    (fun ercl => fork4_11 P
    (fun erel => fork6_11 P
    (fun ergl => fork8_11 P
    (fun eril => fork10_11 P
    (fun erkl => fork2_10 P
    (fun erck => fork6_10 P
    (fun ergk => fork2_6 P
    (fun ercg => fork1_8 P
    (fun erbi => fork4_8 P
    (fun erei => fork1_4 P
    (fun erbe => fork5_11 P
    (fun erfl => piece4835 P ebab ebak ebal ebbc ebcd ebde ebdl ebef ebfg ebgh ebhi ebhl ebij ebjk erbe erbi erbl ercg erck ercl erei erel erfl ergk ergl eril erkl)
    (fun ebfl => fork4_6 P
    (fun ereg => fork2_4 P
    (fun erce => fork6_8 P
    (fun ergi => fork1_6 P
    (fun erbg => piece5261 P ebab ebak ebal ebbc ebcd ebde ebdl ebef ebfg ebfl ebgh ebhi ebhl ebij ebjk erbe erbg erbi erbl erce ercg erck ercl ereg erei erel ergi ergk ergl eril erkl)
    (fun ebbg => cybakjihgbcdefl P ebak ebal ebbc ebbg ebcd ebde ebef ebfl ebgh ebhi ebij ebjk))
    (fun ebgi => cybabcdeflhgijk P ebab ebak ebbc ebcd ebde ebef ebfl ebgh ebgi ebhl ebij ebjk))
    (fun ebce => cybabcedlfghijk P ebab ebak ebbc ebce ebde ebdl ebfg ebfl ebgh ebhi ebij ebjk))
    (fun ebeg => cybabcdegflhijk P ebab ebak ebbc ebcd ebde ebeg ebfg ebfl ebhi ebhl ebij ebjk)))
    (fun ebbe => cybakjihgfebcdl P ebak ebal ebbc ebbe ebcd ebdl ebef ebfg ebgh ebhi ebij ebjk))
    (fun ebei => cybabcdlhgfeijk P ebab ebak ebbc ebcd ebdl ebef ebei ebfg ebgh ebhl ebij ebjk))
    (fun ebbi => cybakjibcdefghl P ebak ebal ebbc ebbi ebcd ebde ebef ebfg ebgh ebhl ebij ebjk))
    (fun ebcg => cybabcgfedlhijk P ebab ebak ebbc ebcg ebde ebdl ebef ebfg ebhi ebhl ebij ebjk))
    (fun ebgk => cybabcdefgkjihl P ebab ebal ebbc ebcd ebde ebef ebfg ebgk ebhi ebhl ebij ebjk))
    (fun ebck => cybabckjihgfedl P ebab ebal ebbc ebck ebde ebdl ebef ebfg ebgh ebhi ebij ebjk))
    (fun ebkl => cybabcdefghijkl P ebab ebal ebbc ebcd ebde ebef ebfg ebgh ebhi ebij ebjk ebkl))
    (fun ebil => cybabcdefghlijk P ebab ebak ebbc ebcd ebde ebef ebfg ebgh ebhl ebij ebil ebjk))
    (fun ebgl => cybabcdefglhijk P ebab ebak ebbc ebcd ebde ebef ebfg ebgl ebhi ebhl ebij ebjk))
    (fun ebel => cybabcdlefghijk P ebab ebak ebbc ebcd ebdl ebef ebel ebfg ebgh ebhi ebij ebjk))
    (fun ebcl => cybabcldefghijk P ebab ebak ebbc ebcl ebde ebdl ebef ebfg ebgh ebhi ebij ebjk))
    (fun ebbl => cybakjihgfedcbl P ebak ebal ebbc ebbl ebcd ebde ebef ebfg ebgh ebhi ebij ebjk)
end WildCycles.Ring.G11
