import Check11L00P00
import Check11L02P00
import Check11L03P00
import Check11L05P00
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Ring.G11
variable (P : Panel 11)
theorem piece1460 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork2_7 P
    (fun erch => cyrbdfjlknch P erbd erbh erch ercn erdf erfj erjl erkl erkn)
    (fun ebch => fork2_5 P
    (fun ercf => cyrbdhjlkncf P erbd erbf ercf ercn erdh erhj erjl erkl erkn)
    (fun ebcf => piece1458 P ebab ebad ebaf ebah ebaj ebbc ebbg ebcd ebcf ebch ebcj ebcl ebde ebdg ebef ebel ebgh ebgj ebgn ebhi ebij ebil ebjk erbd erbf erbh erbj erbk erbl erbn erdf erdh erdk erfh erfj erfk ergl erhj erhk erjl erjn erkl erkn erln))
theorem piece1604 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjn : P.b 9 13) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdn : P.r 3 13) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (ergn : P.r 6 13) (erik : P.r 8 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork0_5 P
    (fun eraf => cyrafbdgikln P eraf eran erbd erbf erdg ergi erik erkl erln)
    (fun ebaf => fork0_9 P
    (fun eraj => cyrajlbdfign P eraj eran erbd erbl erdf erfi ergi ergn erjl)
    (fun ebaj => piece1602 P ebab ebad ebaf ebai ebaj ebbc ebbj ebcd ebcl ebde ebef ebel ebfg ebgh ebgj ebhi ebij ebjk ebjn erbd erbf erbg erbi erbk erbn erdf erdg erdn erfi erfk ergi ergk ergl erik erkl erln))
theorem piece1660 (ebab : P.b 0 1) (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdj : P.b 3 9) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdl : P.r 3 11) (erdn : P.r 3 13) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (ergn : P.r 6 13) (erik : P.r 8 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork2_13 P
    (fun ercn => piece1632 P ebab ebak eban ebbc ebbj ebcd ebde ebdj ebef ebel ebfg ebfj ebgh ebgj ebhi ebhl ebij erbd erbf erbg erbi erbk erbl ercn erdf erdg erdn erfi erfk ergi ergk ergl ergn erik erjl erkl erln)
    (fun ebcn => fork4_13 P
    (fun eren => piece1643 P ebab ebak eban ebbc ebbj ebcd ebcl ebdj ebfg ebfj ebgh ebgj ebhi ebhl erbd erbf erbi erbk erbl erdf erdn eren erfi erfk ergi ergk ergl ergn erjl erkl erln)
    (fun eben => piece1658 P ebab ebak eban ebbc ebcd ebcl ebcn ebde ebef ebel eben ebfg ebgh ebgj ebhl ebjk erbd erbf erbk erbl erbn erdf erdl erdn erfi ergi ergk ergl ergn erjl erkl erln))
theorem piece1731 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebag : P.b 0 6) (ebai : P.b 0 8) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbn : P.r 1 13) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdn : P.r 3 13) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (ergn : P.r 6 13) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork2_8 P
    (fun erci => cyrbdfklgnci P erbd erbi erci ercn erdf erfk ergl ergn erkl)
    (fun ebci => fork2_10 P
    (fun erck => cyrbdfilgnck P erbd erbk erck ercn erdf erfi ergl ergn eril)
    (fun ebck => piece1729 P ebab ebad ebaf ebag ebai ebak ebbc ebcd ebci ebck ebcl ebde ebef ebel ebfg ebgh ebhi ebhl ebij ebjk ebjl eran erbd erbf erbg erbi erbn ercn erdf erdg erdn erfi erfk ergi ergk ergl erik eril erkl erkn))
theorem piece1820 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcg : P.b 2 6) (ebci : P.b 2 8) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdk : P.r 3 10) (erdn : P.r 3 13) (eren : P.r 4 13) (erfi : P.r 5 8) (erfk : P.r 5 10) (erfl : P.r 5 11) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (ergn : P.r 6 13) (erik : P.r 8 10) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork4_10 P
    (fun erek => cyrbdfiglnek P erbd erbk erdf erek eren erfi ergi ergl erln)
    (fun ebek => fork4_8 P
    (fun erei => cyrbdfkglnei P erbd erbi erdf erei eren erfk ergk ergl erln)
    (fun ebei => piece1818 P ebab ebak ebal eban ebbc ebcd ebcg ebci ebck ebcl ebde ebef ebei ebek ebel ebgh ebhi ebhl ebij ebjk ebjl erbd erbf erbg erbi erbk erbn erdf erdg erdk erdn eren erfi erfk erfl ergi ergk ergl ergn erik erkl erkn erln))
theorem piece1919 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdn : P.r 3 13) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (erhn : P.r 7 13) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork7_10 P
    (fun erhk => cyrbdfiglnhk P erbd erbk erdf erfi ergi ergl erhk erhn erln)
    (fun ebhk => fork0_8 P
    (fun erai => cyraibdfkgln P erai eran erbd erbi erdf erfk ergk ergl erln)
    (fun ebai => piece1917 P ebab ebai ebak ebbc ebcd ebck ebde ebef ebfg ebgh ebgn ebhi ebhk ebij ebjk eran erbd erbf erbg erbi ercn erdf erdg erdn erfi erfk ergi ergk ergl erhn erik erkl erln))
theorem piece1951 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (ebkn : P.b 10 13) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdn : P.r 3 13) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (ergn : P.r 6 13) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) : False :=
  fork2_13 P
    (fun ercn => fork4_13 P
    (fun eren => piece1947 P ebab ebak ebal ebbc ebcd ebde ebef ebfg ebgh ebhi ebij ebjk ebjl ebkn eran erbd erbf erbg erbi erbk ercn erdf erdg erdn eren erfi erfk ergi ergk ergl ergn erik eril erin erkl)
    (fun eben => cybabcljihgfenk P ebab ebak ebbc ebcl ebef eben ebfg ebgh ebhi ebij ebjl ebkn))
    (fun ebcn => cybakncdefghijl P ebak ebal ebcd ebcn ebde ebef ebfg ebgh ebhi ebij ebjl ebkn)
theorem piece1977 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebdj : P.b 3 9) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebin : P.b 8 13) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdi : P.r 3 8) (erdn : P.r 3 13) (eren : P.r 4 13) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (ergn : P.r 6 13) (erhn : P.r 7 13) (erik : P.r 8 10) (eril : P.r 8 11) (erjn : P.r 9 13) (erkl : P.r 10 11) : False :=
  fork5_9 P
    (fun erfj => cyrbdiklgnjf P erbd erbf erdi erfj ergl ergn erik erjn erkl)
    (fun ebfj => fork10_13 P
    (fun erkn => piece1974 P ebab ebal ebbc ebcd ebde ebef ebfg ebfj ebgh ebhi ebij ebin ebjk eran erbd erbf erbg erbi erbk ercn erdf erdg erdn eren erfi erfk ergi ergk ergl erhn erik eril erjn erkl erkn)
    (fun ebkn => cybabcdjfelhink P ebab ebak ebbc ebcd ebdj ebef ebel ebfj ebhi ebhl ebin ebkn))
theorem piece2010 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdj : P.b 3 9) (ebdn : P.b 3 13) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdg : P.r 3 6) (eren : P.r 4 13) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (ergn : P.r 6 13) (erhn : P.r 7 13) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork6_9 P
    (fun ergj => cyrbdfilknjg P erbd erbg erdf erfi ergj eril erjn erkl erkn)
    (fun ebgj => fork7_10 P
    (fun erhk => cyrbdfilgnhk P erbd erbk erdf erfi ergl ergn erhk erhn eril)
    (fun ebhk => piece2008 P ebab ebak ebbc ebcd ebdj ebdn ebef ebel ebfg ebfj ebgh ebgj ebhi ebhk ebij ebjk eran erbd erbf erbg erbi erbk ercn erdf erdg eren erfi erfk ergi ergk ergl erik erin erkl erkn))
theorem piece2046 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdi : P.r 3 8) (eren : P.r 4 13) (erfi : P.r 5 8) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfn : P.r 5 13) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (ergn : P.r 6 13) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  fork7_13 P
    (fun erhn => fork7_10 P
    (fun erhk => cyrbdfilgnhk P erbd erbk erdf erfi ergl ergn erhk erhn eril)
    (fun ebhk => piece2044 P ebab ebak ebal ebbc ebbn ebcd ebcl ebde ebef ebel ebfg ebgh ebhi ebhk ebij ebjk ebjl eran erbd erbf erbg erbi erbk ercn erdf erdg erdi eren erfi erfk erfl erfn ergi ergk ergl ergn erik eril erkl))
    (fun ebhn => cybabnhgfedcljk P ebab ebak ebbn ebcd ebcl ebde ebef ebfg ebgh ebhn ebjk ebjl)
theorem piece2122 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebai : P.b 0 8) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdj : P.b 3 9) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebhj : P.b 7 9) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfn : P.r 5 13) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork2_7 P
    (fun erch => cyrbdfiklnch P erbd erbh erch ercn erdf erfi erik erkl erln)
    (fun ebch => fork2_10 P
    (fun erck => cyrbdfhlinck P erbd erbk erck ercn erdf erfh erhl eril erin)
    (fun ebck => piece2120 P ebab ebad ebaf ebai ebal ebbc ebbj ebcd ebcf ebch ebck ebcl ebde ebdj ebef ebel ebfg ebgh ebgl ebhi ebhj ebij ebjk ebjn erbd erbf erbh erbi erbl erbn ercn erdf erdh erdi erdn erfh erfi erfn erhk erik eril erjl erkl erkn erln))
theorem piece2199 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebin : P.b 8 13) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork2_5 P
    (fun ercf => cyrbdhjlkncf P erbd erbf ercf ercn erdh erhj erjl erkl erkn)
    (fun ebcf => fork2_7 P
    (fun erch => cyrbdfjlknch P erbd erbh erch ercn erdf erfj erjl erkl erkn)
    (fun ebch => piece2197 P ebab ebad ebaf ebah ebal ebbc ebbi ebcd ebcf ebch ebcl ebde ebdi ebef ebel ebfg ebgh ebgl ebhi ebij ebin ebjk erbd erbf erbh erbj erbk erbl ercn erdf erdh erdj erdk erfh erfj erfk erhj erhk eril erjl erjn erkl erkn erln))
theorem piece2267 (ebab : P.b 0 1) (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbn : P.r 1 13) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erfh : P.r 5 7) (erfk : P.r 5 10) (erfn : P.r 5 13) (erhl : P.r 7 11) (eril : P.r 8 11) (erin : P.r 8 13) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork2_7 P
    (fun erch => cyrbdfklinch P erbd erbh erch ercn erdf erfk eril erin erkl)
    (fun ebch => fork5_9 P
    (fun erfj => cyrbfjlinkdh P erbf erbh erdh erdk erfj eril erin erjl erkn)
    (fun ebfj => piece2265 P ebab ebak eban ebbc ebcd ebch ebck ebcl ebde ebef ebel ebfg ebfj ebgh ebgl ebhi ebij ebjk erbd erbf erbh erbl erbn erdf erdh erfh erfk erfn erhl eril erin erjl erkl erkn erln))
theorem piece2299 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebin : P.b 8 13) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbk : P.r 1 10) (erbl : P.r 1 11) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erfh : P.r 5 7) (erfk : P.r 5 10) (erhl : P.r 7 11) (erhn : P.r 7 13) (eril : P.r 8 11) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork9_13 P
    (fun erjn => fork7_10 P
    (fun erhk => piece2296 P ebab ebak eban ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebgl ebhi ebjk erbd erbf erbh erbk erbl ercn erdf erdh erdk erfh erfk erhk erhl erhn eril erjl erjn erkl erkn erln)
    (fun ebhk => cybalgfedcjkhin P ebal eban ebcd ebcj ebde ebef ebfg ebgl ebhi ebhk ebin ebjk))
    (fun ebjn => cybabcdefghinjk P ebab ebak ebbc ebcd ebde ebef ebfg ebgh ebhi ebin ebjk ebjn)
theorem piece2345 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdn : P.r 3 13) (eren : P.r 4 13) (erfh : P.r 5 7) (erfk : P.r 5 10) (erfl : P.r 5 11) (erhl : P.r 7 11) (erhn : P.r 7 13) (eril : P.r 8 11) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork8_13 P
    (fun erin => fork4_10 P
    (fun erek => cyrbdfhlinek P erbd erbk erdf erek eren erfh erhl eril erin)
    (fun ebek => piece2323 P ebab ebak ebal eban ebbc ebcd ebcl ebcn ebde ebef ebek ebfg ebgh ebgl ebhi ebij ebjk erbd erbf erbh erbk erbn erdf erdh erdl erdn eren erfh erfk erfl eril erin erjl erkl erkn erln))
    (fun ebin => piece2344 P ebab ebak eban ebbc ebcd ebcl ebcn ebde ebef ebej ebel ebfg ebgh ebgl ebhi ebin ebjk erbd erbf erbh erbk erbl erdf erdh erdk eren erfh erfk erhl erhn eril erjl erkl erkn erln)
theorem piece2367 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgi : P.b 6 8) (ebhi : P.b 7 8) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdl : P.r 3 11) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfk : P.r 5 10) (erfn : P.r 5 13) (ergn : P.r 6 13) (erhl : P.r 7 11) (eril : P.r 8 11) (erin : P.r 8 13) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork3_6 P
    (fun erdg => cyrbdgnilkfh P erbd erbh erdg erfh erfk ergn eril erin erkl)
    (fun ebdg => fork6_10 P
    (fun ergk => cyrbdfhlingk P erbd erbk erdf erfh ergk ergn erhl eril erin)
    (fun ebgk => piece2365 P ebab ebak ebal eban ebbc ebcd ebcl ebcn ebde ebdg ebef ebel eben ebfg ebgh ebgi ebgk ebhi ebjk erbd erbf erbh erbk erbl erbn erdf erdh erdl erdn erfh erfk erfn eril erin erjl erkn erln))
theorem piece2523 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebai : P.b 0 8) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbn : P.r 1 13) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfn : P.r 5 13) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork2_8 P
    (fun erci => cyrbdfhlknci P erbd erbi erci ercn erdf erfh erhl erkl erkn)
    (fun ebci => fork2_7 P
    (fun erch => cyrbdfilknch P erbd erbh erch ercn erdf erfi eril erkl erkn)
    (fun ebch => piece2521 P ebab ebad ebaf ebah ebai ebak ebal ebbc ebcd ebcf ebch ebci ebck ebcl ebde ebef ebel ebfg ebgh ebgl ebhi ebij ebjk ebjl eran erbd erbf erbh erbi erbn erdf erdh erdi erdn erfh erfi erfn erhk erhl erik eril erin erkl erkn))
theorem piece2616 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebci : P.b 2 8) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebij : P.b 8 9) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (eren : P.r 4 13) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfn : P.r 5 13) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork4_10 P
    (fun erek => cyrbdfhlinek P erbd erbk erdf erek eren erfh erhl eril erin)
    (fun ebek => fork4_8 P
    (fun erei => cyrbdfhklnei P erbd erbi erdf erei eren erfh erhk erkl erln)
    (fun ebei => piece2614 P ebab ebak ebal eban ebbc ebcd ebcf ebci ebck ebcl ebde ebef ebei ebek ebel ebfg ebgh ebgl ebij ebjl erbd erbf erbh erbi erbk erbn erdf erdh erdk eren erfh erfi erfn erhk erhl erik eril erin erkl erln))
theorem piece2732 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebin : P.b 8 13) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdn : P.r 3 13) (eren : P.r 4 13) (erfh : P.r 5 7) (erfi : P.r 5 8) (erhk : P.r 7 10) (erhl : P.r 7 11) (erhn : P.r 7 13) (erik : P.r 8 10) (eril : P.r 8 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork4_10 P
    (fun erek => cyrbdfilhnek P erbd erbk erdf erek eren erfi erhl erhn eril)
    (fun ebek => fork0_5 P
    (fun eraf => cyrafbdhkiln P eraf eran erbd erbf erdh erhk erik eril erln)
    (fun ebaf => piece2730 P ebab ebaf ebak ebbc ebcd ebck ebde ebef ebek ebfg ebgh ebhi ebij ebin ebjk eran erbd erbf erbh erbi erbk ercn erdf erdn eren erfh erfi erhk erhl erhn erik eril erjn erkl erln))
theorem piece2760 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhn : P.b 7 13) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdn : P.r 3 13) (eren : P.r 4 13) (erfh : P.r 5 7) (erfi : P.r 5 8) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) : False :=
  fork6_13 P
    (fun ergn => fork11_13 P
    (fun erln => piece2757 P ebab ebak ebbc ebcd ebde ebef ebfg ebhi ebhn ebjk eran erbd erbf erbh erbi erbk ercn erdf erdh erdn eren erfh erfi ergn erhk erhl erik eril erin erkl erln)
    (fun ebln => cybabcdefghnljk P ebab ebak ebbc ebcd ebde ebef ebfg ebgh ebhn ebjk ebjl ebln))
    (fun ebgn => cybabcdefgnhijk P ebab ebak ebbc ebcd ebde ebef ebfg ebgn ebhi ebhn ebij ebjk)
theorem piece2786 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (ebkn : P.b 10 13) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfk : P.r 5 10) (erhk : P.r 7 10) (erhl : P.r 7 11) (erhn : P.r 7 13) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) : False :=
  fork2_13 P
    (fun ercn => fork4_13 P
    (fun eren => piece2784 P ebab ebak ebbc ebcd ebde ebef ebel ebfg ebgh ebhi ebij ebjk ebjl ebkn eran erbd erbf erbh erbi erbk ercn erdf erdh erdn eren erfh erfi erfk erhk erhl erhn erik eril erin erkl)
    (fun eben => cybabcljihgfenk P ebab ebak ebbc ebcl ebef eben ebfg ebgh ebhi ebij ebjl ebkn))
    (fun ebcn => cybakncdefghijl P ebak ebal ebcd ebcn ebde ebef ebfg ebgh ebhi ebij ebjl ebkn)
theorem piece2811 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfn : P.b 5 13) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdn : P.r 3 13) (eren : P.r 4 13) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfk : P.r 5 10) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) : False :=
  fork6_13 P
    (fun ergn => fork9_13 P
    (fun erjn => piece2809 P ebab ebak ebbc ebcd ebde ebef ebfn ebgh ebgl ebhi ebij ebjk eran erbd erbf erbh erbi erbk ercn erdf erdh erdn eren erfh erfi erfk ergn erhk erhl erik eril erin erjn erkl)
    (fun ebjn => cybabcdefnjihgl P ebab ebal ebbc ebcd ebde ebef ebfn ebgh ebgl ebhi ebij ebjn))
    (fun ebgn => cybabcdefnghijk P ebab ebak ebbc ebcd ebde ebef ebfn ebgh ebgn ebhi ebij ebjk)
theorem piece2839 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdj : P.b 3 9) (ebdn : P.b 3 13) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhj : P.b 7 9) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (eren : P.r 4 13) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfn : P.r 5 13) (ergn : P.r 6 13) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) : False :=
  fork11_13 P
    (fun erln => fork6_10 P
    (fun ergk => cyrbdfhlingk P erbd erbk erdf erfh ergk ergn erhl eril erin)
    (fun ebgk => piece2836 P ebab ebak ebbc ebcd ebdj ebdn ebef ebfg ebgh ebgk ebhi ebij ebjk eran erbd erbf erbh erbi erbk ercn erdf erdh eren erfh erfi erfn ergn erhk erhl erik eril erin erkl erln))
    (fun ebln => cybabcdnlefghjk P ebab ebak ebbc ebcd ebdn ebef ebel ebfg ebgh ebhj ebjk ebln)
theorem piece2869 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (eren : P.r 4 13) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfk : P.r 5 10) (erhk : P.r 7 10) (erhl : P.r 7 11) (erhn : P.r 7 13) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) : False :=
  fork6_13 P
    (fun ergn => fork6_10 P
    (fun ergk => cyrbdfhlingk P erbd erbk erdf erfh ergk ergn erhl eril erin)
    (fun ebgk => piece2867 P ebab ebak ebal ebbc ebbn ebcd ebde ebef ebfg ebgh ebgk ebgl ebhi ebij ebjk ebjl eran erbd erbf erbh erbi erbk ercn erdf erdh eren erfh erfi erfk ergn erhk erhl erhn erik eril erin erkl))
    (fun ebgn => cybakjihgnbcdel P ebak ebal ebbc ebbn ebcd ebde ebel ebgh ebgn ebhi ebij ebjk)
theorem piece2960 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbn : P.r 1 13) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfn : P.r 5 13) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erhn : P.r 7 13) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork2_9 P
    (fun ercj => cyrbdfhlkncj P erbd erbj ercj ercn erdf erfh erhl erkl erkn)
    (fun ebcj => fork2_10 P
    (fun erck => cyrbdfhljnck P erbd erbk erck ercn erdf erfh erhl erjl erjn)
    (fun ebck => piece2958 P ebab ebad ebaf ebah ebak ebal ebbc ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebel ebfg ebgh ebgl ebhi ebij ebil ebjk eran erbd erbf erbh erbj erbk erbn erdf erdh erdj erdn erfh erfj erfk erfn erhj erhk erhl erhn erjl erjn erkl erkn))
theorem piece3063 (ebab : P.b 0 1) (ebah : P.b 0 7) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkn : P.b 10 13) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (eren : P.r 4 13) (erfh : P.r 5 7) (erfk : P.r 5 10) (ergn : P.r 6 13) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork2_7 P
    (fun erch => cyrbdfkljnch P erbd erbh erch ercn erdf erfk erjl erjn erkl)
    (fun ebch => fork4_7 P
    (fun ereh => cyrbdfkljneh P erbd erbh erdf ereh eren erfk erjl erjn erkl)
    (fun ebeh => piece3061 P ebab ebah ebbc ebcd ebch ebcl ebde ebef ebeh ebfg ebgh ebgl ebhi ebij ebjk ebkn eran erbd erbf erbj erbk ercn erdf erdh erdk eren erfh ergn erhj erhk erjl erjn erkl erln))
theorem piece3091 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdn : P.r 3 13) (eren : P.r 4 13) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergn : P.r 6 13) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork8_13 P
    (fun erin => fork11_13 P
    (fun erln => piece3089 P ebab ebbc ebcd ebde ebef ebfg ebgh ebhi ebij ebjk ebjn erbd erbf erbh erbj erbk ercn erdf erdh erdn eren erfh erfj ergn erhj erhk erin erjl erkl erkn erln)
    (fun ebln => cybabcdefghijnl P ebab ebal ebbc ebcd ebde ebef ebfg ebgh ebhi ebij ebjn ebln))
    (fun ebin => cybabcdefghinjk P ebab ebak ebbc ebcd ebde ebef ebfg ebgh ebhi ebin ebjk ebjn)
theorem piece3117 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhn : P.b 7 13) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdn : P.r 3 13) (eren : P.r 4 13) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork6_13 P
    (fun ergn => fork8_13 P
    (fun erin => piece3115 P ebab ebak ebbc ebcd ebde ebef ebfg ebgh ebhn ebij ebil ebjk eran erbd erbf erbh erbj erbk ercn erdf erdh erdn eren erfh erfj ergn erhj erhk erhl erin erjl erjn erkl erkn)
    (fun ebin => cybabcdefghnijk P ebab ebak ebbc ebcd ebde ebef ebfg ebgh ebhn ebij ebin ebjk))
    (fun ebgn => cybabcdefgnhijk P ebab ebak ebbc ebcd ebde ebef ebfg ebgn ebhi ebhn ebij ebjk)
theorem piece3147 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfn : P.b 5 13) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork4_13 P
    (fun eren => fork6_13 P
    (fun ergn => piece3145 P ebab ebak ebbc ebcd ebde ebef ebel ebfg ebfn ebgh ebgl ebhi ebij ebjk eran erbd erbf erbh erbj erbk ercn erdf erdh erdn eren erfh erfj ergn erhj erhk erhl erjl erjn erkl erkn)
    (fun ebgn => cybabcdefnghijk P ebab ebak ebbc ebcd ebde ebef ebfn ebgh ebgn ebhi ebij ebjk))
    (fun eben => cybabcdenfghijk P ebab ebak ebbc ebcd ebde eben ebfg ebfn ebgh ebhi ebij ebjk)
theorem piece3175 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdi : P.b 3 8) (ebdn : P.b 3 13) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (eren : P.r 4 13) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfn : P.r 5 13) (ergn : P.r 6 13) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork11_13 P
    (fun erln => fork6_10 P
    (fun ergk => cyrbdfhjlngk P erbd erbk erdf erfh ergk ergn erhj erjl erln)
    (fun ebgk => piece3172 P ebab ebak ebbc ebcd ebdi ebdn ebef ebfg ebgh ebgk ebhi ebij ebik ebjk eran erbd erbf erbh erbj erbk ercn erdf erdh eren erfh erfj erfn ergn erhj erhk erjl erkl erkn erln))
    (fun ebln => cybabcdnlefghik P ebab ebak ebbc ebcd ebdn ebef ebel ebfg ebgh ebhi ebik ebln)
theorem piece3209 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (eren : P.r 4 13) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergn : P.r 6 13) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork8_13 P
    (fun erin => fork4_10 P
    (fun erek => cyrbdfhljnek P erbd erbk erdf erek eren erfh erhl erjl erjn)
    (fun ebek => piece3207 P ebab ebak ebbc ebbn ebcd ebcl ebde ebef ebek ebfg ebgh ebhi ebij ebil ebjk eran erbd erbf erbh erbj erbk ercn erdf erdh eren erfh erfj ergn erhj erhk erhl erin erjl erjn erkl erkn))
    (fun ebin => cybakjinbcdefgl P ebak ebal ebbc ebbn ebcd ebde ebef ebfg ebgl ebij ebin ebjk)
theorem piece3570 (ebab : P.b 0 1) (ebae : P.b 0 4) (ebag : P.b 0 6) (ebai : P.b 0 8) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdj : P.b 3 9) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjn : P.b 9 13) (eran : P.r 0 13) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdg : P.r 3 6) (erdi : P.r 3 8) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (ergi : P.r 6 8) (ergn : P.r 6 13) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erjl : P.r 9 11) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork0_3 P
    (fun erad => cyradbegikln P erad eran erbd erbe ereg ergi erik erkl erln)
    (fun ebad => fork0_9 P
    (fun eraj => cyrajlbdgein P eraj eran erbd erbl erdg ereg erei erin erjl)
    (fun ebaj => piece3568 P ebab ebad ebae ebag ebai ebaj ebal ebbc ebbj ebcd ebcl ebde ebdj ebef ebej ebfg ebfl ebgh ebgj ebhi ebhl ebij ebjk ebjn erbd erbe erbg erbi erbk erbn erdg erdi ereg erei erek ergi ergn erik eril erkl erln))
theorem piece3680 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebae : P.b 0 4) (ebag : P.b 0 6) (ebai : P.b 0 8) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebci : P.b 2 8) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (eran : P.r 0 13) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbn : P.r 1 13) (ercn : P.r 2 13) (erdg : P.r 3 6) (erdi : P.r 3 8) (erdk : P.r 3 10) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (erel : P.r 4 11) (ergi : P.r 6 8) (ergn : P.r 6 13) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork2_6 P
    (fun ercg => cyrbdielkncg P erbd erbg ercg ercn erdi erei erel erkl erkn)
    (fun ebcg => fork2_10 P
    (fun erck => cyrbdgelinck P erbd erbk erck ercn erdg ereg erel eril erin)
    (fun ebck => piece3678 P ebab ebad ebae ebag ebai ebak ebal ebbc ebcd ebcg ebci ebck ebcl ebde ebef ebfg ebfl ebgh ebhi ebhl ebij ebjk ebjl eran erbd erbe erbg erbi erbk erbn ercn erdg erdi erdk ereg erei erek erel ergi ergn erik eril erin erkl erkn))
theorem piece3750 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcg : P.b 2 6) (ebci : P.b 2 8) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbn : P.r 1 13) (ercn : P.r 2 13) (erdg : P.r 3 6) (erdi : P.r 3 8) (erdk : P.r 3 10) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (erel : P.r 4 11) (ergi : P.r 6 8) (ergn : P.r 6 13) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork2_4 P
    (fun erce => cyrbdgiklnce P erbd erbe erce ercn erdg ergi erik erkl erln)
    (fun ebce => fork5_13 P
    (fun erfn => piece3730 P ebab ebak ebal eban ebbc ebcd ebcg ebci ebck ebcl ebef ebfg ebfl ebgh ebhi ebhl ebij ebjk ebjl erbd erbe erbg erbi erbk erbn erdg erdi erdk ereg erei erek erel erfn ergi ergn erik eril erkl erkn erln)
    (fun ebfn => piece3748 P ebab ebak ebal eban ebbc ebce ebcg ebci ebck ebcl ebef ebfg ebfl ebfn ebgh ebhi ebhl ebij ebjk ebjl erbd erbe erbg erbi erbn erdg erdi erdk ereg erei erek erel ergi erik erin erkl erln))
theorem piece3805 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (eran : P.r 0 13) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erdg : P.r 3 6) (erdi : P.r 3 8) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (erfn : P.r 5 13) (ergi : P.r 6 8) (ergn : P.r 6 13) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork7_13 P
    (fun erhn => fork11_13 P
    (fun erln => piece3803 P ebab ebak ebbc ebcd ebde ebef eben ebfg ebgh ebhi ebhl ebij ebjk ebjl eran erbd erbe erbg erbi erbk erdg erdi ereg erei erek erfn ergi ergn erhn erik eril erkl erkn erln)
    (fun ebln => cybabclnefghijk P ebab ebak ebbc ebcl ebef eben ebfg ebgh ebhi ebij ebjk ebln))
    (fun ebhn => cybabcdenhgfljk P ebab ebak ebbc ebcd ebde eben ebfg ebfl ebgh ebhn ebjk ebjl)
theorem piece3827 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdn : P.b 3 13) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdg : P.r 3 6) (erdi : P.r 3 8) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (ergi : P.r 6 8) (ergn : P.r 6 13) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork7_13 P
    (fun erhn => fork9_13 P
    (fun erjn => piece3825 P ebab ebak ebbc ebcd ebde ebdn ebfg ebfl ebgh ebhi ebij ebjk eran erbd erbe erbg erbi erbk ercn erdg erdi ereg erei erek ergi ergn erhn erik eril erjn erkl erkn)
    (fun ebjn => cybabclhgfednjk P ebab ebak ebbc ebcl ebde ebdn ebef ebfg ebgh ebhl ebjk ebjn))
    (fun ebhn => cybabclfednhijk P ebab ebak ebbc ebcl ebde ebdn ebef ebfl ebhi ebhn ebij ebjk)
theorem piece3854 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkn : P.b 10 13) (eran : P.r 0 13) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdg : P.r 3 6) (erdi : P.r 3 8) (ereg : P.r 4 6) (erei : P.r 4 8) (erel : P.r 4 11) (eren : P.r 4 13) (erfn : P.r 5 13) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergn : P.r 6 13) (erhn : P.r 7 13) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erjn : P.r 9 13) (erkl : P.r 10 11) : False :=
  fork5_10 P
    (fun erfk => cyrbdgelinfk P erbd erbk erdg ereg erel erfk erfn eril erin)
    (fun ebfk => fork2_8 P
    (fun erci => cyrbdgklenci P erbd erbi erci ercn erdg erel eren ergk erkl)
    (fun ebci => piece3852 P ebab ebak ebbc ebcd ebci ebde ebef ebfg ebfk ebgh ebhi ebhl ebij ebjk ebkn eran erbd erbe erbg erbi ercn erdg erdi ereg erei erel eren erfn ergi ergk ergn erhn erik eril erin erjn erkl))
theorem piece3884 (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebdj : P.b 3 9) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebin : P.b 8 13) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdg : P.r 3 6) (erdi : P.r 3 8) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (erfn : P.r 5 13) (ergi : P.r 6 8) (ergn : P.r 6 13) (erhn : P.r 7 13) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  fork11_13 P
    (fun erln => fork5_10 P
    (fun erfk => cyrbdgeilnfk P erbd erbk erdg ereg erei erfk erfn eril erln)
    (fun ebfk => piece3881 P ebab ebbc ebde ebef ebfg ebfk ebgh ebhi ebij ebin ebjk eran erbd erbe erbg erbi erbk ercn erdg erdi ereg erei erek erfn ergi ergn erhn erik eril erkl erln))
    (fun ebln => cybabcdjefghinl P ebab ebal ebbc ebcd ebdj ebef ebej ebfg ebgh ebhi ebin ebln)
theorem piece3917 (ebab : P.b 0 1) (ebbc : P.b 1 2) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfk : P.b 5 10) (ebgh : P.b 6 7) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdg : P.r 3 6) (erdi : P.r 3 8) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (eren : P.r 4 13) (erfn : P.r 5 13) (ergi : P.r 6 8) (erhn : P.r 7 13) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork7_10 P
    (fun erhk => cyrbdgeilnhk P erbd erbk erdg ereg erei erhk erhn eril erln)
    (fun ebhk => fork2_10 P
    (fun erck => cyrbdgeilnck P erbd erbk erck ercn erdg ereg erei eril erln)
    (fun ebck => piece3915 P ebab ebbc ebck ebde ebef ebfk ebgh ebgn ebhi ebhk ebij ebjk eran erbd erbe erbg erbi ercn erdg erdi ereg erei erek eren erfn ergi erhn erik erkl erln))
theorem piece3956 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfk : P.b 5 10) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (eran : P.r 0 13) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdg : P.r 3 6) (erdi : P.r 3 8) (erdl : P.r 3 11) (erdn : P.r 3 13) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (erel : P.r 4 11) (eren : P.r 4 13) (erfn : P.r 5 13) (ergi : P.r 6 8) (ergk : P.r 6 10) (erhn : P.r 7 13) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  fork2_10 P
    (fun erck => cyrbdgilenck P erbd erbk erck ercn erdg erel eren ergi eril)
    (fun ebck => fork5_8 P
    (fun erfi => cyrbdgklenfi P erbd erbi erdg erel eren erfi erfn ergk erkl)
    (fun ebfi => piece3954 P ebab ebak ebal ebbc ebbn ebcd ebck ebcl ebde ebef ebfg ebfi ebfk ebgh ebhi ebhk ebij ebjk ebjl eran erbd erbe erbg erbi ercn erdg erdi erdl erdn ereg erei erek eren erfn ergi erhn erik erkl))
theorem piece4251 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebae : P.b 0 4) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork2_13 P
    (fun ercn => piece4247 P ebab ebad ebae ebaf ebah ebaj ebal ebbc ebbe ebcd ebcl ebde ebeh ebej eben ebfg ebgh ebgl ebhi ebij ebil ebjk erbd erbf erbh erbj erbk erbn ercn erdf erdh erdj erdk erfh erfj erfk erhj erhk erjl erkl erkn erln)
    (fun ebcn => fork1_12 P
    (fun erbm => piece291 P ebab ebaf ebbc ebcn ebde ebej ebfg ebgh ebhi ebij erbd erbf erbm erdf erdk erfh erhj erjl erkl erkn erln)
    (fun ebbm => piece4249 P ebab ebad ebaf ebah ebbe ebbm ebcd ebcl ebcn ebef ebej ebfg ebgh ebgl ebhi ebij erbd erbf erfh erhj erjl erkl erkn))
end WildCycles.Ring.G11
