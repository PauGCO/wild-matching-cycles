import Check11L05P00
import Check11L07P00
import Check11L08P00
import Check11L09P00
import Check11L10P00
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Ring.G11
variable (P : Panel 11)
theorem piece1534 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork3_6 P
    (fun erdg => cyrbfhjnkdgl P erbf erbl erdg erdk erfh ergl erhj erjn erkn)
    (fun ebdg => fork6_10 P
    (fun ergk => cyrbdfhjnlgk P erbd erbk erdf erfh ergk ergl erhj erjn erln)
    (fun ebgk => piece1532 P ebab ebak ebbc ebbg ebcd ebcl ebde ebdg ebef ebel ebfg ebgh ebgk ebgn ebhi ebij ebil ebjk erbd erbf erbh erbj erbk erbl erbn erdf erdh erdk erdn erfh erfj erfk ergl erhj erhk erjl erjn erkl erkn erln))
theorem piece1671 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdl : P.r 3 11) (erdn : P.r 3 13) (erfi : P.r 5 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (ergn : P.r 6 13) (erin : P.r 8 13) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork1_9 P
    (fun erbj => cyrbjldfingk P erbj erbk erdf erdl erfi ergk ergn erin erjl)
    (fun ebbj => fork5_10 P
    (fun erfk => piece1668 P ebab ebak ebal ebbc ebbj ebcd ebcl ebde ebef ebel ebfg ebgh ebhi ebhl ebij ebjk ebjn erbd erbf erbg erbi erbk erbl erbn erdf erdg erdl erdn erfi erfk ergk ergl ergn erjl erkl erkn erln)
    (fun ebfk => cybakfghijbcdel P ebak ebal ebbc ebbj ebcd ebde ebel ebfg ebfk ebgh ebhi ebij))
theorem piece1927 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdi : P.r 3 8) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdn : P.r 3 13) (erfi : P.r 5 8) (erfk : P.r 5 10) (erfl : P.r 5 11) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork6_13 P
    (fun ergn => piece1900 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebhi ebhl ebij ebjk ebjl erbd erbf erbg erbi erbk erbl erbn erdf erdg erdi erdk erdl erdn erfi erfk erfl ergi ergk ergl ergn erik eril erin erkl erkn)
    (fun ebgn => fork0_13 P
    (fun eran => piece1924 P ebab ebak ebbc ebcd ebde ebef ebel ebfg ebgh ebgn ebhi ebhl ebij ebjk eran erbd erbf erbg erbi erbk erdf erdg erdn erfi erfk ergi ergk ergl erik erkl)
    (fun eban => cybakjihlcdefgn P ebak eban ebcd ebcl ebde ebef ebfg ebgn ebhi ebhl ebij ebjk))
theorem piece2024 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdn : P.b 3 13) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdi : P.r 3 8) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  fork6_13 P
    (fun ergn => fork0_13 P
    (fun eran => piece2022 P ebab ebak ebal ebbc ebcd ebcl ebde ebdn ebef ebel ebfg ebgh ebhi ebhl ebij ebjk ebjl eran erbd erbf erbg erbi erbk erbl erdf erdg erdi erfi erfk ergi ergk ergl ergn erik eril erkl)
    (fun eban => cybakjihgfelcdn P ebak eban ebcd ebcl ebdn ebef ebel ebfg ebgh ebhi ebij ebjk))
    (fun ebgn => cybabclednghijk P ebab ebak ebbc ebcl ebde ebdn ebel ebgh ebgn ebhi ebij ebjk)
theorem piece2148 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdj : P.b 3 9) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdk : P.r 3 10) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfn : P.r 5 13) (erhk : P.r 7 10) (erhl : P.r 7 11) (eril : P.r 8 11) (erin : P.r 8 13) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork9_13 P
    (fun erjn => cyrbfhkdinjl P erbf erbl erdi erdk erfh erhk erin erjl erjn)
    (fun ebjn => fork11_13 P
    (fun erln => piece2145 P ebab ebad ebaf ebah ebai ebaj ebak ebal ebbc ebcd ebcl ebde ebdj ebef ebel ebfg ebgh ebgl ebhi ebij ebjk ebjn erbd erbf erbh erbk erbl erbn erdf erdh erdi erdn erfh erfk erfl erfn erhk erhl eril erin erjl erkl erkn erln)
    (fun ebln => cybabcdjnlefghi P ebab ebai ebbc ebcd ebdj ebef ebel ebfg ebgh ebhi ebjn ebln))
theorem piece2224 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebin : P.b 8 13) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbk : P.r 1 10) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erdl : P.r 3 11) (erfh : P.r 5 7) (erfk : P.r 5 10) (eril : P.r 8 11) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork0_3 P
    (fun erad => cyradbhfkljn P erad eran erbd erbh erfh erfk erjl erjn erkl)
    (fun ebad => fork0_7 P
    (fun erah => cyrahbdfkljn P erah eran erbd erbh erdf erfk erjl erjn erkl)
    (fun ebah => piece2222 P ebab ebad ebaf ebah ebaj ebak ebal ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebgl ebhi ebij ebin ebjk erbd erbf erbh erbk erbl erdf erdh erdk erdl erfh erfk eril erjl erjn erkl erkn erln))
theorem piece2409 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfn : P.r 5 13) (erhl : P.r 7 11) (erhn : P.r 7 13) (eril : P.r 8 11) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork2_13 P
    (fun ercn => fork2_9 P
    (fun ercj => cyrbdhfkljcn P erbd erbn ercj ercn erdh erfh erfk erjl erkl)
    (fun ebcj => piece2300 P ebab ebak ebal eban ebbc ebcd ebcj ebcl ebde ebef ebel ebfg ebgh ebgl ebhi ebij ebjk erbd erbf erbh erbk erbl erbn ercn erdf erdh erdk erfh erfk erfn erhl erhn eril erjl erkl erkn erln))
    (fun ebcn => piece2408 P ebab ebak ebal eban ebbc ebcd ebcl ebcn ebde ebef ebel ebfg ebgh ebgl ebhi ebij ebjk erbd erbf erbh erbk erbl erbn erdf erdh erdk erdl erdn erfh erfk erfl erfn erhl erhn eril erjl erkl erkn erln)
theorem piece2708 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfn : P.r 5 13) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork0_13 P
    (fun eran => fork0_5 P
    (fun eraf => cyrafdhkilbn P eraf eran erbl erbn erdf erdh erhk erik eril)
    (fun ebaf => piece2590 P ebab ebaf ebak ebal ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebgl ebhi ebij ebjk ebjl eran erbd erbf erbh erbi erbk erbl erbn erdf erdh erdi erdl erdn erfh erfi erfn erhk erhl erik eril erin erkl erkn))
    (fun eban => fork11_13 P
    (fun erln => piece2706 P ebab ebak ebal eban ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebgl ebij ebjk ebjl erbd erbf erbh erbi erbk erbl erbn erdf erdh erdk erdl erdn erfh erfi erfn erhk erhl erik eril erin erkl erkn erln)
    (fun ebln => cybabcdefghijln P ebab eban ebbc ebcd ebde ebef ebfg ebgh ebhi ebij ebjl ebln))
theorem piece3039 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfn : P.r 5 13) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erhn : P.r 7 13) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork0_13 P
    (fun eran => piece2981 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebgl ebhi ebij ebil ebjk eran erbd erbf erbh erbj erbk erbn erdf erdh erdj erdl erdn erfh erfj erfk erfn erhj erhk erhl erhn erjl erjn erkl erkn)
    (fun eban => fork11_13 P
    (fun erln => piece3037 P ebab ebak ebal eban ebbc ebcd ebcl ebde ebef ebfg ebgh ebgl ebhi ebij ebil erbd erbf erbh erbj erbk erbn erdf erdh erdj erdk erdn erfh erfj erhj erhk erhn erjl erkl erkn erln)
    (fun ebln => cybakjihgfedcln P ebak eban ebcd ebcl ebde ebef ebfg ebgh ebhi ebij ebjk ebln))
theorem piece3187 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdn : P.b 3 13) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdh : P.r 3 7) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erjl : P.r 9 11) (erkl : P.r 10 11) : False :=
  fork9_13 P
    (fun erjn => fork10_13 P
    (fun erkn => piece3184 P ebab ebak ebbc ebcd ebcl ebde ebdn ebef ebel ebfg ebgh ebgl ebhi ebij ebil ebjk erbd erbf erbh erbj erbk erdf erdh erfh erfj erhj erhk erhl erjl erjn erkl erkn)
    (fun ebkn => cybabclihgfednk P ebab ebak ebbc ebcl ebde ebdn ebef ebfg ebgh ebhi ebil ebkn))
    (fun ebjn => cybabcdnjihgfel P ebab ebal ebbc ebcd ebdn ebef ebel ebfg ebgh ebhi ebij ebjn)
theorem piece3619 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdg : P.r 3 6) (erdi : P.r 3 8) (erdl : P.r 3 11) (erdn : P.r 3 13) (ereg : P.r 4 6) (erek : P.r 4 10) (erel : P.r 4 11) (ergi : P.r 6 8) (ergl : P.r 6 11) (ergn : P.r 6 13) (eril : P.r 8 11) (erin : P.r 8 13) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork1_9 P
    (fun erbj => cyrbinkegdlj P erbi erbj erdg erdl ereg erek erin erjl erkn)
    (fun ebbj => fork8_10 P
    (fun erik => piece3617 P ebab ebak ebal ebbc ebbj ebcd ebcl ebde ebef ebfg ebfl ebgh ebhi ebhl ebij ebjk ebjn erbd erbe erbg erbi erbk erbl erbn erdg erdi erdl erdn ereg erek erel ergi ergl ergn erik eril erin erjl erkl erkn erln)
    (fun ebik => cybakijbcdefghl P ebak ebal ebbc ebbj ebcd ebde ebef ebfg ebgh ebhl ebij ebik))
theorem piece3831 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdg : P.r 3 6) (erdi : P.r 3 8) (erdk : P.r 3 10) (erdl : P.r 3 11) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (erel : P.r 4 11) (ergi : P.r 6 8) (ergl : P.r 6 11) (ergn : P.r 6 13) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork3_13 P
    (fun erdn => fork4_13 P
    (fun eren => piece3788 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebfg ebfl ebgh ebhi ebhl ebij ebjk ebjl erbd erbe erbg erbi erbk erbl erbn erdg erdi erdk erdl erdn ereg erei erek erel eren ergi ergl ergn erik eril erin erkl erkn)
    (fun eben => piece3808 P ebab ebak ebbc ebcd ebcl ebde ebef eben ebfg ebfl ebgh ebhi ebhl ebij ebjk ebjl erbd erbe erbg erbi erbk erdg erdi ereg erei erek ergi ergn erik eril erkl erkn))
    (fun ebdn => piece3830 P ebab ebak ebbc ebcd ebcl ebde ebdn ebef ebfg ebfl ebgh ebhi ebhl ebij ebjk ebjl erbd erbe erbg erbi erbk erdg erdi ereg erei erek ergi ergn erik eril erkl erkn)
theorem piece3897 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebin : P.b 8 13) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erdg : P.r 3 6) (erdi : P.r 3 8) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (erel : P.r 4 11) (ergi : P.r 6 8) (ergl : P.r 6 11) (ergn : P.r 6 13) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  fork4_13 P
    (fun eren => fork0_13 P
    (fun eran => piece3895 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebfg ebfl ebgh ebhi ebhl ebij ebin ebjk ebjl eran erbd erbe erbg erbi erbk erdg erdi ereg erei erek erel eren ergi ergl ergn erik eril erkl)
    (fun eban => cybakjlcdefghin P ebak eban ebcd ebcl ebde ebef ebfg ebgh ebhi ebin ebjk ebjl))
    (fun eben => cybabclhgfenijk P ebab ebak ebbc ebcl ebef eben ebfg ebgh ebhl ebij ebin ebjk)
theorem piece3931 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (erdg : P.r 3 6) (erdi : P.r 3 8) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (erel : P.r 4 11) (eren : P.r 4 13) (ergi : P.r 6 8) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  fork2_13 P
    (fun ercn => fork5_13 P
    (fun erfn => piece3928 P ebab ebak ebal ebbc ebcd ebde ebef ebfg ebfl ebgh ebgn ebhi ebhl ebij ebjk eran erbd erbe erbg erbi erbk erbl ercn erdg erdi ereg erei erek erel eren erfn ergi erik eril erkl)
    (fun ebfn => cybabcdefnghijk P ebab ebak ebbc ebcd ebde ebef ebfn ebgh ebgn ebhi ebij ebjk))
    (fun ebcn => cybakjihgncdefl P ebak ebal ebcd ebcn ebde ebef ebfl ebgh ebgn ebhi ebij ebjk)
theorem piece4290 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdn : P.r 3 13) (erel : P.r 4 11) (erfh : P.r 5 7) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork5_9 P
    (fun erfj => fork1_4 P
    (fun erbe => cyrbeldfhjnk P erbe erbk erdf erdl erel erfh erhj erjn erkn)
    (fun ebbe => piece4287 P ebab ebak ebal ebbc ebbe ebcd ebcl ebde ebef ebeh eben ebfg ebgh ebgl ebhi ebij ebil ebjk erbd erbf erbh erbj erbk erbl erbn erdf erdh erdj erdk erdn erel erfh erfj erfk erhj erhk erjl erjn erkl erkn erln))
    (fun ebfj => cybabcdehilgfjk P ebab ebak ebbc ebcd ebde ebeh ebfg ebfj ebgl ebhi ebil ebjk)
end WildCycles.Ring.G11
