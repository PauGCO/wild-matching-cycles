import Check11L07P00
import Check11L08P00
import Check11L09P00
import Check11L11P00
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Ring.G11
variable (P : Panel 11)
theorem piece1538 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erdn : P.r 3 13) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergl : P.r 6 11) (erhk : P.r 7 10) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork5_7 P
    (fun erfh => fork7_9 P
    (fun erhj => piece1534 P ebab ebak ebbc ebbg ebcd ebcl ebde ebef ebel ebfg ebgh ebgn ebhi ebij ebil ebjk erbd erbf erbh erbj erbk erbl erbn erdf erdh erdk erdn erfh erfj erfk ergl erhj erhk erjl erjn erkl erkn erln)
    (fun ebhj => cybabgfedclihjk P ebab ebak ebbg ebcd ebcl ebde ebef ebfg ebhi ebhj ebil ebjk))
    (fun ebfh => cybabghfedclijk P ebab ebak ebbg ebcd ebcl ebde ebef ebfh ebgh ebij ebil ebjk)
theorem piece1674 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdl : P.r 3 11) (erdn : P.r 3 13) (erfi : P.r 5 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (ergn : P.r 6 13) (erin : P.r 8 13) (erjl : P.r 9 11) (erkl : P.r 10 11) : False :=
  fork10_13 P
    (fun erkn => fork11_13 P
    (fun erln => piece1671 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebhi ebhl ebij ebjk ebjn erbd erbf erbg erbi erbk erbl erbn erdf erdg erdl erdn erfi ergk ergl ergn erin erjl erkl erkn erln)
    (fun ebln => cybabcdefghijnl P ebab ebal ebbc ebcd ebde ebef ebfg ebgh ebhi ebij ebjn ebln))
    (fun ebkn => cybabcdefghijnk P ebab ebak ebbc ebcd ebde ebef ebfg ebgh ebhi ebij ebjn ebkn)
theorem piece1989 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdi : P.r 3 8) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdn : P.r 3 13) (erfi : P.r 5 8) (erfk : P.r 5 10) (erfl : P.r 5 11) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  fork8_13 P
    (fun erin => fork10_13 P
    (fun erkn => piece1927 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebhi ebhl ebij ebjk ebjl erbd erbf erbg erbi erbk erbl erbn erdf erdg erdi erdk erdl erdn erfi erfk erfl ergi ergk ergl erik eril erin erkl erkn)
    (fun ebkn => piece1953 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebhi ebij ebjk ebjl ebkn erbd erbf erbg erbi erbk erdf erdg erdn erfi erfk ergi ergk ergl erik eril erin erkl))
    (fun ebin => fork6_13 P
    (fun ergn => piece1986 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebhi ebhl ebij ebin ebjk ebjl erbd erbf erbg erbi erbk erdf erdg erdi erdn erfi erfk ergi ergk ergl ergn erik eril erkl)
    (fun ebgn => cybabcdelhgnijk P ebab ebak ebbc ebcd ebde ebel ebgh ebgn ebhl ebij ebin ebjk))
theorem piece2151 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdj : P.b 3 9) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfn : P.r 5 13) (erhl : P.r 7 11) (eril : P.r 8 11) (erin : P.r 8 13) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork7_10 P
    (fun erhk => fork3_8 P
    (fun erdi => piece2148 P ebab ebad ebaf ebah ebai ebaj ebak ebal ebbc ebcd ebcl ebde ebdj ebef ebel ebfg ebgh ebgl ebhi ebij ebjk erbd erbf erbh erbk erbl erbn erdf erdh erdi erdk erdn erfh erfk erfl erfn erhk erhl eril erin erjl erkl erkn)
    (fun ebdi => cybabclefghidjk P ebab ebak ebbc ebcl ebdi ebdj ebef ebel ebfg ebgh ebhi ebjk))
    (fun ebhk => cybabclgfedjihk P ebab ebak ebbc ebcl ebde ebdj ebef ebfg ebgl ebhi ebhk ebij)
theorem piece2227 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebin : P.b 8 13) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbk : P.r 1 10) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erdl : P.r 3 11) (erfh : P.r 5 7) (erfk : P.r 5 10) (eril : P.r 8 11) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork11_13 P
    (fun erln => fork0_5 P
    (fun eraf => cyrafbhdkljn P eraf eran erbf erbh erdh erdk erjl erjn erkl)
    (fun ebaf => piece2224 P ebab ebaf ebaj ebak ebal ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebgl ebhi ebij ebin ebjk eran erbd erbf erbh erbk erbl erdf erdh erdk erdl erfh erfk eril erjl erjn erkl erkn erln))
    (fun ebln => cybabcdefglnijk P ebab ebak ebbc ebcd ebde ebef ebfg ebgl ebij ebin ebjk ebln)
theorem piece2768 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfn : P.r 5 13) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork7_13 P
    (fun erhn => fork8_13 P
    (fun erin => piece2708 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebgl ebhi ebij ebjk ebjl erbd erbf erbh erbi erbk erbl erbn erdf erdh erdi erdk erdl erdn erfh erfi erfn erhk erhl erik eril erin erkl erkn)
    (fun ebin => piece2739 P ebab ebak ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebgl ebhi ebij ebin ebjk ebjl erbd erbf erbh erbi erbk erdf erdh erdn erfh erfi erhk erhl erhn erik eril erkl))
    (fun ebhn => piece2767 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebfg ebgh ebgl ebhi ebhn ebij ebjk ebjl erbd erbf erbh erbi erbk erdf erdh erdn erfh erfi erhk erhl erik eril erkl)
theorem piece3098 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfn : P.r 5 13) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erhn : P.r 7 13) (erjl : P.r 9 11) (erkl : P.r 10 11) : False :=
  fork9_13 P
    (fun erjn => fork10_13 P
    (fun erkn => piece3039 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebgl ebhi ebij ebil ebjk erbd erbf erbh erbj erbk erbn erdf erdh erdj erdk erdl erdn erfh erfj erfk erfn erhj erhk erhl erhn erjl erjn erkl erkn)
    (fun ebkn => piece3072 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebgl ebhi ebij ebil ebjk ebkn erbd erbf erbh erbj erbk erdf erdh erdk erfh erfk erhj erhk erjl erjn erkl))
    (fun ebjn => piece3097 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebhi ebij ebil ebjk ebjn erbd erbf erbh erbj erbk erdf erdh erdn erfh erfj erhj erhk erjl erkl)
theorem piece3621 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdg : P.r 3 6) (erdi : P.r 3 8) (erdl : P.r 3 11) (erdn : P.r 3 13) (ereg : P.r 4 6) (erek : P.r 4 10) (erel : P.r 4 11) (ergi : P.r 6 8) (ergl : P.r 6 11) (ergn : P.r 6 13) (eril : P.r 8 11) (erin : P.r 8 13) (erjl : P.r 9 11) (erkl : P.r 10 11) : False :=
  fork10_13 P
    (fun erkn => fork11_13 P
    (fun erln => piece3619 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebfg ebfl ebgh ebhi ebhl ebij ebjk ebjn erbd erbe erbg erbi erbk erbl erbn erdg erdi erdl erdn ereg erek erel ergi ergl ergn eril erin erjl erkl erkn erln)
    (fun ebln => cybabcdefghijnl P ebab ebal ebbc ebcd ebde ebef ebfg ebgh ebhi ebij ebjn ebln))
    (fun ebkn => cybabcdefghijnk P ebab ebak ebbc ebcd ebde ebef ebfg ebgh ebhi ebij ebjn ebkn)
theorem piece3898 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdg : P.r 3 6) (erdi : P.r 3 8) (erdk : P.r 3 10) (erdl : P.r 3 11) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (erel : P.r 4 11) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (ergn : P.r 6 13) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  fork8_13 P
    (fun erin => fork10_13 P
    (fun erkn => piece3831 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebfg ebfl ebgh ebhi ebhl ebij ebjk ebjl erbd erbe erbg erbi erbk erbl erbn erdg erdi erdk erdl ereg erei erek erel ergi ergl ergn erik eril erin erkl erkn)
    (fun ebkn => piece3862 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebfg ebfl ebgh ebhi ebhl ebij ebjk ebjl ebkn erbd erbe erbg erbi erbk erdg erdi ereg erei erel ergi ergk ergn erik eril erin erkl))
    (fun ebin => piece3897 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebfg ebfl ebgh ebhi ebhl ebij ebin ebjk ebjl erbd erbe erbg erbi erbk erdg erdi ereg erei erek erel ergi ergl ergn erik eril erkl)
theorem piece3933 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (erdg : P.r 3 6) (erdi : P.r 3 8) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (erel : P.r 4 11) (ergi : P.r 6 8) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  fork4_13 P
    (fun eren => fork0_13 P
    (fun eran => piece3931 P ebab ebak ebal ebbc ebcd ebde ebef ebfg ebfl ebgh ebgn ebhi ebhl ebij ebjk eran erbd erbe erbg erbi erbk erbl erdg erdi ereg erei erek erel eren ergi erik eril erkl)
    (fun eban => cybakjihlcdefgn P ebak eban ebcd ebcl ebde ebef ebfg ebgn ebhi ebhl ebij ebjk))
    (fun eben => cybabclfenghijk P ebab ebak ebbc ebcl ebef eben ebfl ebgh ebgn ebhi ebij ebjk)
theorem piece4294 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdn : P.r 3 13) (erel : P.r 4 11) (erfh : P.r 5 7) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork3_10 P
    (fun erdk => fork3_5 P
    (fun erdf => piece4290 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebeh eben ebfg ebgh ebgl ebhi ebij ebil ebjk erbd erbf erbh erbj erbk erbl erbn erdf erdh erdj erdk erdl erdn erel erfh erfk erhj erhk erjl erjn erkl erkn erln)
    (fun ebdf => cybabcdfehglijk P ebab ebak ebbc ebcd ebdf ebef ebeh ebgh ebgl ebij ebil ebjk))
    (fun ebdk => cybabcdkjihefgl P ebab ebal ebbc ebcd ebdk ebef ebeh ebfg ebgl ebhi ebij ebjk)
end WildCycles.Ring.G11
