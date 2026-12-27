import Check11L07P00
import Check11L08P00
import Check11L10P00
import Check11L11P00
import Check11L12P00
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Ring.G11
variable (P : Panel 11)
theorem piece1541 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdn : P.r 3 13) (erfj : P.r 5 9) (ergl : P.r 6 11) (erhk : P.r 7 10) (erhn : P.r 7 13) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork1_6 P
    (fun erbg => cyrbgldfjnhk P erbg erbk erdf erdl erfj ergl erhk erhn erjn)
    (fun ebbg => fork5_10 P
    (fun erfk => piece1538 P ebab ebak ebbc ebbg ebcd ebcl ebde ebef ebel ebfg ebgh ebgn ebhi ebij ebil ebjk erbd erbf erbh erbj erbk erbl erbn erdf erdh erdk erdn erfj erfk ergl erhk erjl erjn erkl erkn erln)
    (fun ebfk => cybabghijkfedcl P ebab ebal ebbg ebcd ebcl ebde ebef ebfk ebgh ebhi ebij ebjk))
theorem piece1677 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdl : P.r 3 11) (erdn : P.r 3 13) (erfi : P.r 5 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (erjl : P.r 9 11) (erkl : P.r 10 11) : False :=
  fork6_13 P
    (fun ergn => fork8_13 P
    (fun erin => piece1674 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebhi ebhl ebij ebjk ebjn erbd erbf erbg erbi erbk erbl erbn erdf erdg erdl erdn erfi ergk ergl ergn erin erjl erkl)
    (fun ebin => cybabcdefghinjk P ebab ebak ebbc ebcd ebde ebef ebfg ebgh ebhi ebin ebjk ebjn))
    (fun ebgn => cybabcdefgnjihl P ebab ebal ebbc ebcd ebde ebef ebfg ebgn ebhi ebhl ebij ebjn)
theorem piece2054 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdi : P.r 3 8) (erdk : P.r 3 10) (erdl : P.r 3 11) (erfi : P.r 5 8) (erfk : P.r 5 10) (erfl : P.r 5 11) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  fork1_13 P
    (fun erbn => fork3_13 P
    (fun erdn => piece1989 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebhi ebhl ebij ebjk ebjl erbd erbf erbg erbi erbk erbl erbn erdf erdg erdi erdk erdl erdn erfi erfk erfl ergi ergk ergl erik eril erkl)
    (fun ebdn => piece2024 P ebab ebak ebal ebbc ebcd ebcl ebde ebdn ebef ebel ebfg ebgh ebhi ebhl ebij ebjk ebjl erbd erbf erbg erbi erbk erbl erdf erdg erdi erfi erfk ergi ergk ergl erik eril erkl))
    (fun ebbn => fork5_13 P
    (fun erfn => piece2052 P ebab ebak ebal ebbc ebbn ebcd ebcl ebde ebef ebel ebfg ebgh ebhi ebij ebjk ebjl erbd erbf erbg erbi erbk erdf erdg erdi erfi erfk erfl erfn ergi ergk ergl erik eril erkl)
    (fun ebfn => cybabnfedclhijk P ebab ebak ebbn ebcd ebcl ebde ebef ebfn ebhi ebhl ebij ebjk))
theorem piece2153 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfn : P.r 5 13) (erhl : P.r 7 11) (eril : P.r 8 11) (erin : P.r 8 13) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork0_7 P
    (fun erah => cyrahbdfklin P erah eran erbd erbh erdf erfk eril erin erkl)
    (fun ebah => fork3_9 P
    (fun erdj => cyrbdjlinkfh P erbd erbh erdj erfh erfk eril erin erjl erkn)
    (fun ebdj => piece2151 P ebab ebad ebaf ebah ebai ebaj ebak ebal ebbc ebcd ebcl ebde ebdj ebef ebel ebfg ebgh ebgl ebhi ebij ebjk erbd erbf erbh erbk erbl erbn erdf erdh erdk erdn erfh erfk erfl erfn erhl eril erin erjl erkl erkn))
theorem piece2791 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfk : P.r 5 10) (erfn : P.r 5 13) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  fork10_13 P
    (fun erkn => piece2768 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebgl ebhi ebij ebjk ebjl erbd erbf erbh erbi erbk erbl erbn erdf erdh erdi erdk erdl erdn erfh erfi erfn erhk erhl erik eril erkl erkn)
    (fun ebkn => fork7_13 P
    (fun erhn => piece2789 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebgl ebhi ebij ebjk ebjl ebkn erbd erbf erbh erbi erbk erdf erdh erdn erfh erfi erfk erhk erhl erhn erik eril erkl)
    (fun ebhn => cybabcdefghnkjl P ebab ebal ebbc ebcd ebde ebef ebfg ebgh ebhn ebjk ebjl ebkn))
theorem piece3128 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfn : P.r 5 13) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erjl : P.r 9 11) (erkl : P.r 10 11) : False :=
  fork7_13 P
    (fun erhn => piece3098 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebgl ebhi ebij ebil ebjk erbd erbf erbh erbj erbk erbn erdf erdh erdj erdk erdl erdn erfh erfj erfk erfn erhj erhk erhl erhn erjl erkl)
    (fun ebhn => fork9_13 P
    (fun erjn => piece3125 P ebab ebak ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebgl ebhi ebhn ebij ebil ebjk erbd erbf erbh erbj erbk erdf erdh erdn erfh erfj erhj erhk erhl erjl erjn erkl)
    (fun ebjn => cybabcdefghnjil P ebab ebal ebbc ebcd ebde ebef ebfg ebgh ebhn ebij ebil ebjn))
theorem piece3624 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdg : P.r 3 6) (erdi : P.r 3 8) (erdl : P.r 3 11) (ereg : P.r 4 6) (erek : P.r 4 10) (erel : P.r 4 11) (ergi : P.r 6 8) (ergl : P.r 6 11) (ergn : P.r 6 13) (eril : P.r 8 11) (erjl : P.r 9 11) (erkl : P.r 10 11) : False :=
  fork3_13 P
    (fun erdn => fork8_13 P
    (fun erin => piece3621 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebfg ebfl ebgh ebhi ebhl ebij ebjk ebjn erbd erbe erbg erbi erbk erbl erbn erdg erdi erdl erdn ereg erek erel ergi ergl ergn eril erin erjl erkl)
    (fun ebin => cybabcdefghinjk P ebab ebak ebbc ebcd ebde ebef ebfg ebgh ebhi ebin ebjk ebjn))
    (fun ebdn => cybabclhgfednjk P ebab ebak ebbc ebcl ebde ebdn ebef ebfg ebgh ebhl ebjk ebjn)
theorem piece3965 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (erdg : P.r 3 6) (erdi : P.r 3 8) (erdk : P.r 3 10) (erdl : P.r 3 11) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (erel : P.r 4 11) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  fork1_13 P
    (fun erbn => fork6_13 P
    (fun ergn => piece3898 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebfg ebfl ebgh ebhi ebhl ebij ebjk ebjl erbd erbe erbg erbi erbk erbl erbn erdg erdi erdk erdl ereg erei erek erel ergi ergk ergl ergn erik eril erkl)
    (fun ebgn => piece3933 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebfg ebfl ebgh ebgn ebhi ebhl ebij ebjk erbd erbe erbg erbi erbk erbl erdg erdi ereg erei erek erel ergi erik eril erkl))
    (fun ebbn => piece3964 P ebab ebak ebal ebbc ebbn ebcd ebcl ebde ebef ebfg ebfl ebgh ebhi ebhl ebij ebjk ebjl erbd erbe erbg erbi erbk erdg erdi erdl ereg erei erek erel ergi ergk erik eril erkl)
theorem piece4296 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erdn : P.r 3 13) (erel : P.r 4 11) (erfh : P.r 5 7) (erfk : P.r 5 10) (erfn : P.r 5 13) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork11_13 P
    (fun erln => fork4_7 P
    (fun ereh => cyrbdjnfkleh P erbd erbh erdj ereh erel erfk erfn erjn erkl)
    (fun ebeh => piece4294 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebeh eben ebfg ebgh ebgl ebhi ebij ebil ebjk erbd erbf erbh erbj erbk erbl erbn erdh erdj erdl erdn erel erfh erfk erhj erhk erjl erjn erkl erkn erln))
    (fun ebln => cybabcdenlghijk P ebab ebak ebbc ebcd ebde eben ebgh ebgl ebhi ebij ebjk ebln)
end WildCycles.Ring.G11
