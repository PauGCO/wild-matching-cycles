import Check11L00P00
import Check11L08P00
import Check11L09P00
import Check11L12P00
import Check11L14P00
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Ring.G11
variable (P : Panel 11)
theorem piece1548 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdn : P.r 3 13) (erfj : P.r 5 9) (ergl : P.r 6 11) (erhk : P.r 7 10) (erjl : P.r 9 11) (erkl : P.r 10 11) : False :=
  fork7_13 P
    (fun erhn => fork9_13 P
    (fun erjn => piece1545 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebgn ebhi ebij ebil ebjk erbd erbf erbh erbj erbk erbl erbn erdf erdh erdk erdl erdn erfj ergl erhk erhn erjl erjn erkl)
    (fun ebjn => cybabcdelihgnjk P ebab ebak ebbc ebcd ebde ebel ebgh ebgn ebhi ebil ebjk ebjn))
    (fun ebhn => cybabcdefgnhijk P ebab ebak ebbc ebcd ebde ebef ebfg ebgn ebhi ebhn ebij ebjk)
theorem piece2060 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdi : P.r 3 8) (erdk : P.r 3 10) (erdl : P.r 3 11) (erfi : P.r 5 8) (erfl : P.r 5 11) (ergk : P.r 6 10) (ergl : P.r 6 11) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  fork9_11 P
    (fun erjl => fork1_13 P
    (fun erbn => piece1679 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebhi ebhl ebij ebjk erbd erbf erbg erbi erbk erbl erbn erdf erdg erdi erdl erfi ergk ergl erjl erkl)
    (fun ebbn => piece1683 P ebab ebak ebal ebbn ebcd ebcl ebde ebef ebfg ebgh ebhi ebhl ebij ebjk erbf erbg erdi erdk ergk eril erjl))
    (fun ebjl => fork5_10 P
    (fun erfk => piece2058 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebhi ebhl ebij ebjk ebjl erbd erbf erbg erbi erbk erbl erdf erdg erdi erdk erdl erfi erfk erfl ergk ergl eril erkl)
    (fun ebfk => cybabcdeljihgfk P ebab ebak ebbc ebcd ebde ebel ebfg ebfk ebgh ebhi ebij ebjl))
theorem piece2229 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfn : P.r 5 13) (erhl : P.r 7 11) (eril : P.r 8 11) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork8_13 P
    (fun erin => piece2155 P ebab ebai ebaj ebak ebal ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebgl ebhi ebij ebjk eran erbd erbf erbh erbk erbl erbn erdf erdh erdk erdn erfh erfk erfl erfn erhl eril erin erjl erkl erkn)
    (fun ebin => fork9_13 P
    (fun erjn => piece2227 P ebab ebaj ebak ebal ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebgl ebhi ebij ebin ebjk eran erbd erbf erbh erbk erbl erdf erdh erdk erdl erfh erfk eril erjl erjn erkl erkn)
    (fun ebjn => cybabcdefghinjk P ebab ebak ebbc ebcd ebde ebef ebfg ebgh ebhi ebin ebjk ebjn))
theorem piece2876 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdk : P.r 3 10) (erdl : P.r 3 11) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfk : P.r 5 10) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  fork1_13 P
    (fun erbn => piece2850 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebgl ebhi ebij ebjk ebjl erbd erbf erbh erbi erbk erbl erbn erdf erdh erdi erdk erdl erfh erfi erfk erhk erhl erik eril erkl)
    (fun ebbn => fork7_13 P
    (fun erhn => piece2874 P ebab ebak ebal ebbc ebbn ebcd ebcl ebde ebef ebel ebfg ebgh ebgl ebhi ebij ebjk ebjl erbd erbf erbh erbi erbk erdf erdh erfh erfi erfk erhk erhl erhn erik eril erkl)
    (fun ebhn => cybabnhgfedcljk P ebab ebak ebbn ebcd ebcl ebde ebef ebfg ebgh ebhn ebjk ebjl))
theorem piece3219 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erdl : P.r 3 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhk : P.r 7 10) (erhl : P.r 7 11) (erjl : P.r 9 11) (erkl : P.r 10 11) : False :=
  fork7_9 P
    (fun erhj => fork1_13 P
    (fun erbn => piece3188 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebgl ebhi ebij ebil ebjk erbd erbf erbh erbj erbk erbn erdf erdh erdj erdk erdl erfh erfj erfk erhj erhk erhl erjl erkl)
    (fun ebbn => piece3216 P ebab ebak ebal ebbc ebbn ebcd ebcl ebde ebef ebfg ebgh ebgl ebhi ebij ebil ebjk erbd erbf erbh erbj erbk erdf erdh erfh erfj erhj erhk erhl erjl erkl))
    (fun ebhj => cybabcdefglihjk P ebab ebak ebbc ebcd ebde ebef ebfg ebgl ebhi ebhj ebil ebjk)
theorem piece3969 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbl : P.r 1 11) (erdg : P.r 3 6) (erdi : P.r 3 8) (erdl : P.r 3 11) (ereg : P.r 4 6) (erek : P.r 4 10) (erel : P.r 4 11) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  fork9_11 P
    (fun erjl => fork1_13 P
    (fun erbn => piece3626 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebfg ebfl ebgh ebhi ebhl ebij ebjk erbd erbe erbg erbi erbk erbl erbn erdg erdi erdl ereg erek erel ergi ergl eril erjl erkl)
    (fun ebbn => piece3629 P ebab ebak ebal ebbn ebcd ebcl ebde ebef ebfg ebfl ebgh ebhi ebij ebjk erbd erbe erek ergi ergk eril erjl))
    (fun ebjl => fork3_10 P
    (fun erdk => piece3967 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebfg ebfl ebgh ebhi ebhl ebij ebjk ebjl erbd erbe erbg erbi erbk erbl erdg erdi erdk erdl ereg erek erel ergi ergk ergl eril erkl)
    (fun ebdk => cybabcljihgfedk P ebab ebak ebbc ebcl ebde ebdk ebef ebfg ebgh ebhi ebij ebjl))
theorem piece4300 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erel : P.r 4 11) (erfh : P.r 5 7) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjl : P.r 9 11) (erkl : P.r 10 11) : False :=
  fork3_13 P
    (fun erdn => fork5_13 P
    (fun erfn => piece4298 P ebab ebak ebal ebbc ebcd ebcl ebde ebef eben ebfg ebgh ebgl ebhi ebij ebil ebjk erbd erbf erbh erbj erbk erbl erbn erdh erdj erdl erdn erel erfh erfk erfn erhj erhk erjl erkl)
    (fun ebfn => cybabcdenfghijk P ebab ebak ebbc ebcd ebde eben ebfg ebfn ebgh ebhi ebij ebjk))
    (fun ebdn => cybabcdnefghijk P ebab ebak ebbc ebcd ebdn ebef eben ebfg ebgh ebhi ebij ebjk)
end WildCycles.Ring.G11
