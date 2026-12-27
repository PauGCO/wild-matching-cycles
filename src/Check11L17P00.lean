import Check11L00P00
import Check11L11P00
import Check11L15P00
import Check11L16P00
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Ring.G11
variable (P : Panel 11)
theorem piece2411 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfn : P.r 5 13) (erhl : P.r 7 11) (erhn : P.r 7 13) (eril : P.r 8 11) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork0_13 P
    (fun eran => piece2231 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebgl ebhi ebij ebjk eran erbd erbf erbh erbk erbl erbn erdf erdh erdk erdl erdn erfh erfk erfl erfn erhl eril erjl erkl erkn)
    (fun eban => fork11_13 P
    (fun erln => piece2409 P ebab ebak ebal eban ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebgl ebhi ebij ebjk erbd erbf erbh erbk erbl erbn erdf erdh erdk erdl erdn erfh erfk erfl erfn erhl erhn eril erjl erkl erkn erln)
    (fun ebln => cybakjihgfedcln P ebak eban ebcd ebcl ebde ebef ebfg ebgh ebhi ebij ebjk ebln))
theorem piece2881 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbk : P.r 1 10) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erdl : P.r 3 11) (erfh : P.r 5 7) (erfk : P.r 5 10) (erhk : P.r 7 10) (erhl : P.r 7 11) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  fork8_10 P
    (fun erik => fork1_8 P
    (fun erbi => piece2879 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebgl ebhi ebij ebjk ebjl erbd erbf erbh erbi erbk erbl erdf erdh erdk erdl erfh erfk erhk erhl erik eril erkl)
    (fun ebbi => cybabihgfedcljk P ebab ebak ebbi ebcd ebcl ebde ebef ebfg ebgh ebhi ebjk ebjl))
    (fun ebik => cybabcdefghikjl P ebab ebal ebbc ebcd ebde ebef ebfg ebgh ebhi ebik ebjk ebjl)
theorem piece3223 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erdl : P.r 3 11) (erfh : P.r 5 7) (erfk : P.r 5 10) (erhl : P.r 7 11) (erjl : P.r 9 11) (erkl : P.r 10 11) : False :=
  fork7_10 P
    (fun erhk => fork1_9 P
    (fun erbj => piece3221 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebgl ebhi ebij ebil ebjk erbd erbf erbh erbj erbk erdf erdh erdk erdl erfh erfk erhk erhl erjl erkl)
    (fun ebbj => cybakjbcdefghil P ebak ebal ebbc ebbj ebcd ebde ebef ebfg ebgh ebhi ebil ebjk))
    (fun ebhk => cybabcdefghkjil P ebab ebal ebbc ebcd ebde ebef ebfg ebgh ebhk ebij ebil ebjk)
theorem piece4394 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  fork1_11 P
    (fun erbl => fork3_11 P
    (fun erdl => fork6_11 P
    (fun ergl => fork8_11 P
    (fun eril => fork10_11 P
    (fun erkl => fork1_10 P
    (fun erbk => fork6_10 P
    (fun ergk => piece4387 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebfg ebgh ebhi ebhl ebij ebjk erbk erbl erdl ergk ergl eril erkl)
    (fun ebgk => cybabcdefgkjihl P ebab ebal ebbc ebcd ebde ebef ebfg ebgk ebhi ebhl ebij ebjk))
    (fun ebbk => cybabkjihgfedcl P ebab ebal ebbk ebcd ebcl ebde ebef ebfg ebgh ebhi ebij ebjk))
    (fun ebkl => cybabcdefghijkl P ebab ebal ebbc ebcd ebde ebef ebfg ebgh ebhi ebij ebjk ebkl))
    (fun ebil => cybabcdefghlijk P ebab ebak ebbc ebcd ebde ebef ebfg ebgh ebhl ebij ebil ebjk))
    (fun ebgl => cybabcdefglhijk P ebab ebak ebbc ebcd ebde ebef ebfg ebgl ebhi ebhl ebij ebjk))
    (fun ebdl => cybabcldefghijk P ebab ebak ebbc ebcl ebde ebdl ebef ebfg ebgh ebhi ebij ebjk))
    (fun ebbl => cybablcdefghijk P ebab ebak ebbl ebcd ebcl ebde ebef ebfg ebgh ebhi ebij ebjk)
theorem piece4454 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erdj : P.r 3 9) (erdl : P.r 3 11) (erhk : P.r 7 10) (erhl : P.r 7 11) (erjl : P.r 9 11) (erkl : P.r 10 11) : False :=
  fork4_11 P
    (fun erel => fork5_11 P
    (fun erfl => fork6_11 P
    (fun ergl => fork1_13 P
    (fun erbn => fork1_12 P
    (fun erbm => fork3_13 P
    (fun erdn => fork7_13 P
    (fun erhn => fork4_12 P
    (fun erem => cyrbjdnhklem P erbj erbm erdj erdn erel erem erhk erhn erkl)
    (fun ebem => fork5_12 P
    (fun erfm => cyrbjdnhklfm P erbj erbm erdj erdn erfl erfm erhk erhn erkl)
    (fun ebfm => cybabcdemfghijk P ebab ebak ebbc ebcd ebde ebem ebfg ebfm ebgh ebhi ebij ebjk)))
    (fun ebhn => fork9_13 P
    (fun erjn => fork6_13 P
    (fun ergn => fork3_12 P
    (fun erdm => cyrbhklgnjdm P erbh erbm erdj erdm ergl ergn erhk erjn erkl)
    (fun ebdm => fork10_12 P
    (fun erkm => cyrbdjnglhkm P erbd erbm erdj ergl ergn erhk erhl erjn erkm)
    (fun ebkm => cybabclihgfedmk P ebab ebak ebbc ebcl ebde ebdm ebef ebfg ebgh ebhi ebil ebkm)))
    (fun ebgn => cybabcdefgnhijk P ebab ebak ebbc ebcd ebde ebef ebfg ebgn ebhi ebhn ebij ebjk))
    (fun ebjn => cybabcdefghnjil P ebab ebal ebbc ebcd ebde ebef ebfg ebgh ebhn ebij ebil ebjn)))
    (fun ebdn => fork10_13 P
    (fun erkn => fork2_13 P
    (fun ercn => fork4_13 P
    (fun eren => fork3_12 P
    (fun erdm => cyrbhkneljdm P erbh erbm erdj erdm erel eren erhk erjl erkn)
    (fun ebdm => fork2_12 P
    (fun ercm => cyrbdjlhkncm P erbd erbm ercm ercn erdj erhk erhl erjl erkn)
    (fun ebcm => cybabcmdefghijk P ebab ebak ebbc ebcm ebde ebdm ebef ebfg ebgh ebhi ebij ebjk)))
    (fun eben => cybabcdnefghijk P ebab ebak ebbc ebcd ebdn ebef eben ebfg ebgh ebhi ebij ebjk))
    (fun ebcn => cybabcndefghijk P ebab ebak ebbc ebcn ebde ebdn ebef ebfg ebgh ebhi ebij ebjk))
    (fun ebkn => cybabclihgfednk P ebab ebak ebbc ebcl ebde ebdn ebef ebfg ebgh ebhi ebil ebkn)))
    (fun ebbm => fork10_12 P
    (fun erkm => fork2_12 P
    (fun ercm => fork4_12 P
    (fun erem => fork9_13 P
    (fun erjn => cyrbhkmeldjn P erbh erbn erdj erdl erel erem erhk erjn erkm)
    (fun ebjn => fork2_13 P
    (fun ercn => cyrbdjlhkmcn P erbd erbn ercm ercn erdj erhk erhl erjl erkm)
    (fun ebcn => cybakjncdefghil P ebak ebal ebcd ebcn ebde ebef ebfg ebgh ebhi ebil ebjk ebjn)))
    (fun ebem => cybakjihgfembcl P ebak ebal ebbc ebbm ebcl ebef ebem ebfg ebgh ebhi ebij ebjk))
    (fun ebcm => cybabmcdefghijk P ebab ebak ebbm ebcd ebcm ebde ebef ebfg ebgh ebhi ebij ebjk))
    (fun ebkm => cybakmbcdefghil P ebak ebal ebbc ebbm ebcd ebde ebef ebfg ebgh ebhi ebil ebkm)))
    (fun ebbn => fork9_13 P
    (fun erjn => fork10_13 P
    (fun erkn => fork4_13 P
    (fun eren => fork6_13 P
    (fun ergn => fork4_10 P
    (fun erek => cyrbdjnglekh P erbd erbh erdj erek erel ergl ergn erhk erjn)
    (fun ebek => fork5_9 P
    (fun erfj => cyrbdjflenkh P erbd erbh erdj erel eren erfj erfl erhk erkn)
    (fun ebfj => cybabcdekjfghil P ebab ebal ebbc ebcd ebde ebek ebfg ebfj ebgh ebhi ebil ebjk)))
    (fun ebgn => cybabngfedclijk P ebab ebak ebbn ebcd ebcl ebde ebef ebfg ebgn ebij ebil ebjk))
    (fun eben => cybakjihgfenbcl P ebak ebal ebbc ebbn ebcl ebef eben ebfg ebgh ebhi ebij ebjk))
    (fun ebkn => cybaknbcdefghil P ebak ebal ebbc ebbn ebcd ebde ebef ebfg ebgh ebhi ebil ebkn))
    (fun ebjn => cybabnjihgfedcl P ebab ebal ebbn ebcd ebcl ebde ebef ebfg ebgh ebhi ebij ebjn)))
    (fun ebgl => fork7_9 P
    (fun erhj => fork3_7 P
    (fun erdh => fork5_7 P
    (fun erfh => fork1_5 P
    (fun erbf => fork5_10 P
    (fun erfk => piece4305 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebfg ebgh ebgl ebhi ebij ebil ebjk erbd erbf erbh erbj erbk erbl erdh erdj erdl erel erfh erfk erhj erhk erjl erkl)
    (fun ebfk => cybabcdefkjihgl P ebab ebal ebbc ebcd ebde ebef ebfk ebgh ebgl ebhi ebij ebjk))
    (fun ebbf => cybabfedclghijk P ebab ebak ebbf ebcd ebcl ebde ebef ebgh ebgl ebhi ebij ebjk))
    (fun ebfh => cybabcdefhglijk P ebab ebak ebbc ebcd ebde ebef ebfh ebgh ebgl ebij ebil ebjk))
    (fun ebdh => cybabclgfedhijk P ebab ebak ebbc ebcl ebde ebdh ebef ebfg ebgl ebhi ebij ebjk))
    (fun ebhj => cybabcdefglihjk P ebab ebak ebbc ebcd ebde ebef ebfg ebgl ebhi ebhj ebil ebjk)))
    (fun ebfl => fork1_6 P
    (fun erbg => fork1_4 P
    (fun erbe => fork4_7 P
    (fun ereh => fork6_9 P
    (fun ergj => fork3_6 P
    (fun erdg => fork1_13 P
    (fun erbn => piece3511 P ebab ebak ebbc ebcd ebef ebfg ebgh ebhi ebij ebjk erbd erbe erbn erdg ereh ergj erhk erjl erkl)
    (fun ebbn => piece3514 P ebab ebak ebal ebbc ebbn ebcd ebcl ebef ebfg ebfl ebgh ebhi ebij ebjk erbd erbg ereh ergj erhk erjl erkl))
    (fun ebdg => cybabclfedghijk P ebab ebak ebbc ebcl ebde ebdg ebef ebfl ebgh ebhi ebij ebjk))
    (fun ebgj => cybabcdeflihgjk P ebab ebak ebbc ebcd ebde ebef ebfl ebgh ebgj ebhi ebil ebjk))
    (fun ebeh => cybabcdehgflijk P ebab ebak ebbc ebcd ebde ebeh ebfg ebfl ebgh ebij ebil ebjk))
    (fun ebbe => cybabedclfghijk P ebab ebak ebbe ebcd ebcl ebde ebfg ebfl ebgh ebhi ebij ebjk))
    (fun ebbg => cybakjihgbcdefl P ebak ebal ebbc ebbg ebcd ebde ebef ebfl ebgh ebhi ebij ebjk)))
    (fun ebel => fork3_10 P
    (fun erdk => fork3_7 P
    (fun erdh => fork1_5 P
    (fun erbf => fork3_5 P
    (fun erdf => fork5_9 P
    (fun erfj => fork6_11 P
    (fun ergl => fork1_13 P
    (fun erbn => piece1551 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebhi ebij ebil ebjk erbd erbf erbh erbj erbk erbl erbn erdf erdh erdj erdk erdl erfj ergl erhk erjl erkl)
    (fun ebbn => piece1555 P ebab ebak ebal ebbn ebcd ebcl ebde ebef ebfg ebgh ebhi ebij ebil ebjk erbf erbj erdf erdh ergl erhk erkl))
    (fun ebgl => fork5_10 P
    (fun erfk => fork5_7 P
    (fun erfh => piece3219 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebgl ebhi ebij ebil ebjk erbd erbf erbh erbj erbk erdf erdh erdj erdk erdl erfh erfj erfk erhk erhl erjl erkl)
    (fun ebfh => cybabcdefhglijk P ebab ebak ebbc ebcd ebde ebef ebfh ebgh ebgl ebij ebil ebjk))
    (fun ebfk => cybabcdefkjihgl P ebab ebal ebbc ebcd ebde ebef ebfk ebgh ebgl ebhi ebij ebjk)))
    (fun ebfj => cybabcdelihgfjk P ebab ebak ebbc ebcd ebde ebel ebfg ebfj ebgh ebhi ebil ebjk))
    (fun ebdf => cybabcledfghijk P ebab ebak ebbc ebcl ebde ebdf ebel ebfg ebgh ebhi ebij ebjk))
    (fun ebbf => cybakjihgfbcdel P ebak ebal ebbc ebbf ebcd ebde ebel ebfg ebgh ebhi ebij ebjk))
    (fun ebdh => cybabcdhgfelijk P ebab ebak ebbc ebcd ebdh ebef ebel ebfg ebgh ebij ebil ebjk))
    (fun ebdk => cybabcdkjihgfel P ebab ebal ebbc ebcd ebdk ebef ebel ebfg ebgh ebhi ebij ebjk))
end WildCycles.Ring.G11
