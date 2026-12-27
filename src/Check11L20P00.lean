import Check11L01P00
import Check11L17P00
import Check11L19P00
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Ring.G11
variable (P : Panel 11)
theorem piece2884 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbk : P.r 1 10) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erdl : P.r 3 11) (erfh : P.r 5 7) (erfk : P.r 5 10) (erfl : P.r 5 11) (erhl : P.r 7 11) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  fork9_11 P
    (fun erjl => fork1_13 P
    (fun erbn => piece2452 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebgl ebhi ebij ebjk erbd erbf erbh erbk erbl erbn erdf erdh erdk erdl erfh erfk erfl erhl eril erjl erkl)
    (fun ebbn => piece2458 P ebab ebak ebal ebbc ebbn ebcd ebcl ebde ebef ebfg ebgh ebgl ebhi ebij ebjk erbd erbk erdf erdh erdl erfh erfk erhl eril erjl))
    (fun ebjl => fork7_10 P
    (fun erhk => piece2881 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebgl ebhi ebij ebjk ebjl erbd erbf erbh erbk erbl erdf erdh erdk erdl erfh erfk erhk erhl eril erkl)
    (fun ebhk => cybabcdefgljihk P ebab ebak ebbc ebcd ebde ebef ebfg ebgl ebhi ebhk ebij ebjl))
end WildCycles.Ring.G11
