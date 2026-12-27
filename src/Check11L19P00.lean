import Check11L01P00
import Check11L18P00
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Ring.G11
variable (P : Panel 11)
theorem piece2452 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erdl : P.r 3 11) (erfh : P.r 5 7) (erfk : P.r 5 10) (erfl : P.r 5 11) (erhl : P.r 7 11) (eril : P.r 8 11) (erjl : P.r 9 11) (erkl : P.r 10 11) : False :=
  fork3_13 P
    (fun erdn => fork5_13 P
    (fun erfn => piece2434 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebgl ebhi ebij ebjk erbd erbf erbh erbk erbl erbn erdf erdh erdk erdl erdn erfh erfk erfl erfn erhl eril erjl erkl)
    (fun ebfn => piece2443 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebel ebfg ebfn ebgh ebgl ebhi ebij ebjk erbf erbh erbk erdh erdk erdn erfh erfk eril erjl))
    (fun ebdn => piece2451 P ebab ebak ebal ebbc ebcd ebcl ebde ebdn ebef ebel ebfg ebgh ebgl ebhi ebij ebjk erbh erbk erbn erdf erdh erdk erdl erfh erfk eril erjl)
end WildCycles.Ring.G11
