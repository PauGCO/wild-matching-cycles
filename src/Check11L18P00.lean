import Check11L02P00
import Check11L17P00
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Ring.G11
variable (P : Panel 11)
theorem piece2434 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erdl : P.r 3 11) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfk : P.r 5 10) (erfl : P.r 5 11) (erfn : P.r 5 13) (erhl : P.r 7 11) (eril : P.r 8 11) (erjl : P.r 9 11) (erkl : P.r 10 11) : False :=
  fork7_13 P
    (fun erhn => fork10_13 P
    (fun erkn => piece2411 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebgl ebhi ebij ebjk erbd erbf erbh erbk erbl erbn erdf erdh erdk erdl erdn erfh erfk erfl erfn erhl erhn eril erjl erkl erkn)
    (fun ebkn => piece2420 P ebab ebak ebbc ebcd ebde ebef ebel ebfg ebgh ebgl ebhi ebij ebjk ebkn erbd erbf erbh erbk erbl erdh erdk erfk erhl erhn eril erjl erkl))
    (fun ebhn => fork8_13 P
    (fun erin => piece2432 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebfg ebgh ebgl ebhi ebhn ebij ebjk erbd erbh erbk erdf erdh erdk erdl erfh erfk erfn erhl eril erin erjl erkl)
    (fun ebin => cybabcdefghnijk P ebab ebak ebbc ebcd ebde ebef ebfg ebgh ebhn ebij ebin ebjk))
theorem piece4465 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) : False :=
  fork1_11 P
    (fun erbl => fork3_11 P
    (fun erdl => fork7_11 P
    (fun erhl => fork9_11 P
    (fun erjl => fork10_11 P
    (fun erkl => fork1_10 P
    (fun erbk => fork7_10 P
    (fun erhk => fork1_7 P
    (fun erbh => fork1_9 P
    (fun erbj => fork1_3 P
    (fun erbd => fork3_9 P
    (fun erdj => piece4454 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebfg ebgh ebhi ebij ebil ebjk erbd erbh erbj erbk erbl erdj erdl erhk erhl erjl erkl)
    (fun ebdj => cybabclihgfedjk P ebab ebak ebbc ebcl ebde ebdj ebef ebfg ebgh ebhi ebil ebjk))
    (fun ebbd => cybakjihgfedbcl P ebak ebal ebbc ebbd ebcl ebde ebef ebfg ebgh ebhi ebij ebjk))
    (fun ebbj => cybakjbcdefghil P ebak ebal ebbc ebbj ebcd ebde ebef ebfg ebgh ebhi ebil ebjk))
    (fun ebbh => cybabhgfedclijk P ebab ebak ebbh ebcd ebcl ebde ebef ebfg ebgh ebij ebil ebjk))
    (fun ebhk => cybabcdefghkjil P ebab ebal ebbc ebcd ebde ebef ebfg ebgh ebhk ebij ebil ebjk))
    (fun ebbk => cybabkjihgfedcl P ebab ebal ebbk ebcd ebcl ebde ebef ebfg ebgh ebhi ebij ebjk))
    (fun ebkl => cybabcdefghijkl P ebab ebal ebbc ebcd ebde ebef ebfg ebgh ebhi ebij ebjk ebkl))
    (fun ebjl => cybabcdefghiljk P ebab ebak ebbc ebcd ebde ebef ebfg ebgh ebhi ebil ebjk ebjl))
    (fun ebhl => cybabcdefghlijk P ebab ebak ebbc ebcd ebde ebef ebfg ebgh ebhl ebij ebil ebjk))
    (fun ebdl => cybabcldefghijk P ebab ebak ebbc ebcl ebde ebdl ebef ebfg ebgh ebhi ebij ebjk))
    (fun ebbl => cybablcdefghijk P ebab ebak ebbl ebcd ebcl ebde ebef ebfg ebgh ebhi ebij ebjk)
end WildCycles.Ring.G11
