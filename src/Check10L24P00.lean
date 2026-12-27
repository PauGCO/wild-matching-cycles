import Check10L11P00
import Check10L14P00
import Check10L17P00
import Check10L23P00
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Ring.G10
variable (P : Panel 10)
theorem piece5465 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhk : P.r 7 10) (erik : P.r 8 10) (erjk : P.r 9 10) : False :=
  fork1_12 P
    (fun erbm => fork3_12 P
    (fun erdm => piece5349 P ebab ebaj ebak ebbc ebcd ebck ebde ebef ebek ebfg ebgh ebgk ebhi ebij erbd erbf erbh erbj erbk erbm erdf erdh erdj erdk erdm erfh erfj erfk erhk erik erjk)
    (fun ebdm => piece5390 P ebab ebaj ebak ebbc ebcd ebck ebde ebdm ebef ebek ebfg ebgh ebgk ebhi ebij erbd erbf erbh erbj erbk erbm erdf erdh erdj erdk erfh erfj erhk erik erjk))
    (fun ebbm => piece5464 P ebab ebaj ebak ebbc ebbm ebcd ebck ebde ebef ebek ebfg ebgh ebgk ebhi ebij erbd erbf erbh erbj erbk erdf erdh erdj erdk erfh erfj erhk erik erjk)
theorem piece12540 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjk : P.r 9 10) : False :=
  fork3_12 P
    (fun erdm => fork5_12 P
    (fun erfm => piece12240 P ebab ebaj ebak ebbc ebcd ebck ebde ebef ebek ebfg ebgh ebgk ebhi ebij ebik erbd erbf erbh erbj erbk erbm erdf erdh erdj erdk erdm erfh erfj erfk erfm erhj erhk erjk)
    (fun ebfm => piece12349 P ebab ebaj ebak ebbc ebcd ebck ebde ebef ebek ebfg ebfm ebgh ebgk ebhi ebij ebik erbd erbf erbh erbj erbk erbm erdf erdh erdj erdk erdm erfh erfj erfk erhj erhk erjk))
    (fun ebdm => piece12539 P ebab ebaj ebak ebbc ebcd ebck ebde ebdm ebef ebek ebfg ebgh ebgk ebhi ebij ebik erbd erbf erbh erbj erbk erbm erdf erdh erdj erdk erfh erfj erfk erhj erhk erjk)
end WildCycles.Ring.G10
