import TenProofL03P00
import TenProofL10P00
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Table.Ten
variable (P : Desk 13 9 10 3)
theorem piece6303 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebdj : P.b 3 9) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) : False :=
  fork1_9 P
    (fun erbj => fork2_9 P
    (fun ercj => fork4_9 P
    (fun erej => fork5_9 P
    (fun erfj => fork7_9 P
    (fun erhj => fork8_9 P
    (fun erij => fork2_8 P
    (fun erci => fork5_8 P
    (fun erfi => fork1_7 P
    (fun erbh => fork4_7 P
    (fun ereh => fork2_5 P
    (fun ercf => fork1_4 P
    (fun erbe => fork0_10 P
    (fun erak => piece5686 P ebab ebai ebaj ebbc ebcd ebde ebdj ebef ebfg ebgh ebgj ebhi erak erbe erbh erbj ercf erci ercj ereh erej erfi erfj erhj erij)
    (fun ebak => fork1_10 P
    (fun erbk => fork8_10 P
    (fun erik => piece6279 P ebab ebai ebaj ebak ebbc ebcd ebde ebdj ebef ebfg ebgh ebgj ebhi erbe erbh erbj erbk ercf erci ercj ereh erej erfi erfj erhj erij erik)
    (fun ebik => cybabcdefghik P ebab ebak ebbc ebcd ebde ebef ebfg ebgh ebhi ebik))
    (fun ebbk => cybaihgfedcbk P ebai ebak ebbc ebbk ebcd ebde ebef ebfg ebgh ebhi)))
    (fun ebbe => cybaihgfebcdj P ebai ebaj ebbc ebbe ebcd ebdj ebef ebfg ebgh ebhi))
    (fun ebcf => cybabcfedjghi P ebab ebai ebbc ebcf ebde ebdj ebef ebgh ebgj ebhi))
    (fun ebeh => cybabcdjgfehi P ebab ebai ebbc ebcd ebdj ebef ebeh ebfg ebgj ebhi))
    (fun ebbh => cybaihbcdefgj P ebai ebaj ebbc ebbh ebcd ebde ebef ebfg ebgj ebhi))
    (fun ebfi => cybabcdefihgj P ebab ebaj ebbc ebcd ebde ebef ebfi ebgh ebgj ebhi))
    (fun ebci => cybabcihgfedj P ebab ebaj ebbc ebci ebde ebdj ebef ebfg ebgh ebhi))
    (fun ebij => deg9_0368 P ebaj ebdj ebgj ebij))
    (fun ebhj => deg9_0367 P ebaj ebdj ebgj ebhj))
    (fun ebfj => deg9_0356 P ebaj ebdj ebfj ebgj))
    (fun ebej => deg9_0346 P ebaj ebdj ebej ebgj))
    (fun ebcj => deg9_0236 P ebaj ebcj ebdj ebgj))
    (fun ebbj => deg9_0136 P ebaj ebbj ebdj ebgj)
end WildCycles.Table.Ten
