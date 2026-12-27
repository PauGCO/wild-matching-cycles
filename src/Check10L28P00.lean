import Check10L27P00
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Ring.G10
variable (P : Panel 10)
theorem piece13283 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  fork1_10 P
    (fun erbk => fork3_10 P
    (fun erdk => fork5_10 P
    (fun erfk => fork9_10 P
    (fun erjk => fork1_9 P
    (fun erbj => fork3_9 P
    (fun erdj => fork1_3 P
    (fun erbd => fork1_5 P
    (fun erbf => fork3_5 P
    (fun erdf => piece13271 P ebab ebaj ebak ebbc ebcd ebck ebde ebef ebek ebfg ebgh ebhi ebij erbd erbf erbj erbk erdf erdj erdk erfk erjk)
    (fun ebdf => cybabckedfghij P ebab ebaj ebbc ebck ebde ebdf ebek ebfg ebgh ebhi ebij))
    (fun ebbf => cybajihgfbcdek P ebaj ebak ebbc ebbf ebcd ebde ebek ebfg ebgh ebhi ebij))
    (fun ebbd => cybabdckefghij P ebab ebaj ebbd ebcd ebck ebef ebek ebfg ebgh ebhi ebij))
    (fun ebdj => cybabcdjihgfek P ebab ebak ebbc ebcd ebdj ebef ebek ebfg ebgh ebhi ebij))
    (fun ebbj => cybabjihgfedck P ebab ebak ebbj ebcd ebck ebde ebef ebfg ebgh ebhi ebij))
    (fun ebjk => cybabcdefghijk P ebab ebak ebbc ebcd ebde ebef ebfg ebgh ebhi ebij ebjk))
    (fun ebfk => cybabcdekfghij P ebab ebaj ebbc ebcd ebde ebek ebfg ebfk ebgh ebhi ebij))
    (fun ebdk => cybabcdkefghij P ebab ebaj ebbc ebcd ebdk ebef ebek ebfg ebgh ebhi ebij))
    (fun ebbk => cybabkcdefghij P ebab ebaj ebbk ebcd ebck ebde ebef ebfg ebgh ebhi ebij)
theorem piece15401 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  fork1_10 P
    (fun erbk => piece15400 P ebab ebaj ebak ebbc ebcd ebck ebde ebef ebfg ebgh ebgk ebhi ebij erbk)
    (fun ebbk => cybabkcdefghij P ebab ebaj ebbk ebcd ebck ebde ebef ebfg ebgh ebhi ebij)
end WildCycles.Ring.G10
