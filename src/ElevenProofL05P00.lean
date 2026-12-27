import ElevenProofL00P06
import ElevenProofL01P05
import ElevenProofL03P00
import ElevenProofL04P00
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Table.Eleven
variable (P : Desk 14 10 11 4)
theorem piece15320 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  fork1_10 P
    (fun erbk => fork3_10 P
    (fun erdk => fork7_10 P
    (fun erhk => fork8_10 P
    (fun erik => fork9_10 P
    (fun erjk => fork1_9 P
    (fun erbj => fork3_9 P
    (fun erdj => fork5_9 P
    (fun erfj => fork1_7 P
    (fun erbh => fork3_7 P
    (fun erdh => fork5_7 P
    (fun erfh => fork1_5 P
    (fun erbf => fork3_5 P
    (fun erdf => fork1_3 P
    (fun erbd => star10 P
    (fun erak ebak => piece3827 P ebab ebaj ebak ebbc ebcd ebck ebde ebef ebek ebfg ebgh ebgk ebhi ebij erak erbd erbf erbh erbj erbk erdf erdh erdj erdk erfh erfj erhk erik erjk)
    (fun _ ebbk => deg10_0_1_2_4_6 P ebak ebbk ebck ebek ebgk)
    (fun erck ebck => piece7520 P ebab ebaj ebak ebbc ebcd ebck ebde ebef ebek ebfg ebgh ebgk ebhi ebij erbd erbf erbh erbj erbk erck erdf erdh erdj erdk erfh erfj erhk erik erjk)
    (fun _ ebdk => deg10_0_2_3_4_6 P ebak ebck ebdk ebek ebgk)
    (fun erek ebek => piece11122 P ebab ebaj ebak ebbc ebcd ebck ebde ebef ebek ebfg ebgh ebgk ebhi ebij erbd erbf erbh erbj erbk erdf erdh erdj erdk erek erfh erfj erhk erik erjk)
    (fun _ ebfk => deg10_0_2_4_5_6 P ebak ebck ebek ebfk ebgk)
    (fun ergk ebgk => piece14534 P ebab ebaj ebak ebbc ebcd ebck ebde ebef ebek ebfg ebgh ebgk ebhi ebij erbd erbf erbh erbj erbk erdf erdh erdj erdk erfh erfj ergk erhk erik erjk)
    (fun _ ebhk => deg10_0_2_4_6_7 P ebak ebck ebek ebgk ebhk)
    (fun _ ebik => deg10_0_2_4_6_8 P ebak ebck ebek ebgk ebik)
    (fun _ ebjk => deg10_0_2_4_6_9 P ebak ebck ebek ebgk ebjk)
    (fun erkl ebkl => fork0_11 P
    (fun eral => fork2_11 P
    (fun ercl => fork4_11 P
    (fun erel => fork6_11 P
    (fun ergl => fork8_11 P
    (fun eril => piece14811 P ebab ebaj ebak ebbc ebcd ebck ebde ebef ebek ebfg ebgh ebgk ebhi ebij ebkl eral erbd erbf erbh erbj erbk ercl erdf erdh erdj erdk erel erfh erfj ergl erhk erik eril erjk erkl)
    (fun ebil => cybabcdefghilk P ebab ebak ebbc ebcd ebde ebef ebfg ebgh ebhi ebil ebkl))
    (fun ebgl => cybabcdeklghij P ebab ebaj ebbc ebcd ebde ebek ebgh ebgl ebhi ebij ebkl))
    (fun ebel => cybabcdelkghij P ebab ebaj ebbc ebcd ebde ebel ebgh ebgk ebhi ebij ebkl))
    (fun ebcl => cybabclkefghij P ebab ebaj ebbc ebcl ebef ebek ebfg ebgh ebhi ebij ebkl))
    (fun ebal => cybajihgfedckl P ebaj ebal ebcd ebck ebde ebef ebfg ebgh ebhi ebij ebkl))
    (fun erkm ebkm => fork0_12 P
    (fun eram => fork2_12 P
    (fun ercm => fork4_12 P
    (fun erem => fork6_12 P
    (fun ergm => fork8_12 P
    (fun erim => piece15011 P ebab ebaj ebak ebbc ebcd ebck ebde ebef ebek ebfg ebgh ebgk ebhi ebij ebkm eram erbd erbf erbh erbj erbk ercm erdf erdh erdj erdk erem erfh erfj ergm erhk erik erim erjk erkm)
    (fun ebim => cybabcdefghimk P ebab ebak ebbc ebcd ebde ebef ebfg ebgh ebhi ebim ebkm))
    (fun ebgm => cybabcdekmghij P ebab ebaj ebbc ebcd ebde ebek ebgh ebgm ebhi ebij ebkm))
    (fun ebem => cybabcdemkghij P ebab ebaj ebbc ebcd ebde ebem ebgh ebgk ebhi ebij ebkm))
    (fun ebcm => cybabcmkefghij P ebab ebaj ebbc ebcm ebef ebek ebfg ebgh ebhi ebij ebkm))
    (fun ebam => cybajihgfedckm P ebaj ebam ebcd ebck ebde ebef ebfg ebgh ebhi ebij ebkm))
    (fun erkn ebkn => fork0_13 P
    (fun eran => fork2_13 P
    (fun ercn => fork4_13 P
    (fun eren => fork6_13 P
    (fun ergn => fork8_13 P
    (fun erin => piece15300 P ebab ebaj ebak ebbc ebcd ebck ebde ebef ebek ebfg ebgh ebgk ebhi ebij ebkn eran erbd erbf erbh erbj erbk ercn erdf erdh erdj erdk eren erfh erfj ergn erhk erik erin erjk erkn)
    (fun ebin => cybabcdefghink P ebab ebak ebbc ebcd ebde ebef ebfg ebgh ebhi ebin ebkn))
    (fun ebgn => cybabcdeknghij P ebab ebaj ebbc ebcd ebde ebek ebgh ebgn ebhi ebij ebkn))
    (fun eben => cybabcdenkghij P ebab ebaj ebbc ebcd ebde eben ebgh ebgk ebhi ebij ebkn))
    (fun ebcn => cybabcnkefghij P ebab ebaj ebbc ebcn ebef ebek ebfg ebgh ebhi ebij ebkn))
    (fun eban => cybajihgfedckn P ebaj eban ebcd ebck ebde ebef ebfg ebgh ebhi ebij ebkn)))
    (fun ebbd => cybabdckefghij P ebab ebaj ebbd ebcd ebck ebef ebek ebfg ebgh ebhi ebij))
    (fun ebdf => cybabcdfekghij P ebab ebaj ebbc ebcd ebdf ebef ebek ebgh ebgk ebhi ebij))
    (fun ebbf => cybabfedckghij P ebab ebaj ebbf ebcd ebck ebde ebef ebgh ebgk ebhi ebij))
    (fun ebfh => cybabcdekgfhij P ebab ebaj ebbc ebcd ebde ebek ebfg ebfh ebgk ebhi ebij))
    (fun ebdh => cybabckgfedhij P ebab ebaj ebbc ebck ebde ebdh ebef ebfg ebgk ebhi ebij))
    (fun ebbh => cybajihbcdefgk P ebaj ebak ebbc ebbh ebcd ebde ebef ebfg ebgk ebhi ebij))
    (fun ebfj => cybabcdefjihgk P ebab ebak ebbc ebcd ebde ebef ebfj ebgh ebgk ebhi ebij))
    (fun ebdj => cybabcdjihgfek P ebab ebak ebbc ebcd ebdj ebef ebek ebfg ebgh ebhi ebij))
    (fun ebbj => cybabjihgfedck P ebab ebak ebbj ebcd ebck ebde ebef ebfg ebgh ebhi ebij))
    (fun ebjk => deg10_0_2_4_6_9 P ebak ebck ebek ebgk ebjk))
    (fun ebik => deg10_0_2_4_6_8 P ebak ebck ebek ebgk ebik))
    (fun ebhk => deg10_0_2_4_6_7 P ebak ebck ebek ebgk ebhk))
    (fun ebdk => deg10_0_2_3_4_6 P ebak ebck ebdk ebek ebgk))
    (fun ebbk => deg10_0_1_2_4_6 P ebak ebbk ebck ebek ebgk)
theorem piece21572 (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (ebij : P.b 8 9) : False :=
  fork1_10 P
    (fun erbk => fork3_10 P
    (fun erdk => fork5_10 P
    (fun erfk => fork6_10 P
    (fun ergk => fork8_10 P
    (fun erik => fork9_10 P
    (fun erjk => piece21566 P ebab ebaj ebak ebbc ebcd ebck ebde ebef ebek ebfg ebgh ebhi ebhk ebij erbk erdk erfk ergk erik erjk)
    (fun ebjk => deg10_0_2_4_7_9 P ebak ebck ebek ebhk ebjk))
    (fun ebik => deg10_0_2_4_7_8 P ebak ebck ebek ebhk ebik))
    (fun ebgk => deg10_0_2_4_6_7 P ebak ebck ebek ebgk ebhk))
    (fun ebfk => deg10_0_2_4_5_7 P ebak ebck ebek ebfk ebhk))
    (fun ebdk => deg10_0_2_3_4_7 P ebak ebck ebdk ebek ebhk))
    (fun ebbk => deg10_0_1_2_4_7 P ebak ebbk ebck ebek ebhk)
end WildCycles.Table.Eleven
