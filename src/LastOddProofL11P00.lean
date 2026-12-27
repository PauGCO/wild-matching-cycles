import LastOddProofL10P00
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Table.LastOdd
variable (P : OddDesk 17 13 12 5)
theorem piece101344 (ebab : P.b 0 1) (ebam : P.b 0 12) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebef : P.b 4 5) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebin : P.b 8 13) (ebjk : P.b 9 10) (ebkl : P.b 10 11) (ebkn : P.b 10 13) (eblm : P.b 11 12) : False :=
  fork1_13 P
    (fun erbn => fork3_13 P
    (fun erdn => fork6_13 P
    (fun ergn => fork7_13 P
    (fun erhn => fork11_13 P
    (fun erln => fork12_13 P
    (fun ermn => fork1_12 P
    (fun erbm => fork3_12 P
    (fun erdm => fork7_12 P
    (fun erhm => fork9_12 P
    (fun erjm => fork1_11 P
    (fun erbl => fork3_11 P
    (fun erdl => fork5_11 P
    (fun erfl => fork9_11 P
    (fun erjl => fork1_9 P
    (fun erbj => fork3_9 P
    (fun erdj => fork5_9 P
    (fun erfj => fork7_9 P
    (fun erhj => fork1_7 P
    (fun erbh => fork3_7 P
    (fun erdh => fork1_5 P
    (fun erbf => fork3_5 P
    (fun erdf => fork1_3 P
    (fun erbd => piece101321 P ebab ebam eban ebbc ebcd ebcn ebde ebef eben ebfg ebgh ebhi ebij ebin ebjk ebkl ebkn eblm erbd erbf erbh erbj erbl erbm erbn erdf erdh erdj erdl erdm erdn erfj erfl ergn erhj erhm erhn erjl erjm erln ermn)
    (fun ebbd => cybabdcnefghijklm P ebab ebam ebbd ebcd ebcn ebef eben ebfg ebgh ebhi ebij ebjk ebkl eblm))
    (fun ebdf => cybabcnedfghijklm P ebab ebam ebbc ebcn ebde ebdf eben ebfg ebgh ebhi ebij ebjk ebkl eblm))
    (fun ebbf => cybamlkjihgfbcden P ebam eban ebbc ebbf ebcd ebde eben ebfg ebgh ebhi ebij ebjk ebkl eblm))
    (fun ebdh => cybabcdhgfenijklm P ebab ebam ebbc ebcd ebdh ebef eben ebfg ebgh ebij ebin ebjk ebkl eblm))
    (fun ebbh => cybabhgfedcnijklm P ebab ebam ebbh ebcd ebcn ebde ebef ebfg ebgh ebij ebin ebjk ebkl eblm))
    (fun ebhj => cybabcdefghjinklm P ebab ebam ebbc ebcd ebde ebef ebfg ebgh ebhj ebij ebin ebkl ebkn eblm))
    (fun ebfj => cybabcdenihgfjklm P ebab ebam ebbc ebcd ebde eben ebfg ebfj ebgh ebhi ebin ebjk ebkl eblm))
    (fun ebdj => cybabcdjihgfenklm P ebab ebam ebbc ebcd ebdj ebef eben ebfg ebgh ebhi ebij ebkl ebkn eblm))
    (fun ebbj => cybabjihgfedcnklm P ebab ebam ebbj ebcd ebcn ebde ebef ebfg ebgh ebhi ebij ebkl ebkn eblm))
    (fun ebjl => cybabcdefghinkjlm P ebab ebam ebbc ebcd ebde ebef ebfg ebgh ebhi ebin ebjk ebjl ebkn eblm))
    (fun ebfl => cybabcdenkjihgflm P ebab ebam ebbc ebcd ebde eben ebfg ebfl ebgh ebhi ebij ebjk ebkn eblm))
    (fun ebdl => cybabcnkjihgfedlm P ebab ebam ebbc ebcn ebde ebdl ebef ebfg ebgh ebhi ebij ebjk ebkn eblm))
    (fun ebbl => cybamlbcdefghijkn P ebam eban ebbc ebbl ebcd ebde ebef ebfg ebgh ebhi ebij ebjk ebkn eblm))
    (fun ebjm => cybabcdefghijmlkn P ebab eban ebbc ebcd ebde ebef ebfg ebgh ebhi ebij ebjm ebkl ebkn eblm))
    (fun ebhm => cybabcdefghmlkjin P ebab eban ebbc ebcd ebde ebef ebfg ebgh ebhm ebij ebin ebjk ebkl eblm))
    (fun ebdm => cybabcdmlkjihgfen P ebab eban ebbc ebcd ebdm ebef eben ebfg ebgh ebhi ebij ebjk ebkl eblm))
    (fun ebbm => cybabmlkjihgfedcn P ebab eban ebbm ebcd ebcn ebde ebef ebfg ebgh ebhi ebij ebjk ebkl eblm))
    (fun ebmn => deg13_0_2_4_8_10_12 P eban ebcn eben ebin ebkn ebmn))
    (fun ebln => deg13_0_2_4_8_10_11 P eban ebcn eben ebin ebkn ebln))
    (fun ebhn => deg13_0_2_4_7_8_10 P eban ebcn eben ebhn ebin ebkn))
    (fun ebgn => deg13_0_2_4_6_8_10 P eban ebcn eben ebgn ebin ebkn))
    (fun ebdn => deg13_0_2_3_4_8_10 P eban ebcn ebdn eben ebin ebkn))
    (fun ebbn => deg13_0_1_2_4_8_10 P eban ebbn ebcn eben ebin ebkn)
end WildCycles.Table.LastOdd
