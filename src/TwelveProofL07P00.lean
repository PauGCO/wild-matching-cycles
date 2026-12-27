import TwelveProofL06P00
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Table.Twelve
variable (P : Desk 16 12 12 5)
theorem piece51046 (ebab : P.b 0 1) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjm : P.b 9 12) (ebkl : P.b 10 11) : False :=
  fork1_12 P
    (fun erbm => fork3_12 P
    (fun erdm => fork5_12 P
    (fun erfm => fork7_12 P
    (fun erhm => fork8_12 P
    (fun erim => fork10_12 P
    (fun erkm => fork11_12 P
    (fun erlm => fork1_11 P
    (fun erbl => fork3_11 P
    (fun erdl => fork5_11 P
    (fun erfl => fork8_11 P
    (fun eril => fork1_10 P
    (fun erbk => fork3_10 P
    (fun erdk => fork5_10 P
    (fun erfk => fork7_10 P
    (fun erhk => fork1_8 P
    (fun erbi => fork3_8 P
    (fun erdi => piece51029 P ebab ebal ebam ebbc ebcd ebcm ebde ebef ebem ebfg ebgh ebgm ebhi ebij ebjk ebjm ebkl erbi erbk erbl erbm erdi erdk erdl erdm erfk erfl erfm erhk erhm eril erim erkm erlm)
    (fun ebdi => cybabcdihgfemjkl P ebab ebal ebbc ebcd ebdi ebef ebem ebfg ebgh ebhi ebjk ebjm ebkl))
    (fun ebbi => cybabihgfedcmjkl P ebab ebal ebbi ebcd ebcm ebde ebef ebfg ebgh ebhi ebjk ebjm ebkl))
    (fun ebhk => cybabcdefgmjihkl P ebab ebal ebbc ebcd ebde ebef ebfg ebgm ebhi ebhk ebij ebjm ebkl))
    (fun ebfk => cybabcdemjihgfkl P ebab ebal ebbc ebcd ebde ebem ebfg ebfk ebgh ebhi ebij ebjm ebkl))
    (fun ebdk => cybabcmjihgfedkl P ebab ebal ebbc ebcm ebde ebdk ebef ebfg ebgh ebhi ebij ebjm ebkl))
    (fun ebbk => cybalkbcdefghijm P ebal ebam ebbc ebbk ebcd ebde ebef ebfg ebgh ebhi ebij ebjm ebkl))
    (fun ebil => cybabcdefghilkjm P ebab ebam ebbc ebcd ebde ebef ebfg ebgh ebhi ebil ebjk ebjm ebkl))
    (fun ebfl => cybabcdeflkjihgm P ebab ebam ebbc ebcd ebde ebef ebfl ebgh ebgm ebhi ebij ebjk ebkl))
    (fun ebdl => cybabcdlkjihgfem P ebab ebam ebbc ebcd ebdl ebef ebem ebfg ebgh ebhi ebij ebjk ebkl))
    (fun ebbl => cybablkjihgfedcm P ebab ebam ebbl ebcd ebcm ebde ebef ebfg ebgh ebhi ebij ebjk ebkl))
    (fun eblm => deg12_0_2_4_6_9_11 P ebam ebcm ebem ebgm ebjm eblm))
    (fun ebkm => deg12_0_2_4_6_9_10 P ebam ebcm ebem ebgm ebjm ebkm))
    (fun ebim => deg12_0_2_4_6_8_9 P ebam ebcm ebem ebgm ebim ebjm))
    (fun ebhm => deg12_0_2_4_6_7_9 P ebam ebcm ebem ebgm ebhm ebjm))
    (fun ebfm => deg12_0_2_4_5_6_9 P ebam ebcm ebem ebfm ebgm ebjm))
    (fun ebdm => deg12_0_2_3_4_6_9 P ebam ebcm ebdm ebem ebgm ebjm))
    (fun ebbm => deg12_0_1_2_4_6_9 P ebam ebbm ebcm ebem ebgm ebjm)
theorem piece65775 (ebab : P.b 0 1) (ebal : P.b 0 11) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjm : P.b 9 12) (ebkl : P.b 10 11) : False :=
  fork1_12 P
    (fun erbm => fork3_12 P
    (fun erdm => fork5_12 P
    (fun erfm => fork6_12 P
    (fun ergm => fork8_12 P
    (fun erim => fork10_12 P
    (fun erkm => fork11_12 P
    (fun erlm => fork1_11 P
    (fun erbl => fork3_11 P
    (fun erdl => fork6_11 P
    (fun ergl => fork8_11 P
    (fun eril => fork1_10 P
    (fun erbk => fork3_10 P
    (fun erdk => fork5_10 P
    (fun erfk => fork8_10 P
    (fun erik => fork1_8 P
    (fun erbi => fork3_8 P
    (fun erdi => piece65758 P ebab ebal ebam ebbc ebcd ebcm ebde ebef ebem ebfg ebgh ebhi ebhm ebij ebjk ebjm ebkl erbi erbk erbl erbm erdi erdk erdl erdm erfk erfm ergl ergm erik eril erim erkm erlm)
    (fun ebdi => cybabcdihgfemjkl P ebab ebal ebbc ebcd ebdi ebef ebem ebfg ebgh ebhi ebjk ebjm ebkl))
    (fun ebbi => cybabihgfedcmjkl P ebab ebal ebbi ebcd ebcm ebde ebef ebfg ebgh ebhi ebjk ebjm ebkl))
    (fun ebik => cybabcdefghmjikl P ebab ebal ebbc ebcd ebde ebef ebfg ebgh ebhm ebij ebik ebjm ebkl))
    (fun ebfk => cybabcdemjihgfkl P ebab ebal ebbc ebcd ebde ebem ebfg ebfk ebgh ebhi ebij ebjm ebkl))
    (fun ebdk => cybabcmjihgfedkl P ebab ebal ebbc ebcm ebde ebdk ebef ebfg ebgh ebhi ebij ebjm ebkl))
    (fun ebbk => cybalkbcdefghijm P ebal ebam ebbc ebbk ebcd ebde ebef ebfg ebgh ebhi ebij ebjm ebkl))
    (fun ebil => cybabcdefghilkjm P ebab ebam ebbc ebcd ebde ebef ebfg ebgh ebhi ebil ebjk ebjm ebkl))
    (fun ebgl => cybabcdefglkjihm P ebab ebam ebbc ebcd ebde ebef ebfg ebgl ebhi ebhm ebij ebjk ebkl))
    (fun ebdl => cybabcdlkjihgfem P ebab ebam ebbc ebcd ebdl ebef ebem ebfg ebgh ebhi ebij ebjk ebkl))
    (fun ebbl => cybablkjihgfedcm P ebab ebam ebbl ebcd ebcm ebde ebef ebfg ebgh ebhi ebij ebjk ebkl))
    (fun eblm => deg12_0_2_4_7_9_11 P ebam ebcm ebem ebhm ebjm eblm))
    (fun ebkm => deg12_0_2_4_7_9_10 P ebam ebcm ebem ebhm ebjm ebkm))
    (fun ebim => deg12_0_2_4_7_8_9 P ebam ebcm ebem ebhm ebim ebjm))
    (fun ebgm => deg12_0_2_4_6_7_9 P ebam ebcm ebem ebgm ebhm ebjm))
    (fun ebfm => deg12_0_2_4_5_7_9 P ebam ebcm ebem ebfm ebhm ebjm))
    (fun ebdm => deg12_0_2_3_4_7_9 P ebam ebcm ebdm ebem ebhm ebjm))
    (fun ebbm => deg12_0_1_2_4_7_9 P ebam ebbm ebcm ebem ebhm ebjm)
end WildCycles.Table.Twelve
