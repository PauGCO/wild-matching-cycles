import Check11L00P00
import Check11L02P00
import Check11L03P00
import Check11L04P00
import Check11L15P00
import Check11L16P00
import Check11L21P00
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Ring.G11
variable (P : Panel 11)
theorem piece3254 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  fork1_11 P
    (fun erbl => fork3_11 P
    (fun erdl => fork5_11 P
    (fun erfl => fork10_11 P
    (fun erkl => fork1_10 P
    (fun erbk => fork3_10 P
    (fun erdk => fork1_3 P
    (fun erbd => fork1_5 P
    (fun erbf => fork3_5 P
    (fun erdf => fork6_11 P
    (fun ergl => fork7_11 P
    (fun erhl => fork8_11 P
    (fun eril => fork9_11 P
    (fun erjl => piece902 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebhi ebij ebjk erbd erbf erbk erbl erdf erdk erdl erfl ergl erhl eril erjl erkl)
    (fun ebjl => fork5_10 P
    (fun erfk => fork8_10 P
    (fun erik => fork1_8 P
    (fun erbi => fork3_8 P
    (fun erdi => piece1410 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebhi ebij ebjk ebjl erbd erbf erbi erbk erbl erdf erdi erdk erdl erfk erfl ergl erhl erik eril erkl)
    (fun ebdi => cybabcdihgfeljk P ebab ebak ebbc ebcd ebdi ebef ebel ebfg ebgh ebhi ebjk ebjl))
    (fun ebbi => cybabihgfedcljk P ebab ebak ebbi ebcd ebcl ebde ebef ebfg ebgh ebhi ebjk ebjl))
    (fun ebik => cybabcdefghikjl P ebab ebal ebbc ebcd ebde ebef ebfg ebgh ebhi ebik ebjk ebjl))
    (fun ebfk => cybabcdeljihgfk P ebab ebak ebbc ebcd ebde ebel ebfg ebfk ebgh ebhi ebij ebjl)))
    (fun ebil => fork9_11 P
    (fun erjl => fork1_9 P
    (fun erbj => fork3_9 P
    (fun erdj => fork5_9 P
    (fun erfj => fork1_7 P
    (fun erbh => fork3_7 P
    (fun erdh => fork7_10 P
    (fun erhk => fork1_13 P
    (fun erbn => piece1551 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebhi ebij ebil ebjk erbd erbf erbh erbj erbk erbl erbn erdf erdh erdj erdk erdl erfj ergl erhk erjl erkl)
    (fun ebbn => piece1555 P ebab ebak ebal ebbn ebcd ebcl ebde ebef ebfg ebgh ebhi ebij ebil ebjk erbf erbj erdf erdh ergl erhk erkl))
    (fun ebhk => cybabcdefghkjil P ebab ebal ebbc ebcd ebde ebef ebfg ebgh ebhk ebij ebil ebjk))
    (fun ebdh => cybabcdhgfelijk P ebab ebak ebbc ebcd ebdh ebef ebel ebfg ebgh ebij ebil ebjk))
    (fun ebbh => cybabhgfedclijk P ebab ebak ebbh ebcd ebcl ebde ebef ebfg ebgh ebij ebil ebjk))
    (fun ebfj => cybabcdelihgfjk P ebab ebak ebbc ebcd ebde ebel ebfg ebfj ebgh ebhi ebil ebjk))
    (fun ebdj => cybabclihgfedjk P ebab ebak ebbc ebcl ebde ebdj ebef ebfg ebgh ebhi ebil ebjk))
    (fun ebbj => cybakjbcdefghil P ebak ebal ebbc ebbj ebcd ebde ebef ebfg ebgh ebhi ebil ebjk))
    (fun ebjl => cybabcdefghiljk P ebab ebak ebbc ebcd ebde ebef ebfg ebgh ebhi ebil ebjk ebjl)))
    (fun ebhl => fork8_11 P
    (fun eril => fork1_8 P
    (fun erbi => fork3_8 P
    (fun erdi => fork5_8 P
    (fun erfi => fork1_6 P
    (fun erbg => fork3_6 P
    (fun erdg => fork6_10 P
    (fun ergk => piece2060 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebhi ebhl ebij ebjk erbd erbf erbg erbi erbk erbl erdf erdg erdi erdk erdl erfi erfl ergk ergl eril erkl)
    (fun ebgk => cybabcdefgkjihl P ebab ebal ebbc ebcd ebde ebef ebfg ebgk ebhi ebhl ebij ebjk))
    (fun ebdg => cybabcdgfelhijk P ebab ebak ebbc ebcd ebdg ebef ebel ebfg ebhi ebhl ebij ebjk))
    (fun ebbg => cybabgfedclhijk P ebab ebak ebbg ebcd ebcl ebde ebef ebfg ebhi ebhl ebij ebjk))
    (fun ebfi => cybabcdelhgfijk P ebab ebak ebbc ebcd ebde ebel ebfg ebfi ebgh ebhl ebij ebjk))
    (fun ebdi => cybabclhgfedijk P ebab ebak ebbc ebcl ebde ebdi ebef ebfg ebgh ebhl ebij ebjk))
    (fun ebbi => cybakjibcdefghl P ebak ebal ebbc ebbi ebcd ebde ebef ebfg ebgh ebhl ebij ebjk))
    (fun ebil => cybabcdefghlijk P ebab ebak ebbc ebcd ebde ebef ebfg ebgh ebhl ebij ebil ebjk)))
    (fun ebgl => fork7_11 P
    (fun erhl => fork5_10 P
    (fun erfk => fork1_7 P
    (fun erbh => fork3_7 P
    (fun erdh => fork5_7 P
    (fun erfh => piece3225 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebgl ebhi ebij ebjk erbd erbf erbh erbk erbl erdf erdh erdk erdl erfh erfk erfl erhl erkl)
    (fun ebfh => cybabcdelgfhijk P ebab ebak ebbc ebcd ebde ebel ebfg ebfh ebgl ebhi ebij ebjk))
    (fun ebdh => cybabclgfedhijk P ebab ebak ebbc ebcl ebde ebdh ebef ebfg ebgl ebhi ebij ebjk))
    (fun ebbh => cybakjihbcdefgl P ebak ebal ebbc ebbh ebcd ebde ebef ebfg ebgl ebhi ebij ebjk))
    (fun ebfk => cybabcdefkjihgl P ebab ebal ebbc ebcd ebde ebef ebfk ebgh ebgl ebhi ebij ebjk))
    (fun ebhl => cybabcdefglhijk P ebab ebak ebbc ebcd ebde ebef ebfg ebgl ebhi ebhl ebij ebjk)))
    (fun ebdf => cybabcledfghijk P ebab ebak ebbc ebcl ebde ebdf ebel ebfg ebgh ebhi ebij ebjk))
    (fun ebbf => cybakjihgfbcdel P ebak ebal ebbc ebbf ebcd ebde ebel ebfg ebgh ebhi ebij ebjk))
    (fun ebbd => cybabdclefghijk P ebab ebak ebbd ebcd ebcl ebef ebel ebfg ebgh ebhi ebij ebjk))
    (fun ebdk => cybabcdkjihgfel P ebab ebal ebbc ebcd ebdk ebef ebel ebfg ebgh ebhi ebij ebjk))
    (fun ebbk => cybabkjihgfedcl P ebab ebal ebbk ebcd ebcl ebde ebef ebfg ebgh ebhi ebij ebjk))
    (fun ebkl => cybabcdefghijkl P ebab ebal ebbc ebcd ebde ebef ebfg ebgh ebhi ebij ebjk ebkl))
    (fun ebfl => cybabcdelfghijk P ebab ebak ebbc ebcd ebde ebel ebfg ebfl ebgh ebhi ebij ebjk))
    (fun ebdl => cybabcdlefghijk P ebab ebak ebbc ebcd ebdl ebef ebel ebfg ebgh ebhi ebij ebjk))
    (fun ebbl => cybablcdefghijk P ebab ebak ebbl ebcd ebcl ebde ebef ebfg ebgh ebhi ebij ebjk)
theorem piece4329 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) : False :=
  fork1_11 P
    (fun erbl => fork3_11 P
    (fun erdl => fork5_11 P
    (fun erfl => fork7_11 P
    (fun erhl => fork10_11 P
    (fun erkl => fork1_10 P
    (fun erbk => fork5_10 P
    (fun erfk => fork1_5 P
    (fun erbf => fork1_7 P
    (fun erbh => fork1_3 P
    (fun erbd => fork3_7 P
    (fun erdh => fork4_11 P
    (fun erel => fork8_11 P
    (fun eril => piece4198 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebfg ebgh ebgl ebhi ebij ebjk erbd erbf erbh erbk erbl erdh erdl erel erfk erfl erhl eril erkl)
    (fun ebil => fork9_11 P
    (fun erjl => fork7_10 P
    (fun erhk => fork5_7 P
    (fun erfh => fork1_9 P
    (fun erbj => fork7_9 P
    (fun erhj => fork3_9 P
    (fun erdj => piece4305 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebfg ebgh ebgl ebhi ebij ebil ebjk erbd erbf erbh erbj erbk erbl erdh erdj erdl erel erfh erfk erhj erhk erjl erkl)
    (fun ebdj => cybabclihgfedjk P ebab ebak ebbc ebcl ebde ebdj ebef ebfg ebgh ebhi ebil ebjk))
    (fun ebhj => cybabcdefglihjk P ebab ebak ebbc ebcd ebde ebef ebfg ebgl ebhi ebhj ebil ebjk))
    (fun ebbj => cybakjbcdefghil P ebak ebal ebbc ebbj ebcd ebde ebef ebfg ebgh ebhi ebil ebjk))
    (fun ebfh => cybabcdefhglijk P ebab ebak ebbc ebcd ebde ebef ebfh ebgh ebgl ebij ebil ebjk))
    (fun ebhk => cybabcdefghkjil P ebab ebal ebbc ebcd ebde ebef ebfg ebgh ebhk ebij ebil ebjk))
    (fun ebjl => cybabcdefghiljk P ebab ebak ebbc ebcd ebde ebef ebfg ebgh ebhi ebil ebjk ebjl)))
    (fun ebel => fork3_10 P
    (fun erdk => fork3_5 P
    (fun erdf => fork5_7 P
    (fun erfh => piece3225 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebgl ebhi ebij ebjk erbd erbf erbh erbk erbl erdf erdh erdk erdl erfh erfk erfl erhl erkl)
    (fun ebfh => cybabcdelgfhijk P ebab ebak ebbc ebcd ebde ebel ebfg ebfh ebgl ebhi ebij ebjk))
    (fun ebdf => cybabcdfelghijk P ebab ebak ebbc ebcd ebdf ebef ebel ebgh ebgl ebhi ebij ebjk))
    (fun ebdk => cybabcdkjihgfel P ebab ebal ebbc ebcd ebdk ebef ebel ebfg ebgh ebhi ebij ebjk)))
    (fun ebdh => cybabclgfedhijk P ebab ebak ebbc ebcl ebde ebdh ebef ebfg ebgl ebhi ebij ebjk))
    (fun ebbd => cybakjihgfedbcl P ebak ebal ebbc ebbd ebcl ebde ebef ebfg ebgh ebhi ebij ebjk))
    (fun ebbh => cybakjihbcdefgl P ebak ebal ebbc ebbh ebcd ebde ebef ebfg ebgl ebhi ebij ebjk))
    (fun ebbf => cybabfedclghijk P ebab ebak ebbf ebcd ebcl ebde ebef ebgh ebgl ebhi ebij ebjk))
    (fun ebfk => cybabcdefkjihgl P ebab ebal ebbc ebcd ebde ebef ebfk ebgh ebgl ebhi ebij ebjk))
    (fun ebbk => cybabkjihgfedcl P ebab ebal ebbk ebcd ebcl ebde ebef ebfg ebgh ebhi ebij ebjk))
    (fun ebkl => cybabcdefghijkl P ebab ebal ebbc ebcd ebde ebef ebfg ebgh ebhi ebij ebjk ebkl))
    (fun ebhl => cybabcdefglhijk P ebab ebak ebbc ebcd ebde ebef ebfg ebgl ebhi ebhl ebij ebjk))
    (fun ebfl => cybabcdeflghijk P ebab ebak ebbc ebcd ebde ebef ebfl ebgh ebgl ebhi ebij ebjk))
    (fun ebdl => cybabcldefghijk P ebab ebak ebbc ebcl ebde ebdl ebef ebfg ebgh ebhi ebij ebjk))
    (fun ebbl => cybablcdefghijk P ebab ebak ebbl ebcd ebcl ebde ebef ebfg ebgh ebhi ebij ebjk)
end WildCycles.Ring.G11
