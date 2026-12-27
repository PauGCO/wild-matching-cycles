import Check11L00P00
import Check11L01P00
import Check11L02P00
import Check11L03P00
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Ring.G11
variable (P : Panel 11)
theorem piece902 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbk : P.r 1 10) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdk : P.r 3 10) (erdl : P.r 3 11) (erfl : P.r 5 11) (ergl : P.r 6 11) (erhl : P.r 7 11) (eril : P.r 8 11) (erjl : P.r 9 11) (erkl : P.r 10 11) : False :=
  fork1_13 P
    (fun erbn => fork3_13 P
    (fun erdn => fork5_13 P
    (fun erfn => piece812 P ebab ebak ebal ebbc ebcd ebcl ebde ebef ebel ebfg ebgh ebhi ebij ebjk erbd erbf erbk erbl erbn erdf erdk erdl erdn erfl erfn ergl erhl eril erjl erkl)
    (fun ebfn => fork2_13 P
    (fun ercn => fork6_13 P
    (fun ergn => fork10_13 P
    (fun erkn => fork0_13 P
    (fun eran => fork7_13 P
    (fun erhn => fork1_12 P
    (fun erbm => piece4 P ebab ebak ebbc ebcd ebde ebef ebfg ebhi ebij ebjk erbf erbm erdf erdk ergl ergn erhl erhn erkn)
    (fun ebbm => piece9 P ebak ebal ebbc ebbm ebcd ebde ebef ebel ebfg ebgh ebhi ebij ebjk eran erbf erbl erdf erdk ergl erkn))
    (fun ebhn => fork6_8 P
    (fun ergi => fork2_6 P
    (fun ercg => cyrbfdkligcn P erbf erbn ercg ercn erdf erdk ergi eril erkl)
    (fun ebcg => cybakjihnfgcdel P ebak ebal ebcd ebcg ebde ebel ebfg ebfn ebhi ebhn ebij ebjk))
    (fun ebgi => cybabcdefnhgijk P ebab ebak ebbc ebcd ebde ebef ebfn ebgh ebgi ebhn ebij ebjk)))
    (fun eban => fork3_6 P
    (fun erdg => fork1_9 P
    (fun erbj => fork2_10 P
    (fun erck => cyrbjlfdgnck P erbj erbk erck ercn erdf erdg erfl ergn erjl)
    (fun ebck => cybaledckjihgfn P ebal eban ebcd ebck ebde ebel ebfg ebfn ebgh ebhi ebij ebjk))
    (fun ebbj => cybaledcbjihgfn P ebal eban ebbc ebbj ebcd ebde ebel ebfg ebfn ebgh ebhi ebij))
    (fun ebdg => cybakjihgdclefn P ebak eban ebcd ebcl ebdg ebef ebel ebfn ebgh ebhi ebij ebjk)))
    (fun ebkn => fork9_13 P
    (fun erjn => fork1_8 P
    (fun erbi => fork3_8 P
    (fun erdi => fork1_7 P
    (fun erbh => fork3_7 P
    (fun erdh => fork5_9 P
    (fun erfj => cyrbfjnglhdi P erbf erbi erdh erdi erfj ergl ergn erhl erjn)
    (fun ebfj => fork2_9 P
    (fun ercj => fork2_6 P
    (fun ercg => cyrbhdflgcjn P erbh erbn ercg ercj erdf erdh erfl ergl erjn)
    (fun ebcg => cybaknfjihgcdel P ebak ebal ebcd ebcg ebde ebel ebfj ebfn ebgh ebhi ebij ebkn))
    (fun ebcj => cybaknfghijcdel P ebak ebal ebcd ebcj ebde ebel ebfg ebfn ebgh ebhi ebij ebkn)))
    (fun ebdh => cybabcdhijknfel P ebab ebal ebbc ebcd ebdh ebef ebel ebfn ebhi ebij ebjk ebkn))
    (fun ebbh => cybabhijknfedcl P ebab ebal ebbh ebcd ebcl ebde ebef ebfn ebhi ebij ebjk ebkn))
    (fun ebdi => cybabcledihgfnk P ebab ebak ebbc ebcl ebde ebdi ebel ebfg ebfn ebgh ebhi ebkn))
    (fun ebbi => cybaknfghibcdel P ebak ebal ebbc ebbi ebcd ebde ebel ebfg ebfn ebgh ebhi ebkn))
    (fun ebjn => cybabcdefghijnk P ebab ebak ebbc ebcd ebde ebef ebfg ebgh ebhi ebij ebjn ebkn)))
    (fun ebgn => cybabcdefnghijk P ebab ebak ebbc ebcd ebde ebef ebfn ebgh ebgn ebhi ebij ebjk))
    (fun ebcn => cybakjihgfncdel P ebak ebal ebcd ebcn ebde ebel ebfg ebfn ebgh ebhi ebij ebjk)))
    (fun ebdn => fork0_13 P
    (fun eran => fork6_13 P
    (fun ergn => fork9_13 P
    (fun erjn => fork5_13 P
    (fun erfn => fork10_13 P
    (fun erkn => fork7_13 P
    (fun erhn => fork1_12 P
    (fun erbm => piece4 P ebab ebak ebbc ebcd ebde ebef ebfg ebhi ebij ebjk erbf erbm erdf erdk ergl ergn erhl erhn erkn)
    (fun ebbm => piece9 P ebak ebal ebbc ebbm ebcd ebde ebef ebel ebfg ebgh ebhi ebij ebjk eran erbf erbl erdf erdk ergl erkn))
    (fun ebhn => fork8_13 P
    (fun erin => fork5_10 P
    (fun erfk => fork1_9 P
    (fun erbj => fork6_9 P
    (fun ergj => cyrbdfknilgj P erbd erbj erdf erfk ergj ergl eril erin erkn)
    (fun ebgj => cybabcdnhijgfel P ebab ebal ebbc ebcd ebdn ebef ebel ebfg ebgj ebhi ebhn ebij))
    (fun ebbj => cybakjbcdnhgfel P ebak ebal ebbc ebbj ebcd ebdn ebef ebel ebfg ebgh ebhn ebjk))
    (fun ebfk => cybabcdnhijkfel P ebab ebal ebbc ebcd ebdn ebef ebel ebfk ebhi ebhn ebij ebjk))
    (fun ebin => cybabcdefghnijk P ebab ebak ebbc ebcd ebde ebef ebfg ebgh ebhn ebij ebin ebjk)))
    (fun ebkn => fork1_8 P
    (fun erbi => fork0_9 P
    (fun eraj => cyrajlibkdfn P eraj eran erbi erbk erdf erdk erfn eril erjl)
    (fun ebaj => cybajihgfelcdnk P ebaj ebak ebcd ebcl ebdn ebef ebel ebfg ebgh ebhi ebij ebkn))
    (fun ebbi => cybakndefghibcl P ebak ebal ebbc ebbi ebcl ebde ebdn ebef ebfg ebgh ebhi ebkn)))
    (fun ebfn => fork1_7 P
    (fun erbh => fork7_9 P
    (fun erhj => cyrbfdklgnjh P erbf erbh erdf erdk ergl ergn erhj erjn erkl)
    (fun ebhj => cybabclednfghjk P ebab ebak ebbc ebcl ebde ebdn ebel ebfg ebfn ebgh ebhj ebjk))
    (fun ebbh => cybakjihbcdnfel P ebak ebal ebbc ebbh ebcd ebdn ebef ebel ebfn ebhi ebij ebjk)))
    (fun ebjn => cybabcdnjihgfel P ebab ebal ebbc ebcd ebdn ebef ebel ebfg ebgh ebhi ebij ebjn))
    (fun ebgn => cybabclednghijk P ebab ebak ebbc ebcl ebde ebdn ebel ebgh ebgn ebhi ebij ebjk))
    (fun eban => cybakjihgfelcdn P ebak eban ebcd ebcl ebdn ebef ebel ebfg ebgh ebhi ebij ebjk)))
    (fun ebbn => fork0_13 P
    (fun eran => fork6_13 P
    (fun ergn => fork9_13 P
    (fun erjn => fork5_13 P
    (fun erfn => fork10_13 P
    (fun erkn => fork7_13 P
    (fun erhn => fork1_12 P
    (fun erbm => piece4 P ebab ebak ebbc ebcd ebde ebef ebfg ebhi ebij ebjk erbf erbm erdf erdk ergl ergn erhl erhn erkn)
    (fun ebbm => piece9 P ebak ebal ebbc ebbm ebcd ebde ebef ebel ebfg ebgh ebhi ebij ebjk eran erbf erbl erdf erdk ergl erkn))
    (fun ebhn => fork8_13 P
    (fun erin => fork5_10 P
    (fun erfk => fork1_9 P
    (fun erbj => fork6_9 P
    (fun ergj => cyrbdfknilgj P erbd erbj erdf erfk ergj ergl eril erin erkn)
    (fun ebgj => cybabnhijgfedcl P ebab ebal ebbn ebcd ebcl ebde ebef ebfg ebgj ebhi ebhn ebij))
    (fun ebbj => cybakjbnhgfedcl P ebak ebal ebbj ebbn ebcd ebcl ebde ebef ebfg ebgh ebhn ebjk))
    (fun ebfk => cybabnhijkfedcl P ebab ebal ebbn ebcd ebcl ebde ebef ebfk ebhi ebhn ebij ebjk))
    (fun ebin => cybabcdefghnijk P ebab ebak ebbc ebcd ebde ebef ebfg ebgh ebhn ebij ebin ebjk)))
    (fun ebkn => fork1_8 P
    (fun erbi => fork0_9 P
    (fun eraj => cyrajlibkdfn P eraj eran erbi erbk erdf erdk erfn eril erjl)
    (fun ebaj => cybajihgfedcbnk P ebaj ebak ebbc ebbn ebcd ebde ebef ebfg ebgh ebhi ebij ebkn))
    (fun ebbi => cybaknbihgfedcl P ebak ebal ebbi ebbn ebcd ebcl ebde ebef ebfg ebgh ebhi ebkn)))
    (fun ebfn => fork1_7 P
    (fun erbh => fork7_9 P
    (fun erhj => cyrbfdklgnjh P erbf erbh erdf erdk ergl ergn erhj erjn erkl)
    (fun ebhj => cybakjhgfnbcdel P ebak ebal ebbc ebbn ebcd ebde ebel ebfg ebfn ebgh ebhj ebjk))
    (fun ebbh => cybakjihbnfedcl P ebak ebal ebbh ebbn ebcd ebcl ebde ebef ebfn ebhi ebij ebjk)))
    (fun ebjn => cybabnjihgfedcl P ebab ebal ebbn ebcd ebcl ebde ebef ebfg ebgh ebhi ebij ebjn))
    (fun ebgn => cybakjihgnbcdel P ebak ebal ebbc ebbn ebcd ebde ebel ebgh ebgn ebhi ebij ebjk))
    (fun eban => cybakjihgfedcbn P ebak eban ebbc ebbn ebcd ebde ebef ebfg ebgh ebhi ebij ebjk))
theorem piece1454 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (eren : P.r 4 13) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork4_9 P
    (fun erej => cyrbdfhklnej P erbd erbj erdf erej eren erfh erhk erkl erln)
    (fun ebej => fork4_7 P
    (fun ereh => cyrbdfjlkneh P erbd erbh erdf ereh eren erfj erjl erkl erkn)
    (fun ebeh => piece1452 P ebab ebad ebaf ebah ebaj ebbc ebcd ebcf ebch ebcj ebcl ebde ebdg ebef ebeh ebej ebgh ebgj ebgn ebhi ebij ebil ebjk erbd erbf erbh erbj erbk erbl erbn erdf erdh erdk eren erfh erfj erfk ergl erhj erhk erjl erjn erkl erkn erln))
theorem piece1530 (ebab : P.b 0 1) (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork2_13 P
    (fun ercn => fork2_10 P
    (fun erck => cyrbdfhjlnck P erbd erbk erck ercn erdf erfh erhj erjl erln)
    (fun ebck => piece1494 P ebab ebak eban ebbc ebbg ebcd ebck ebde ebdg ebef ebel ebfg ebgh ebgj ebgk ebhi ebij ebil erbd erbf erbh erbj erbk ercn erdf erdk erfh erfj erhj erhk erjl erkl erkn erln))
    (fun ebcn => piece1529 P ebab ebak eban ebbc ebcd ebcl ebcn ebde ebdg ebef ebel ebfg ebgh ebgj ebgk ebhi ebij ebil erbd erbf erbh erbj erbk erbn erdf erdh erdk erdn erfh erfj erfk erhj erhk erjl erkl erkn erln)
theorem piece1600 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebci : P.b 2 8) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbn : P.r 1 13) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdn : P.r 3 13) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork2_5 P
    (fun ercf => cyrbdgiklncf P erbd erbf ercf ercn erdg ergi erik erkl erln)
    (fun ebcf => fork2_10 P
    (fun erck => cyrbdfiglnck P erbd erbk erck ercn erdf erfi ergi ergl erln)
    (fun ebck => piece1598 P ebab ebad ebaf ebai ebbc ebbj ebcd ebcf ebci ebck ebcl ebde ebef ebel ebgh ebgj ebhi ebij ebjk ebjn erbd erbf erbg erbi erbn erdf erdg erdn erfi erfk ergi ergk ergl erik erkl erln))
theorem piece1630 (ebab : P.b 0 1) (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebci : P.b 2 8) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdj : P.b 3 9) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbl : P.r 1 11) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdn : P.r 3 13) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (ergn : P.r 6 13) (erik : P.r 8 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork2_6 P
    (fun ercg => cyrbdfiklncg P erbd erbg ercg ercn erdf erfi erik erkl erln)
    (fun ebcg => fork2_9 P
    (fun ercj => cyrbdfigncjl P erbd erbl ercj ercn erdf erfi ergi ergn erjl)
    (fun ebcj => piece1628 P ebab ebak eban ebbc ebbj ebcd ebcg ebci ebcj ebck ebde ebdj ebef ebel ebfg ebfj ebgh ebgj ebhi ebhl ebij erbd erbf erbg erbi erdf erdg erdn erfi erfk ergi ergk ergl erik erkl erln))
theorem piece1727 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebag : P.b 0 6) (ebai : P.b 0 8) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebcg : P.b 2 6) (ebci : P.b 2 8) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdn : P.r 3 13) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork4_13 P
    (fun eren => fork4_6 P
    (fun ereg => cyrbdfilkneg P erbd erbg erdf ereg eren erfi eril erkl erkn)
    (fun ebeg => piece1703 P ebab ebaf ebak ebbc ebcd ebck ebde ebef ebeg ebfg ebgh ebhi ebij ebjk eran erbd erbf erdf erdn eren erfi ergi ergk ergl erkl erkn))
    (fun eben => fork11_13 P
    (fun erln => piece1724 P ebab ebad ebag ebai ebak ebbc ebcf ebcg ebci ebck ebcl ebde ebef ebel eben ebgh ebhi ebhl ebij ebjk ebjl erbd erbf erbg erbi erbn erdf erdg erdn erfi erfk ergi ergk ergl erik erkl erln)
    (fun ebln => cybadenlckjihgf P ebad ebaf ebck ebcl ebde eben ebfg ebgh ebhi ebij ebjk ebln))
theorem piece1765 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebag : P.b 0 6) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebel : P.b 4 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdi : P.r 3 8) (erdn : P.r 3 13) (eren : P.r 4 13) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork4_8 P
    (fun erei => cyrbdfkglnei P erbd erbi erdf erei eren erfk ergk ergl erln)
    (fun ebei => fork4_10 P
    (fun erek => cyrbdfiglnek P erbd erbk erdf erek eren erfi ergi ergl erln)
    (fun ebek => piece1763 P ebab ebad ebaf ebag ebak ebbc ebcd ebcl ebcn ebde ebei ebek ebel ebgh ebhi ebhl ebij ebjk ebjl erbd erbf erbg erbi erbn erdf erdg erdi erdn eren erfi erfk ergi ergk ergl erik erkl erln))
theorem piece1816 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcg : P.b 2 6) (ebci : P.b 2 8) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeg : P.b 4 6) (ebei : P.b 4 8) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdk : P.r 3 10) (erdn : P.r 3 13) (erfi : P.r 5 8) (erfk : P.r 5 10) (erfl : P.r 5 11) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (ergn : P.r 6 13) (erik : P.r 8 10) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork7_13 P
    (fun erhn => fork3_7 P
    (fun erdh => cyrbdhnlkgif P erbd erbf erdh erfi ergi ergk erhn erkl erln)
    (fun ebdh => piece1797 P ebab ebak ebal eban ebbc ebcd ebck ebcl ebde ebdh ebef ebei ebek ebel ebhi ebij ebjl erbd erbf erbk erbn erdf erdg erdk erfi ergi ergk ergl erhn erik erkl erln))
    (fun ebhn => piece1815 P ebab ebak eban ebbc ebbe ebcd ebcg ebci ebck ebde ebef ebeg ebei ebek ebel ebgh ebhi ebhl ebhn ebij ebjk ebjl erbd erbf erbg erbi erbk erdf erdg erdn erfi erfk erfl ergi ergk ergl ergn erik erkl erkn erln)
theorem piece1867 (ebab : P.b 0 1) (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdn : P.r 3 13) (eren : P.r 4 13) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (erik : P.r 8 10) (erin : P.r 8 13) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork4_8 P
    (fun erei => cyrbdfkglnei P erbd erbi erdf erei eren erfk ergk ergl erln)
    (fun ebei => fork4_6 P
    (fun ereg => cyrbdfiklneg P erbd erbg erdf ereg eren erfi erik erkl erln)
    (fun ebeg => piece1865 P ebab ebak eban ebbc ebcd ebcl ebcn ebde ebef ebeg ebei ebek ebgh ebhi ebhl ebij ebjk ebjl erbd erbf erbg erbi erdf erdg erdn erfi erfk ergi ergk ergl erik erin erkl erln))
theorem piece1896 (ebab : P.b 0 1) (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (eben : P.b 4 13) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdl : P.r 3 11) (erdn : P.r 3 13) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork7_13 P
    (fun erhn => fork7_10 P
    (fun erhk => cyrbdfiglnhk P erbd erbk erdf erfi ergi ergl erhk erhn erln)
    (fun ebhk => piece1887 P ebab ebak eban ebbc ebcd ebcl ebcn ebde ebef ebel eben ebgh ebhi ebhk ebij ebjk ebjl erbd erbf erbg erbl erbn erdf erdg erdl erdn erfi ergi ergk erhn erik erkl erln))
    (fun ebhn => fork1_12 P
    (fun erbm => piece1890 P ebab ebak ebbc ebcd ebel eben ebhi ebhl ebij ebjk erbf erbl erbm erdf erdn erfi ergi ergk erkl erln)
    (fun ebbm => piece1894 P ebab ebak ebbm ebcd ebcl ebcn ebde ebel eben ebhi ebhl ebhn ebij ebjk erbf erbn erdl erfi ergi ergk erkl))
theorem piece1915 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbh : P.b 1 7) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfh : P.b 5 7) (ebgh : P.b 6 7) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdn : P.r 3 13) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork4_13 P
    (fun eren => fork4_8 P
    (fun erei => cyrbdfkglnei P erbd erbi erdf erei eren erfk ergk ergl erln)
    (fun ebei => piece1912 P ebab ebak ebbc ebcd ebck ebde ebef ebei ebfg ebgh ebgn ebhi ebhk ebij ebjk eran erbd erbf erbg ercn erdf erdg erdn eren erfi ergi ergk erik erkl erln))
    (fun eben => cybabhfgnedckji P ebab ebai ebbh ebcd ebck ebde eben ebfg ebfh ebgn ebij ebjk)
theorem piece1945 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (ebkn : P.b 10 13) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdn : P.r 3 13) (eren : P.r 4 13) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (ergn : P.r 6 13) (erhn : P.r 7 13) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) : False :=
  fork2_8 P
    (fun erci => cyrbdfklgnci P erbd erbi erci ercn erdf erfk ergl ergn erkl)
    (fun ebci => fork1_4 P
    (fun erbe => cyrbdfiklgne P erbd erbe erdf eren erfi ergl ergn erik erkl)
    (fun ebbe => piece1943 P ebab ebak ebbc ebbe ebcd ebci ebck ebde ebef ebfg ebgh ebhi ebij ebjk ebjl ebkn eran erbd erbf erbg erdf erdg erdn eren erfi ergi ergk ergl ergn erhn erik eril erin erkl))
theorem piece1971 (ebab : P.b 0 1) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebin : P.b 8 13) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdn : P.r 3 13) (eren : P.r 4 13) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (erhn : P.r 7 13) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork7_10 P
    (fun erhk => cyrbdfiglnhk P erbd erbk erdf erfi ergi ergl erhk erhn erln)
    (fun ebhk => fork1_4 P
    (fun erbe => cyrbdfigklne P erbd erbe erdf eren erfi ergi ergk erkl erln)
    (fun ebbe => piece1969 P ebab ebbc ebbe ebcd ebde ebef ebfg ebgh ebhi ebhk ebij ebin ebjk eran erbd erbf erbg erbi erbk ercn erdf erdg erdn eren erfi erfk ergi ergk ergl erik erkl erln))
theorem piece2005 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebdj : P.b 3 9) (ebdn : P.b 3 13) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdg : P.r 3 6) (eren : P.r 4 13) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (erik : P.r 8 10) (erin : P.r 8 13) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork2_10 P
    (fun erck => cyrbdfiglnck P erbd erbk erck ercn erdf erfi ergi ergl erln)
    (fun ebck => fork4_8 P
    (fun erei => cyrbdfkglnei P erbd erbi erdf erei eren erfk ergk ergl erln)
    (fun ebei => piece2003 P ebab ebak ebbc ebbe ebcd ebck ebdj ebdn ebef ebei ebfg ebgh ebhi ebhk ebij ebjk eran erbd erbf erbg ercn erdf erdg eren erfi ergi ergk erik erin erkl erkn erln))
theorem piece2042 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebei : P.b 4 8) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbg : P.r 1 6) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdg : P.r 3 6) (erdi : P.r 3 8) (eren : P.r 4 13) (erfi : P.r 5 8) (erfl : P.r 5 11) (erfn : P.r 5 13) (ergi : P.r 6 8) (ergk : P.r 6 10) (erik : P.r 8 10) (erkl : P.r 10 11) : False :=
  fork4_6 P
    (fun ereg => cyrbdiklfneg P erbd erbg erdi ereg eren erfl erfn erik erkl)
    (fun ebeg => fork10_13 P
    (fun erkn => piece2039 P ebab ebak ebal ebbc ebbn ebcd ebck ebde ebef ebeg ebei ebel ebfg ebgh ebhi ebhk ebij ebjk ebjl eran erbd erbf ercn erdf erdg erfi ergi ergk erik erkl erkn)
    (fun ebkn => cybabnkjihgedcl P ebab ebal ebbn ebcd ebcl ebde ebeg ebgh ebhi ebij ebjk ebkn))
theorem piece2118 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebai : P.b 0 8) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebci : P.b 2 8) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdj : P.b 3 9) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebhj : P.b 7 9) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfn : P.r 5 13) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork4_13 P
    (fun eren => fork4_7 P
    (fun ereh => cyrbdfiklneh P erbd erbh erdf ereh eren erfi erik erkl erln)
    (fun ebeh => piece2104 P ebab ebad ebaf ebai ebbc ebcd ebcf ebch ebci ebck ebcl ebde ebdj ebef ebeh ebfg ebgh ebgl ebhi ebij ebjk ebjn erbd erbf erbh erbi erbl erbn erdf erdh erdi erdn eren erfh erfi erhk erik eril erjl erkl erkn erln))
    (fun eben => piece2117 P ebab ebad ebaf ebal ebbc ebbj ebcd ebcf ebcj ebcl ebde ebef ebel eben ebgh ebgl ebhi ebhj ebij ebjn erbd erbf erbh erdf erdh erdn erfh erfn erhk erik eril erln)
theorem piece2195 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebin : P.b 8 13) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork4_13 P
    (fun eren => fork4_7 P
    (fun ereh => cyrbdfjlkneh P erbd erbh erdf ereh eren erfj erjl erkl erkn)
    (fun ebeh => piece2181 P ebab ebad ebaf ebah ebbc ebcd ebcf ebch ebcj ebck ebcl ebde ebdi ebef ebeh ebfg ebgh ebgl ebij ebin ebjk erbd erbf erbh erbj erbk erbl erdf erdh erdj erdk eren erfh erfj erhj erhk eril erjl erjn erkl erkn erln))
    (fun eben => piece2194 P ebab ebad ebaf ebal ebbc ebbi ebcd ebcf ebcj ebcl ebde ebef ebel eben ebgh ebgl ebhi ebij ebin erbd erbf erbh erdf erdh erdk erfh erfk erhj erjl erkl erkn erln)
theorem piece2261 (ebab : P.b 0 1) (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfk : P.r 5 10) (erfn : P.r 5 13) (erhk : P.r 7 10) (erhl : P.r 7 11) (eril : P.r 8 11) (erin : P.r 8 13) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork9_13 P
    (fun erjn => cyrbdhkfinjl P erbd erbl erdh erfi erfk erhk erin erjl erjn)
    (fun ebjn => fork8_10 P
    (fun erik => piece2258 P ebab ebak eban ebbc ebcd ebch ebck ebcl ebde ebef ebel ebfg ebfj ebgh ebgl erbd erbf erbh erbn erdf erdh erfh erfi erfn erhk erhl erik eril erin erjl erkl erkn erln)
    (fun ebik => cybakihcdelgfjn P ebak eban ebcd ebch ebde ebel ebfg ebfj ebgl ebhi ebik ebjn))
theorem piece2294 (ebab : P.b 0 1) (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbk : P.r 1 10) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erfh : P.r 5 7) (erfk : P.r 5 10) (erhk : P.r 7 10) (erhn : P.r 7 13) (eril : P.r 8 11) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork8_10 P
    (fun erik => cyrbdfhnjlik P erbd erbk erdf erfh erhn erik eril erjl erjn)
    (fun ebik => fork5_8 P
    (fun erfi => cyrbdhknjlif P erbd erbf erdh erfi erhk eril erjl erjn erkn)
    (fun ebfi => piece2292 P ebab ebak eban ebbc ebcd ebch ebck ebcl ebde ebef ebel ebfg ebfi ebgh ebgl ebhi ebik ebjk erbd erbf erbk erbl erdf erdh erdk erfh erfk eril erjl erjn erkl erkn erln))
theorem piece2321 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbk : P.r 1 10) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdl : P.r 3 11) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfk : P.r 5 10) (erfl : P.r 5 11) (eril : P.r 8 11) (erin : P.r 8 13) (erjl : P.r 9 11) (erln : P.r 11 13) : False :=
  fork7_10 P
    (fun erhk => fork1_8 P
    (fun erbi => piece2317 P ebab ebak eban ebbc ebbj ebcd ebcl ebcn ebde ebef ebeh ebek ebfg ebgh ebgl ebhi erbd erbf erbh erbi erbk erbn erdf erdh erdl erdn erfh erfk erfl erhk eril erin erjl erln)
    (fun ebbi => cybakjbihefglcn P ebak eban ebbi ebbj ebcl ebcn ebef ebeh ebfg ebgl ebhi ebjk))
    (fun ebhk => cybakhijbcdefgl P ebak ebal ebbc ebbj ebcd ebde ebef ebfg ebgl ebhi ebhk ebij)
theorem piece2341 (ebab : P.b 0 1) (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebin : P.b 8 13) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbk : P.r 1 10) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (eren : P.r 4 13) (erfh : P.r 5 7) (erfk : P.r 5 10) (erhk : P.r 7 10) (erhl : P.r 7 11) (erhn : P.r 7 13) (eril : P.r 8 11) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork4_10 P
    (fun erek => cyrbdfhljnek P erbd erbk erdf erek eren erfh erhl erjl erjn)
    (fun ebek => fork4_7 P
    (fun ereh => cyrbdfkljneh P erbd erbh erdf ereh eren erfk erjl erjn erkl)
    (fun ebeh => piece2339 P ebab ebak eban ebbc ebcd ebcl ebcn ebef ebeh ebek ebel ebfg ebgh ebgl ebhi ebin ebjk erbd erbf erbk erbl erdf erdh erdk eren erfh erfk erhk erhn eril erjl erjn erkl erkn erln))
theorem piece2362 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebel : P.b 4 11) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdl : P.r 3 11) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfn : P.r 5 13) (erhk : P.r 7 10) (eril : P.r 8 11) (erin : P.r 8 13) (erjl : P.r 9 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork1_8 P
    (fun erbi => fork9_13 P
    (fun erjn => cyrbinjldfhk P erbi erbk erdf erdl erfh erhk erin erjl erjn)
    (fun ebjn => piece2359 P ebab ebak eban ebbc ebbj ebcd ebcl ebcn ebde ebef ebel ebfg ebgh ebgk ebhi ebjk ebjn erbd erbf erbh erbl erbn erdf erdh erdl erdn erfh erfn erhk eril erin erjl erkn erln))
    (fun ebbi => cybakjbihgdcnel P ebak ebal ebbi ebbj ebcd ebcn ebdg ebel eben ebgh ebhi ebjk)
theorem piece2396 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbk : P.r 1 10) (erbl : P.r 1 11) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdl : P.r 3 11) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfk : P.r 5 10) (eril : P.r 8 11) (erin : P.r 8 13) (erjl : P.r 9 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork1_9 P
    (fun erbj => cyrbdhfknilj P erbd erbj erdh erfh erfk eril erin erjl erkn)
    (fun ebbj => fork7_10 P
    (fun erhk => piece2393 P ebab ebak ebal ebbc ebbj ebcd ebcl ebcn ebde ebef ebel eben ebfg ebgh ebgl ebhi ebjk erbf erbh erbk erbl erbn erdf erdl erdn erfh erhk eril erjl erkn erln)
    (fun ebhk => cybakhijbcngfel P ebak ebal ebbc ebbj ebcn ebef ebel ebfg ebgn ebhi ebhk ebij))
theorem piece2498 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebai : P.b 0 8) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebci : P.b 2 8) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebei : P.b 4 8) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdi : P.r 3 8) (erdn : P.r 3 13) (eren : P.r 4 13) (erfh : P.r 5 7) (erfi : P.r 5 8) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork4_7 P
    (fun ereh => cyrbdfilkneh P erbd erbh erdf ereh eren erfi eril erkl erkn)
    (fun ebeh => fork1_4 P
    (fun erbe => cyrbdfhkline P erbd erbe erdf eren erfh erhk eril erin erkl)
    (fun ebbe => piece2496 P ebab ebaf ebai ebak ebbc ebbe ebcd ebch ebci ebck ebcl ebde ebef ebeh ebei ebfg ebgh ebgl ebhi ebij ebjk ebjl eran erbd erbf erbh erbi erbn erdf erdh erdi erdn erfh erfi erhk erhl erik eril erin erkl erkn))
theorem piece2520 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebai : P.b 0 8) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebci : P.b 2 8) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfn : P.r 5 13) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  fork11_13 P
    (fun erln => fork6_13 P
    (fun ergn => piece2506 P ebab ebad ebaf ebcd ebcf ebci ebck ebcl ebde ebef ebel eben ebgh ebij ebjk erbd erbf erbh erbi erdf erdh erfh erfi erfn ergn erhk erik eril erkl erln)
    (fun ebgn => piece2518 P ebab ebad ebah ebai ebal ebbc ebcf ebch ebci ebcl ebde ebef ebel eben ebgh ebgl ebgn ebij ebjl erbd erbf erbh erdf erdh erdn erfh erfi erhk erik eril erkl erln))
    (fun ebln => cybadenlckjihgf P ebad ebaf ebck ebcl ebde eben ebfg ebgh ebhi ebij ebjk ebln)
theorem piece2556 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdn : P.r 3 13) (eren : P.r 4 13) (erfh : P.r 5 7) (erfi : P.r 5 8) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork4_10 P
    (fun erek => cyrbdfhlinek P erbd erbk erdf erek eren erfh erhl eril erin)
    (fun ebek => fork4_8 P
    (fun erei => cyrbdfhklnei P erbd erbi erdf erei eren erfh erhk erkl erln)
    (fun ebei => piece2554 P ebab ebad ebaf ebbc ebcd ebcl ebcn ebde ebei ebek ebel ebfg ebgh ebgl ebij ebjk ebjl erbd erbf erbh erbi erdf erdn eren erfh erfi erhk erik eril erkl erln))
theorem piece2584 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebah : P.b 0 7) (ebai : P.b 0 8) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfn : P.r 5 13) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork6_13 P
    (fun ergn => fork6_10 P
    (fun ergk => cyrbdfhlingk P erbd erbk erdf erfh ergk ergn erhl eril erin)
    (fun ebgk => piece2562 P ebab ebai ebak ebbc ebcd ebcl ebcn ebde ebef ebel ebfg ebgk ebij ebjk erbd erbf erbi erbn erdf erfh ergn erhk erik eril erkl erln))
    (fun ebgn => piece2583 P ebab ebad ebah ebai ebbc ebcd ebcl ebcn ebde ebef ebel eben ebfg ebgh ebgl ebgn ebij ebjl erbd erbf erbh erdf erdh erfh erfi erfn erhk erik eril erkl erln)
theorem piece2612 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebci : P.b 2 8) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebei : P.b 4 8) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebij : P.b 8 9) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfn : P.r 5 13) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork6_13 P
    (fun ergn => fork6_8 P
    (fun ergi => cyrbdfhklngi P erbd erbi erdf erfh ergi ergn erhk erkl erln)
    (fun ebgi => piece2598 P ebab ebak ebal eban ebbc ebcd ebck ebcl ebde ebef ebek ebel ebfg ebgi ebij ebjl erbd erbf erbk erbn erdf erdk erfh ergn erhk erhl erik eril erin erln))
    (fun ebgn => piece2611 P ebab ebak ebal eban ebbc ebbe ebcd ebcf ebci ebck ebef ebeh ebei ebek ebel ebfg ebgh ebgl ebgn ebij ebjl erbd erbf erbh erbk erbn erdf erdh erdk erfh erfi erfn erhk erhl erik eril erin erkl erln)
theorem piece2635 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebci : P.b 2 8) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebel : P.b 4 11) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebij : P.b 8 9) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfi : P.r 5 8) (ergn : P.r 6 13) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork6_10 P
    (fun ergk => cyrbdfhlingk P erbd erbk erdf erfh ergk ergn erhl eril erin)
    (fun ebgk => fork6_8 P
    (fun ergi => cyrbdfhklngi P erbd erbi erdf erfh ergi ergn erhk erkl erln)
    (fun ebgi => piece2633 P ebab ebak ebal eban ebbc ebcd ebch ebci ebck ebde ebef ebel eben ebfg ebgh ebgi ebgk ebij ebjl erbd erbf erbh erbk erbn erdf erdh erdk erdn erfh erfi ergn erhk erhl erik eril erin erkl erln))
theorem piece2688 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebei : P.b 4 8) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfi : P.r 5 8) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork6_13 P
    (fun ergn => fork6_10 P
    (fun ergk => cyrbdfhlingk P erbd erbk erdf erfh ergk ergn erhl eril erin)
    (fun ebgk => piece2678 P ebab ebak ebal eban ebbc ebcd ebcl ebcn ebde ebef ebei ebek ebel ebgh ebgk ebgl ebij ebjl erbd erbf erbh erbi erbk erdf erdh erdn erfh erfi ergn erhk erhl erik eril erin erkl erkn erln))
    (fun ebgn => fork1_12 P
    (fun erbm => piece2682 P ebab ebak ebbc ebcd ebde ebei ebgl ebgn ebij ebjl erbd erbm erdf erfh erhk erhl erik eril erin erkn erln)
    (fun ebbm => piece2686 P ebab ebak ebal ebbm ebcd ebcl ebcn ebde ebef ebei ebfg ebgl ebgn ebij ebjk ebjl erbd erbk erdf erfh erhl eril erin))
theorem piece2728 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdj : P.b 3 9) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhj : P.b 7 9) (ebij : P.b 8 9) (ebin : P.b 8 13) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdn : P.r 3 13) (eren : P.r 4 13) (erfh : P.r 5 7) (erfi : P.r 5 8) (erhk : P.r 7 10) (erhl : P.r 7 11) (erhn : P.r 7 13) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork6_13 P
    (fun ergn => fork6_10 P
    (fun ergk => cyrbdfilhngk P erbd erbk erdf erfi ergk ergn erhl erhn eril)
    (fun ebgk => piece2725 P ebab ebaf ebak ebbc ebcd ebck ebde ebef ebfg ebgh ebgk ebhi ebij ebin ebjk eran erbd erbf erbh erbi ercn erdf erdn eren erfh erfi ergn erhk erik eril erkl erln))
    (fun ebgn => cybabckedjhingf P ebab ebaf ebbc ebck ebde ebdj ebek ebfg ebgn ebhi ebhj ebin)
theorem piece2755 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgi : P.b 6 8) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhn : P.b 7 13) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdn : P.r 3 13) (eren : P.r 4 13) (erfh : P.r 5 7) (erfi : P.r 5 8) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork9_13 P
    (fun erjn => fork1_4 P
    (fun erbe => cyrbdfhkilne P erbd erbe erdf eren erfh erhk erik eril erln)
    (fun ebbe => piece2753 P ebab ebak ebbc ebbe ebcd ebde ebef ebfg ebgi ebgk ebhi ebhn ebjk eran erbd erbf erbh erbi ercn erdf erdh erdn eren erfh erfi erhk erik eril erjn erkl erln))
    (fun ebjn => cybabcdefgihnjk P ebab ebak ebbc ebcd ebde ebef ebfg ebgi ebhi ebhn ebjk ebjn)
theorem piece2782 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (ebkn : P.b 10 13) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdn : P.r 3 13) (eren : P.r 4 13) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergn : P.r 6 13) (erhk : P.r 7 10) (erhl : P.r 7 11) (erhn : P.r 7 13) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  fork6_8 P
    (fun ergi => cyrbdfklhngi P erbd erbi erdf erfk ergi ergn erhl erhn erkl)
    (fun ebgi => fork11_13 P
    (fun erln => piece2779 P ebab ebak ebbc ebcd ebck ebde ebef ebfg ebgh ebgi ebhi ebij ebjk ebkn eran erbd erbf erbh erbi ercn erdf erdh erdn eren erfh erfi erhk erik eril erkl erln)
    (fun ebln => cybabcdefgijlnk P ebab ebak ebbc ebcd ebde ebef ebfg ebgi ebij ebjl ebkn ebln))
theorem piece2806 (ebab : P.b 0 1) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfn : P.b 5 13) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdn : P.r 3 13) (eren : P.r 4 13) (erfh : P.r 5 7) (erfi : P.r 5 8) (ergn : P.r 6 13) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork6_10 P
    (fun ergk => cyrbdfhlingk P erbd erbk erdf erfh ergk ergn erhl eril erin)
    (fun ebgk => fork6_8 P
    (fun ergi => cyrbdfhklngi P erbd erbi erdf erfh ergi ergn erhk erkl erln)
    (fun ebgi => piece2804 P ebab ebbc ebcd ebde ebef ebfn ebgh ebgi ebgk ebhi ebij ebjk eran erbd erbf erbh erbk ercn erdf erdh erdn eren erfh erfi erhk erhl erik eril erin erkl erln))
theorem piece2834 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebdj : P.b 3 9) (ebdn : P.b 3 13) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgi : P.b 6 8) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (eren : P.r 4 13) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfn : P.r 5 13) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork2_10 P
    (fun erck => cyrbdfhlinck P erbd erbk erck ercn erdf erfh erhl eril erin)
    (fun ebck => fork4_8 P
    (fun erei => cyrbdfhklnei P erbd erbi erdf erei eren erfh erhk erkl erln)
    (fun ebei => piece2832 P ebab ebak ebbc ebbe ebcd ebck ebdj ebdn ebef ebei ebfg ebgh ebgi ebgk ebhi ebij ebjk eran erbd erbf erbh ercn erdf erdh eren erfh erfi erfn erhk erik eril erin erkl erln))
theorem piece2865 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebei : P.b 4 8) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbi : P.r 1 8) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (eren : P.r 4 13) (erfh : P.r 5 7) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergn : P.r 6 13) (erhk : P.r 7 10) (erhl : P.r 7 11) (erhn : P.r 7 13) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkl : P.r 10 11) : False :=
  fork3_13 P
    (fun erdn => fork6_8 P
    (fun ergi => cyrbdfklhngi P erbd erbi erdf erfk ergi ergn erhl erhn erkl)
    (fun ebgi => piece2862 P ebab ebak ebbc ebbn ebcd ebck ebde ebef ebfg ebgh ebgi ebgk ebhi ebij ebjk ebjl eran erbd erbf erbh ercn erdf erdh erdn eren erfh erfi erhk erik eril erin erkl))
    (fun ebdn => cybabndckjiefgl P ebab ebal ebbn ebcd ebck ebdn ebef ebei ebfg ebgl ebij ebjk)
theorem piece2935 (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdn : P.r 3 13) (eren : P.r 4 13) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erfn : P.r 5 13) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erhn : P.r 7 13) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork4_9 P
    (fun erej => cyrbdfhlknej P erbd erbj erdf erej eren erfh erhl erkl erkn)
    (fun ebej => fork1_4 P
    (fun erbe => cyrbdfhjlkne P erbd erbe erdf eren erfh erhj erjl erkl erkn)
    (fun ebbe => piece2933 P ebab ebaf ebah ebak ebal ebbc ebbe ebcd ebcf ebch ebcj ebck ebcl ebde ebef ebeh ebej ebfg ebgh ebgl ebhi ebij ebil ebjk eran erbd erbf erbh erbj erbk erbn erdf erdh erdj erdn erfh erfj erfk erfn erhj erhk erhl erhn erjl erjn erkl erkn))
theorem piece3036 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erhn : P.r 7 13) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork4_13 P
    (fun eren => fork4_7 P
    (fun ereh => cyrbdfjlkneh P erbd erbh erdf ereh eren erfj erjl erkl erkn)
    (fun ebeh => piece3026 P ebab ebak eban ebbc ebcd ebcl ebcn ebde ebef ebeh ebfg ebgh ebgl ebhi ebij ebil erbd erbf erbh erbj erbk erdf erdh erdn eren erfh erfj erhj erhk erhn erjl erkl erkn erln))
    (fun eben => fork1_12 P
    (fun erbm => piece3030 P ebab ebal ebbc ebcd ebef eben ebfg ebgh ebhi ebil erbf erbk erbm erdf erdn erfh erhj erjl erkl erkn)
    (fun ebbm => piece3034 P ebab ebal eban ebbm ebcd ebcl ebcn ebde ebef eben ebfg ebgh ebhi ebil erbf erbn erdk erfh erhj erjl erkl))
theorem piece3059 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkn : P.b 10 13) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdk : P.r 3 10) (eren : P.r 4 13) (erfh : P.r 5 7) (ergn : P.r 6 13) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjl : P.r 9 11) (erjn : P.r 9 13) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork0_9 P
    (fun eraj => cyrajbdfhkln P eraj eran erbd erbj erdf erfh erhk erkl erln)
    (fun ebaj => fork8_13 P
    (fun erin => piece3056 P ebab ebad ebaf ebah ebbc ebcd ebde ebef ebeh ebfg ebgh ebij ebjk ebkn erbd erbf erbj erbk ercn erdf erdk eren erfh ergn erhj erhk erin erjl erjn erkl erln)
    (fun ebin => cybadefglchinkj P ebad ebaj ebch ebcl ebde ebef ebfg ebgl ebhi ebin ebjk ebkn))
theorem piece3087 (ebab : P.b 0 1) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjk : P.b 9 10) (ebjn : P.b 9 13) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdn : P.r 3 13) (eren : P.r 4 13) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergn : P.r 6 13) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork6_9 P
    (fun ergj => cyrbdfhklngj P erbd erbj erdf erfh ergj ergn erhk erkl erln)
    (fun ebgj => fork1_4 P
    (fun erbe => cyrbdfhjlkne P erbd erbe erdf eren erfh erhj erjl erkl erkn)
    (fun ebbe => piece3085 P ebab ebbc ebbe ebcd ebde ebef ebfg ebgh ebgj ebij ebik ebjk ebjn eran erbd erbf erbh erbk ercn erdf erdh erdn eren erfh erfj erhj erjl erkl erkn erln))
theorem piece3112 (ebab : P.b 0 1) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhn : P.b 7 13) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdn : P.r 3 13) (eren : P.r 4 13) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergn : P.r 6 13) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork6_9 P
    (fun ergj => cyrbdfhklngj P erbd erbj erdf erfh ergj ergn erhk erkl erln)
    (fun ebgj => fork1_4 P
    (fun erbe => cyrbdfhjlkne P erbd erbe erdf eren erfh erhj erjl erkl erkn)
    (fun ebbe => piece3110 P ebab ebbc ebbe ebcd ebde ebef ebfg ebgh ebgj ebhn ebij ebik ebjk eran erbd erbf erbh erbk ercn erdf erdh erdn eren erfh erfj erhj erjl erkl erkn erln))
theorem piece3143 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfn : P.b 5 13) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdn : P.r 3 13) (eren : P.r 4 13) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergn : P.r 6 13) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork11_13 P
    (fun erln => fork6_9 P
    (fun ergj => cyrbdfhklngj P erbd erbj erdf erfh ergj ergn erhk erkl erln)
    (fun ebgj => piece3140 P ebab ebbc ebcd ebde ebef ebfn ebgh ebgj ebij ebik ebjk eran erbd erbf erbh erbk ercn erdf erdh erdn eren erfh erfj erhj erjl erkl erkn erln))
    (fun ebln => cybabcdefnlghik P ebab ebak ebbc ebcd ebde ebef ebfn ebgh ebgl ebhi ebik ebln)
theorem piece3170 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebdi : P.b 3 8) (ebdn : P.b 3 13) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (eren : P.r 4 13) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfn : P.r 5 13) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork2_10 P
    (fun erck => cyrbdfhjlnck P erbd erbk erck ercn erdf erfh erhj erjl erln)
    (fun ebck => fork4_9 P
    (fun erej => cyrbdfhklnej P erbd erbj erdf erej eren erfh erhk erkl erln)
    (fun ebej => piece3168 P ebab ebak ebbc ebbe ebcd ebck ebdi ebdn ebef ebej ebfg ebgh ebgj ebgk ebhi ebij ebik ebjk eran erbd erbf erbh ercn erdf erdh eren erfh erfj erfn erhj erjl erkl erkn erln))
theorem piece3204 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebik : P.b 8 10) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdn : P.r 3 13) (eren : P.r 4 13) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergn : P.r 6 13) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork11_13 P
    (fun erln => fork2_10 P
    (fun erck => cyrbdfhjlnck P erbd erbk erck ercn erdf erfh erhj erjl erln)
    (fun ebck => piece3201 P ebab ebak ebbc ebbn ebcd ebck ebde ebef ebfg ebgh ebhi ebij ebik ebjk eran erbd erbf erbh erbj ercn erdf erdh erdn eren erfh erfj ergn erhj erhk erjl erkl erkn erln))
    (fun ebln => cybabnlcdefghik P ebab ebak ebbn ebcd ebcl ebde ebef ebfg ebgh ebhi ebik ebln)
theorem piece3558 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebae : P.b 0 4) (ebag : P.b 0 6) (ebai : P.b 0 8) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebcg : P.b 2 6) (ebcl : P.b 2 11) (ebdj : P.b 3 9) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjn : P.b 9 13) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbn : P.r 1 13) (ercn : P.r 2 13) (erdg : P.r 3 6) (erdi : P.r 3 8) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (ergi : P.r 6 8) (ergn : P.r 6 13) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork2_8 P
    (fun erci => cyrbdgeklnci P erbd erbi erci ercn erdg ereg erek erkl erln)
    (fun ebci => fork2_4 P
    (fun erce => cyrbdgiklnce P erbd erbe erce ercn erdg ergi erik erkl erln)
    (fun ebce => piece3556 P ebab ebad ebae ebag ebai ebal ebbc ebbj ebcd ebce ebcg ebci ebcl ebdj ebef ebfg ebfl ebgh ebgj ebhi ebhl ebij ebjk ebjn erbd erbe erbg erbi erbk erbn ercn erdg erdi ereg erei erek ergi ergn erik eril erkl erln))
theorem piece3676 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebae : P.b 0 4) (ebag : P.b 0 6) (ebai : P.b 0 8) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebce : P.b 2 4) (ebcg : P.b 2 6) (ebci : P.b 2 8) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebfn : P.b 5 13) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbn : P.r 1 13) (erdg : P.r 3 6) (erdi : P.r 3 8) (erdk : P.r 3 10) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (erel : P.r 4 11) (ergi : P.r 6 8) (ergn : P.r 6 13) (erik : P.r 8 10) (erin : P.r 8 13) (erkl : P.r 10 11) : False :=
  fork11_13 P
    (fun erln => fork7_13 P
    (fun erhn => piece3661 P ebab ebag ebai ebak ebal ebbc ebce ebci ebck ebcl ebef ebfg ebfl ebfn ebhi ebij ebjk erbd erbe erbg erdg erdi ereg erei erek ergi ergn erhn erik erkl erln)
    (fun ebhn => piece3673 P ebab ebae ebag ebai ebce ebcg ebci ebck ebcl ebef ebfg ebfl ebfn ebgh ebhi ebhl ebhn ebij ebjk ebjl erbd erbe erbg erbi erbn erdg erdi erdk ereg erei erek erel ergi erik erin erkl erln))
    (fun ebln => cybadefnlckjihg P ebad ebag ebck ebcl ebde ebef ebfn ebgh ebhi ebij ebjk ebln)
theorem piece3728 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcg : P.b 2 6) (ebci : P.b 2 8) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebfk : P.b 5 10) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbk : P.r 1 10) (erbn : P.r 1 13) (erdg : P.r 3 6) (erdi : P.r 3 8) (erdk : P.r 3 10) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (erel : P.r 4 11) (erfn : P.r 5 13) (ergi : P.r 6 8) (ergn : P.r 6 13) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork1_5 P
    (fun erbf => cyrbdgeiklnf P erbd erbf erdg ereg erei erfn erik erkl erln)
    (fun ebbf => fork3_5 P
    (fun erdf => cyrbdfnlkige P erbd erbe erdf ereg erfn ergi erik erkl erln)
    (fun ebdf => piece3726 P ebab ebak ebal eban ebbc ebbf ebcd ebcg ebci ebck ebcl ebdf ebef ebfg ebfi ebfk ebfl ebgh ebhi ebhl ebij ebjk ebjl erbd erbe erbg erbi erbk erbn erdg erdi erdk ereg erei erek erel ergi ergn erik eril erkl erkn erln))
theorem piece3777 (ebab : P.b 0 1) (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfk : P.b 5 10) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbl : P.r 1 11) (erdg : P.r 3 6) (erdi : P.r 3 8) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (eren : P.r 4 13) (erfn : P.r 5 13) (ergi : P.r 6 8) (ergn : P.r 6 13) (erik : P.r 8 10) (erin : P.r 8 13) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork5_8 P
    (fun erfi => cyrbdgeklnfi P erbd erbi erdg ereg erek erfi erfn erkl erln)
    (fun ebfi => fork3_5 P
    (fun erdf => cyrbdfnegikl P erbd erbl erdf ereg eren erfn ergi erik erkl)
    (fun ebdf => piece3775 P ebab ebak eban ebbc ebcd ebcl ebcn ebdf ebef ebfg ebfi ebfk ebfl ebgh ebhi ebhl ebij ebjk ebjl erbd erbe erbg erbi erdg erdi ereg erei erek ergi ergn erik erin erkl erln))
theorem piece3801 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (eran : P.r 0 13) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbk : P.r 1 10) (erdg : P.r 3 6) (erdi : P.r 3 8) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (erfn : P.r 5 13) (ergi : P.r 6 8) (ergn : P.r 6 13) (erik : P.r 8 10) (eril : P.r 8 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork1_5 P
    (fun erbf => cyrbdgeiklnf P erbd erbf erdg ereg erei erfn erik erkl erln)
    (fun ebbf => fork3_5 P
    (fun erdf => cyrbdfnlkige P erbd erbe erdf ereg erfn ergi erik erkl erln)
    (fun ebdf => piece3799 P ebab ebak ebbc ebbf ebcd ebde ebdf ebef eben ebfg ebfi ebgh ebhi ebhk ebhl ebij ebjk ebjl eran erbd erbe erbg erbk erdg erdi ereg erei erek ergi ergn erik eril erkl erkn erln))
theorem piece3822 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebde : P.b 3 4) (ebdn : P.b 3 13) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (ercn : P.r 2 13) (erdg : P.r 3 6) (erdi : P.r 3 8) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (ergi : P.r 6 8) (ergn : P.r 6 13) (erik : P.r 8 10) (erjn : P.r 9 13) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork2_6 P
    (fun ercg => cyrbdieklncg P erbd erbg ercg ercn erdi erei erek erkl erln)
    (fun ebcg => fork2_4 P
    (fun erce => cyrbdgiklnce P erbd erbe erce ercn erdg ergi erik erkl erln)
    (fun ebce => piece3820 P ebab ebak ebbc ebce ebcg ebde ebdn ebfg ebgh ebhi ebhk ebij ebjk eran erbd erbe erbi erdg ereg erei erek ergi ergn erik erjn erkl erkn erln))
theorem piece3850 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcg : P.b 2 6) (ebci : P.b 2 8) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebfk : P.b 5 10) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebkn : P.b 10 13) (eran : P.r 0 13) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (ercn : P.r 2 13) (erdg : P.r 3 6) (erdi : P.r 3 8) (ereg : P.r 4 6) (erei : P.r 4 8) (erel : P.r 4 11) (eren : P.r 4 13) (erfn : P.r 5 13) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergn : P.r 6 13) (erhn : P.r 7 13) (erik : P.r 8 10) (eril : P.r 8 11) (erin : P.r 8 13) (erjn : P.r 9 13) (erkl : P.r 10 11) : False :=
  fork6_9 P
    (fun ergj => cyrbdiklenjg P erbd erbg erdi erel eren ergj erik erjn erkl)
    (fun ebgj => fork3_5 P
    (fun erdf => cyrbdfnilkge P erbd erbe erdf ereg erfn ergk eril erin erkl)
    (fun ebdf => piece3848 P ebab ebak ebbc ebcd ebcg ebci ebde ebdf ebef ebfg ebfi ebfk ebgh ebgj ebhi ebhl ebij ebjk ebkn eran erbd erbe ercn erdg ereg erei ergi ergn erhn erik erkl))
theorem piece3879 (ebab : P.b 0 1) (ebbc : P.b 1 2) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfk : P.b 5 10) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (ebij : P.b 8 9) (ebin : P.b 8 13) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (ercn : P.r 2 13) (erdg : P.r 3 6) (erdi : P.r 3 8) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (erfn : P.r 5 13) (ergi : P.r 6 8) (ergn : P.r 6 13) (erhn : P.r 7 13) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork3_5 P
    (fun erdf => cyrbdfnlkige P erbd erbe erdf ereg erfn ergi erik erkl erln)
    (fun ebdf => fork4_7 P
    (fun ereh => cyrbdgiklnhe P erbd erbe erdg ereh ergi erhn erik erkl erln)
    (fun ebeh => piece3877 P ebab ebbc ebck ebde ebdf ebef ebeh ebfg ebfk ebgh ebhi ebhk ebij ebin ebjk eran erbd erbe erbg erbi ercn erdg erdi ereg erei erek ergi ergn erik erkl erln))
theorem piece3913 (ebab : P.b 0 1) (ebbc : P.b 1 2) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdf : P.b 3 5) (ebef : P.b 4 5) (ebfi : P.b 5 8) (ebfk : P.b 5 10) (ebgh : P.b 6 7) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (ebij : P.b 8 9) (ebjk : P.b 9 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (ercn : P.r 2 13) (erdg : P.r 3 6) (erdi : P.r 3 8) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (eren : P.r 4 13) (ergi : P.r 6 8) (erhn : P.r 7 13) (erik : P.r 8 10) (erkl : P.r 10 11) (erln : P.r 11 13) : False :=
  fork4_7 P
    (fun ereh => cyrbdgiklnhe P erbd erbe erdg ereh ergi erhn erik erkl erln)
    (fun ebeh => fork2_8 P
    (fun erci => cyrbdgeklnci P erbd erbi erci ercn erdg ereg erek erkl erln)
    (fun ebci => piece3911 P ebab ebbc ebci ebck ebde ebdf ebef ebeh ebfi ebfk ebgh ebgn ebhi ebhk ebij ebjk eran erbd erbe erbg erbi ercn erdg erdi ereg erei erek eren ergi erik erkl erln))
theorem piece3951 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdf : P.b 3 5) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebfk : P.b 5 10) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhk : P.b 7 10) (ebij : P.b 8 9) (ebjk : P.b 9 10) (ebjl : P.b 9 11) (eran : P.r 0 13) (erbd : P.r 1 3) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (ercn : P.r 2 13) (erdg : P.r 3 6) (erdi : P.r 3 8) (erdn : P.r 3 13) (ereg : P.r 4 6) (erei : P.r 4 8) (erek : P.r 4 10) (ergi : P.r 6 8) (erhn : P.r 7 13) (erik : P.r 8 10) (erkl : P.r 10 11) (erkn : P.r 10 13) : False :=
  fork11_13 P
    (fun erln => fork2_8 P
    (fun erci => cyrbdgeklnci P erbd erbi erci ercn erdg ereg erek erkl erln)
    (fun ebci => piece3948 P ebab ebak ebbc ebbn ebcd ebci ebde ebdf ebef ebfg ebfi ebfk ebgh ebhi ebhk ebij ebjk eran erbd erbe erbg ercn erdg erdi erdn ereg erei erek ergi erhn erik erkl erkn erln))
    (fun ebln => cybabnljihgfdck P ebab ebak ebbn ebcd ebck ebdf ebfg ebgh ebhi ebij ebjl ebln)
theorem piece4245 (ebab : P.b 0 1) (ebad : P.b 0 3) (ebae : P.b 0 4) (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebeh : P.b 4 7) (ebej : P.b 4 9) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (ebjk : P.b 9 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbn : P.r 1 13) (ercn : P.r 2 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdj : P.r 3 9) (erdk : P.r 3 10) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork2_5 P
    (fun ercf => cyrbdhjlkncf P erbd erbf ercf ercn erdh erhj erjl erkl erkn)
    (fun ebcf => fork6_13 P
    (fun ergn => piece4224 P ebab ebad ebae ebah ebaj ebbc ebbe ebcd ebcf ebcj ebcl ebde ebeh ebej eben ebfg ebgh ebgl ebhi ebij ebil ebjk erbd erbf erbh erbj erbk erbn erdf erdh erdk erfh erfj erfk ergn erhj erhk erjl erkl erkn erln)
    (fun ebgn => piece4243 P ebab ebaf ebah ebaj ebal ebbc ebbe ebcd ebcf ebch ebcl ebde ebej eben ebfg ebgh ebgl ebgn ebhi ebij ebil erbd erbf erbh erdf erdh erdj erfh erfj erfk erhj erhk erjl erkl erkn erln))
theorem piece4284 (ebab : P.b 0 1) (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (eben : P.b 4 13) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebil : P.b 8 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erbn : P.r 1 13) (erdf : P.r 3 5) (erdh : P.r 3 7) (erdk : P.r 3 10) (erdn : P.r 3 13) (erfh : P.r 5 7) (erfj : P.r 5 9) (erfk : P.r 5 10) (erhj : P.r 7 9) (erhk : P.r 7 10) (erjl : P.r 9 11) (erkl : P.r 10 11) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  fork2_13 P
    (fun ercn => fork2_10 P
    (fun erck => cyrbdfhjlnck P erbd erbk erck ercn erdf erfh erhj erjl erln)
    (fun ebck => piece4266 P ebab ebak eban ebbc ebck ebef ebeh eben ebfg ebgh ebgl ebhi ebij ebil erbd erbh erbj erbk ercn erdf erdh erfh erfj erhj erhk erjl erkl erkn erln))
    (fun ebcn => piece4283 P ebab ebak eban ebbc ebbe ebcd ebcl ebcn ebef ebeh ebej ebek ebfg ebgh ebgl ebhi ebij ebil erbd erbf erbk erbn erdf erdh erdk erdn erfh erfj erfk erhj erhk erjl erkl erkn erln)
theorem piece5261 (ebab : P.b 0 1) (ebak : P.b 0 10) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebdl : P.b 3 11) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebjk : P.b 9 10) (erbe : P.r 1 4) (erbg : P.r 1 6) (erbi : P.r 1 8) (erbl : P.r 1 11) (erce : P.r 2 4) (ercg : P.r 2 6) (erck : P.r 2 10) (ercl : P.r 2 11) (ereg : P.r 4 6) (erei : P.r 4 8) (erel : P.r 4 11) (ergi : P.r 6 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  fork9_11 P
    (fun erjl => fork4_13 P
    (fun eren => fork9_13 P
    (fun erjn => cyrbenjlkcgi P erbe erbi ercg erck eren ergi erjl erjn erkl)
    (fun ebjn => fork6_13 P
    (fun ergn => fork1_13 P
    (fun erbn => fork2_13 P
    (fun ercn => fork8_13 P
    (fun erin => fork10_13 P
    (fun erkn => fork11_13 P
    (fun erln => fork4_9 P
    (fun erej => cyrbgckniejl P erbg erbl ercg erck erei erej erin erjl erkn)
    (fun ebej => fork1_10 P
    (fun erbk => fork8_10 P
    (fun erik => fork2_8 P
    (fun erci => fork6_9 P
    (fun ergj => cyrbecikngjl P erbe erbl erce erci ergj ergn erik erjl erkn)
    (fun ebgj => fork1_9 P
    (fun erbj => cyrbenkigclj P erbe erbj ercg ercl eren ergi erik erjl erkn)
    (fun ebbj => fork2_9 P
    (fun ercj => cyrbgiknecjl P erbg erbl erce ercj eren ergi erik erjl erkn)
    (fun ebcj => fork0_13 P
    (fun eran => fork0_6 P
    (fun erag => cyragbecikln P erag eran erbe erbg erce erci erik erkl erln)
    (fun ebag => piece4902 P ebab ebag ebal ebbc ebbj ebcd ebcj ebde ebdl ebef ebej ebfg ebfl ebgh ebgj ebhi ebhl ebij ebjk ebjn eran erbe erbg erbi erbk erbl erce ercg erci erck ercn ereg eren ergi ergk ergn erik eril erin erjl erkl erln))
    (fun eban => fork5_13 P
    (fun erfn => fork5_10 P
    (fun erfk => cyrbecgilnfk P erbe erbk erce ercg erfk erfn ergi eril erln)
    (fun ebfk => fork5_8 P
    (fun erfi => cyrbecgklnfi P erbe erbi erce ercg erfi erfn ergk erkl erln)
    (fun ebfi => fork1_5 P
    (fun erbf => cyrbelkigcnf P erbe erbf ercg ercn erel erfn ergi erik erkl)
    (fun ebbf => fork5_9 P
    (fun erfj => cyrbecginfjl P erbe erbl erce ercg erfj erfn ergi erin erjl)
    (fun ebfj => fork1_12 P
    (fun erbm => fork2_12 P
    (fun ercm => cyrbegiklncm P erbe erbm ercm ercn ereg ergi erik erkl erln)
    (fun ebcm => fork12_13 P
    (fun ermn => cyrbecgiklnm P erbe erbm erce ercg ergi erik erkl erln ermn)
    (fun ebmn => cybabfihgjedcmn P ebab eban ebbf ebcd ebcm ebde ebej ebfi ebgh ebgj ebhi ebmn)))
    (fun ebbm => piece4789 P ebab ebak eban ebbc ebbm ebcd ebde ebdl ebej ebfg ebfj ebfk ebgh ebgj ebhi ebhl ebij erbe erbg erce ergi erik erkl erln))))))
    (fun ebfn => fork7_13 P
    (fun erhn => fork7_10 P
    (fun erhk => cyrbecgilnhk P erbe erbk erce ercg ergi erhk erhn eril erln)
    (fun ebhk => fork2_7 P
    (fun erch => cyrbgiklechn P erbg erbn erce erch erel ergi erhn erik erkl)
    (fun ebch => fork7_9 P
    (fun erhj => cyrbecginhjl P erbe erbl erce ercg ergi erhj erhn erin erjl)
    (fun ebhj => fork4_12 P
    (fun erem => fork1_12 P
    (fun erbm => cyrbgnlkicem P erbg erbm erce erci erem ergn erik erkl erln)
    (fun ebbm => fork12_13 P
    (fun ermn => cyrbemnlkicg P erbe erbg ercg erci erem erik erkl erln ermn)
    (fun ebmn => cybakhjgfedcbmn P ebak eban ebbc ebbm ebcd ebde ebef ebfg ebgj ebhj ebhk ebmn)))
    (fun ebem => fork1_12 P
    (fun erbm => fork12_13 P
    (fun ermn => cyrbecgiklnm P erbe erbm erce ercg ergi erik erkl erln ermn)
    (fun ebmn => cybabcdlfghjemn P ebab eban ebbc ebcd ebdl ebej ebem ebfg ebfl ebgh ebhj ebmn))
    (fun ebbm => cybabmedchgfnjk P ebab ebak ebbm ebcd ebch ebde ebem ebfg ebfn ebgh ebjk ebjn))))))
    (fun ebhn => fork4_12 P
    (fun erem => fork6_12 P
    (fun ergm => cyrbemgnlkci P erbe erbi erci erck erem ergm ergn erkl erln)
    (fun ebgm => fork12_13 P
    (fun ermn => cyrbgciklemn P erbg erbn ercg erci erel erem erik erkl ermn)
    (fun ebmn => cybalhijcdefgmn P ebal eban ebcd ebcj ebde ebef ebfg ebgm ebhi ebhl ebij ebmn)))
    (fun ebem => fork6_12 P
    (fun ergm => fork12_13 P
    (fun ermn => cyrbeciklgmn P erbe erbn erce erci ergl ergm erik erkl ermn)
    (fun ebmn => cybalfghijcdemn P ebal eban ebcd ebcj ebde ebem ebfg ebfl ebgh ebhi ebij ebmn))
    (fun ebgm => cybalfgmedcjihn P ebal eban ebcd ebcj ebde ebem ebfg ebfl ebgm ebhi ebhn ebij)))))))))
    (fun ebci => cybabcihgfldejk P ebab ebak ebbc ebci ebde ebdl ebej ebfg ebfl ebgh ebhi ebjk))
    (fun ebik => cybabcdlhgfejik P ebab ebak ebbc ebcd ebdl ebef ebej ebfg ebgh ebhl ebij ebik))
    (fun ebbk => cybakbcdejihgfl P ebak ebal ebbc ebbk ebcd ebde ebej ebfg ebfl ebgh ebhi ebij)))
    (fun ebln => cybabcdefghijnl P ebab ebal ebbc ebcd ebde ebef ebfg ebgh ebhi ebij ebjn ebln))
    (fun ebkn => cybabcdefghijnk P ebab ebak ebbc ebcd ebde ebef ebfg ebgh ebhi ebij ebjn ebkn))
    (fun ebin => cybabcdefghinjk P ebab ebak ebbc ebcd ebde ebef ebfg ebgh ebhi ebin ebjk ebjn))
    (fun ebcn => cybabcnjihgfedl P ebab ebal ebbc ebcn ebde ebdl ebef ebfg ebgh ebhi ebij ebjn))
    (fun ebbn => cybakjnbcdefghl P ebak ebal ebbc ebbn ebcd ebde ebef ebfg ebgh ebhl ebjk ebjn))
    (fun ebgn => cybabcdefgnjihl P ebab ebal ebbc ebcd ebde ebef ebfg ebgn ebhi ebhl ebij ebjn)))
    (fun eben => fork1_13 P
    (fun erbn => fork9_13 P
    (fun erjn => cyrbeckgiljn P erbe erbn erce erck ergi ergk eril erjl erjn)
    (fun ebjn => cybabcdenjihgfl P ebab ebal ebbc ebcd ebde eben ebfg ebfl ebgh ebhi ebij ebjn))
    (fun ebbn => cybabnedlfghijk P ebab ebak ebbn ebde ebdl eben ebfg ebfl ebgh ebhi ebij ebjk)))
    (fun ebjl => fork1_10 P
    (fun erbk => fork8_10 P
    (fun erik => fork2_8 P
    (fun erci => piece5257 P ebab ebak ebal ebbc ebcd ebde ebdl ebef ebfg ebfl ebgh ebhi ebhl ebij ebjk ebjl erbe erbg erbi erbk erbl erce ercg erci erck ercl ereg erel ergi ergk ergl erik eril erkl)
    (fun ebci => cybabcihgfedljk P ebab ebak ebbc ebci ebde ebdl ebef ebfg ebgh ebhi ebjk ebjl))
    (fun ebik => cybabcdefghljik P ebab ebak ebbc ebcd ebde ebef ebfg ebgh ebhl ebij ebik ebjl))
    (fun ebbk => cybakbcdefghijl P ebak ebal ebbc ebbk ebcd ebde ebef ebfg ebgh ebhi ebij ebjl))
end WildCycles.Ring.G11
