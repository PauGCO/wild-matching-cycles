import TenProofL00P00
import TenProofL01P00
import TenProofL02P00
import TenProofL06P00
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Table.Ten
variable (P : Desk 13 9 10 3)
theorem piece688 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (erak : P.r 0 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erbi : P.r 1 8) (erbj : P.r 1 9) (erbk : P.r 1 10) (erck : P.r 2 10) (erdf : P.r 3 5) (erdi : P.r 3 8) (erdj : P.r 3 9) (erfj : P.r 5 9) (ergj : P.r 6 9) (erhj : P.r 7 9) (erij : P.r 8 9) : False :=
  fork3_10 P
    (fun erdk => fork4_10 P
    (fun erek => piece372 P ebab ebai ebaj ebbc ebcd ebcj ebde ebef ebej ebfg ebgh ebhi erak erbd erbf erbi erbj erbk erck erdf erdi erdj erdk erek erfj ergj erhj erij)
    (fun ebek => fork5_10 P
    (fun erfk => fork9_10 P
    (fun erjk => fork6_10 P
    (fun ergk => fork7_10 P
    (fun erhk => piece470 P ebab ebai ebaj ebbc ebcd ebcj ebde ebef ebej ebek ebfg ebgh ebhi erak erbd erbf erbi erbj erck erdf erdi erdk erfj erfk ergj ergk erhj erhk erij)
    (fun ebhk => fork8_10 P
    (fun erik => fork5_8 P
    (fun erfi => fork1_6 P
    (fun erbg => fork3_6 P
    (fun erdg => piece551 P ebab ebai ebaj ebbc ebcd ebcj ebde ebef ebej ebek ebfg ebgh ebhi ebhk erak erbd erbf erbg erbi erbj erbk erck erdf erdg erdi erdj erfi erfj ergj ergk erhj erij erik erjk)
    (fun ebdg => cybabcdgfekhi P ebab ebai ebbc ebcd ebdg ebef ebek ebfg ebhi ebhk))
    (fun ebbg => cybaihkefgbcj P ebai ebaj ebbc ebbg ebcj ebef ebek ebfg ebhi ebhk))
    (fun ebfi => cybabcdekhgfi P ebab ebai ebbc ebcd ebde ebek ebfg ebfi ebgh ebhk))
    (fun ebik => cybabcdefghki P ebab ebai ebbc ebcd ebde ebef ebfg ebgh ebhk ebik)))
    (fun ebgk => fork7_10 P
    (fun erhk => fork5_7 P
    (fun erfh => piece632 P ebab ebai ebaj ebbc ebcd ebcj ebde ebef ebej ebek ebfg ebgh ebgk ebhi erak erbd erbf erbi erbj erbk erck erdf erdi erdj erdk erfh erfj ergj erhj erhk erij erjk)
    (fun ebfh => cybabcdekgfhi P ebab ebai ebbc ebcd ebde ebek ebfg ebfh ebgk ebhi))
    (fun ebhk => cybabcdefgkhi P ebab ebai ebbc ebcd ebde ebef ebfg ebgk ebhi ebhk)))
    (fun ebjk => cybabcjkefghi P ebab ebai ebbc ebcj ebef ebek ebfg ebgh ebhi ebjk))
    (fun ebfk => cybabcdekfghi P ebab ebai ebbc ebcd ebde ebek ebfg ebfk ebgh ebhi)))
    (fun ebdk => fork4_10 P
    (fun erek => fork6_10 P
    (fun ergk => fork7_10 P
    (fun erhk => fork5_10 P
    (fun erfk => fork8_10 P
    (fun erik => fork0_11 P
    (fun eral => fork1_11 P
    (fun erbl => piece8 P ebab ebai ebaj ebbc ebcd ebcj ebde ebef ebfg ebgh ebhi erak eral erbf erbi erbl erdf erdi erfj ergj ergk erhj erhk)
    (fun ebbl => piece115 P ebab ebai ebaj ebbc ebbl ebcd ebcj ebde ebef ebej ebfg ebgh ebhi erak eral erbd erbf erbi erdf erdi erfk ergj erhj erik))
    (fun ebal => fork3_11 P
    (fun erdl => fork8_11 P
    (fun eril => fork2_11 P
    (fun ercl => piece21 P ebab ebaj ebcd ebcj ebde ebef ebfg ebhi erbf erbi erck ercl erdf erdi erdl ergj ergk erhj erhk eril)
    (fun ebcl => fork5_11 P
    (fun erfl => fork4_11 P
    (fun erel => piece25 P ebab ebaj ebcd ebcj ebde ebef ebfg ebhi erbd erbf erbi erdf erdi erek erel erfl ergj ergk erhj erhk eril)
    (fun ebel => fork6_11 P
    (fun ergl => fork7_11 P
    (fun erhl => fork4_6 P
    (fun ereg => cyrbfdilhkegj P erbf erbj erdf erdi ereg erek ergj erhk erhl eril)
    (fun ebeg => fork2_5 P
    (fun ercf => cyrbdijglhkcf P erbd erbf ercf erck erdi ergj ergl erhk erhl erij)
    (fun ebcf => fork1_4 P
    (fun erbe => cyrbekhlgjidf P erbe erbf erdf erdi erek ergj ergl erhk erhl erij)
    (fun ebbe => fork0_12 P
    (fun eram => fork1_12 P
    (fun erbm => cyrakhlgjfdbm P erak eram erbd erbm erdf erfj ergj ergl erhk erhl)
    (fun ebbm => fork3_12 P
    (fun erdm => cyrakhlgjfbdm P erak eram erbd erbf erdm erfj ergj ergl erhk erhl)
    (fun ebdm => cybabmdcfeghi P ebab ebai ebbm ebcd ebcf ebdm ebef ebeg ebgh ebhi)))
    (fun ebam => piece275 P ebai ebam ebbc ebbe ebcd ebde ebef ebfg ebgh ebhi erbi erdf erfj ergj ergl erhk erhl erik)))))
    (fun ebhl => deg11_0247 P ebal ebcl ebel ebhl))
    (fun ebgl => deg11_0246 P ebal ebcl ebel ebgl)))
    (fun ebfl => cybaihgflcdej P ebai ebaj ebcd ebcl ebde ebej ebfg ebfl ebgh ebhi)))
    (fun ebil => cybabcdefghil P ebab ebal ebbc ebcd ebde ebef ebfg ebgh ebhi ebil))
    (fun ebdl => cybaihgfejcdl P ebai ebal ebcd ebcj ebdl ebef ebej ebfg ebgh ebhi)))
    (fun ebik => fork6_8 P
    (fun ergi => fork0_7 P
    (fun erah => fork2_7 P
    (fun erch => fork0_6 P
    (fun erag => cyragibjdfkch P erag erah erbi erbj erch erck erdf erdj erfk ergi)
    (fun ebag => cybabcjedkihg P ebab ebag ebbc ebcj ebde ebdk ebej ebgh ebhi ebik))
    (fun ebch => cybabchgfedki P ebab ebai ebbc ebch ebde ebdk ebef ebfg ebgh ebik))
    (fun ebah => cybahgfejcdki P ebah ebai ebcd ebcj ebdk ebef ebej ebfg ebgh ebik))
    (fun ebgi => cybabcdkigfej P ebab ebaj ebbc ebcd ebdk ebef ebej ebfg ebgi ebik)))
    (fun ebfk => fork6_8 P
    (fun ergi => fork0_7 P
    (fun erah => fork1_7 P
    (fun erbh => fork4_8 P
    (fun erei => cyrahbdfjgiek P erah erak erbd erbh erdf erei erek erfj ergi ergj)
    (fun ebei => fork2_7 P
    (fun erch => fork0_6 P
    (fun erag => cyragidfjbkch P erag erah erbj erbk erch erck erdf erdi erfj ergi)
    (fun ebag => cybabcdkfeihg P ebab ebag ebbc ebcd ebdk ebef ebei ebfk ebgh ebhi))
    (fun ebch => cybabchgfkdei P ebab ebai ebbc ebch ebde ebdk ebei ebfg ebfk ebgh)))
    (fun ebbh => cybaihbcdkfej P ebai ebaj ebbc ebbh ebcd ebdk ebef ebej ebfk ebhi))
    (fun ebah => cybabcjedkfgh P ebab ebah ebbc ebcj ebde ebdk ebej ebfg ebfk ebgh))
    (fun ebgi => cybabcjedkfgi P ebab ebai ebbc ebcj ebde ebdk ebej ebfg ebfk ebgi)))
    (fun ebhk => cybabcdkhgfej P ebab ebaj ebbc ebcd ebdk ebef ebej ebfg ebgh ebhk))
    (fun ebgk => cybabcjedkghi P ebab ebai ebbc ebcj ebde ebdk ebej ebgh ebgk ebhi))
    (fun ebek => cybabcdkefghi P ebab ebai ebbc ebcd ebdk ebef ebek ebfg ebgh ebhi))
theorem piece5102 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) : False :=
  fork1_9 P
    (fun erbj => fork3_9 P
    (fun erdj => fork4_9 P
    (fun erej => fork5_9 P
    (fun erfj => fork7_9 P
    (fun erhj => fork8_9 P
    (fun erij => fork1_8 P
    (fun erbi => fork5_8 P
    (fun erfi => fork1_7 P
    (fun erbh => fork3_7 P
    (fun erdh => fork1_5 P
    (fun erbf => fork1_3 P
    (fun erbd => piece5082 P ebab ebai ebaj ebbc ebcd ebcj ebde ebef ebfg ebgh ebgj ebhi erbd erbf erbh erbi erbj erdh erdj erej erfi erfj erhj erij)
    (fun ebbd => cybaihgfedbcj P ebai ebaj ebbc ebbd ebcj ebde ebef ebfg ebgh ebhi))
    (fun ebbf => cybabfedcjghi P ebab ebai ebbf ebcd ebcj ebde ebef ebgh ebgj ebhi))
    (fun ebdh => cybabcjgfedhi P ebab ebai ebbc ebcj ebde ebdh ebef ebfg ebgj ebhi))
    (fun ebbh => cybaihbcdefgj P ebai ebaj ebbc ebbh ebcd ebde ebef ebfg ebgj ebhi))
    (fun ebfi => cybabcdefihgj P ebab ebaj ebbc ebcd ebde ebef ebfi ebgh ebgj ebhi))
    (fun ebbi => cybabihgfedcj P ebab ebaj ebbi ebcd ebcj ebde ebef ebfg ebgh ebhi))
    (fun ebij => deg9_0268 P ebaj ebcj ebgj ebij))
    (fun ebhj => deg9_0267 P ebaj ebcj ebgj ebhj))
    (fun ebfj => deg9_0256 P ebaj ebcj ebfj ebgj))
    (fun ebej => deg9_0246 P ebaj ebcj ebej ebgj))
    (fun ebdj => deg9_0236 P ebaj ebcj ebdj ebgj))
    (fun ebbj => deg9_0126 P ebaj ebbj ebcj ebgj)
theorem piece5220 (ebab : P.b 0 1) (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebdj : P.b 3 9) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (erak : P.r 0 10) (erbe : P.r 1 4) (erbh : P.r 1 7) (erbj : P.r 1 9) (erbl : P.r 1 11) (ercf : P.r 2 5) (erci : P.r 2 8) (ercj : P.r 2 9) (erdk : P.r 3 10) (ereh : P.r 4 7) (erej : P.r 4 9) (erfi : P.r 5 8) (erfj : P.r 5 9) (erfl : P.r 5 11) (ergk : P.r 6 10) (erhj : P.r 7 9) (erhl : P.r 7 11) (erij : P.r 8 9) (erik : P.r 8 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erkl : P.r 10 11) : False :=
  fork6_8 P
    (fun ergi => cyrbehlkgicfj P erbe erbj ercf erci ereh erfj ergi ergk erhl erkl)
    (fun ebgi => fork0_7 P
    (fun erah => cyrahbejcfilk P erah erak erbe erbh ercf ercj erej erfi eril erkl)
    (fun ebah => piece5218 P ebab ebah ebai ebaj ebbc ebcd ebde ebdi ebdj ebef ebfg ebgh ebgi ebgj ebhi erak erbe erbh erbl ercf erci ercj erdk ereh erfi erfj erfl ergk erhj erij erik eril erjk erkl))
end WildCycles.Table.Ten
