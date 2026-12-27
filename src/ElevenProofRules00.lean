import TagsElevenXI
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Table.Eleven
variable (P : Desk 14 10 11 4)
theorem deg10_0_1_2_4_6 (ebak : P.b 0 10) (ebbk : P.b 1 10) (ebck : P.b 2 10) (ebek : P.b 4 10) (ebgk : P.b 6 10) : False :=
  forbid5 P 10 0 1 2 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebak) (P.bs ebbk) (P.bs ebck) (P.bs ebek) (P.bs ebgk)
theorem deg10_0_2_3_4_6 (ebak : P.b 0 10) (ebck : P.b 2 10) (ebdk : P.b 3 10) (ebek : P.b 4 10) (ebgk : P.b 6 10) : False :=
  forbid5 P 10 0 2 3 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebak) (P.bs ebck) (P.bs ebdk) (P.bs ebek) (P.bs ebgk)
theorem deg10_0_2_4_5_6 (ebak : P.b 0 10) (ebck : P.b 2 10) (ebek : P.b 4 10) (ebfk : P.b 5 10) (ebgk : P.b 6 10) : False :=
  forbid5 P 10 0 2 4 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebak) (P.bs ebck) (P.bs ebek) (P.bs ebfk) (P.bs ebgk)
theorem deg10_0_2_4_6_7 (ebak : P.b 0 10) (ebck : P.b 2 10) (ebek : P.b 4 10) (ebgk : P.b 6 10) (ebhk : P.b 7 10) : False :=
  forbid5 P 10 0 2 4 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebak) (P.bs ebck) (P.bs ebek) (P.bs ebgk) (P.bs ebhk)
theorem deg10_0_2_4_6_8 (ebak : P.b 0 10) (ebck : P.b 2 10) (ebek : P.b 4 10) (ebgk : P.b 6 10) (ebik : P.b 8 10) : False :=
  forbid5 P 10 0 2 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebak) (P.bs ebck) (P.bs ebek) (P.bs ebgk) (P.bs ebik)
theorem deg10_0_2_4_6_9 (ebak : P.b 0 10) (ebck : P.b 2 10) (ebek : P.b 4 10) (ebgk : P.b 6 10) (ebjk : P.b 9 10) : False :=
  forbid5 P 10 0 2 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebak) (P.bs ebck) (P.bs ebek) (P.bs ebgk) (P.bs ebjk)
theorem cybabjihgfedck (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 12319416949281 0 1 9 8 7 6 5 4 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbj (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebck (P.bs ebak))
theorem cybabcdjihgfek (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdj : P.b 3 9) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 12466018468641 0 1 2 3 9 8 7 6 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdj (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebek (P.bs ebak))
theorem cybabcdefjihgk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 12612614308641 0 1 2 3 4 5 9 8 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfj (P.bs ebij) (P.bs ebhi) (P.bs ebgh) ebgk (P.bs ebak))
theorem cybajihbcdefgk (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbh : P.b 1 7) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 12246203266641 0 9 8 7 1 2 3 4 5 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) (P.bs ebhi) (P.bs ebbh) ebbc ebcd ebde ebef ebfg ebgk (P.bs ebak))
theorem cybabckgfedhij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdh : P.b 3 7) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 5199417017121 0 1 2 10 6 5 4 3 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebck (P.bs ebgk) (P.bs ebfg) (P.bs ebef) (P.bs ebde) ebdh ebhi ebij (P.bs ebaj))
theorem cybabcdekgfhij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfh : P.b 5 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 7398475776801 0 1 2 3 4 10 6 5 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebek (P.bs ebgk) (P.bs ebfg) ebfh ebhi ebij (P.bs ebaj))
theorem cybabfedckghij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbf : P.b 1 5) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 8497998878241 0 1 5 4 3 2 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbf (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebck (P.bs ebgk) ebgh ebhi ebij (P.bs ebaj))
theorem cybabcdfekghij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdf : P.b 3 5) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 8498001101601 0 1 2 3 5 4 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdf (P.bs ebef) ebek (P.bs ebgk) ebgh ebhi ebij (P.bs ebaj))
theorem cybabdckefghij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbd : P.b 1 3) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 6298979939361 0 1 3 2 10 4 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbd (P.bs ebcd) ebck (P.bs ebek) ebef ebfg ebgh ebhi ebij (P.bs ebaj))
theorem bad10_0_11 (ebak : P.b 0 10) (ebal : P.b 0 11) (erak : P.r 0 10) (eral : P.r 0 11) : False :=
  P.one 0 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erak ebak eral ebal
theorem cybajihgfedcbl (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 193665534757281 0 9 8 7 6 5 4 3 2 1 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) (P.bs ebbc) ebbl (P.bs ebal))
theorem cybablcdefghij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 53577979941921 0 1 11 2 3 4 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl (P.bs ebcl) ebcd ebde ebef ebfg ebgh ebhi ebij (P.bs ebaj))
theorem cybabledckghij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebel : P.b 4 11) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 61274553865761 0 1 11 4 3 2 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl (P.bs ebel) (P.bs ebde) (P.bs ebcd) ebck (P.bs ebgk) ebgh ebhi ebij (P.bs ebaj))
theorem cybajihglbcdek (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebek : P.b 4 10) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 117799226349681 0 9 8 7 6 11 1 2 3 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) (P.bs ebhi) (P.bs ebgh) ebgl (P.bs ebbl) ebbc ebcd ebde ebek (P.bs ebak))
theorem cybablihgfedck (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebil : P.b 8 11) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 64889816652321 0 1 11 8 7 6 5 4 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl (P.bs ebil) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebck (P.bs ebak))
theorem bad10_0_12 (ebak : P.b 0 10) (ebam : P.b 0 12) (erak : P.r 0 10) (eram : P.r 0 12) : False :=
  P.one 0 10 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erak ebak eram ebam
theorem bad11_1_12 (ebbl : P.b 1 11) (ebbm : P.b 1 12) (erbl : P.r 1 11) (erbm : P.r 1 12) : False :=
  P.one 1 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erbl ebbl erbm ebbm
theorem cybabmcdefghij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 845226351940641 0 1 12 2 3 4 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbm (P.bs ebcm) ebcd ebde ebef ebfg ebgh ebhi ebij (P.bs ebaj))
theorem cybabcmdefghij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 1126701328651041 0 1 2 12 3 4 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcm (P.bs ebdm) ebde ebef ebfg ebgh ebhi ebij (P.bs ebaj))
theorem cybabcmfekghij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcm : P.b 2 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 1134397907927841 0 1 2 12 5 4 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcm (P.bs ebfm) (P.bs ebef) ebek (P.bs ebgk) ebgh ebhi ebij (P.bs ebaj))
theorem cybajihmcdefgk (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 1419621086819841 0 9 8 7 12 2 3 4 5 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) (P.bs ebhi) ebhm (P.bs ebcm) ebcd ebde ebef ebfg ebgk (P.bs ebak))
theorem cybabcmjihgfek (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcm : P.b 2 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjm : P.b 9 12) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 1138365925294881 0 1 2 12 9 8 7 6 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcm (P.bs ebjm) (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebek (P.bs ebak))
theorem cybabcmkefghij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcm : P.b 2 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebkm : P.b 10 12) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 1132198886769441 0 1 2 12 10 4 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcm (P.bs ebkm) (P.bs ebek) ebef ebfg ebgh ebhi ebij (P.bs ebaj))
theorem cyrailcmjfhdbk (erai : P.r 0 8) (erak : P.r 0 10) (erbd : P.r 1 3) (erbk : P.r 1 10) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdh : P.r 3 7) (erfh : P.r 5 7) (erfj : P.r 5 9) (eril : P.r 8 11) (erjm : P.r 9 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 1472669131248801 0 8 11 2 12 9 5 7 3 1 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erai eril (P.rs ercl) ercm (P.rs erjm) (P.rs erfj) erfh (P.rs erdh) (P.rs erbd) erbk (P.rs erak))
theorem cybablmcdefghi (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (eblm : P.b 11 12) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 1178726553838881 0 1 11 12 2 3 4 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl eblm (P.bs ebcm) ebcd ebde ebef ebfg ebgh ebhi (P.bs ebai))
theorem cybaihlbcdefgk (ebai : P.b 0 8) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhl : P.b 7 11) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 82472945088081 0 8 7 11 1 2 3 4 5 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebai (P.bs ebhi) ebhl (P.bs ebbl) ebbc ebcd ebde ebef ebfg ebgk (P.bs ebak))
theorem cybaihgfedcblj (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebjl : P.b 9 11) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 176687242705041 0 8 7 6 5 4 3 2 1 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebai (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) (P.bs ebbc) ebbl (P.bs ebjl) (P.bs ebaj))
theorem cybablkcdefghi (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebkl : P.b 10 11) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 57224693507361 0 1 11 10 2 3 4 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl (P.bs ebkl) (P.bs ebck) ebcd ebde ebef ebfg ebgh ebhi (P.bs ebai))
theorem cyrakibdhfjmcl (erak : P.r 0 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbi : P.r 1 8) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdh : P.r 3 7) (erfh : P.r 5 7) (erfj : P.r 5 9) (erik : P.r 8 10) (erjm : P.r 9 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 2729552118831681 0 10 8 1 3 7 5 9 12 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erik) (P.rs erbi) erbd erdh (P.rs erfh) erfj erjm (P.rs ercm) ercl (P.rs eral))
theorem cybabijhgfedck (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhj : P.b 7 9) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 12383841458721 0 1 8 9 7 6 5 4 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbi ebij (P.bs ebhj) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebck (P.bs ebak))
theorem cyrakifbdhjmcl (erak : P.r 0 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdh : P.r 3 7) (erfi : P.r 5 8) (erhj : P.r 7 9) (erik : P.r 8 10) (erjm : P.r 9 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 2729552384125521 0 10 8 5 1 3 7 9 12 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erik) (P.rs erfi) (P.rs erbf) erbd erdh erhj erjm (P.rs ercm) ercl (P.rs eral))
theorem cyrahbdfjmclik (erah : P.r 0 7) (erak : P.r 0 10) (erbd : P.r 1 3) (erbh : P.r 1 7) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erfj : P.r 5 9) (erik : P.r 8 10) (eril : P.r 8 11) (erjm : P.r 9 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 2141204947945521 0 7 1 3 5 9 12 2 11 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erah (P.rs erbh) erbd erdf erfj erjm (P.rs ercm) ercl (P.rs eril) erik (P.rs erak))
theorem bad10_0_13 (ebak : P.b 0 10) (eban : P.b 0 13) (erak : P.r 0 10) (eran : P.r 0 13) : False :=
  P.one 0 10 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erak ebak eran eban
theorem bad11_1_13 (ebbl : P.b 1 11) (ebbn : P.b 1 13) (erbl : P.r 1 11) (erbn : P.r 1 13) : False :=
  P.one 1 11 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erbl ebbl erbn ebbn
theorem bad12_2_13 (ebcm : P.b 2 12) (ebcn : P.b 2 13) (ercm : P.r 2 12) (ercn : P.r 2 13) : False :=
  P.one 2 12 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ercm ebcm ercn ebcn
theorem cybahgkefibcdn (ebah : P.b 0 7) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebdn : P.b 3 13) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 49544024606222721 0 7 6 10 4 5 8 1 2 3 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebah (P.bs ebgh) ebgk (P.bs ebek) ebef ebfi (P.bs ebbi) ebbc ebcd ebdn (P.bs eban))
theorem cyrakmcljhfbdn (erak : P.r 0 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdn : P.r 3 13) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkm : P.r 10 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 50474594989024401 0 10 12 2 11 9 7 5 1 3 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak erkm (P.rs ercm) ercl (P.rs erjl) (P.rs erhj) (P.rs erfh) (P.rs erbf) erbd erdn (P.rs eran))
theorem fork0_13 (l : P.r 0 13 → False) (r : P.b 0 13 → False) : False :=
  (P.casesAt 0 13 (by decide) (by decide) (by decide)).elim l r
theorem cyrakbdfhjmlen (erak : P.r 0 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbk : P.r 1 10) (erdf : P.r 3 5) (erel : P.r 4 11) (eren : P.r 4 13) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjm : P.r 9 12) (erlm : P.r 11 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 51952407065280561 0 10 1 3 5 7 9 12 11 4 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erbk) erbd erdf erfh erhj erjm (P.rs erlm) (P.rs erel) eren (P.rs eran))
theorem cybajihgfedcbn (ebaj : P.b 0 9) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 49539747389344161 0 9 8 7 6 5 4 3 2 1 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) (P.bs ebbc) ebbn (P.bs eban))
theorem cyrbdfhjkmclen (erbd : P.r 1 3) (erbn : P.r 1 13) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erel : P.r 4 11) (eren : P.r 4 13) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 51675192157153296 1 3 5 7 9 10 12 2 11 4 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj erjk erkm (P.rs ercm) ercl (P.rs erel) eren (P.rs erbn))
theorem fork1_13 (l : P.r 1 13 → False) (r : P.b 1 13 → False) : False :=
  (P.casesAt 1 13 (by decide) (by decide) (by decide)).elim l r
theorem cybakghibcdefn (ebak : P.b 0 10) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfn : P.b 5 13) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 49541817534351201 0 10 6 7 8 1 2 3 4 5 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebgk) ebgh ebhi (P.bs ebbi) ebbc ebcd ebde ebef ebfn (P.bs eban))
theorem cyrakmcljhdbfn (erak : P.r 0 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdh : P.r 3 7) (erfn : P.r 5 13) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkm : P.r 10 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 50474594991113361 0 10 12 2 11 9 7 3 1 5 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak erkm (P.rs ercm) ercl (P.rs erjl) (P.rs erhj) (P.rs erdh) (P.rs erbd) erbf erfn (P.rs eran))
theorem cyrakbdfhjmlgn (erak : P.r 0 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbk : P.r 1 10) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergl : P.r 6 11) (ergn : P.r 6 13) (erhj : P.r 7 9) (erjm : P.r 9 12) (erlm : P.r 11 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 51952407232397361 0 10 1 3 5 7 9 12 11 6 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erbk) erbd erdf erfh erhj erjm (P.rs erlm) (P.rs ergl) ergn (P.rs eran))
theorem cyrbdfhjkmclgn (erbd : P.r 1 3) (erbn : P.r 1 13) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergl : P.r 6 11) (ergn : P.r 6 13) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 51675192324270096 1 3 5 7 9 10 12 2 11 6 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj erjk erkm (P.rs ercm) ercl (P.rs ergl) ergn (P.rs erbn))
theorem cybajibcdefghn (ebaj : P.b 0 9) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhn : P.b 7 13) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 49539749069153601 0 9 8 1 2 3 4 5 6 7 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) (P.bs ebbi) ebbc ebcd ebde ebef ebfg ebgh ebhn (P.bs eban))
theorem cyrakmcljfdbhn (erak : P.r 0 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbh : P.r 1 7) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erfj : P.r 5 9) (erhn : P.r 7 13) (erjl : P.r 9 11) (erkm : P.r 10 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 50474595793274001 0 10 12 2 11 9 5 3 1 7 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak erkm (P.rs ercm) ercl (P.rs erjl) (P.rs erfj) (P.rs erdf) (P.rs erbd) erbh erhn (P.rs eran))
theorem cyrakbdfhjmlin (erak : P.r 0 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbk : P.r 1 10) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (eril : P.r 8 11) (erin : P.r 8 13) (erjm : P.r 9 12) (erlm : P.r 11 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 51952450014298161 0 10 1 3 5 7 9 12 11 8 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erbk) erbd erdf erfh erhj erjm (P.rs erlm) (P.rs eril) erin (P.rs eran))
theorem cyrbdfhjlcmkin (erbd : P.r 1 3) (erbn : P.r 1 13) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erik : P.r 8 10) (erin : P.r 8 13) (erjl : P.r 9 11) (erkm : P.r 10 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 51907232059631376 1 3 5 7 9 11 2 12 10 8 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj erjl (P.rs ercl) ercm (P.rs erkm) (P.rs erik) erin (P.rs erbn))
theorem cybahgfedcbijn (ebah : P.b 0 7) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebij : P.b 8 9) (ebjn : P.b 9 13) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 49540322342299521 0 7 6 5 4 3 2 1 8 9 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebah (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) (P.bs ebbc) ebbi ebij ebjn (P.bs eban))
theorem cyrakmclhfdbjn (erak : P.r 0 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbj : P.r 1 9) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhl : P.r 7 11) (erjn : P.r 9 13) (erkm : P.r 10 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 50474869597439121 0 10 12 2 11 7 5 3 1 9 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak erkm (P.rs ercm) ercl (P.rs erhl) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbj erjn (P.rs eran))
theorem bad0_10_13 (ebak : P.b 0 10) (ebkn : P.b 10 13) (erak : P.r 0 10) (erkn : P.r 10 13) : False :=
  P.one 10 0 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erak) (P.bs ebak) erkn ebkn
theorem bad1_11_13 (ebbl : P.b 1 11) (ebln : P.b 11 13) (erbl : P.r 1 11) (erln : P.r 11 13) : False :=
  P.one 11 1 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbl) (P.bs ebbl) erln ebln
theorem bad2_12_13 (ebcm : P.b 2 12) (ebmn : P.b 12 13) (ercm : P.r 2 12) (ermn : P.r 12 13) : False :=
  P.one 12 2 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ercm) (P.bs ebcm) ermn ebmn
theorem star13
    (h0 : P.r 0 13 → P.b 0 13 → False)
    (h1 : P.r 1 13 → P.b 1 13 → False)
    (h2 : P.r 2 13 → P.b 2 13 → False)
    (h3 : P.r 3 13 → P.b 3 13 → False)
    (h4 : P.r 4 13 → P.b 4 13 → False)
    (h5 : P.r 5 13 → P.b 5 13 → False)
    (h6 : P.r 6 13 → P.b 6 13 → False)
    (h7 : P.r 7 13 → P.b 7 13 → False)
    (h8 : P.r 8 13 → P.b 8 13 → False)
    (h9 : P.r 9 13 → P.b 9 13 → False)
    (h10 : P.r 10 13 → P.b 10 13 → False)
    (h11 : P.r 11 13 → P.b 11 13 → False)
    (h12 : P.r 12 13 → P.b 12 13 → False) : False := by
  obtain ⟨j,hi,ne,r,b⟩ := P.matched 13 (by decide)
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h0 (P.rs r) (P.bs b)
  · exact h1 (P.rs r) (P.bs b)
  · exact h2 (P.rs r) (P.bs b)
  · exact h3 (P.rs r) (P.bs b)
  · exact h4 (P.rs r) (P.bs b)
  · exact h5 (P.rs r) (P.bs b)
  · exact h6 (P.rs r) (P.bs b)
  · exact h7 (P.rs r) (P.bs b)
  · exact h8 (P.rs r) (P.bs b)
  · exact h9 (P.rs r) (P.bs b)
  · exact h10 (P.rs r) (P.bs b)
  · exact h11 (P.rs r) (P.bs b)
  · exact h12 (P.rs r) (P.bs b)
theorem fork0_7 (l : P.r 0 7 → False) (r : P.b 0 7 → False) : False :=
  (P.casesAt 0 7 (by decide) (by decide) (by decide)).elim l r
theorem fork5_8 (l : P.r 5 8 → False) (r : P.b 5 8 → False) : False :=
  (P.casesAt 5 8 (by decide) (by decide) (by decide)).elim l r
theorem fork7_9 (l : P.r 7 9 → False) (r : P.b 7 9 → False) : False :=
  (P.casesAt 7 9 (by decide) (by decide) (by decide)).elim l r
theorem fork1_8 (l : P.r 1 8 → False) (r : P.b 1 8 → False) : False :=
  (P.casesAt 1 8 (by decide) (by decide) (by decide)).elim l r
theorem fork9_11 (l : P.r 9 11 → False) (r : P.b 9 11 → False) : False :=
  (P.casesAt 9 11 (by decide) (by decide) (by decide)).elim l r
theorem fork7_11 (l : P.r 7 11 → False) (r : P.b 7 11 → False) : False :=
  (P.casesAt 7 11 (by decide) (by decide) (by decide)).elim l r
theorem fork11_12 (l : P.r 11 12 → False) (r : P.b 11 12 → False) : False :=
  (P.casesAt 11 12 (by decide) (by decide) (by decide)).elim l r
theorem fork0_8 (l : P.r 0 8 → False) (r : P.b 0 8 → False) : False :=
  (P.casesAt 0 8 (by decide) (by decide) (by decide)).elim l r
theorem fork10_12 (l : P.r 10 12 → False) (r : P.b 10 12 → False) : False :=
  (P.casesAt 10 12 (by decide) (by decide) (by decide)).elim l r
theorem fork9_12 (l : P.r 9 12 → False) (r : P.b 9 12 → False) : False :=
  (P.casesAt 9 12 (by decide) (by decide) (by decide)).elim l r
theorem cybajihgfekcdm (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 3105172325116161 0 9 8 7 6 5 4 10 2 3 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebek (P.bs ebck) ebcd ebdm (P.bs ebam))
theorem cybabcdmefghij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 1408176305357601 0 1 2 3 12 4 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdm (P.bs ebem) ebef ebfg ebgh ebhi ebij (P.bs ebaj))
theorem cybabckedmghij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebek : P.b 4 10) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 1975524297892641 0 1 2 10 4 3 12 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebck (P.bs ebek) (P.bs ebde) ebdm (P.bs ebgm) ebgh ebhi ebij (P.bs ebaj))
theorem cybabcdmihgfek (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebim : P.b 8 12) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 1419497304638241 0 1 2 3 12 8 7 6 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdm (P.bs ebim) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebek (P.bs ebak))
theorem cybablmdefghij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbl : P.b 1 11) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (eblm : P.b 11 12) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 1179477886783521 0 1 11 12 3 4 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl eblm (P.bs ebdm) ebde ebef ebfg ebgh ebhi ebij (P.bs ebaj))
theorem cyrakhfdbjclem (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbj : P.r 1 9) (ercj : P.r 2 9) (ercl : P.r 2 11) (erdf : P.r 3 5) (erel : P.r 4 11) (erem : P.r 4 12) (erfh : P.r 5 7) (erhk : P.r 7 10) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 3257235287988321 0 10 7 5 3 1 9 2 11 4 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erhk) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbj (P.rs ercj) ercl (P.rs erel) erem (P.rs eram))
theorem cyrakhfdbjelcm (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbj : P.r 1 9) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erej : P.r 4 9) (erel : P.r 4 11) (erfh : P.r 5 7) (erhk : P.r 7 10) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 3257235287857761 0 10 7 5 3 1 9 4 11 2 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erhk) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbj (P.rs erej) erel (P.rs ercl) ercm (P.rs eram))
theorem cyrakhfdbjglcm (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbj : P.r 1 9) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergj : P.r 6 9) (ergl : P.r 6 11) (erhk : P.r 7 10) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 3257235421551201 0 10 7 5 3 1 9 6 11 2 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erhk) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbj (P.rs ergj) ergl (P.rs ercl) ercm (P.rs eram))
theorem cyrailcmdjfhbk (erai : P.r 0 8) (erak : P.r 0 10) (erbh : P.r 1 7) (erbk : P.r 1 10) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (eril : P.r 8 11) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 1472738120197281 0 8 11 2 12 3 9 5 7 1 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erai eril (P.rs ercl) ercm (P.rs erdm) erdj (P.rs erfj) erfh (P.rs erbh) erbk (P.rs erak))
theorem cybabcdmhgfeji (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhm : P.b 7 12) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 1408111060009761 0 1 2 3 12 7 6 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdm (P.bs ebhm) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebej (P.bs ebij) (P.bs ebai))
theorem cybabcdmjefghi (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebjm : P.b 9 12) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 1407837289268001 0 1 2 3 12 9 4 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdm (P.bs ebjm) (P.bs ebej) ebef ebfg ebgh ebhi (P.bs ebai))
theorem cybabcdmkefghi (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebkm : P.b 10 12) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 1414022042174241 0 1 2 3 12 10 4 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdm (P.bs ebkm) (P.bs ebek) ebef ebfg ebgh ebhi (P.bs ebai))
theorem cybabldcjefghi (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebdl : P.b 3 11) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 53238963848481 0 1 11 3 2 9 4 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl (P.bs ebdl) (P.bs ebcd) ebcj (P.bs ebej) ebef ebfg ebgh ebhi (P.bs ebai))
theorem cybablfedcjghi (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 53376398485281 0 1 11 5 4 3 2 9 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl (P.bs ebfl) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcj (P.bs ebgj) ebgh ebhi (P.bs ebai))
theorem cybablhgfedcji (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhl : P.b 7 11) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 53512161954081 0 1 11 7 6 5 4 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl (P.bs ebhl) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcj (P.bs ebij) (P.bs ebai))
theorem cybabljcdefghi (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebjl : P.b 9 11) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 53101524903201 0 1 11 9 2 3 4 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl (P.bs ebjl) (P.bs ebcj) ebcd ebde ebef ebfg ebgh ebhi (P.bs ebai))
theorem cyrakibdhfjlcm (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbi : P.r 1 8) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdh : P.r 3 7) (erfh : P.r 5 7) (erfj : P.r 5 9) (erik : P.r 8 10) (erjl : P.r 9 11) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 3257317700164161 0 10 8 1 3 7 5 9 11 2 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erik) (P.rs erbi) erbd erdh (P.rs erfh) erfj erjl (P.rs ercl) ercm (P.rs eram))
theorem cyrakifbdhjlcm (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdh : P.r 3 7) (erfi : P.r 5 8) (erhj : P.r 7 9) (erik : P.r 8 10) (erjl : P.r 9 11) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 3257317965458001 0 10 8 5 1 3 7 9 11 2 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erik) (P.rs erfi) (P.rs erbf) erbd erdh erhj erjl (P.rs ercl) ercm (P.rs eram))
theorem cyrahbdfjlcmik (erah : P.r 0 7) (erak : P.r 0 10) (erbd : P.r 1 3) (erbh : P.r 1 7) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erfj : P.r 5 9) (erik : P.r 8 10) (erim : P.r 8 12) (erjl : P.r 9 11) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 2668970529278001 0 7 1 3 5 9 11 2 12 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erah (P.rs erbh) erbd erdf erfj erjl (P.rs ercl) ercm (P.rs erim) erik (P.rs erak))
theorem cyrakjfdbhclem (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbh : P.r 1 7) (erch : P.r 2 7) (ercl : P.r 2 11) (erdf : P.r 3 5) (erel : P.r 4 11) (erem : P.r 4 12) (erfj : P.r 5 9) (erjk : P.r 9 10) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 3256961483823201 0 10 9 5 3 1 7 2 11 4 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erjk) (P.rs erfj) (P.rs erdf) (P.rs erbd) erbh (P.rs erch) ercl (P.rs erel) erem (P.rs eram))
theorem cyrakjhfbdglcm (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdg : P.r 3 6) (erfh : P.r 5 7) (ergl : P.r 6 11) (erhj : P.r 7 9) (erjk : P.r 9 10) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 3256960813136481 0 10 9 7 5 1 3 6 11 2 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erjk) (P.rs erhj) (P.rs erfh) (P.rs erbf) erbd erdg ergl (P.rs ercl) ercm (P.rs eram))
theorem cyrakjhdbfclem (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (ercf : P.r 2 5) (ercl : P.r 2 11) (erdh : P.r 3 7) (erel : P.r 4 11) (erem : P.r 4 12) (erhj : P.r 7 9) (erjk : P.r 9 10) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 3256960681662561 0 10 9 7 3 1 5 2 11 4 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erjk) (P.rs erhj) (P.rs erdh) (P.rs erbd) erbf (P.rs ercf) ercl (P.rs erel) erem (P.rs eram))
theorem cyrakjhfdbelcm (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbe : P.r 1 4) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erel : P.r 4 11) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjk : P.r 9 10) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 3256960679438961 0 10 9 7 5 3 1 4 11 2 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erjk) (P.rs erhj) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbe erel (P.rs ercl) ercm (P.rs eram))
theorem cyradbfhjlcmik (erad : P.r 0 3) (erak : P.r 0 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (ercl : P.r 2 11) (ercm : P.r 2 12) (erfh : P.r 5 7) (erhj : P.r 7 9) (erik : P.r 8 10) (erim : P.r 8 12) (erjl : P.r 9 11) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 2668971333527601 0 3 1 5 7 9 11 2 12 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erad (P.rs erbd) erbf erfh erhj erjl (P.rs ercl) ercm (P.rs erim) erik (P.rs erak))
theorem cyrakbdfhjmlcn (erak : P.r 0 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbk : P.r 1 10) (ercl : P.r 2 11) (ercn : P.r 2 13) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjm : P.r 9 12) (erlm : P.r 11 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 51952407064627761 0 10 1 3 5 7 9 12 11 2 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erbk) erbd erdf erfh erhj erjm (P.rs erlm) (P.rs ercl) ercn (P.rs eran))
theorem cyrakjhfdbnclm (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbn : P.r 1 13) (ercl : P.r 2 11) (ercn : P.r 2 13) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjk : P.r 9 10) (erlm : P.r 11 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 39303349883922801 0 10 9 7 5 3 1 13 2 11 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erjk) (P.rs erhj) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbn (P.rs ercn) ercl erlm (P.rs eram))
theorem bad12_3_13 (ebdm : P.b 3 12) (ebdn : P.b 3 13) (erdm : P.r 3 12) (erdn : P.r 3 13) : False :=
  P.one 3 12 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erdm ebdm erdn ebdn
theorem cyrakjhfdbnelm (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbn : P.r 1 13) (erdf : P.r 3 5) (erel : P.r 4 11) (eren : P.r 4 13) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjk : P.r 9 10) (erlm : P.r 11 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 39303349884510321 0 10 9 7 5 3 1 13 4 11 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erjk) (P.rs erhj) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbn (P.rs eren) erel erlm (P.rs eram))
theorem cybabedghijcfn (ebab : P.b 0 1) (eban : P.b 0 13) (ebbe : P.b 1 4) (ebcf : P.b 2 5) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebfn : P.b 5 13) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 49540177426860321 0 1 4 3 6 7 8 9 2 5 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbe (P.bs ebde) ebdg ebgh ebhi ebij (P.bs ebcj) ebcf ebfn (P.bs eban))
theorem cyrakimljhdbfn (erak : P.r 0 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (erfn : P.r 5 13) (erhj : P.r 7 9) (erik : P.r 8 10) (erim : P.r 8 12) (erjl : P.r 9 11) (erlm : P.r 11 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 50756082852724881 0 10 8 12 11 9 7 3 1 5 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erik) erim (P.rs erlm) (P.rs erjl) (P.rs erhj) (P.rs erdh) (P.rs erbd) erbf erfn (P.rs eran))
theorem cyrakjhfdbnglm (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbn : P.r 1 13) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergl : P.r 6 11) (ergn : P.r 6 13) (erhj : P.r 7 9) (erjk : P.r 9 10) (erlm : P.r 11 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 39303350034915441 0 10 9 7 5 3 1 13 6 11 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erjk) (P.rs erhj) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbn (P.rs ergn) ergl erlm (P.rs eram))
theorem cybabedgfijchn (ebab : P.b 0 1) (eban : P.b 0 13) (ebbe : P.b 1 4) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebhn : P.b 7 13) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 49540178496407841 0 1 4 3 6 5 8 9 2 7 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbe (P.bs ebde) ebdg (P.bs ebfg) ebfi ebij (P.bs ebcj) ebch ebhn (P.bs eban))
theorem cyrakimljfdbhn (erak : P.r 0 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbh : P.r 1 7) (erdf : P.r 3 5) (erfj : P.r 5 9) (erhn : P.r 7 13) (erik : P.r 8 10) (erim : P.r 8 12) (erjl : P.r 9 11) (erlm : P.r 11 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 50756083654885521 0 10 8 12 11 9 5 3 1 7 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erik) erim (P.rs erlm) (P.rs erjl) (P.rs erfj) (P.rs erdf) (P.rs erbd) erbh erhn (P.rs eran))
theorem cyrakinbdfhjlm (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbn : P.r 1 13) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erik : P.r 8 10) (erin : P.r 8 13) (erjl : P.r 9 11) (erlm : P.r 11 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 21289377652039761 0 10 8 13 1 3 5 7 9 11 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erik) erin (P.rs erbn) erbd erdf erfh erhj erjl erlm (P.rs eram))
theorem cybabedgfihcjn (ebab : P.b 0 1) (eban : P.b 0 13) (ebbe : P.b 1 4) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebhi : P.b 7 8) (ebjn : P.b 9 13) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 49540315398490401 0 1 4 3 6 5 8 7 2 9 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbe (P.bs ebde) ebdg (P.bs ebfg) ebfi (P.bs ebhi) (P.bs ebch) ebcj ebjn (P.bs eban))
theorem cyrakimlhfdbjn (erak : P.r 0 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbj : P.r 1 9) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhl : P.r 7 11) (erik : P.r 8 10) (erim : P.r 8 12) (erjn : P.r 9 13) (erlm : P.r 11 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 50756357459050641 0 10 8 12 11 7 5 3 1 9 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erik) erim (P.rs erlm) (P.rs erhl) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbj erjn (P.rs eran))
theorem bad3_12_13 (ebdm : P.b 3 12) (ebmn : P.b 12 13) (erdm : P.r 3 12) (ermn : P.r 12 13) : False :=
  P.one 12 3 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erdm) (P.bs ebdm) ermn ebmn
theorem fork1_4 (l : P.r 1 4 → False) (r : P.b 1 4 → False) : False :=
  (P.casesAt 1 4 (by decide) (by decide) (by decide)).elim l r
theorem fork2_5 (l : P.r 2 5 → False) (r : P.b 2 5 → False) : False :=
  (P.casesAt 2 5 (by decide) (by decide) (by decide)).elim l r
theorem fork3_6 (l : P.r 3 6 → False) (r : P.b 3 6 → False) : False :=
  (P.casesAt 3 6 (by decide) (by decide) (by decide)).elim l r
theorem fork2_7 (l : P.r 2 7 → False) (r : P.b 2 7 → False) : False :=
  (P.casesAt 2 7 (by decide) (by decide) (by decide)).elim l r
theorem fork4_9 (l : P.r 4 9 → False) (r : P.b 4 9 → False) : False :=
  (P.casesAt 4 9 (by decide) (by decide) (by decide)).elim l r
theorem fork2_9 (l : P.r 2 9 → False) (r : P.b 2 9 → False) : False :=
  (P.casesAt 2 9 (by decide) (by decide) (by decide)).elim l r
theorem fork8_12 (l : P.r 8 12 → False) (r : P.b 8 12 → False) : False :=
  (P.casesAt 8 12 (by decide) (by decide) (by decide)).elim l r
theorem fork4_12 (l : P.r 4 12 → False) (r : P.b 4 12 → False) : False :=
  (P.casesAt 4 12 (by decide) (by decide) (by decide)).elim l r
theorem fork2_12 (l : P.r 2 12 → False) (r : P.b 2 12 → False) : False :=
  (P.casesAt 2 12 (by decide) (by decide) (by decide)).elim l r
theorem fork0_12 (l : P.r 0 12 → False) (r : P.b 0 12 → False) : False :=
  (P.casesAt 0 12 (by decide) (by decide) (by decide)).elim l r
theorem cybabmedckghij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebem : P.b 4 12) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 852922925864481 0 1 12 4 3 2 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbm (P.bs ebem) (P.bs ebde) (P.bs ebcd) ebck (P.bs ebgk) ebgh ebhi ebij (P.bs ebaj))
theorem cybabcdemfghij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 1689651282002721 0 1 2 3 4 12 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebem (P.bs ebfm) ebfg ebgh ebhi ebij (P.bs ebaj))
theorem cybabckgfemhij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebck : P.b 2 10) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 2256999230669601 0 1 2 10 6 5 4 12 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebck (P.bs ebgk) (P.bs ebfg) (P.bs ebef) ebem (P.bs ebhm) ebhi ebij (P.bs ebaj))
theorem cybabcdemjihgk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebem : P.b 4 12) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjm : P.b 9 12) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 1701462468281121 0 1 2 3 4 12 9 8 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebem (P.bs ebjm) (P.bs ebij) (P.bs ebhi) (P.bs ebgh) ebgk (P.bs ebak))
theorem cybabcdemkghij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebem : P.b 4 12) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebkm : P.b 10 12) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 1697347856057121 0 1 2 3 4 12 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebem (P.bs ebkm) (P.bs ebgk) ebgh ebhi ebij (P.bs ebaj))
theorem cyrailemjfhdbk (erai : P.r 0 8) (erak : P.r 0 10) (erbd : P.r 1 3) (erbk : P.r 1 10) (erdh : P.r 3 7) (erel : P.r 4 11) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (eril : P.r 8 11) (erjm : P.r 9 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 1472669131509921 0 8 11 4 12 9 5 7 3 1 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erai eril (P.rs erel) erem (P.rs erjm) (P.rs erfj) erfh (P.rs erdh) (P.rs erbd) erbk (P.rs erak))
theorem cybablmedckghi (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebem : P.b 4 12) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (eblm : P.b 11 12) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 1187522638341921 0 1 11 12 4 3 2 10 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl eblm (P.bs ebem) (P.bs ebde) (P.bs ebcd) ebck (P.bs ebgk) ebgh ebhi (P.bs ebai))
theorem cyrakibdhfjmel (erak : P.r 0 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbi : P.r 1 8) (erdh : P.r 3 7) (erel : P.r 4 11) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erik : P.r 8 10) (erjm : P.r 9 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 2729552119484481 0 10 8 1 3 7 5 9 12 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erik) (P.rs erbi) erbd erdh (P.rs erfh) erfj erjm (P.rs erem) erel (P.rs eral))
theorem cyrakifbdhjmel (erak : P.r 0 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (erel : P.r 4 11) (erem : P.r 4 12) (erfi : P.r 5 8) (erhj : P.r 7 9) (erik : P.r 8 10) (erjm : P.r 9 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 2729552384778321 0 10 8 5 1 3 7 9 12 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erik) (P.rs erfi) (P.rs erbf) erbd erdh erhj erjm (P.rs erem) erel (P.rs eral))
theorem cyrahbdfjmelik (erah : P.r 0 7) (erak : P.r 0 10) (erbd : P.r 1 3) (erbh : P.r 1 7) (erdf : P.r 3 5) (erel : P.r 4 11) (erem : P.r 4 12) (erfj : P.r 5 9) (erik : P.r 8 10) (eril : P.r 8 11) (erjm : P.r 9 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 2141204948467761 0 7 1 3 5 9 12 4 11 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erah (P.rs erbh) erbd erdf erfj erjm (P.rs erem) erel (P.rs eril) erik (P.rs erak))
theorem cyrafbdhjmelik (eraf : P.r 0 5) (erak : P.r 0 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (erel : P.r 4 11) (erem : P.r 4 12) (erhj : P.r 7 9) (erik : P.r 8 10) (eril : P.r 8 11) (erjm : P.r 9 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 2141205750628401 0 5 1 3 7 9 12 4 11 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eraf (P.rs erbf) erbd erdh erhj erjm (P.rs erem) erel (P.rs eril) erik (P.rs erak))
theorem cyrbdfhjkmelcn (erbd : P.r 1 3) (erbn : P.r 1 13) (ercl : P.r 2 11) (ercn : P.r 2 13) (erdf : P.r 3 5) (erel : P.r 4 11) (erem : P.r 4 12) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 51675192157022736 1 3 5 7 9 10 12 4 11 2 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj erjk erkm (P.rs erem) erel (P.rs ercl) ercn (P.rs erbn))
theorem cyrakmeljhfbdn (erak : P.r 0 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdn : P.r 3 13) (erel : P.r 4 11) (erem : P.r 4 12) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkm : P.r 10 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 50474594989285521 0 10 12 4 11 9 7 5 1 3 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak erkm (P.rs erem) erel (P.rs erjl) (P.rs erhj) (P.rs erfh) (P.rs erbf) erbd erdn (P.rs eran))
theorem bad12_4_13 (ebem : P.b 4 12) (eben : P.b 4 13) (erem : P.r 4 12) (eren : P.r 4 13) : False :=
  P.one 4 12 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erem ebem eren eben
theorem cyrakmeljhdbfn (erak : P.r 0 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (erel : P.r 4 11) (erem : P.r 4 12) (erfn : P.r 5 13) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkm : P.r 10 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 50474594991374481 0 10 12 4 11 9 7 3 1 5 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak erkm (P.rs erem) erel (P.rs erjl) (P.rs erhj) (P.rs erdh) (P.rs erbd) erbf erfn (P.rs eran))
theorem cyrbdfhjkmelgn (erbd : P.r 1 3) (erbn : P.r 1 13) (erdf : P.r 3 5) (erel : P.r 4 11) (erem : P.r 4 12) (erfh : P.r 5 7) (ergl : P.r 6 11) (ergn : P.r 6 13) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 51675192324792336 1 3 5 7 9 10 12 4 11 6 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj erjk erkm (P.rs erem) erel (P.rs ergl) ergn (P.rs erbn))
theorem cyrakmeljfdbhn (erak : P.r 0 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbh : P.r 1 7) (erdf : P.r 3 5) (erel : P.r 4 11) (erem : P.r 4 12) (erfj : P.r 5 9) (erhn : P.r 7 13) (erjl : P.r 9 11) (erkm : P.r 10 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 50474595793535121 0 10 12 4 11 9 5 3 1 7 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak erkm (P.rs erem) erel (P.rs erjl) (P.rs erfj) (P.rs erdf) (P.rs erbd) erbh erhn (P.rs eran))
theorem cyrbdfhjlemkin (erbd : P.r 1 3) (erbn : P.r 1 13) (erdf : P.r 3 5) (erel : P.r 4 11) (erem : P.r 4 12) (erfh : P.r 5 7) (erhj : P.r 7 9) (erik : P.r 8 10) (erin : P.r 8 13) (erjl : P.r 9 11) (erkm : P.r 10 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 51907232060088336 1 3 5 7 9 11 4 12 10 8 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj erjl (P.rs erel) erem (P.rs erkm) (P.rs erik) erin (P.rs erbn))
theorem cybafgkedcbijn (ebaf : P.b 0 5) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgk : P.b 6 10) (ebij : P.b 8 9) (ebjn : P.b 9 13) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 49544719849842561 0 5 6 10 4 3 2 1 8 9 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaf ebfg ebgk (P.bs ebek) (P.bs ebde) (P.bs ebcd) (P.bs ebbc) ebbi ebij ebjn (P.bs eban))
theorem cyrakmelhfdbjn (erak : P.r 0 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbj : P.r 1 9) (erdf : P.r 3 5) (erel : P.r 4 11) (erem : P.r 4 12) (erfh : P.r 5 7) (erhl : P.r 7 11) (erjn : P.r 9 13) (erkm : P.r 10 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 50474869597700241 0 10 12 4 11 7 5 3 1 9 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak erkm (P.rs erem) erel (P.rs erhl) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbj erjn (P.rs eran))
theorem bad4_12_13 (ebem : P.b 4 12) (ebmn : P.b 12 13) (erem : P.r 4 12) (ermn : P.r 12 13) : False :=
  P.one 12 4 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erem) (P.bs ebem) ermn ebmn
theorem fork0_5 (l : P.r 0 5 → False) (r : P.b 0 5 → False) : False :=
  (P.casesAt 0 5 (by decide) (by decide) (by decide)).elim l r
theorem cybajihgkcdefm (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 3102973306177281 0 9 8 7 6 10 2 3 4 5 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) (P.bs ebhi) (P.bs ebgh) ebgk (P.bs ebck) ebcd ebde ebef ebfm (P.bs ebam))
theorem cybabcdefmghij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 1971126257664801 0 1 2 3 4 5 12 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfm (P.bs ebgm) ebgh ebhi ebij (P.bs ebaj))
theorem cybabcdefmihgk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebim : P.b 8 12) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 1982456414946081 0 1 2 3 4 5 12 8 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfm (P.bs ebim) (P.bs ebhi) (P.bs ebgh) ebgk (P.bs ebak))
theorem cybablmfekghij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbl : P.b 1 11) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (eblm : P.b 11 12) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 1187174466060321 0 1 11 12 5 4 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl eblm (P.bs ebfm) (P.bs ebef) ebek (P.bs ebgk) ebgh ebhi ebij (P.bs ebaj))
theorem cyrailcmfjdhbk (erai : P.r 0 8) (erak : P.r 0 10) (erbh : P.r 1 7) (erbk : P.r 1 10) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdh : P.r 3 7) (erdj : P.r 3 9) (erfj : P.r 5 9) (erfm : P.r 5 12) (eril : P.r 8 11) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 1472738118108321 0 8 11 2 12 5 9 3 7 1 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erai eril (P.rs ercl) ercm (P.rs erfm) erfj (P.rs erdj) erdh (P.rs erbh) erbk (P.rs erak))
theorem cybabcdefmhgji (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhm : P.b 7 12) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 1971061581497121 0 1 2 3 4 5 12 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfm (P.bs ebhm) (P.bs ebgh) ebgj (P.bs ebij) (P.bs ebai))
theorem cybabcdefmjghi (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebjm : P.b 9 12) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 1970924679414561 0 1 2 3 4 5 12 9 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfm (P.bs ebjm) (P.bs ebgj) ebgh ebhi (P.bs ebai))
theorem cybaihgjcdefmk (ebai : P.b 0 8) (ebak : P.b 0 10) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebkm : P.b 10 12) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 2827197464737281 0 8 7 6 9 2 3 4 5 12 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebai (P.bs ebhi) (P.bs ebgh) ebgj (P.bs ebcj) ebcd ebde ebef ebfm (P.bs ebkm) (P.bs ebak))
theorem cybabefghijcdn (ebab : P.b 0 1) (eban : P.b 0 13) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebdn : P.b 3 13) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 49540177420593441 0 1 4 5 6 7 8 9 2 3 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbe ebef ebfg ebgh ebhi ebij (P.bs ebcj) ebcd ebdn (P.bs eban))
theorem cyrakimljhfbdn (erak : P.r 0 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdn : P.r 3 13) (erfh : P.r 5 7) (erhj : P.r 7 9) (erik : P.r 8 10) (erim : P.r 8 12) (erjl : P.r 9 11) (erlm : P.r 11 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 50756082850635921 0 10 8 12 11 9 7 5 1 3 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erik) erim (P.rs erlm) (P.rs erjl) (P.rs erhj) (P.rs erfh) (P.rs erbf) erbd erdn (P.rs eran))
theorem bad12_5_13 (ebfm : P.b 5 12) (ebfn : P.b 5 13) (erfm : P.r 5 12) (erfn : P.r 5 13) : False :=
  P.one 5 12 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erfm ebfm erfn ebfn
theorem bad5_12_13 (ebfm : P.b 5 12) (ebmn : P.b 12 13) (erfm : P.r 5 12) (ermn : P.r 12 13) : False :=
  P.one 12 5 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erfm) (P.bs ebfm) ermn ebmn
theorem fork6_9 (l : P.r 6 9 → False) (r : P.b 6 9 → False) : False :=
  (P.casesAt 6 9 (by decide) (by decide) (by decide)).elim l r
theorem cybajihgmbcdek (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebek : P.b 4 10) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 1701095970347121 0 9 8 7 6 12 1 2 3 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) (P.bs ebhi) (P.bs ebgh) ebgm (P.bs ebbm) ebbc ebcd ebde ebek (P.bs ebak))
theorem cybabcdefgmhij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 2252601217598241 0 1 2 3 4 5 6 12 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgm (P.bs ebhm) ebhi ebij (P.bs ebaj))
theorem cybabcdekmghij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebek : P.b 4 10) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebkm : P.b 10 12) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 1977723321140001 0 1 2 3 4 10 12 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebek ebkm (P.bs ebgm) ebgh ebhi ebij (P.bs ebaj))
theorem cyrailgmbjfhdk (erai : P.r 0 8) (erak : P.r 0 10) (erbj : P.r 1 9) (erbm : P.r 1 12) (erdh : P.r 3 7) (erdk : P.r 3 10) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergl : P.r 6 11) (ergm : P.r 6 12) (eril : P.r 8 11) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 1472738187321441 0 8 11 6 12 1 9 5 7 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erai eril (P.rs ergl) ergm (P.rs erbm) erbj (P.rs erfj) erfh (P.rs erdh) erdk (P.rs erak))
theorem cybaihgmlbcdek (ebai : P.b 0 8) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebek : P.b 4 10) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (eblm : P.b 11 12) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 1525032090769521 0 8 7 6 12 11 1 2 3 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebai (P.bs ebhi) (P.bs ebgh) ebgm (P.bs eblm) (P.bs ebbl) ebbc ebcd ebde ebek (P.bs ebak))
theorem cyrakibdjfhmgl (erak : P.r 0 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbi : P.r 1 8) (erdj : P.r 3 9) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergl : P.r 6 11) (ergm : P.r 6 12) (erhm : P.r 7 12) (erik : P.r 8 10) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 2729415384518721 0 10 8 1 3 9 5 7 12 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erik) (P.rs erbi) erbd erdj (P.rs erfj) erfh erhm (P.rs ergm) ergl (P.rs eral))
theorem cybajmghibcdek (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebek : P.b 4 10) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebjm : P.b 9 12) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 856684176775281 0 9 12 6 7 8 1 2 3 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj ebjm (P.bs ebgm) ebgh ebhi (P.bs ebbi) ebbc ebcd ebde ebek (P.bs ebak))
theorem cyrakifbdhjmgl (erak : P.r 0 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (erfi : P.r 5 8) (ergl : P.r 6 11) (ergm : P.r 6 12) (erhj : P.r 7 9) (erik : P.r 8 10) (erjm : P.r 9 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 2729552551895121 0 10 8 5 1 3 7 9 12 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erik) (P.rs erfi) (P.rs erbf) erbd erdh erhj erjm (P.rs ergm) ergl (P.rs eral))
theorem cyrahbdfjmglik (erah : P.r 0 7) (erak : P.r 0 10) (erbd : P.r 1 3) (erbh : P.r 1 7) (erdf : P.r 3 5) (erfj : P.r 5 9) (ergl : P.r 6 11) (ergm : P.r 6 12) (erik : P.r 8 10) (eril : P.r 8 11) (erjm : P.r 9 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 2141205082161201 0 7 1 3 5 9 12 6 11 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erah (P.rs erbh) erbd erdf erfj erjm (P.rs ergm) ergl (P.rs eril) erik (P.rs erak))
theorem cyrbdfhjkmglcn (erbd : P.r 1 3) (erbn : P.r 1 13) (ercl : P.r 2 11) (ercn : P.r 2 13) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergl : P.r 6 11) (ergm : P.r 6 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 51675192290716176 1 3 5 7 9 10 12 6 11 2 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj erjk erkm (P.rs ergm) ergl (P.rs ercl) ercn (P.rs erbn))
theorem cyrakmgljhfbdn (erak : P.r 0 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdn : P.r 3 13) (erfh : P.r 5 7) (ergl : P.r 6 11) (ergm : P.r 6 12) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkm : P.r 10 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 50474595056132241 0 10 12 6 11 9 7 5 1 3 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak erkm (P.rs ergm) ergl (P.rs erjl) (P.rs erhj) (P.rs erfh) (P.rs erbf) erbd erdn (P.rs eran))
theorem cyrbdfhjkmglen (erbd : P.r 1 3) (erbn : P.r 1 13) (erdf : P.r 3 5) (erel : P.r 4 11) (eren : P.r 4 13) (erfh : P.r 5 7) (ergl : P.r 6 11) (ergm : P.r 6 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 51675192291368976 1 3 5 7 9 10 12 6 11 4 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj erjk erkm (P.rs ergm) ergl (P.rs erel) eren (P.rs erbn))
theorem cyrakmgljhdbfn (erak : P.r 0 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (erfn : P.r 5 13) (ergl : P.r 6 11) (ergm : P.r 6 12) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkm : P.r 10 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 50474595058221201 0 10 12 6 11 9 7 3 1 5 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak erkm (P.rs ergm) ergl (P.rs erjl) (P.rs erhj) (P.rs erdh) (P.rs erbd) erbf erfn (P.rs eran))
theorem bad12_6_13 (ebgm : P.b 6 12) (ebgn : P.b 6 13) (ergm : P.r 6 12) (ergn : P.r 6 13) : False :=
  P.one 6 12 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ergm ebgm ergn ebgn
theorem cyrakmgljfdbhn (erak : P.r 0 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbh : P.r 1 7) (erdf : P.r 3 5) (erfj : P.r 5 9) (ergl : P.r 6 11) (ergm : P.r 6 12) (erhn : P.r 7 13) (erjl : P.r 9 11) (erkm : P.r 10 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 50474595860381841 0 10 12 6 11 9 5 3 1 7 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak erkm (P.rs ergm) ergl (P.rs erjl) (P.rs erfj) (P.rs erdf) (P.rs erbd) erbh erhn (P.rs eran))
theorem cyrbdfhjlgmkin (erbd : P.r 1 3) (erbn : P.r 1 13) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergl : P.r 6 11) (ergm : P.r 6 12) (erhj : P.r 7 9) (erik : P.r 8 10) (erin : P.r 8 13) (erjl : P.r 9 11) (erkm : P.r 10 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 51907232177070096 1 3 5 7 9 11 6 12 10 8 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj erjl (P.rs ergl) ergm (P.rs erkm) (P.rs erik) erin (P.rs erbn))
theorem cyrakmglhfdbjn (erak : P.r 0 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbj : P.r 1 9) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergl : P.r 6 11) (ergm : P.r 6 12) (erhl : P.r 7 11) (erjn : P.r 9 13) (erkm : P.r 10 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 50474869664546961 0 10 12 6 11 7 5 3 1 9 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak erkm (P.rs ergm) ergl (P.rs erhl) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbj erjn (P.rs eran))
theorem bad6_12_13 (ebgm : P.b 6 12) (ebmn : P.b 12 13) (ergm : P.r 6 12) (ermn : P.r 12 13) : False :=
  P.one 12 6 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ergm) (P.bs ebgm) ermn ebmn
theorem fork7_12 (l : P.r 7 12 → False) (r : P.b 7 12 → False) : False :=
  (P.casesAt 7 12 (by decide) (by decide) (by decide)).elim l r
theorem fork1_12 (l : P.r 1 12 → False) (r : P.b 1 12 → False) : False :=
  (P.casesAt 1 12 (by decide) (by decide) (by decide)).elim l r
theorem cybabcdefghmij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhm : P.b 7 12) (ebij : P.b 8 9) (ebim : P.b 8 12) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 2534075925873441 0 1 2 3 4 5 6 7 12 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgh ebhm (P.bs ebim) ebij (P.bs ebaj))
theorem cybablmhgfedck (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhm : P.b 7 12) (eblm : P.b 11 12) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 1190772543625761 0 1 11 12 7 6 5 4 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl eblm (P.bs ebhm) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebck (P.bs ebak))
theorem cyrbdfhkimelcj (erbd : P.r 1 3) (erbj : P.r 1 9) (ercj : P.r 2 9) (ercl : P.r 2 11) (erdf : P.r 3 5) (erel : P.r 4 11) (erem : P.r 4 12) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (erim : P.r 8 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 2134934830983696 1 3 5 7 10 8 12 4 11 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhk (P.rs erik) erim (P.rs erem) erel (P.rs ercl) ercj (P.rs erbj))
theorem cybakgfedcjihm (ebak : P.b 0 10) (ebam : P.b 0 12) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 3099014916826881 0 10 6 5 4 3 2 9 8 7 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebgk) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcj (P.bs ebij) (P.bs ebhi) ebhm (P.bs ebam))
theorem cyrailcmhfjdbk (erai : P.r 0 8) (erak : P.r 0 10) (erbd : P.r 1 3) (erbk : P.r 1 10) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdj : P.r 3 9) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhm : P.r 7 12) (eril : P.r 8 11) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 1472806033331361 0 8 11 2 12 7 5 9 3 1 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erai eril (P.rs ercl) ercm (P.rs erhm) (P.rs erfh) erfj (P.rs erdj) (P.rs erbd) erbk (P.rs erak))
theorem cybabmhgfedcji (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhm : P.b 7 12) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 845160533952801 0 1 12 7 6 5 4 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbm (P.bs ebhm) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcj (P.bs ebij) (P.bs ebai))
theorem cybabcdefghmji (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhm : P.b 7 12) (ebij : P.b 8 9) (ebjm : P.b 9 12) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 2534011501364001 0 1 2 3 4 5 6 7 12 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgh ebhm (P.bs ebjm) (P.bs ebij) (P.bs ebai))
theorem cybaijcdefghmk (ebai : P.b 0 8) (ebak : P.b 0 10) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhm : P.b 7 12) (ebij : P.b 8 9) (ebkm : P.b 10 12) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 2827061701268481 0 8 9 2 3 4 5 6 7 12 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebai ebij (P.bs ebcj) ebcd ebde ebef ebfg ebgh ebhm (P.bs ebkm) (P.bs ebak))
theorem bad12_7_13 (ebhm : P.b 7 12) (ebhn : P.b 7 13) (erhm : P.r 7 12) (erhn : P.r 7 13) : False :=
  P.one 7 12 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erhm ebhm erhn ebhn
theorem bad7_12_13 (ebhm : P.b 7 12) (ebmn : P.b 12 13) (erhm : P.r 7 12) (ermn : P.r 12 13) : False :=
  P.one 12 7 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erhm) (P.bs ebhm) ermn ebmn
theorem cybabmihgfedck (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebim : P.b 8 12) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 856538188651041 0 1 12 8 7 6 5 4 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbm (P.bs ebim) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebck (P.bs ebak))
theorem cybabcdefghimj (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebim : P.b 8 12) (ebjm : P.b 9 12) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 2815546607616801 0 1 2 3 4 5 6 7 8 12 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgh ebhi ebim (P.bs ebjm) (P.bs ebaj))
theorem cybabcdefghimk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebim : P.b 8 12) (ebkm : P.b 10 12) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 2826885321278241 0 1 2 3 4 5 6 7 8 12 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgh ebhi ebim (P.bs ebkm) (P.bs ebak))
theorem cyrakimhfdbjcl (erak : P.r 0 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbj : P.r 1 9) (ercj : P.r 2 9) (ercl : P.r 2 11) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhm : P.r 7 12) (erik : P.r 8 10) (erim : P.r 8 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 1322245685279361 0 10 8 12 7 5 3 1 9 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erik) erim (P.rs erhm) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbj (P.rs ercj) ercl (P.rs eral))
theorem cyrakimhfdbjel (erak : P.r 0 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbj : P.r 1 9) (erdf : P.r 3 5) (erej : P.r 4 9) (erel : P.r 4 11) (erfh : P.r 5 7) (erhm : P.r 7 12) (erik : P.r 8 10) (erim : P.r 8 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 1322245685932161 0 10 8 12 7 5 3 1 9 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erik) erim (P.rs erhm) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbj (P.rs erej) erel (P.rs eral))
theorem cyrakimhfdbjgl (erak : P.r 0 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbj : P.r 1 9) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergj : P.r 6 9) (ergl : P.r 6 11) (erhm : P.r 7 12) (erik : P.r 8 10) (erim : P.r 8 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 1322245853048961 0 10 8 12 7 5 3 1 9 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erik) erim (P.rs erhm) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbj (P.rs ergj) ergl (P.rs eral))
theorem cyrakbdhfjmicl (erak : P.r 0 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbk : P.r 1 10) (erci : P.r 2 8) (ercl : P.r 2 11) (erdh : P.r 3 7) (erfh : P.r 5 7) (erfj : P.r 5 9) (erim : P.r 8 12) (erjm : P.r 9 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 2448033922959921 0 10 1 3 7 5 9 12 8 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erbk) erbd erdh (P.rs erfh) erfj erjm (P.rs erim) (P.rs erci) ercl (P.rs eral))
theorem cybablmickgfej (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbl : P.b 1 11) (ebci : P.b 2 8) (ebck : P.b 2 10) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgk : P.b 6 10) (ebim : P.b 8 12) (eblm : P.b 11 12) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 1187150579762721 0 1 11 12 8 2 10 6 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl eblm (P.bs ebim) (P.bs ebci) ebck (P.bs ebgk) (P.bs ebfg) (P.bs ebef) ebej (P.bs ebaj))
theorem cybablhgfedcij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebci : P.b 2 8) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhl : P.b 7 11) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 53576586463521 0 1 11 7 6 5 4 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl (P.bs ebhl) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebci ebij (P.bs ebaj))
theorem cybabljefghick (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbl : P.b 1 11) (ebci : P.b 2 8) (ebck : P.b 2 10) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebjl : P.b 9 11) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 65186990197281 0 1 11 9 4 5 6 7 8 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl (P.bs ebjl) (P.bs ebej) ebef ebfg ebgh ebhi (P.bs ebci) ebck (P.bs ebak))
theorem cyrakimjfdbhcl (erak : P.r 0 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbh : P.r 1 7) (erch : P.r 2 7) (ercl : P.r 2 11) (erdf : P.r 3 5) (erfj : P.r 5 9) (erik : P.r 8 10) (erim : P.r 8 12) (erjm : P.r 9 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 1321971881114241 0 10 8 12 9 5 3 1 7 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erik) erim (P.rs erjm) (P.rs erfj) (P.rs erdf) (P.rs erbd) erbh (P.rs erch) ercl (P.rs eral))
theorem cyrakimjfdbhel (erak : P.r 0 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbh : P.r 1 7) (erdf : P.r 3 5) (ereh : P.r 4 7) (erel : P.r 4 11) (erfj : P.r 5 9) (erik : P.r 8 10) (erim : P.r 8 12) (erjm : P.r 9 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 1321971881767041 0 10 8 12 9 5 3 1 7 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erik) erim (P.rs erjm) (P.rs erfj) (P.rs erdf) (P.rs erbd) erbh (P.rs ereh) erel (P.rs eral))
theorem cyrakimjfhbdgl (erak : P.r 0 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbh : P.r 1 7) (erdg : P.r 3 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergl : P.r 6 11) (erik : P.r 8 10) (erim : P.r 8 12) (erjm : P.r 9 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 1321971512021121 0 10 8 12 9 5 7 1 3 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erik) erim (P.rs erjm) (P.rs erfj) erfh (P.rs erbh) erbd erdg ergl (P.rs eral))
theorem cyrakimjdhbfcl (erak : P.r 0 10) (eral : P.r 0 11) (erbf : P.r 1 5) (erbh : P.r 1 7) (ercf : P.r 2 5) (ercl : P.r 2 11) (erdh : P.r 3 7) (erdj : P.r 3 9) (erik : P.r 8 10) (erim : P.r 8 12) (erjm : P.r 9 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 1321971347384961 0 10 8 12 9 3 7 1 5 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erik) erim (P.rs erjm) (P.rs erdj) erdh (P.rs erbh) erbf (P.rs ercf) ercl (P.rs eral))
theorem cyraelimjfhdbk (erae : P.r 0 4) (erak : P.r 0 10) (erbd : P.r 1 3) (erbk : P.r 1 10) (erdh : P.r 3 7) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (eril : P.r 8 11) (erim : P.r 8 12) (erjm : P.r 9 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 1472677721313441 0 4 11 8 12 9 5 7 3 1 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erae erel (P.rs eril) erim (P.rs erjm) (P.rs erfj) erfh (P.rs erdh) (P.rs erbd) erbk (P.rs erak))
theorem cyrakimjfhdbel (erak : P.r 0 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbe : P.r 1 4) (erdh : P.r 3 7) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erik : P.r 8 10) (erim : P.r 8 12) (erjm : P.r 9 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 1321971344900241 0 10 8 12 9 5 7 3 1 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erik) erim (P.rs erjm) (P.rs erfj) erfh (P.rs erdh) (P.rs erbd) erbe erel (P.rs eral))
theorem cyrakbdfhmilcn (erak : P.r 0 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbk : P.r 1 10) (ercl : P.r 2 11) (ercn : P.r 2 13) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhm : P.r 7 12) (eril : P.r 8 11) (erim : P.r 8 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 51670485411318321 0 10 1 3 5 7 12 8 11 2 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erbk) erbd erdf erfh erhm (P.rs erim) eril (P.rs ercl) ercn (P.rs eran))
theorem cyrbdfhkimjlcn (erbd : P.r 1 3) (erbn : P.r 1 13) (ercl : P.r 2 11) (ercn : P.r 2 13) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (erim : P.r 8 12) (erjl : P.r 9 11) (erjm : P.r 9 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 51674324573104656 1 3 5 7 10 8 12 9 11 2 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhk (P.rs erik) erim (P.rs erjm) erjl (P.rs ercl) ercn (P.rs erbn))
theorem cyrakimjlhfbdn (erak : P.r 0 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdn : P.r 3 13) (erfh : P.r 5 7) (erhl : P.r 7 11) (erik : P.r 8 10) (erim : P.r 8 12) (erjl : P.r 9 11) (erjm : P.r 9 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 50773606317203601 0 10 8 12 9 11 7 5 1 3 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erik) erim (P.rs erjm) erjl (P.rs erhl) (P.rs erfh) (P.rs erbf) erbd erdn (P.rs eran))
theorem cyrakbdfhmilen (erak : P.r 0 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbk : P.r 1 10) (erdf : P.r 3 5) (erel : P.r 4 11) (eren : P.r 4 13) (erfh : P.r 5 7) (erhm : P.r 7 12) (eril : P.r 8 11) (erim : P.r 8 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 51670485411971121 0 10 1 3 5 7 12 8 11 4 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erbk) erbd erdf erfh erhm (P.rs erim) eril (P.rs erel) eren (P.rs eran))
theorem cyrbdfhkimjlen (erbd : P.r 1 3) (erbn : P.r 1 13) (erdf : P.r 3 5) (erel : P.r 4 11) (eren : P.r 4 13) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (erim : P.r 8 12) (erjl : P.r 9 11) (erjm : P.r 9 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 51674324573757456 1 3 5 7 10 8 12 9 11 4 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhk (P.rs erik) erim (P.rs erjm) erjl (P.rs erel) eren (P.rs erbn))
theorem cyrakimjlhdbfn (erak : P.r 0 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (erfn : P.r 5 13) (erhl : P.r 7 11) (erik : P.r 8 10) (erim : P.r 8 12) (erjl : P.r 9 11) (erjm : P.r 9 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 50773606319292561 0 10 8 12 9 11 7 3 1 5 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erik) erim (P.rs erjm) erjl (P.rs erhl) (P.rs erdh) (P.rs erbd) erbf erfn (P.rs eran))
theorem cyrakbdfhmilgn (erak : P.r 0 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbk : P.r 1 10) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergl : P.r 6 11) (ergn : P.r 6 13) (erhm : P.r 7 12) (eril : P.r 8 11) (erim : P.r 8 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 51670485579087921 0 10 1 3 5 7 12 8 11 6 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erbk) erbd erdf erfh erhm (P.rs erim) eril (P.rs ergl) ergn (P.rs eran))
theorem cyrbdfhkimjlgn (erbd : P.r 1 3) (erbn : P.r 1 13) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergl : P.r 6 11) (ergn : P.r 6 13) (erhk : P.r 7 10) (erik : P.r 8 10) (erim : P.r 8 12) (erjl : P.r 9 11) (erjm : P.r 9 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 51674324740874256 1 3 5 7 10 8 12 9 11 6 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhk (P.rs erik) erim (P.rs erjm) erjl (P.rs ergl) ergn (P.rs erbn))
theorem cybabedgfcjihn (ebab : P.b 0 1) (eban : P.b 0 13) (ebbe : P.b 1 4) (ebcf : P.b 2 5) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (ebhn : P.b 7 13) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 49540187086341921 0 1 4 3 6 5 2 9 8 7 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbe (P.bs ebde) ebdg (P.bs ebfg) (P.bs ebcf) ebcj (P.bs ebij) (P.bs ebhi) ebhn (P.bs eban))
theorem bad12_8_13 (ebim : P.b 8 12) (ebin : P.b 8 13) (erim : P.r 8 12) (erin : P.r 8 13) : False :=
  P.one 8 12 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erim ebim erin ebin
theorem cybabcdefghijn (ebab : P.b 0 1) (eban : P.b 0 13) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjn : P.b 9 13) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 49540324022108961 0 1 2 3 4 5 6 7 8 9 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgh ebhi ebij ebjn (P.bs eban))
theorem bad8_12_13 (ebim : P.b 8 12) (ebmn : P.b 12 13) (erim : P.r 8 12) (ermn : P.r 12 13) : False :=
  P.one 12 8 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erim) (P.bs ebim) ermn ebmn
theorem fork2_8 (l : P.r 2 8 → False) (r : P.b 2 8 → False) : False :=
  (P.casesAt 2 8 (by decide) (by decide) (by decide)).elim l r
theorem cybabcdefghijm (ebab : P.b 0 1) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjm : P.b 9 12) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 3096952864850721 0 1 2 3 4 5 6 7 8 9 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgh ebhi ebij ebjm (P.bs ebam))
theorem cybablmjihgfek (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbl : P.b 1 11) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjm : P.b 9 12) (eblm : P.b 11 12) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 1191142483427361 0 1 11 12 9 8 7 6 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl eblm (P.bs ebjm) (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebek (P.bs ebak))
theorem cybabmjcdefghi (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebjm : P.b 9 12) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 844749896901921 0 1 12 9 2 3 4 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbm (P.bs ebjm) (P.bs ebcj) ebcd ebde ebef ebfg ebgh ebhi (P.bs ebai))
theorem cybaihgfedcjmk (ebai : P.b 0 8) (ebak : P.b 0 10) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebjm : P.b 9 12) (ebkm : P.b 10 12) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 2827472338319361 0 8 7 6 5 4 3 2 9 12 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebai (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcj ebjm (P.bs ebkm) (P.bs ebak))
theorem cybabijmgfedck (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgm : P.b 6 12) (ebij : P.b 8 9) (ebjm : P.b 9 12) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 1419757382834721 0 1 8 9 12 6 5 4 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbi ebij ebjm (P.bs ebgm) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebck (P.bs ebak))
theorem bad12_9_13 (ebjm : P.b 9 12) (ebjn : P.b 9 13) (erjm : P.r 9 12) (erjn : P.r 9 13) : False :=
  P.one 9 12 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erjm ebjm erjn ebjn
theorem bad9_12_13 (ebjm : P.b 9 12) (ebmn : P.b 12 13) (erjm : P.r 9 12) (ermn : P.r 12 13) : False :=
  P.one 12 9 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erjm) (P.bs ebjm) ermn ebmn
theorem bad0_10_12 (ebak : P.b 0 10) (ebkm : P.b 10 12) (erak : P.r 0 10) (erkm : P.r 10 12) : False :=
  P.one 10 0 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erak) (P.bs ebak) erkm ebkm
theorem bad1_11_12 (ebbl : P.b 1 11) (eblm : P.b 11 12) (erbl : P.r 1 11) (erlm : P.r 11 12) : False :=
  P.one 11 1 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbl) (P.bs ebbl) erlm eblm
theorem cyrakiljfhdbnm (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbn : P.r 1 13) (erdh : P.r 3 7) (erfh : P.r 5 7) (erfj : P.r 5 9) (erik : P.r 8 10) (eril : P.r 8 11) (erjl : P.r 9 11) (ermn : P.r 12 13) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 48205147152613521 0 10 8 11 9 5 7 3 1 13 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erik) eril (P.rs erjl) (P.rs erfj) erfh (P.rs erdh) (P.rs erbd) erbn (P.rs ermn) (P.rs eram))
theorem cybabncdefghij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 13511600303920161 0 1 13 2 3 4 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbn (P.bs ebcn) ebcd ebde ebef ebfg ebgh ebhi ebij (P.bs ebaj))
theorem cyrakbdhfjlcnm (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbk : P.r 1 10) (ercl : P.r 2 11) (ercn : P.r 2 13) (erdh : P.r 3 7) (erfh : P.r 5 7) (erfj : P.r 5 9) (erjl : P.r 9 11) (ermn : P.r 12 13) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 48275639913957681 0 10 1 3 7 5 9 11 2 13 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erbk) erbd erdh (P.rs erfh) erfj erjl (P.rs ercl) ercn (P.rs ermn) (P.rs eram))
theorem fork2_13 (l : P.r 2 13 → False) (r : P.b 2 13 → False) : False :=
  (P.casesAt 2 13 (by decide) (by decide) (by decide)).elim l r
theorem cybajihgfedcnm (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebcd : P.b 2 3) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebmn : P.b 12 13) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 48132372505790721 0 9 8 7 6 5 4 3 2 13 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcn (P.bs ebmn) (P.bs ebam))
theorem cybajihgkcdenm (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (eben : P.b 4 13) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebmn : P.b 12 13) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 48138969569396481 0 9 8 7 6 10 2 3 4 13 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) (P.bs ebhi) (P.bs ebgh) ebgk (P.bs ebck) ebcd ebde eben (P.bs ebmn) (P.bs ebam))
theorem cybabcdefghinm (ebab : P.b 0 1) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebin : P.b 8 13) (ebmn : P.b 12 13) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 48132261943788321 0 1 2 3 4 5 6 7 8 13 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgh ebhi ebin (P.bs ebmn) (P.bs ebam))
theorem cybajihgfedcbm (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 3096376232085921 0 9 8 7 6 5 4 3 2 1 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) (P.bs ebbc) ebbm (P.bs ebam))
theorem cyrakjfhdbmncl (erak : P.r 0 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbm : P.r 1 12) (ercl : P.r 2 11) (ercn : P.r 2 13) (erdh : P.r 3 7) (erfh : P.r 5 7) (erfj : P.r 5 9) (erjk : P.r 9 10) (ermn : P.r 12 13) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 42980117034592881 0 10 9 5 7 3 1 12 13 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erjk) (P.rs erfj) erfh (P.rs erdh) (P.rs erbd) erbm ermn (P.rs ercn) ercl (P.rs eral))
theorem cybabljhgfedck (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhj : P.b 7 9) (ebjl : P.b 9 11) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 65147514690081 0 1 11 9 7 6 5 4 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl (P.bs ebjl) (P.bs ebhj) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebck (P.bs ebak))
theorem cybajlbcihgfek (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebci : P.b 2 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebjl : P.b 9 11) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 65036418155841 0 9 11 1 2 8 7 6 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj ebjl (P.bs ebbl) ebbc ebci (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebek (P.bs ebak))
theorem cyraiclejbdfhk (erai : P.r 0 8) (erak : P.r 0 10) (erbd : P.r 1 3) (erbj : P.r 1 9) (erci : P.r 2 8) (ercl : P.r 2 11) (erdf : P.r 3 5) (erej : P.r 4 9) (erel : P.r 4 11) (erfh : P.r 5 7) (erhk : P.r 7 10) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 82886973031281 0 8 2 11 4 9 1 3 5 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erai (P.rs erci) ercl (P.rs erel) erej (P.rs erbj) erbd erdf erfh erhk (P.rs erak))
theorem cyraiclgjbdfhk (erai : P.r 0 8) (erak : P.r 0 10) (erbd : P.r 1 3) (erbj : P.r 1 9) (erci : P.r 2 8) (ercl : P.r 2 11) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergj : P.r 6 9) (ergl : P.r 6 11) (erhk : P.r 7 10) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 82887056589681 0 8 2 11 6 9 1 3 5 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erai (P.rs erci) ercl (P.rs ergl) ergj (P.rs erbj) erbd erdf erfh erhk (P.rs erak))
theorem cybabljghiedck (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebei : P.b 4 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebjl : P.b 9 11) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 65177823779361 0 1 11 9 6 7 8 4 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl (P.bs ebjl) (P.bs ebgj) ebgh ebhi (P.bs ebei) (P.bs ebde) (P.bs ebcd) ebck (P.bs ebak))
theorem cyrakhfdbjciel (erak : P.r 0 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbj : P.r 1 9) (erci : P.r 2 8) (ercj : P.r 2 9) (erdf : P.r 3 5) (erei : P.r 4 8) (erel : P.r 4 11) (erfh : P.r 5 7) (erhk : P.r 7 10) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 196233570965601 0 10 7 5 3 1 9 2 8 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erhk) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbj (P.rs ercj) erci (P.rs erei) erel (P.rs eral))
theorem cybabljigfedck (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgi : P.b 6 8) (ebij : P.b 8 9) (ebjl : P.b 9 11) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 65167647349281 0 1 11 9 8 6 5 4 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl (P.bs ebjl) (P.bs ebij) (P.bs ebgi) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebck (P.bs ebak))
theorem cyrakbdfjhciel (erak : P.r 0 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbk : P.r 1 10) (erch : P.r 2 7) (erci : P.r 2 8) (erdf : P.r 3 5) (erei : P.r 4 8) (erel : P.r 4 11) (erfj : P.r 5 9) (erhj : P.r 7 9) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 196165926275121 0 10 1 3 5 9 7 2 8 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erbk) erbd erdf erfj (P.rs erhj) (P.rs erch) erci (P.rs erei) erel (P.rs eral))
theorem cyrakbdfjheicl (erak : P.r 0 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbk : P.r 1 10) (erci : P.r 2 8) (ercl : P.r 2 11) (erdf : P.r 3 5) (ereh : P.r 4 7) (erei : P.r 4 8) (erfj : P.r 5 9) (erhj : P.r 7 9) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 196165926144561 0 10 1 3 5 9 7 4 8 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erbk) erbd erdf erfj (P.rs erhj) (P.rs ereh) erei (P.rs erci) ercl (P.rs eral))
theorem cybabljihcdefg (ebab : P.b 0 1) (ebag : P.b 0 6) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjl : P.b 9 11) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 53074717148961 0 1 11 9 8 7 2 3 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl (P.bs ebjl) (P.bs ebij) (P.bs ebhi) (P.bs ebch) ebcd ebde ebef ebfg (P.bs ebag))
theorem cyragiclhjfdbk (erag : P.r 0 6) (erak : P.r 0 10) (erbd : P.r 1 3) (erbk : P.r 1 10) (erci : P.r 2 8) (ercl : P.r 2 11) (erdf : P.r 3 5) (erfj : P.r 5 9) (ergi : P.r 6 8) (erhj : P.r 7 9) (erhl : P.r 7 11) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 100551131960481 0 6 8 2 11 7 9 5 3 1 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erag ergi (P.rs erci) ercl (P.rs erhl) erhj (P.rs erfj) (P.rs erdf) (P.rs erbd) erbk (P.rs erak))
theorem fork0_6 (l : P.r 0 6 → False) (r : P.b 0 6 → False) : False :=
  (P.casesAt 0 6 (by decide) (by decide) (by decide)).elim l r
theorem fork6_8 (l : P.r 6 8 → False) (r : P.b 6 8 → False) : False :=
  (P.casesAt 6 8 (by decide) (by decide) (by decide)).elim l r
theorem fork4_8 (l : P.r 4 8 → False) (r : P.b 4 8 → False) : False :=
  (P.casesAt 4 8 (by decide) (by decide) (by decide)).elim l r
theorem cybajhlbcdefgk (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgk : P.b 6 10) (ebhj : P.b 7 9) (ebhl : P.b 7 11) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 82601794106961 0 9 7 11 1 2 3 4 5 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebhj) ebhl (P.bs ebbl) ebbc ebcd ebde ebef ebfg ebgk (P.bs ebak))
theorem cybablhicdefgk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebci : P.b 2 8) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhl : P.b 7 11) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 64893912380961 0 1 11 7 8 2 3 4 5 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl (P.bs ebhl) ebhi (P.bs ebci) ebcd ebde ebef ebfg ebgk (P.bs ebak))
theorem cybablhiedckgj (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebei : P.b 4 8) (ebgj : P.b 6 9) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhl : P.b 7 11) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 63450793801761 0 1 11 7 8 4 3 2 10 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl (P.bs ebhl) ebhi (P.bs ebei) (P.bs ebde) (P.bs ebcd) ebck (P.bs ebgk) ebgj (P.bs ebaj))
theorem cyrakbdfhjciel (erak : P.r 0 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbk : P.r 1 10) (erci : P.r 2 8) (ercj : P.r 2 9) (erdf : P.r 3 5) (erei : P.r 4 8) (erel : P.r 4 11) (erfh : P.r 5 7) (erhj : P.r 7 9) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 196234377316401 0 10 1 3 5 7 9 2 8 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erbk) erbd erdf erfh erhj (P.rs ercj) erci (P.rs erei) erel (P.rs eral))
theorem cybablhigfedcj (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgi : P.b 6 8) (ebhi : P.b 7 8) (ebhl : P.b 7 11) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 53555129522721 0 1 11 7 8 6 5 4 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl (P.bs ebhl) ebhi (P.bs ebgi) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcj (P.bs ebaj))
theorem cybablhijcdefg (ebab : P.b 0 1) (ebag : P.b 0 6) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 53211619231521 0 1 11 7 8 9 2 3 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl (P.bs ebhl) ebhi ebij (P.bs ebcj) ebcd ebde ebef ebfg (P.bs ebag))
theorem cyragiclbjhfdk (erag : P.r 0 6) (erak : P.r 0 10) (erbj : P.r 1 9) (erbl : P.r 1 11) (erci : P.r 2 8) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdk : P.r 3 10) (erfh : P.r 5 7) (ergi : P.r 6 8) (erhj : P.r 7 9) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 100551669884001 0 6 8 2 11 1 9 7 5 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erag ergi (P.rs erci) ercl (P.rs erbl) erbj (P.rs erhj) (P.rs erfh) (P.rs erdf) erdk (P.rs erak))
theorem star12
    (h0 : P.r 0 12 → P.b 0 12 → False)
    (h1 : P.r 1 12 → P.b 1 12 → False)
    (h2 : P.r 2 12 → P.b 2 12 → False)
    (h3 : P.r 3 12 → P.b 3 12 → False)
    (h4 : P.r 4 12 → P.b 4 12 → False)
    (h5 : P.r 5 12 → P.b 5 12 → False)
    (h6 : P.r 6 12 → P.b 6 12 → False)
    (h7 : P.r 7 12 → P.b 7 12 → False)
    (h8 : P.r 8 12 → P.b 8 12 → False)
    (h9 : P.r 9 12 → P.b 9 12 → False)
    (h10 : P.r 10 12 → P.b 10 12 → False)
    (h11 : P.r 11 12 → P.b 11 12 → False)
    (h13 : P.r 12 13 → P.b 12 13 → False) : False := by
  obtain ⟨j,hi,ne,r,b⟩ := P.matched 12 (by decide)
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=13 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h0 (P.rs r) (P.bs b)
  · exact h1 (P.rs r) (P.bs b)
  · exact h2 (P.rs r) (P.bs b)
  · exact h3 (P.rs r) (P.bs b)
  · exact h4 (P.rs r) (P.bs b)
  · exact h5 (P.rs r) (P.bs b)
  · exact h6 (P.rs r) (P.bs b)
  · exact h7 (P.rs r) (P.bs b)
  · exact h8 (P.rs r) (P.bs b)
  · exact h9 (P.rs r) (P.bs b)
  · exact h10 (P.rs r) (P.bs b)
  · exact h11 (P.rs r) (P.bs b)
  · exact h13 r b
theorem fork8_11 (l : P.r 8 11 → False) (r : P.b 8 11 → False) : False :=
  (P.casesAt 8 11 (by decide) (by decide) (by decide)).elim l r
theorem fork6_11 (l : P.r 6 11 → False) (r : P.b 6 11 → False) : False :=
  (P.casesAt 6 11 (by decide) (by decide) (by decide)).elim l r
theorem fork4_11 (l : P.r 4 11 → False) (r : P.b 4 11 → False) : False :=
  (P.casesAt 4 11 (by decide) (by decide) (by decide)).elim l r
theorem fork2_11 (l : P.r 2 11 → False) (r : P.b 2 11 → False) : False :=
  (P.casesAt 2 11 (by decide) (by decide) (by decide)).elim l r
theorem fork0_11 (l : P.r 0 11 → False) (r : P.b 0 11 → False) : False :=
  (P.casesAt 0 11 (by decide) (by decide) (by decide)).elim l r
theorem cybabcldefghij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdl : P.b 3 11) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 71170165986081 0 1 2 11 3 4 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcl (P.bs ebdl) ebde ebef ebfg ebgh ebhi ebij (P.bs ebaj))
theorem cybabclfekghij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcl : P.b 2 11) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 78866745262881 0 1 2 11 5 4 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcl (P.bs ebfl) (P.bs ebef) ebek (P.bs ebgk) ebgh ebhi ebij (P.bs ebaj))
theorem cybajihlcdefgk (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 100207133488641 0 9 8 7 11 2 3 4 5 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) (P.bs ebhi) ebhl (P.bs ebcl) ebcd ebde ebef ebfg ebgk (P.bs ebak))
theorem cybabcljihgfek (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcl : P.b 2 11) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjl : P.b 9 11) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 82834762629921 0 1 2 11 9 8 7 6 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcl (P.bs ebjl) (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebek (P.bs ebak))
theorem cybabclkefghij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcl : P.b 2 11) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebkl : P.b 10 11) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 76667724104481 0 1 2 11 10 4 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcl (P.bs ebkl) (P.bs ebek) ebef ebfg ebgh ebhi ebij (P.bs ebaj))
theorem cyraimcljfhdbk (erai : P.r 0 8) (erak : P.r 0 10) (erbd : P.r 1 3) (erbk : P.r 1 10) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdh : P.r 3 7) (erfh : P.r 5 7) (erfj : P.r 5 9) (erim : P.r 8 12) (erjl : P.r 9 11) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 944903549916321 0 8 12 2 11 9 5 7 3 1 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erai erim (P.rs ercm) ercl (P.rs erjl) (P.rs erfj) erfh (P.rs erdh) (P.rs erbd) erbk (P.rs erak))
theorem cybabmdckefghi (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 851072088753441 0 1 12 3 2 10 4 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbm (P.bs ebdm) (P.bs ebcd) ebck (P.bs ebek) ebef ebfg ebgh ebhi (P.bs ebai))
theorem cybabmfedckghi (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 853271107692321 0 1 12 5 4 3 2 10 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbm (P.bs ebfm) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebck (P.bs ebgk) ebgh ebhi (P.bs ebai))
theorem cybaihgfedcbmj (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebjm : P.b 9 12) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 2815515149367441 0 8 7 6 5 4 3 2 1 12 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebai (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) (P.bs ebbc) ebbm (P.bs ebjm) (P.bs ebaj))
theorem cybabmkcdefghi (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebkm : P.b 10 12) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 848873065506081 0 1 12 10 2 3 4 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbm (P.bs ebkm) (P.bs ebck) ebcd ebde ebef ebfg ebgh ebhi (P.bs ebai))
theorem cybabmlcdefghi (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (eblm : P.b 11 12) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 914843763172641 0 1 12 11 2 3 4 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbm (P.bs eblm) (P.bs ebcl) ebcd ebde ebef ebfg ebgh ebhi (P.bs ebai))
theorem bad12_1_13 (ebbm : P.b 1 12) (ebbn : P.b 1 13) (erbm : P.r 1 12) (erbn : P.r 1 13) : False :=
  P.one 1 12 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erbm ebbm erbn ebbn
theorem bad11_2_13 (ebcl : P.b 2 11) (ebcn : P.b 2 13) (ercl : P.r 2 11) (ercn : P.r 2 13) : False :=
  P.one 2 11 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ercl ebcl ercn ebcn
theorem cyrakbdfhjlmen (erak : P.r 0 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbk : P.r 1 10) (erdf : P.r 3 5) (erem : P.r 4 12) (eren : P.r 4 13) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) (erlm : P.r 11 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 52216289855946801 0 10 1 3 5 7 9 11 12 4 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erbk) erbd erdf erfh erhj erjl erlm (P.rs erem) eren (P.rs eran))
theorem cyrbdfhjklcmen (erbd : P.r 1 3) (erbn : P.r 1 13) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erem : P.r 4 12) (eren : P.r 4 13) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 52202957738485776 1 3 5 7 9 10 11 2 12 4 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj erjk erkl (P.rs ercl) ercm (P.rs erem) eren (P.rs erbn))
theorem cyrakbdfhjlmgn (erak : P.r 0 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbk : P.r 1 10) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergm : P.r 6 12) (ergn : P.r 6 13) (erhj : P.r 7 9) (erjl : P.r 9 11) (erlm : P.r 11 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 52216290023063601 0 10 1 3 5 7 9 11 12 6 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erbk) erbd erdf erfh erhj erjl erlm (P.rs ergm) ergn (P.rs eran))
theorem cyrbdfhjklcmgn (erbd : P.r 1 3) (erbn : P.r 1 13) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergm : P.r 6 12) (ergn : P.r 6 13) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 52202957905602576 1 3 5 7 9 10 11 2 12 6 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj erjk erkl (P.rs ercl) ercm (P.rs ergm) ergn (P.rs erbn))
theorem cyrakbdfhjlmin (erak : P.r 0 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbk : P.r 1 10) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erim : P.r 8 12) (erin : P.r 8 13) (erjl : P.r 9 11) (erlm : P.r 11 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 52216332804964401 0 10 1 3 5 7 9 11 12 8 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erbk) erbd erdf erfh erhj erjl erlm (P.rs erim) erin (P.rs eran))
theorem bad2_11_13 (ebcl : P.b 2 11) (ebln : P.b 11 13) (ercl : P.r 2 11) (erln : P.r 11 13) : False :=
  P.one 11 2 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs ercl) (P.bs ebcl) erln ebln
theorem bad1_12_13 (ebbm : P.b 1 12) (ebmn : P.b 12 13) (erbm : P.r 1 12) (ermn : P.r 12 13) : False :=
  P.one 12 1 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.rs erbm) (P.bs ebbm) ermn ebmn
theorem fork6_12 (l : P.r 6 12 → False) (r : P.b 6 12 → False) : False :=
  (P.casesAt 6 12 (by decide) (by decide) (by decide)).elim l r
theorem bad11_2_12 (ebcl : P.b 2 11) (ebcm : P.b 2 12) (ercl : P.r 2 11) (ercm : P.r 2 12) : False :=
  P.one 2 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ercl ebcl ercm ebcm
theorem cybabcdmfekghi (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 1416221063332641 0 1 2 3 12 5 4 10 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdm (P.bs ebfm) (P.bs ebef) ebek (P.bs ebgk) ebgh ebhi (P.bs ebai))
theorem cybabckgfedmhi (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhm : P.b 7 12) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 2537722856571681 0 1 2 10 6 5 4 3 12 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebck (P.bs ebgk) (P.bs ebfg) (P.bs ebef) (P.bs ebde) ebdm (P.bs ebhm) ebhi (P.bs ebai))
theorem cybaihgfekcdmj (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebjm : P.b 9 12) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 2823211730769921 0 8 7 6 5 4 10 2 3 12 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebai (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebek (P.bs ebck) ebcd ebdm (P.bs ebjm) (P.bs ebaj))
theorem cybabclmdefghi (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (eblm : P.b 11 12) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 1477793716593441 0 1 2 11 12 3 4 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcl eblm (P.bs ebdm) ebde ebef ebfg ebgh ebhi (P.bs ebai))
theorem cyrakimljhfdbn (erak : P.r 0 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbn : P.r 1 13) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erik : P.r 8 10) (erim : P.r 8 12) (erjl : P.r 9 11) (erlm : P.r 11 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 50756082850631841 0 10 8 12 11 9 7 5 3 1 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erik) erim (P.rs erlm) (P.rs erjl) (P.rs erhj) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbn (P.rs eran))
theorem cybabclmefghij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcl : P.b 2 11) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (eblm : P.b 11 12) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 1478545049518881 0 1 2 11 12 4 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcl eblm (P.bs ebem) ebef ebfg ebgh ebhi ebij (P.bs ebaj))
theorem cyrakjmhfdblcn (erak : P.r 0 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbl : P.r 1 11) (ercl : P.r 2 11) (ercn : P.r 2 13) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhm : P.r 7 12) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 50826232012503681 0 10 9 12 7 5 3 1 11 2 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erjk) erjm (P.rs erhm) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbl (P.rs ercl) ercn (P.rs eran))
theorem cybajihgfekcdn (ebaj : P.b 0 9) (eban : P.b 0 13) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebdn : P.b 3 13) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 49548543482374401 0 9 8 7 6 5 4 10 2 3 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebek (P.bs ebck) ebcd ebdn (P.bs eban))
theorem cybabcndefghij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcn : P.b 2 13) (ebde : P.b 3 4) (ebdn : P.b 3 13) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 18015199931290401 0 1 2 13 3 4 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcn (P.bs ebdn) ebde ebef ebfg ebgh ebhi ebij (P.bs ebaj))
theorem cybajihgkcdefn (ebaj : P.b 0 9) (eban : P.b 0 13) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfn : P.b 5 13) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 49546344463435521 0 9 8 7 6 10 2 3 4 5 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) (P.bs ebhi) (P.bs ebgh) ebgk (P.bs ebck) ebcd ebde ebef ebfn (P.bs eban))
theorem cybabcnfekghij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcn : P.b 2 13) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfn : P.b 5 13) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 18022896510567201 0 1 2 13 5 4 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcn (P.bs ebfn) (P.bs ebef) ebek (P.bs ebgk) ebgh ebhi ebij (P.bs ebaj))
theorem cybajihgnbcdek (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbn : P.b 1 13) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebek : P.b 4 10) (ebgh : P.b 6 7) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 27033843874306161 0 9 8 7 6 13 1 2 3 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) (P.bs ebhi) (P.bs ebgh) ebgn (P.bs ebbn) ebbc ebcd ebde ebek (P.bs ebak))
theorem cybabckednghij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdn : P.b 3 13) (ebek : P.b 4 10) (ebgh : P.b 6 7) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 31530396852511521 0 1 2 10 4 3 13 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebck (P.bs ebek) (P.bs ebde) ebdn (P.bs ebgn) ebgh ebhi ebij (P.bs ebaj))
theorem cybabcdefnghij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfn : P.b 5 13) (ebgh : P.b 6 7) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 31525998812283681 0 1 2 3 4 5 13 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfn (P.bs ebgn) ebgh ebhi ebij (P.bs ebaj))
theorem cybabcdefgnhij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebhn : P.b 7 13) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 36029598422876961 0 1 2 3 4 5 6 13 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgn (P.bs ebhn) ebhi ebij (P.bs ebaj))
theorem cybabcdeknghij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebek : P.b 4 10) (ebgh : P.b 6 7) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebkn : P.b 10 13) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 31532595875758881 0 1 2 3 4 10 13 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebek ebkn (P.bs ebgn) ebgh ebhi ebij (P.bs ebaj))
theorem cybajihgnlcdek (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebek : P.b 4 10) (ebgh : P.b 6 7) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebln : P.b 11 13) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 27156989176616961 0 9 8 7 6 13 11 2 3 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) (P.bs ebhi) (P.bs ebgh) ebgn (P.bs ebln) (P.bs ebcl) ebcd ebde ebek (P.bs ebak))
theorem cybabcdemnghij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebem : P.b 4 12) (ebgh : P.b 6 7) (ebgn : P.b 6 13) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebmn : P.b 12 13) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 33214848666256161 0 1 2 3 4 12 13 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebem ebmn (P.bs ebgn) ebgh ebhi ebij (P.bs ebaj))
theorem cyrbdfhnmjkicl (erbd : P.r 1 3) (erbl : P.r 1 11) (erci : P.r 2 8) (ercl : P.r 2 11) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhn : P.r 7 13) (erik : P.r 8 10) (erjk : P.r 9 10) (erjm : P.r 9 12) (ermn : P.r 12 13) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 24409678904568336 1 3 5 7 13 12 9 10 8 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhn (P.rs ermn) (P.rs erjm) erjk (P.rs erik) (P.rs erci) ercl (P.rs erbl))
theorem cyrakjmhfdbncl (erak : P.r 0 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbn : P.r 1 13) (ercl : P.r 2 11) (ercn : P.r 2 13) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhm : P.r 7 12) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 41854217129851521 0 10 9 12 7 5 3 1 13 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erjk) erjm (P.rs erhm) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbn (P.rs ercn) ercl (P.rs eral))
theorem cyrakjfdbmenhl (erak : P.r 0 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbm : P.r 1 12) (erdf : P.r 3 5) (erem : P.r 4 12) (eren : P.r 4 13) (erfj : P.r 5 9) (erhl : P.r 7 11) (erhn : P.r 7 13) (erjk : P.r 9 10) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 42698643400577121 0 10 9 5 3 1 12 4 13 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erjk) (P.rs erfj) (P.rs erdf) (P.rs erbd) erbm (P.rs erem) eren (P.rs erhn) erhl (P.rs eral))
theorem cyrakinbdfhmjl (erak : P.r 0 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbn : P.r 1 13) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhm : P.r 7 12) (erik : P.r 8 10) (erin : P.r 8 13) (erjl : P.r 9 11) (erjm : P.r 9 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 20744088604139601 0 10 8 13 1 3 5 7 12 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erik) erin (P.rs erbn) erbd erdf erfh erhm (P.rs erjm) erjl (P.rs eral))
theorem deg13_0_2_4_6_8 (eban : P.b 0 13) (ebcn : P.b 2 13) (eben : P.b 4 13) (ebgn : P.b 6 13) (ebin : P.b 8 13) : False :=
  forbid5 P 13 0 2 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs eban) (P.bs ebcn) (P.bs eben) (P.bs ebgn) (P.bs ebin)
theorem deg13_2_4_6_8_9 (ebcn : P.b 2 13) (eben : P.b 4 13) (ebgn : P.b 6 13) (ebin : P.b 8 13) (ebjn : P.b 9 13) : False :=
  forbid5 P 13 2 4 6 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebcn) (P.bs eben) (P.bs ebgn) (P.bs ebin) (P.bs ebjn)
theorem cyrakbdfhnjmcl (erak : P.r 0 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbk : P.r 1 10) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhn : P.r 7 13) (erjm : P.r 9 12) (erjn : P.r 9 13) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 34254736623422001 0 10 1 3 5 7 13 9 12 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erbk) erbd erdf erfh erhn (P.rs erjn) erjm (P.rs ercm) ercl (P.rs eral))
theorem cyrakbdfhljmgn (erak : P.r 0 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbk : P.r 1 10) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergm : P.r 6 12) (ergn : P.r 6 13) (erhl : P.r 7 11) (erjl : P.r 9 11) (erjm : P.r 9 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 52198766556495921 0 10 1 3 5 7 11 9 12 6 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erbk) erbd erdf erfh erhl (P.rs erjl) erjm (P.rs ergm) ergn (P.rs eran))
theorem cyrakimjnhfdbl (erak : P.r 0 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbl : P.r 1 11) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhn : P.r 7 13) (erik : P.r 8 10) (erim : P.r 8 12) (erjm : P.r 9 12) (erjn : P.r 9 13) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 28343569110569121 0 10 8 12 9 13 7 5 3 1 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erik) erim (P.rs erjm) erjn (P.rs erhn) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbl (P.rs eral))
theorem deg12_0_2_4_6_8 (ebam : P.b 0 12) (ebcm : P.b 2 12) (ebem : P.b 4 12) (ebgm : P.b 6 12) (ebim : P.b 8 12) : False :=
  forbid5 P 12 0 2 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebam) (P.bs ebcm) (P.bs ebem) (P.bs ebgm) (P.bs ebim)
theorem cyrakbdfhnjlem (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbk : P.r 1 10) (erdf : P.r 3 5) (erel : P.r 4 11) (erem : P.r 4 12) (erfh : P.r 5 7) (erhn : P.r 7 13) (erjl : P.r 9 11) (erjn : P.r 9 13) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 34782502205407281 0 10 1 3 5 7 13 9 11 4 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erbk) erbd erdf erfh erhn (P.rs erjn) erjl (P.rs erel) erem (P.rs eram))
theorem cyrakbdfhmjlgn (erak : P.r 0 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbk : P.r 1 10) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergl : P.r 6 11) (ergn : P.r 6 13) (erhm : P.r 7 12) (erjl : P.r 9 11) (erjm : P.r 9 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 51671000975163441 0 10 1 3 5 7 12 9 11 6 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erbk) erbd erdf erfh erhm (P.rs erjm) erjl (P.rs ergl) ergn (P.rs eran))
theorem cyrakiljnhfdbm (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbm : P.r 1 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhn : P.r 7 13) (erik : P.r 8 10) (eril : P.r 8 11) (erjl : P.r 9 11) (erjn : P.r 9 13) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 30190748645232801 0 10 8 11 9 13 7 5 3 1 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erik) eril (P.rs erjl) erjn (P.rs erhn) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbm (P.rs eram))
theorem cyralcjbdfhknm (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbj : P.r 1 9) (ercj : P.r 2 9) (ercl : P.r 2 11) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhk : P.r 7 10) (erkn : P.r 10 13) (ermn : P.r 12 13) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 48177578027017041 0 11 2 9 1 3 5 7 10 13 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eral (P.rs ercl) ercj (P.rs erbj) erbd erdf erfh erhk erkn (P.rs ermn) (P.rs eram))
theorem cyralnkhfdbjem (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbj : P.r 1 9) (erdf : P.r 3 5) (erej : P.r 4 9) (erem : P.r 4 12) (erfh : P.r 5 7) (erhk : P.r 7 10) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 16647225868972161 0 11 13 10 7 5 3 1 9 4 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eral erln (P.rs erkn) (P.rs erhk) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbj (P.rs erej) erem (P.rs eram))
theorem cybabcmilefghj (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcm : P.b 2 12) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhj : P.b 7 9) (ebil : P.b 8 11) (ebim : P.b 8 12) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 1232233256387361 0 1 2 12 8 11 4 5 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcm (P.bs ebim) ebil (P.bs ebel) ebef ebfg ebgh ebhj (P.bs ebaj))
theorem cyrakibdfhjlnm (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbi : P.r 1 8) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erik : P.r 8 10) (erjl : P.r 9 11) (erln : P.r 11 13) (ermn : P.r 12 13) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 48293314241253441 0 10 8 1 3 5 7 9 11 13 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erik) (P.rs erbi) erbd erdf erfh erhj erjl erln (P.rs ermn) (P.rs eram))
theorem cyrakifbdhjlnm (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (erfi : P.r 5 8) (erhj : P.r 7 9) (erik : P.r 8 10) (erjl : P.r 9 11) (erln : P.r 11 13) (ermn : P.r 12 13) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 48293314239160401 0 10 8 5 1 3 7 9 11 13 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erik) (P.rs erfi) (P.rs erbf) erbd erdh erhj erjl erln (P.rs ermn) (P.rs eram))
theorem cyralchbdfjknm (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbh : P.r 1 7) (erch : P.r 2 7) (ercl : P.r 2 11) (erdf : P.r 3 5) (erfj : P.r 5 9) (erjk : P.r 9 10) (erkn : P.r 10 13) (ermn : P.r 12 13) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 48177851831182161 0 11 2 7 1 3 5 9 10 13 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eral (P.rs ercl) erch (P.rs erbh) erbd erdf erfj erjk erkn (P.rs ermn) (P.rs eram))
theorem cyralmkjhfdbgn (eral : P.r 0 11) (eran : P.r 0 13) (erbd : P.r 1 3) (erbg : P.r 1 6) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergn : P.r 6 13) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 50423948632948881 0 11 12 10 9 7 5 3 1 6 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eral erlm (P.rs erkm) (P.rs erjk) (P.rs erhj) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbg ergn (P.rs eran))
theorem cyralmkjhfbdgn (eral : P.r 0 11) (eran : P.r 0 13) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdg : P.r 3 6) (erfh : P.r 5 7) (ergn : P.r 6 13) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 50423948632952961 0 11 12 10 9 7 5 1 3 6 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eral erlm (P.rs erkm) (P.rs erjk) (P.rs erhj) (P.rs erfh) (P.rs erbf) erbd erdg ergn (P.rs eran))
theorem cyralcfbdhjknm (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (ercf : P.r 2 5) (ercl : P.r 2 11) (erdh : P.r 3 7) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkn : P.r 10 13) (ermn : P.r 12 13) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 48177852633342801 0 11 2 5 1 3 7 9 10 13 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eral (P.rs ercl) ercf (P.rs erbf) erbd erdh erhj erjk erkn (P.rs ermn) (P.rs eram))
theorem cyralnkjhfdbem (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbe : P.r 1 4) (erdf : P.r 3 5) (erem : P.r 4 12) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 16646951260553361 0 11 13 10 9 7 5 3 1 4 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eral erln (P.rs erkn) (P.rs erjk) (P.rs erhj) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbe erem (P.rs eram))
theorem cybabdclihgfej (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbd : P.b 1 3) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebil : P.b 8 11) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 88744637641761 0 1 3 2 11 8 7 6 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbd (P.bs ebcd) ebcl (P.bs ebil) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebej (P.bs ebaj))
theorem cybabfclihgdej (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbf : P.b 1 5) (ebcf : P.b 2 5) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebej : P.b 4 9) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebil : P.b 8 11) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 88744631374881 0 1 5 2 11 8 7 6 3 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbf (P.bs ebcf) ebcl (P.bs ebil) (P.bs ebhi) (P.bs ebgh) (P.bs ebdg) ebde ebej (P.bs ebaj))
theorem cybabhclifgdej (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbh : P.b 1 7) (ebch : P.b 2 7) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebil : P.b 8 11) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 88743561827361 0 1 7 2 11 8 5 6 3 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbh (P.bs ebch) ebcl (P.bs ebil) (P.bs ebfi) ebfg (P.bs ebdg) ebde ebej (P.bs ebaj))
theorem cybabjchifgdek (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbj : P.b 1 9) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebhi : P.b 7 8) : False :=
  P.nb (fast11 (n:=14) (E:=P.b) 12328040567841 0 1 9 2 7 8 5 6 3 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbj (P.bs ebcj) ebch ebhi (P.bs ebfi) ebfg (P.bs ebdg) ebde ebek (P.bs ebak))
theorem bad1_0_10 (ebab : P.b 0 1) (ebak : P.b 0 10) (erab : P.r 0 1) (erak : P.r 0 10) : False :=
  P.one 0 1 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) erab ebab erak ebak
theorem cyralcbdfhjknm (eral : P.r 0 11) (eram : P.r 0 12) (erbc : P.r 1 2) (erbd : P.r 1 3) (ercl : P.r 2 11) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkn : P.r 10 13) (ermn : P.r 12 13) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 48177852635435841 0 11 2 1 3 5 7 9 10 13 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eral (P.rs ercl) (P.rs erbc) erbd erdf erfh erhj erjk erkn (P.rs ermn) (P.rs eram))
theorem deg11_1_2_4_6_8 (ebbl : P.b 1 11) (ebcl : P.b 2 11) (ebel : P.b 4 11) (ebgl : P.b 6 11) (ebil : P.b 8 11) : False :=
  forbid5 P 11 1 2 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebbl) (P.bs ebcl) (P.bs ebel) (P.bs ebgl) (P.bs ebil)
theorem deg12_1_2_4_6_8 (ebbm : P.b 1 12) (ebcm : P.b 2 12) (ebem : P.b 4 12) (ebgm : P.b 6 12) (ebim : P.b 8 12) : False :=
  forbid5 P 12 1 2 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebbm) (P.bs ebcm) (P.bs ebem) (P.bs ebgm) (P.bs ebim)
theorem deg13_1_2_4_6_8 (ebbn : P.b 1 13) (ebcn : P.b 2 13) (eben : P.b 4 13) (ebgn : P.b 6 13) (ebin : P.b 8 13) : False :=
  forbid5 P 13 1 2 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebbn) (P.bs ebcn) (P.bs eben) (P.bs ebgn) (P.bs ebin)
theorem star1
    (h0 : P.r 0 1 → P.b 0 1 → False)
    (h2 : P.r 1 2 → P.b 1 2 → False)
    (h3 : P.r 1 3 → P.b 1 3 → False)
    (h4 : P.r 1 4 → P.b 1 4 → False)
    (h5 : P.r 1 5 → P.b 1 5 → False)
    (h6 : P.r 1 6 → P.b 1 6 → False)
    (h7 : P.r 1 7 → P.b 1 7 → False)
    (h8 : P.r 1 8 → P.b 1 8 → False)
    (h9 : P.r 1 9 → P.b 1 9 → False)
    (h10 : P.r 1 10 → P.b 1 10 → False)
    (h11 : P.r 1 11 → P.b 1 11 → False)
    (h12 : P.r 1 12 → P.b 1 12 → False)
    (h13 : P.r 1 13 → P.b 1 13 → False) : False := by
  obtain ⟨j,hi,ne,r,b⟩ := P.matched 1 (by decide)
  have cases : j=0 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h0 (P.rs r) (P.bs b)
  · exact h2 r b
  · exact h3 r b
  · exact h4 r b
  · exact h5 r b
  · exact h6 r b
  · exact h7 r b
  · exact h8 r b
  · exact h9 r b
  · exact h10 r b
  · exact h11 r b
  · exact h12 r b
  · exact h13 r b
theorem fork9_13 (l : P.r 9 13 → False) (r : P.b 9 13 → False) : False :=
  (P.casesAt 9 13 (by decide) (by decide) (by decide)).elim l r
theorem fork8_13 (l : P.r 8 13 → False) (r : P.b 8 13 → False) : False :=
  (P.casesAt 8 13 (by decide) (by decide) (by decide)).elim l r
theorem fork4_13 (l : P.r 4 13 → False) (r : P.b 4 13 → False) : False :=
  (P.casesAt 4 13 (by decide) (by decide) (by decide)).elim l r
theorem cyrakjmelhfdbn (erak : P.r 0 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbn : P.r 1 13) (erdf : P.r 3 5) (erel : P.r 4 11) (erem : P.r 4 12) (erfh : P.r 5 7) (erhl : P.r 7 11) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 50773455993671841 0 10 9 12 4 11 7 5 3 1 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erjk) erjm (P.rs erem) erel (P.rs erhl) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbn (P.rs eran))
theorem cyrbdfhkjmelcn (erbd : P.r 1 3) (erbn : P.r 1 13) (ercl : P.r 2 11) (ercn : P.r 2 13) (erdf : P.r 3 5) (erel : P.r 4 11) (erem : P.r 4 12) (erfh : P.r 5 7) (erhk : P.r 7 10) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 51674161364871696 1 3 5 7 10 9 12 4 11 2 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhk (P.rs erjk) erjm (P.rs erem) erel (P.rs ercl) ercn (P.rs erbn))
theorem cyrbdfhlemjkin (erbd : P.r 1 3) (erbn : P.r 1 13) (erdf : P.r 3 5) (erel : P.r 4 11) (erem : P.r 4 12) (erfh : P.r 5 7) (erhl : P.r 7 11) (erik : P.r 8 10) (erin : P.r 8 13) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 51608371055697936 1 3 5 7 11 4 12 9 10 8 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhl (P.rs erel) erem (P.rs erjm) erjk (P.rs erik) erin (P.rs erbn))
theorem deg13_0_2_6_8_9 (eban : P.b 0 13) (ebcn : P.b 2 13) (ebgn : P.b 6 13) (ebin : P.b 8 13) (ebjn : P.b 9 13) : False :=
  forbid5 P 13 0 2 6 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs eban) (P.bs ebcn) (P.bs ebgn) (P.bs ebin) (P.bs ebjn)
theorem cyrakbdfhljnem (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbk : P.r 1 10) (erdf : P.r 3 5) (erem : P.r 4 12) (eren : P.r 4 13) (erfh : P.r 5 7) (erhl : P.r 7 11) (erjl : P.r 9 11) (erjn : P.r 9 13) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 43754517088059441 0 10 1 3 5 7 11 9 13 4 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erbk) erbd erdf erfh erhl (P.rs erjl) erjn (P.rs eren) erem (P.rs eram))
theorem cyrbdfhkjnemcl (erbd : P.r 1 3) (erbl : P.r 1 11) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erem : P.r 4 12) (eren : P.r 4 13) (erfh : P.r 5 7) (erhk : P.r 7 10) (erjk : P.r 9 10) (erjn : P.r 9 13) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 34257897180899856 1 3 5 7 10 9 13 4 12 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhk (P.rs erjk) erjn (P.rs eren) erem (P.rs ercm) ercl (P.rs erbl))
theorem cyrbdfhkjlemgn (erbd : P.r 1 3) (erbn : P.r 1 13) (erdf : P.r 3 5) (erel : P.r 4 11) (erem : P.r 4 12) (erfh : P.r 5 7) (ergm : P.r 6 12) (ergn : P.r 6 13) (erhk : P.r 7 10) (erjk : P.r 9 10) (erjl : P.r 9 11) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 52201927113973776 1 3 5 7 10 9 11 4 12 6 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhk (P.rs erjk) erjl (P.rs erel) erem (P.rs ergm) ergn (P.rs erbn))
theorem cyrbdfhljnemik (erbd : P.r 1 3) (erbk : P.r 1 10) (erdf : P.r 3 5) (erem : P.r 4 12) (eren : P.r 4 13) (erfh : P.r 5 7) (erhl : P.r 7 11) (erik : P.r 8 10) (erim : P.r 8 12) (erjl : P.r 9 11) (erjn : P.r 9 13) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 34158984084070416 1 3 5 7 11 9 13 4 12 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhl (P.rs erjl) erjn (P.rs eren) erem (P.rs erim) erik (P.rs erbk))
theorem cyrbdfhkjlgnem (erbd : P.r 1 3) (erbm : P.r 1 12) (erdf : P.r 3 5) (erem : P.r 4 12) (eren : P.r 4 13) (erfh : P.r 5 7) (ergl : P.r 6 11) (ergn : P.r 6 13) (erhk : P.r 7 10) (erjk : P.r 9 10) (erjl : P.r 9 11) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 43757677779230736 1 3 5 7 10 9 11 6 13 4 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhk (P.rs erjk) erjl (P.rs ergl) ergn (P.rs eren) erem (P.rs erbm))
theorem cyrbdfhmjlgnik (erbd : P.r 1 3) (erbk : P.r 1 10) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergl : P.r 6 11) (ergn : P.r 6 13) (erhm : P.r 7 12) (erik : P.r 8 10) (erin : P.r 8 13) (erjl : P.r 9 11) (erjm : P.r 9 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 42075467937751056 1 3 5 7 12 9 11 6 13 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhm (P.rs erjm) erjl (P.rs ergl) ergn (P.rs erin) erik (P.rs erbk))
theorem deg13_0_4_6_8_9 (eban : P.b 0 13) (eben : P.b 4 13) (ebgn : P.b 6 13) (ebin : P.b 8 13) (ebjn : P.b 9 13) : False :=
  forbid5 P 13 0 4 6 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs eban) (P.bs eben) (P.bs ebgn) (P.bs ebin) (P.bs ebjn)
theorem cyrakbdfhlcnjm (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbk : P.r 1 10) (ercl : P.r 2 11) (ercn : P.r 2 13) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhl : P.r 7 11) (erjm : P.r 9 12) (erjn : P.r 9 13) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 43754654526359601 0 10 1 3 5 7 11 2 13 9 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erbk) erbd erdf erfh erhl (P.rs ercl) ercn (P.rs erjn) erjm (P.rs eram))
theorem cyrbdfhkjmclgn (erbd : P.r 1 3) (erbn : P.r 1 13) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergl : P.r 6 11) (ergn : P.r 6 13) (erhk : P.r 7 10) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 51674161532119056 1 3 5 7 10 9 12 2 11 6 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhk (P.rs erjk) erjm (P.rs ercm) ercl (P.rs ergl) ergn (P.rs erbn))
theorem cyrbdfhkjmglcn (erbd : P.r 1 3) (erbn : P.r 1 13) (ercl : P.r 2 11) (ercn : P.r 2 13) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergl : P.r 6 11) (ergm : P.r 6 12) (erhk : P.r 7 10) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 51674161498565136 1 3 5 7 10 9 12 6 11 2 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhk (P.rs erjk) erjm (P.rs ergm) ergl (P.rs ercl) ercn (P.rs erbn))
theorem cyrbdfhlcnjmik (erbd : P.r 1 3) (erbk : P.r 1 10) (ercl : P.r 2 11) (ercn : P.r 2 13) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhl : P.r 7 11) (erik : P.r 8 10) (erim : P.r 8 12) (erjm : P.r 9 12) (erjn : P.r 9 13) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 34159121522501136 1 3 5 7 11 2 13 9 12 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhl (P.rs ercl) ercn (P.rs erjn) erjm (P.rs erim) erik (P.rs erbk))
theorem deg11_0_2_4_6_8 (ebal : P.b 0 11) (ebcl : P.b 2 11) (ebel : P.b 4 11) (ebgl : P.b 6 11) (ebil : P.b 8 11) : False :=
  forbid5 P 11 0 2 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebal) (P.bs ebcl) (P.bs ebel) (P.bs ebgl) (P.bs ebil)
theorem cyrakiljmhfdbn (erak : P.r 0 10) (eran : P.r 0 13) (erbd : P.r 1 3) (erbn : P.r 1 13) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhm : P.r 7 12) (erik : P.r 8 10) (eril : P.r 8 11) (erjl : P.r 9 11) (erjm : P.r 9 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 51301371898532001 0 10 8 11 9 12 7 5 3 1 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erik) eril (P.rs erjl) erjm (P.rs erhm) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbn (P.rs eran))
theorem cyrbdfhmjkilcn (erbd : P.r 1 3) (erbn : P.r 1 13) (ercl : P.r 2 11) (ercn : P.r 2 13) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhm : P.r 7 12) (erik : P.r 8 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 51113444793920016 1 3 5 7 12 9 10 8 11 2 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhm (P.rs erjm) erjk (P.rs erik) eril (P.rs ercl) ercn (P.rs erbn))
theorem cyrbdfjkilhnem (erbd : P.r 1 3) (erbm : P.r 1 12) (erdf : P.r 3 5) (erem : P.r 4 12) (eren : P.r 4 13) (erfj : P.r 5 9) (erhl : P.r 7 11) (erhn : P.r 7 13) (erik : P.r 8 10) (eril : P.r 8 11) (erjk : P.r 9 10) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 43757567049605136 1 3 5 9 10 8 11 7 13 4 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfj erjk (P.rs erik) eril (P.rs erhl) erhn (P.rs eren) erem (P.rs erbm))
theorem deg13_0_2_4_6_9 (eban : P.b 0 13) (ebcn : P.b 2 13) (eben : P.b 4 13) (ebgn : P.b 6 13) (ebjn : P.b 9 13) : False :=
  forbid5 P 13 0 2 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs eban) (P.bs ebcn) (P.bs eben) (P.bs ebgn) (P.bs ebjn)
theorem cyrakbdfhlinjm (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbk : P.r 1 10) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhl : P.r 7 11) (eril : P.r 8 11) (erin : P.r 8 13) (erjm : P.r 9 12) (erjn : P.r 9 13) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 43754688886095921 0 10 1 3 5 7 11 8 13 9 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erbk) erbd erdf erfh erhl (P.rs eril) erin (P.rs erjn) erjm (P.rs eram))
theorem cyrbdfhkinjmcl (erbd : P.r 1 3) (erbl : P.r 1 11) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (erin : P.r 8 13) (erjm : P.r 9 12) (erjn : P.r 9 13) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 34258060389132816 1 3 5 7 10 8 13 9 12 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhk (P.rs erik) erin (P.rs erjn) erjm (P.rs ercm) ercl (P.rs erbl))
theorem cyrbdfhkiljmgn (erbd : P.r 1 3) (erbn : P.r 1 13) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergm : P.r 6 12) (ergn : P.r 6 13) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) (erjl : P.r 9 11) (erjm : P.r 9 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 52202090322206736 1 3 5 7 10 8 11 9 12 6 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhk (P.rs erik) eril (P.rs erjl) erjm (P.rs ergm) ergn (P.rs erbn))
theorem cyrbdfhknmilcj (erbd : P.r 1 3) (erbj : P.r 1 9) (ercj : P.r 2 9) (ercl : P.r 2 11) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhk : P.r 7 10) (eril : P.r 8 11) (erim : P.r 8 12) (erkn : P.r 10 13) (ermn : P.r 12 13) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 29156541184616976 1 3 5 7 10 13 12 8 11 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhk erkn (P.rs ermn) (P.rs erim) eril (P.rs ercl) ercj (P.rs erbj))
theorem cyrbdfhknlimej (erbd : P.r 1 3) (erbj : P.r 1 9) (erdf : P.r 3 5) (erej : P.r 4 9) (erem : P.r 4 12) (erfh : P.r 5 7) (erhk : P.r 7 10) (eril : P.r 8 11) (erim : P.r 8 12) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 29684306766602256 1 3 5 7 10 13 11 8 12 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhk erkn (P.rs erln) (P.rs eril) erim (P.rs erem) erej (P.rs erbj))
theorem cyrbdfhkmlingj (erbd : P.r 1 3) (erbj : P.r 1 9) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergj : P.r 6 9) (ergn : P.r 6 13) (erhk : P.r 7 10) (eril : P.r 8 11) (erin : P.r 8 13) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 42350680885698576 1 3 5 7 10 12 11 8 13 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhk erkm (P.rs erlm) (P.rs eril) erin (P.rs ergn) ergj (P.rs erbj))
theorem cyrahbdfjlnmik (erah : P.r 0 7) (erak : P.r 0 10) (erbd : P.r 1 3) (erbh : P.r 1 7) (erdf : P.r 3 5) (erfj : P.r 5 9) (erik : P.r 8 10) (erim : P.r 8 12) (erjl : P.r 9 11) (erln : P.r 11 13) (ermn : P.r 12 13) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 38697767548239921 0 7 1 3 5 9 11 13 12 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erah (P.rs erbh) erbd erdf erfj erjl erln (P.rs ermn) (P.rs erim) erik (P.rs erak))
theorem cyrbdfjknmilch (erbd : P.r 1 3) (erbh : P.r 1 7) (erch : P.r 2 7) (ercl : P.r 2 11) (erdf : P.r 3 5) (erfj : P.r 5 9) (eril : P.r 8 11) (erim : P.r 8 12) (erjk : P.r 9 10) (erkn : P.r 10 13) (ermn : P.r 12 13) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 29156062027328016 1 3 5 9 10 13 12 8 11 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfj erjk erkn (P.rs ermn) (P.rs erim) eril (P.rs ercl) erch (P.rs erbh))
theorem cyrbdfjknlimeh (erbd : P.r 1 3) (erbh : P.r 1 7) (erdf : P.r 3 5) (ereh : P.r 4 7) (erem : P.r 4 12) (erfj : P.r 5 9) (eril : P.r 8 11) (erim : P.r 8 12) (erjk : P.r 9 10) (erkn : P.r 10 13) (erln : P.r 11 13) : False :=
  P.nr (fast11 (n:=14) (E:=P.r) 29683827609313296 1 3 5 9 10 13 11 8 12 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfj erjk erkn (P.rs erln) (P.rs eril) erim (P.rs erem) ereh (P.rs erbh))
end WildCycles.Table.Eleven
