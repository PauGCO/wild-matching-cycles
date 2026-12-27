import RingTags
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Ring.G10
variable (P : Panel 10)
theorem cyrbfdjmhkgl (erbf : P.r 1 5) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdj : P.r 3 9) (ergk : P.r 6 10) (ergl : P.r 6 11) (erhk : P.r 7 10) (erhm : P.r 7 12) (erjm : P.r 9 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1573677764194320 1 5 3 9 12 7 10 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf (P.rs erdf) erdj erjm (P.rs erhm) erhk (P.rs ergk) ergl (P.rs erbl))
theorem cyrbfdjmgkhl (erbf : P.r 1 5) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdj : P.r 3 9) (ergk : P.r 6 10) (ergm : P.r 6 12) (erhk : P.r 7 10) (erhl : P.r 7 11) (erjm : P.r 9 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1573678267510800 1 5 3 9 12 6 10 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf (P.rs erdf) erdj erjm (P.rs ergm) ergk (P.rs erhk) erhl (P.rs erbl))
theorem cybabcdefglhij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 141538892268321 0 1 2 3 4 5 6 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgl (P.bs ebhl) ebhi ebij (P.bs ebaj))
theorem fork7_11 (l : P.r 7 11 → False) (r : P.b 7 11 → False) : False :=
  (P.casesAt 7 11 (by decide) (by decide) (by decide)).elim l r
theorem fork6_11 (l : P.r 6 11 → False) (r : P.b 6 11 → False) : False :=
  (P.casesAt 6 11 (by decide) (by decide) (by decide)).elim l r
theorem cyralgkbfdjm (eral : P.r 0 11) (eram : P.r 0 12) (erbf : P.r 1 5) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdj : P.r 3 9) (ergk : P.r 6 10) (ergl : P.r 6 11) (erjm : P.r 9 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2573407021461585 0 11 6 10 1 5 3 9 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl eral (P.rs ergl) ergk (P.rs erbk) erbf (P.rs erdf) erdj erjm (P.rs eram))
theorem cybajihglbcdek (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebek : P.b 4 10) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 117799226349681 0 9 8 7 6 11 1 2 3 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) (P.bs ebhi) (P.bs ebgh) ebgl (P.bs ebbl) ebbc ebcd ebde ebek (P.bs ebak))
theorem cybajihgfedcbl (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 193665534757281 0 9 8 7 6 5 4 3 2 1 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) (P.bs ebbc) ebbl (P.bs ebal))
theorem fork0_11 (l : P.r 0 11 → False) (r : P.b 0 11 → False) : False :=
  (P.casesAt 0 11 (by decide) (by decide) (by decide)).elim l r
theorem fork1_11 (l : P.r 1 11 → False) (r : P.b 1 11 → False) : False :=
  (P.casesAt 1 11 (by decide) (by decide) (by decide)).elim l r
theorem cyrbfdjmikgl (erbf : P.r 1 5) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdj : P.r 3 9) (ergk : P.r 6 10) (ergl : P.r 6 11) (erik : P.r 8 10) (erim : P.r 8 12) (erjm : P.r 9 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1573701923385360 1 5 3 9 12 8 10 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf (P.rs erdf) erdj erjm (P.rs erim) erik (P.rs ergk) ergl (P.rs erbl))
theorem cybabcdefghmij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhm : P.b 7 12) (ebij : P.b 8 9) (ebim : P.b 8 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 2534075925873441 0 1 2 3 4 5 6 7 12 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgh ebhm (P.bs ebim) ebij (P.bs ebaj))
theorem fork8_12 (l : P.r 8 12 → False) (r : P.b 8 12 → False) : False :=
  (P.casesAt 8 12 (by decide) (by decide) (by decide)).elim l r
theorem fork7_12 (l : P.r 7 12 → False) (r : P.b 7 12 → False) : False :=
  (P.casesAt 7 12 (by decide) (by decide) (by decide)).elim l r
theorem cyralbfdjkhm (eral : P.r 0 11) (eram : P.r 0 12) (erbf : P.r 1 5) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdj : P.r 3 9) (erhk : P.r 7 10) (erhm : P.r 7 12) (erjk : P.r 9 10) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2576570212438065 0 11 1 5 3 9 10 7 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl eral (P.rs erbl) erbf (P.rs erdf) erdj erjk (P.rs erhk) erhm (P.rs eram))
theorem cyrabfdljkhm (erab : P.r 0 1) (eram : P.r 0 12) (erbf : P.r 1 5) (erdf : P.r 3 5) (erdl : P.r 3 11) (erhk : P.r 7 10) (erhm : P.r 7 12) (erjk : P.r 9 10) (erjl : P.r 9 11) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2629346769518625 0 1 5 3 11 9 10 7 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erab erbf (P.rs erdf) erdl (P.rs erjl) erjk (P.rs erhk) erhm (P.rs eram))
theorem cyrbcmhkjldf (erbc : P.r 1 2) (erbf : P.r 1 5) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdl : P.r 3 11) (erhk : P.r 7 10) (erhm : P.r 7 12) (erjk : P.r 9 10) (erjl : P.r 9 11) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 973481190654480 1 2 12 7 10 9 11 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbc ercm (P.rs erhm) erhk (P.rs erjk) erjl (P.rs erdl) erdf (P.rs erbf))
theorem cybabdckefghij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbd : P.b 1 3) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 6298979939361 0 1 3 2 10 4 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbd (P.bs ebcd) ebck (P.bs ebek) ebef ebfg ebgh ebhi ebij (P.bs ebaj))
theorem cyrbemhkjldf (erbe : P.r 1 4) (erbf : P.r 1 5) (erdf : P.r 3 5) (erdl : P.r 3 11) (erem : P.r 4 12) (erhk : P.r 7 10) (erhm : P.r 7 12) (erjk : P.r 9 10) (erjl : P.r 9 11) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 973481190785040 1 4 12 7 10 9 11 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbe erem (P.rs erhm) erhk (P.rs erjk) erjl (P.rs erdl) erdf (P.rs erbf))
theorem cybajihgfbcdek (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbf : P.b 1 5) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 12246116374641 0 9 8 7 6 5 1 2 3 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebbf) ebbc ebcd ebde ebek (P.bs ebak))
theorem cyrbfdljmhkg (erbf : P.r 1 5) (erbg : P.r 1 6) (erdf : P.r 3 5) (erdl : P.r 3 11) (ergk : P.r 6 10) (erhk : P.r 7 10) (erhm : P.r 7 12) (erjl : P.r 9 11) (erjm : P.r 9 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1768360327000080 1 5 3 11 9 12 7 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf (P.rs erdf) erdl (P.rs erjl) erjm (P.rs erhm) erhk (P.rs ergk) (P.rs erbg))
theorem cyrbfdljmikh (erbf : P.r 1 5) (erbh : P.r 1 7) (erdf : P.r 3 5) (erdl : P.r 3 11) (erhk : P.r 7 10) (erik : P.r 8 10) (erim : P.r 8 12) (erjl : P.r 9 11) (erjm : P.r 9 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1768390777647120 1 5 3 11 9 12 8 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf (P.rs erdf) erdl (P.rs erjl) erjm (P.rs erim) erik (P.rs erhk) (P.rs erbh))
theorem cyrbfdljmhki (erbf : P.r 1 5) (erbi : P.r 1 8) (erdf : P.r 3 5) (erdl : P.r 3 11) (erhk : P.r 7 10) (erhm : P.r 7 12) (erik : P.r 8 10) (erjl : P.r 9 11) (erjm : P.r 9 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1768398830710800 1 5 3 11 9 12 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf (P.rs erdf) erdl (P.rs erjl) erjm (P.rs erhm) erhk (P.rs erik) (P.rs erbi))
theorem cybabjihgfedck (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 12319416949281 0 1 9 8 7 6 5 4 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbj (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebck (P.bs ebak))
theorem cybabkcdefghij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbk : P.b 1 10) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 4099956692001 0 1 10 2 3 4 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbk (P.bs ebck) ebcd ebde ebef ebfg ebgh ebhi ebij (P.bs ebaj))
theorem cybajihgmbcdek (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebek : P.b 4 10) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1701095970347121 0 9 8 7 6 12 1 2 3 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) (P.bs ebhi) (P.bs ebgh) ebgm (P.bs ebbm) ebbc ebcd ebde ebek (P.bs ebak))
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
    (h12 : P.r 1 12 → P.b 1 12 → False) : False := by
  obtain ⟨j,hi,ne,r,b⟩ := P.matched 1 (by decide)
  have cases : j=0 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
theorem cybabcdefghijl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebjl : P.b 9 11) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 194242167522081 0 1 2 3 4 5 6 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgh ebhi ebij ebjl (P.bs ebal))
theorem fork9_11 (l : P.r 9 11 → False) (r : P.b 9 11 → False) : False :=
  (P.casesAt 9 11 (by decide) (by decide) (by decide)).elim l r
theorem cybajihgfekcdl (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebdl : P.b 3 11) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 202461627787521 0 9 8 7 6 5 4 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebek (P.bs ebck) ebcd ebdl (P.bs ebal))
theorem fork3_11 (l : P.r 3 11 → False) (r : P.b 3 11 → False) : False :=
  (P.casesAt 3 11 (by decide) (by decide) (by decide)).elim l r
theorem cyrbdfhjmcik (erbd : P.r 1 3) (erbk : P.r 1 10) (erci : P.r 2 8) (ercm : P.r 2 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erik : P.r 8 10) (erjm : P.r 9 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1699124498933520 1 3 5 7 9 12 2 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj erjm (P.rs ercm) erci erik (P.rs erbk))
theorem cyrbdfhjmkgl (erbd : P.r 1 3) (erbl : P.r 1 11) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergk : P.r 6 10) (ergl : P.r 6 11) (erhj : P.r 7 9) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1855220924555280 1 3 5 7 9 12 10 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj erjm (P.rs erkm) (P.rs ergk) ergl (P.rs erbl))
theorem cyrabldfhjkm (erab : P.r 0 1) (eram : P.r 0 12) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdl : P.r 3 11) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2595330093760545 0 1 11 3 5 7 9 10 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erab erbl (P.rs erdl) erdf erfh erhj erjk erkm (P.rs eram))
theorem cyrbcmkjhfdl (erbc : P.r 1 2) (erbl : P.r 1 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdl : P.r 3 11) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1007497866412560 1 2 12 10 9 7 5 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbc ercm (P.rs erkm) (P.rs erjk) (P.rs erhj) (P.rs erfh) (P.rs erdf) erdl (P.rs erbl))
theorem cyrbemkjhfdl (erbe : P.r 1 4) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdl : P.r 3 11) (erem : P.r 4 12) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1007497866543120 1 4 12 10 9 7 5 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbe erem (P.rs erkm) (P.rs erjk) (P.rs erhj) (P.rs erfh) (P.rs erdf) erdl (P.rs erbl))
theorem cyrbgkmjhfdl (erbg : P.r 1 6) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdl : P.r 3 11) (erfh : P.r 5 7) (ergk : P.r 6 10) (erhj : P.r 7 9) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1287873365049360 1 6 10 12 9 7 5 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbg ergk erkm (P.rs erjm) (P.rs erhj) (P.rs erfh) (P.rs erdf) erdl (P.rs erbl))
theorem cybabhimgfedck (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbh : P.b 1 7) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebim : P.b 8 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1419487605201441 0 1 7 8 12 6 5 4 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbh ebhi ebim (P.bs ebgm) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebck (P.bs ebak))
theorem cyrbikmjhfdl (erbi : P.r 1 8) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdl : P.r 3 11) (erfh : P.r 5 7) (erhj : P.r 7 9) (erik : P.r 8 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1287881921429520 1 8 10 12 9 7 5 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbi erik erkm (P.rs erjm) (P.rs erhj) (P.rs erfh) (P.rs erdf) erdl (P.rs erbl))
theorem cybabmihgfedck (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebim : P.b 8 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 856538188651041 0 1 12 8 7 6 5 4 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbm (P.bs ebim) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebck (P.bs ebak))
theorem cybabckedlghij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdl : P.b 3 11) (ebek : P.b 4 10) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 128344763228961 0 1 2 10 4 3 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebck (P.bs ebek) (P.bs ebde) ebdl (P.bs ebgl) ebgh ebhi ebij (P.bs ebaj))
theorem cyraldbfhjkm (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdl : P.r 3 11) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2577737907712065 0 11 3 1 5 7 9 10 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl eral (P.rs erdl) (P.rs erbd) erbf erfh erhj erjk erkm (P.rs eram))
theorem cybabldcihgfek (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebci : P.b 2 8) (ebdl : P.b 3 11) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 64898979218721 0 1 11 3 2 8 7 6 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl (P.bs ebdl) (P.bs ebcd) ebci (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebek (P.bs ebak))
theorem fork2_8 (l : P.r 2 8 → False) (r : P.b 2 8 → False) : False :=
  (P.casesAt 2 8 (by decide) (by decide) (by decide)).elim l r
theorem cybabcdefhgmij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfh : P.b 5 7) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebij : P.b 8 9) (ebim : P.b 8 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 2534075674215201 0 1 2 3 4 5 7 6 12 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfh (P.bs ebgh) ebgm (P.bs ebim) ebij (P.bs ebaj))
theorem fork5_7 (l : P.r 5 7 → False) (r : P.b 5 7 → False) : False :=
  (P.casesAt 5 7 (by decide) (by decide) (by decide)).elim l r
theorem cybabcdefgmihj (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebhj : P.b 7 9) (ebim : P.b 8 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 2252597191066401 0 1 2 3 4 5 6 12 8 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgm (P.bs ebim) (P.bs ebhi) ebhj (P.bs ebaj))
theorem fork7_9 (l : P.r 7 9 → False) (r : P.b 7 9 → False) : False :=
  (P.casesAt 7 9 (by decide) (by decide) (by decide)).elim l r
theorem cybabcdekmghij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebek : P.b 4 10) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebkm : P.b 10 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1977723321140001 0 1 2 3 4 10 12 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebek ebkm (P.bs ebgm) ebgh ebhi ebij (P.bs ebaj))
theorem fork10_12 (l : P.r 10 12 → False) (r : P.b 10 12 → False) : False :=
  (P.casesAt 10 12 (by decide) (by decide) (by decide)).elim l r
theorem cybabcdefgmhij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 2252601217598241 0 1 2 3 4 5 6 12 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgm (P.bs ebhm) ebhi ebij (P.bs ebaj))
theorem fork6_12 (l : P.r 6 12 → False) (r : P.b 6 12 → False) : False :=
  (P.casesAt 6 12 (by decide) (by decide) (by decide)).elim l r
theorem cyrbfdgkimcj (erbf : P.r 1 5) (erbj : P.r 1 9) (ercj : P.r 2 9) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdg : P.r 3 6) (ergk : P.r 6 10) (erik : P.r 8 10) (erim : P.r 8 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1976466709428240 1 5 3 6 10 8 12 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf (P.rs erdf) erdg ergk (P.rs erik) erim (P.rs ercm) ercj (P.rs erbj))
theorem cyrbfdgmikhj (erbf : P.r 1 5) (erbj : P.r 1 9) (erdf : P.r 3 5) (erdg : P.r 3 6) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erim : P.r 8 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1415717926744080 1 5 3 6 12 8 10 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf (P.rs erdf) erdg ergm (P.rs erim) erik (P.rs erhk) erhj (P.rs erbj))
theorem cyrbhkfidgmj (erbh : P.r 1 7) (erbj : P.r 1 9) (erdg : P.r 3 6) (erdi : P.r 3 8) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergm : P.r 6 12) (erhk : P.r 7 10) (erjm : P.r 9 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2255738957226000 1 7 10 5 8 3 6 12 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbh erhk (P.rs erfk) erfi (P.rs erdi) erdg ergm (P.rs erjm) (P.rs erbj))
theorem cyrbgmjdhkfi (erbg : P.r 1 6) (erbi : P.r 1 8) (erdh : P.r 3 7) (erdj : P.r 3 9) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergm : P.r 6 12) (erhk : P.r 7 10) (erjm : P.r 9 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 852436696715280 1 6 12 9 3 7 10 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbg ergm (P.rs erjm) (P.rs erdj) erdh erhk (P.rs erfk) erfi (P.rs erbi))
theorem cyrbfhkdgimj (erbf : P.r 1 5) (erbj : P.r 1 9) (erdg : P.r 3 6) (erdk : P.r 3 10) (erfh : P.r 5 7) (ergi : P.r 6 8) (erhk : P.r 7 10) (erim : P.r 8 12) (erjm : P.r 9 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2256847308345360 1 5 7 10 3 6 8 12 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf erfh erhk (P.rs erdk) erdg ergi erim (P.rs erjm) (P.rs erbj))
theorem cyradbfigjkm (erad : P.r 0 3) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2542573499457585 0 3 1 5 8 6 9 10 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erad (P.rs erbd) erbf erfi (P.rs ergi) ergj erjk erkm (P.rs eram))
theorem cyraibdfkgjm (erai : P.r 0 8) (eram : P.r 0 12) (erbd : P.r 1 3) (erbi : P.r 1 8) (erdf : P.r 3 5) (erfk : P.r 5 10) (ergj : P.r 6 9) (ergk : P.r 6 10) (erjm : P.r 9 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2540430328610865 0 8 1 3 5 10 6 9 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erai (P.rs erbi) erbd erdf erfk (P.rs ergk) ergj erjm (P.rs eram))
theorem cyrafbdgikjm (eraf : P.r 0 5) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdg : P.r 3 6) (ergi : P.r 6 8) (erik : P.r 8 10) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2541546983407665 0 5 1 3 6 8 10 9 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl eraf (P.rs erbf) erbd erdg ergi erik (P.rs erjk) erjm (P.rs eram))
theorem cyragbdfikjm (erag : P.r 0 6) (eram : P.r 0 12) (erbd : P.r 1 3) (erbg : P.r 1 6) (erdf : P.r 3 5) (erfi : P.r 5 8) (erik : P.r 8 10) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2541546936221745 0 6 1 3 5 8 10 9 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erag (P.rs erbg) erbd erdf erfi erik (P.rs erjk) erjm (P.rs eram))
theorem cyrbdgikjmcf (erbd : P.r 1 3) (erbf : P.r 1 5) (ercf : P.r 2 5) (ercm : P.r 2 12) (erdg : P.r 3 6) (ergi : P.r 6 8) (erik : P.r 8 10) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1976251951622160 1 3 6 8 10 9 12 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdg ergi erik (P.rs erjk) erjm (P.rs ercm) ercf (P.rs erbf))
theorem cyrbdfjgkmci (erbd : P.r 1 3) (erbi : P.r 1 8) (erci : P.r 2 8) (ercm : P.r 2 12) (erdf : P.r 3 5) (erfj : P.r 5 9) (ergj : P.r 6 9) (ergk : P.r 6 10) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1977235526395920 1 3 5 9 6 10 12 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfj (P.rs ergj) ergk erkm (P.rs ercm) erci (P.rs erbi))
theorem cyrbdfikjmcg (erbd : P.r 1 3) (erbg : P.r 1 6) (ercg : P.r 2 6) (ercm : P.r 2 12) (erdf : P.r 3 5) (erfi : P.r 5 8) (erik : P.r 8 10) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1976252045994000 1 3 5 8 10 9 12 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfi erik (P.rs erjk) erjm (P.rs ercm) ercg (P.rs erbg))
theorem cyrabdfigjkm (erab : P.r 0 1) (eram : P.r 0 12) (erbd : P.r 1 3) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2542573499461665 0 1 3 5 8 6 9 10 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erab erbd erdf erfi (P.rs ergi) ergj erjk erkm (P.rs eram))
theorem cyrbcmkjgifd (erbc : P.r 1 2) (erbd : P.r 1 3) (ercm : P.r 2 12) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 849196747887120 1 2 12 10 9 6 8 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbc ercm (P.rs erkm) (P.rs erjk) (P.rs ergj) ergi (P.rs erfi) (P.rs erdf) (P.rs erbd))
theorem cybabdcjihmefg (ebab : P.b 0 1) (ebag : P.b 0 6) (ebbd : P.b 1 3) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 2252171255559201 0 1 3 2 9 8 7 12 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbd (P.bs ebcd) ebcj (P.bs ebij) (P.bs ebhi) ebhm (P.bs ebem) ebef ebfg (P.bs ebag))
theorem cyrbejdfigkm (erbe : P.r 1 4) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdj : P.r 3 9) (erej : P.r 4 9) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2542302934482960 1 4 9 3 5 8 6 10 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbe erej (P.rs erdj) erdf erfi (P.rs ergi) ergk erkm (P.rs erbm))
theorem cyrbeidfjgkm (erbe : P.r 1 4) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdi : P.r 3 8) (erei : P.r 4 8) (erfj : P.r 5 9) (ergj : P.r 6 9) (ergk : P.r 6 10) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2542496208011280 1 4 8 3 5 9 6 10 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbe erei (P.rs erdi) erdf erfj (P.rs ergj) ergk erkm (P.rs erbm))
theorem cyrbegdfikmj (erbe : P.r 1 4) (erbj : P.r 1 9) (erdf : P.r 3 5) (erdg : P.r 3 6) (ereg : P.r 4 6) (erfi : P.r 5 8) (erik : P.r 8 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2260140695896080 1 4 6 3 5 8 10 12 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbe ereg (P.rs erdg) erdf erfi erik erkm (P.rs erjm) (P.rs erbj))
theorem cybadbcijhmegf (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebbd : P.b 1 3) (ebci : P.b 2 8) (ebeg : P.b 4 6) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebhj : P.b 7 9) (ebhm : P.b 7 12) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 2252235664335921 0 3 1 2 8 9 7 12 4 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebad (P.bs ebbd) ebbc ebci ebij (P.bs ebhj) ebhm (P.bs ebem) ebeg (P.bs ebfg) (P.bs ebaf))
theorem cyrbdcmkjgif (erbd : P.r 1 3) (erbf : P.r 1 5) (ercd : P.r 2 3) (ercm : P.r 2 12) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1131844268466960 1 3 2 12 10 9 6 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd (P.rs ercd) ercm (P.rs erkm) (P.rs erjk) (P.rs ergj) ergi (P.rs erfi) (P.rs erbf))
theorem cyrbedfigjkm (erbe : P.r 1 4) (erbm : P.r 1 12) (erde : P.r 3 4) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2542573499592720 1 4 3 5 8 6 9 10 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbe (P.rs erde) erdf erfi (P.rs ergi) ergj erjk erkm (P.rs erbm))
theorem cybabemhjicgfd (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbe : P.b 1 4) (ebcg : P.b 2 6) (ebci : P.b 2 8) (ebdf : P.b 3 5) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebhj : P.b 7 9) (ebhm : P.b 7 12) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1126343792375841 0 1 4 12 7 9 8 2 6 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbe ebem (P.bs ebhm) ebhj (P.bs ebij) (P.bs ebci) ebcg (P.bs ebfg) (P.bs ebdf) (P.bs ebad))
theorem cybabemhjicfgd (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbe : P.b 1 4) (ebcf : P.b 2 5) (ebci : P.b 2 8) (ebdg : P.b 3 6) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebhj : P.b 7 9) (ebhm : P.b 7 12) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1126343808104481 0 1 4 12 7 9 8 2 5 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbe ebem (P.bs ebhm) ebhj (P.bs ebij) (P.bs ebci) ebcf ebfg (P.bs ebdg) (P.bs ebad))
theorem cyrbdhkfigjm (erbd : P.r 1 3) (erbm : P.r 1 12) (erdh : P.r 3 7) (erfi : P.r 5 8) (erfk : P.r 5 10) (ergi : P.r 6 8) (ergj : P.r 6 9) (erhk : P.r 7 10) (erjm : P.r 9 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2538249290522640 1 3 7 10 5 8 6 9 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdh erhk (P.rs erfk) erfi (P.rs ergi) ergj erjm (P.rs erbm))
theorem cybabemhgfcjid (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbe : P.b 1 4) (ebcf : P.b 2 5) (ebcj : P.b 2 9) (ebdi : P.b 3 8) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhm : P.b 7 12) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1126562782230561 0 1 4 12 7 6 5 2 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbe ebem (P.bs ebhm) (P.bs ebgh) (P.bs ebfg) (P.bs ebcf) ebcj (P.bs ebij) (P.bs ebdi) (P.bs ebad))
theorem cybabemhgfcijd (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbe : P.b 1 4) (ebcf : P.b 2 5) (ebci : P.b 2 8) (ebdj : P.b 3 9) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhm : P.b 7 12) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1126627206740001 0 1 4 12 7 6 5 2 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbe ebem (P.bs ebhm) (P.bs ebgh) (P.bs ebfg) (P.bs ebcf) ebci ebij (P.bs ebdj) (P.bs ebad))
theorem cybafghjiebcdk (ebaf : P.b 0 5) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebdk : P.b 3 10) (ebei : P.b 4 8) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhj : P.b 7 9) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 12465121765761 0 5 6 7 9 8 4 1 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaf ebfg ebgh ebhj (P.bs ebij) (P.bs ebei) (P.bs ebbe) ebbc ebcd ebdk (P.bs ebak))
theorem cyrbdlmkjgif (erbd : P.r 1 3) (erbf : P.r 1 5) (erdl : P.r 3 11) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erjk : P.r 9 10) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1184620826599440 1 3 11 12 10 9 6 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdl erlm (P.rs erkm) (P.rs erjk) (P.rs ergj) ergi (P.rs erfi) (P.rs erbf))
theorem cybabcihgfemld (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbc : P.b 1 2) (ebci : P.b 2 8) (ebdl : P.b 3 11) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (eblm : P.b 11 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 2709215281460001 0 1 2 8 7 6 5 4 12 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebci (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebem (P.bs eblm) (P.bs ebdl) (P.bs ebad))
theorem fork11_12 (l : P.r 11 12 → False) (r : P.b 11 12 → False) : False :=
  (P.casesAt 11 12 (by decide) (by decide) (by decide)).elim l r
theorem cybabcfghijemd (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbc : P.b 1 2) (ebcf : P.b 2 5) (ebdm : P.b 3 12) (ebej : P.b 4 9) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 2815331287020321 0 1 2 5 6 7 8 9 4 12 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcf ebfg ebgh ebhi ebij (P.bs ebej) ebem (P.bs ebdm) (P.bs ebad))
theorem star3
    (h0 : P.r 0 3 → P.b 0 3 → False)
    (h1 : P.r 1 3 → P.b 1 3 → False)
    (h2 : P.r 2 3 → P.b 2 3 → False)
    (h4 : P.r 3 4 → P.b 3 4 → False)
    (h5 : P.r 3 5 → P.b 3 5 → False)
    (h6 : P.r 3 6 → P.b 3 6 → False)
    (h7 : P.r 3 7 → P.b 3 7 → False)
    (h8 : P.r 3 8 → P.b 3 8 → False)
    (h9 : P.r 3 9 → P.b 3 9 → False)
    (h10 : P.r 3 10 → P.b 3 10 → False)
    (h11 : P.r 3 11 → P.b 3 11 → False)
    (h12 : P.r 3 12 → P.b 3 12 → False) : False := by
  obtain ⟨j,hi,ne,r,b⟩ := P.matched 3 (by decide)
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h0 (P.rs r) (P.bs b)
  · exact h1 (P.rs r) (P.bs b)
  · exact h2 (P.rs r) (P.bs b)
  · exact h4 r b
  · exact h5 r b
  · exact h6 r b
  · exact h7 r b
  · exact h8 r b
  · exact h9 r b
  · exact h10 r b
  · exact h11 r b
  · exact h12 r b
theorem fork4_6 (l : P.r 4 6 → False) (r : P.b 4 6 → False) : False :=
  (P.casesAt 4 6 (by decide) (by decide) (by decide)).elim l r
theorem fork4_8 (l : P.r 4 8 → False) (r : P.b 4 8 → False) : False :=
  (P.casesAt 4 8 (by decide) (by decide) (by decide)).elim l r
theorem fork4_9 (l : P.r 4 9 → False) (r : P.b 4 9 → False) : False :=
  (P.casesAt 4 9 (by decide) (by decide) (by decide)).elim l r
theorem cybabfgcjihmed (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbf : P.b 1 5) (ebcg : P.b 2 6) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 2533719390467361 0 1 5 6 2 9 8 7 12 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbf ebfg (P.bs ebcg) ebcj (P.bs ebij) (P.bs ebhi) ebhm (P.bs ebem) (P.bs ebde) (P.bs ebad))
theorem cybabgfcjihmed (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbg : P.b 1 6) (ebcf : P.b 2 5) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 2533719374738721 0 1 6 5 2 9 8 7 12 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbg (P.bs ebfg) (P.bs ebcf) ebcj (P.bs ebij) (P.bs ebhi) ebhm (P.bs ebem) (P.bs ebde) (P.bs ebad))
theorem cyrbdfigjmkh (erbd : P.r 1 3) (erbh : P.r 1 7) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erhk : P.r 7 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1979552929685520 1 3 5 8 6 9 12 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfi (P.rs ergi) ergj erjm (P.rs erkm) (P.rs erhk) (P.rs erbh))
theorem cybabijcgfhmed (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbi : P.b 1 8) (ebcg : P.b 2 6) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfh : P.b 5 7) (ebhm : P.b 7 12) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 2533564809393441 0 1 8 9 2 6 5 7 12 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbi ebij (P.bs ebcj) ebcg (P.bs ebfg) ebfh ebhm (P.bs ebem) (P.bs ebde) (P.bs ebad))
theorem cybabjicgfhmed (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbj : P.b 1 9) (ebcg : P.b 2 6) (ebci : P.b 2 8) (ebde : P.b 3 4) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfh : P.b 5 7) (ebhm : P.b 7 12) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 2533500384884001 0 1 9 8 2 6 5 7 12 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbj (P.bs ebij) (P.bs ebci) ebcg (P.bs ebfg) ebfh ebhm (P.bs ebem) (P.bs ebde) (P.bs ebad))
theorem cybabkcijhgfed (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbk : P.b 1 10) (ebci : P.b 2 8) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhj : P.b 7 9) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 3734349984801 0 1 10 2 8 9 7 6 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbk (P.bs ebck) ebci ebij (P.bs ebhj) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebad))
theorem cyrbdfigjkml (erbd : P.r 1 3) (erbl : P.r 1 11) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erjk : P.r 9 10) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2418255653249040 1 3 5 8 6 9 10 12 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfi (P.rs ergi) ergj erjk erkm (P.rs erlm) (P.rs erbl))
theorem cybademlbcihgf (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebci : P.b 2 8) (ebde : P.b 3 4) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (eblm : P.b 11 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1213897792235361 0 3 4 12 11 1 2 8 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebad ebde ebem (P.bs eblm) (P.bs ebbl) ebbc ebci (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebaf))
theorem cybabmedcjihgf (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 844942921717281 0 1 12 4 3 2 9 8 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbm (P.bs ebem) (P.bs ebde) (P.bs ebcd) ebcj (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebaf))
theorem fork2_6 (l : P.r 2 6 → False) (r : P.b 2 6 → False) : False :=
  (P.casesAt 2 6 (by decide) (by decide) (by decide)).elim l r
theorem fork2_5 (l : P.r 2 5 → False) (r : P.b 2 5 → False) : False :=
  (P.casesAt 2 5 (by decide) (by decide) (by decide)).elim l r
theorem fork0_6 (l : P.r 0 6 → False) (r : P.b 0 6 → False) : False :=
  (P.casesAt 0 6 (by decide) (by decide) (by decide)).elim l r
theorem fork0_5 (l : P.r 0 5 → False) (r : P.b 0 5 → False) : False :=
  (P.casesAt 0 5 (by decide) (by decide) (by decide)).elim l r
theorem cybabcdemhgfji (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebhm : P.b 7 12) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1689586322719521 0 1 2 3 4 12 7 6 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebem (P.bs ebhm) (P.bs ebgh) (P.bs ebfg) ebfj (P.bs ebij) (P.bs ebai))
theorem fork5_9 (l : P.r 5 9 → False) (r : P.b 5 9 → False) : False :=
  (P.casesAt 5 9 (by decide) (by decide) (by decide)).elim l r
theorem fork0_8 (l : P.r 0 8 → False) (r : P.b 0 8 → False) : False :=
  (P.casesAt 0 8 (by decide) (by decide) (by decide)).elim l r
theorem fork0_3 (l : P.r 0 3 → False) (r : P.b 0 3 → False) : False :=
  (P.casesAt 0 3 (by decide) (by decide) (by decide)).elim l r
theorem cybabcdhmefgij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdh : P.b 3 7) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgi : P.b 6 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1689650226217761 0 1 2 3 7 12 4 5 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdh ebhm (P.bs ebem) ebef ebfg ebgi ebij (P.bs ebaj))
theorem fork6_8 (l : P.r 6 8 → False) (r : P.b 6 8 → False) : False :=
  (P.casesAt 6 8 (by decide) (by decide) (by decide)).elim l r
theorem cybabhijgfedck (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbh : P.b 1 7) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 12456319031841 0 1 7 8 9 6 5 4 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbh ebhi ebij (P.bs ebgj) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebck (P.bs ebak))
theorem fork6_9 (l : P.r 6 9 → False) (r : P.b 6 9 → False) : False :=
  (P.casesAt 6 9 (by decide) (by decide) (by decide)).elim l r
theorem fork3_7 (l : P.r 3 7 → False) (r : P.b 3 7 → False) : False :=
  (P.casesAt 3 7 (by decide) (by decide) (by decide)).elim l r
theorem fork1_7 (l : P.r 1 7 → False) (r : P.b 1 7 → False) : False :=
  (P.casesAt 1 7 (by decide) (by decide) (by decide)).elim l r
theorem cybabcdemhgfij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhm : P.b 7 12) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1689650747228961 0 1 2 3 4 12 7 6 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebem (P.bs ebhm) (P.bs ebgh) (P.bs ebfg) ebfi ebij (P.bs ebaj))
theorem fork5_8 (l : P.r 5 8 → False) (r : P.b 5 8 → False) : False :=
  (P.casesAt 5 8 (by decide) (by decide) (by decide)).elim l r
theorem cybabcdijhgfek (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhj : P.b 7 9) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 12530442978081 0 1 2 3 8 9 7 6 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdi ebij (P.bs ebhj) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebek (P.bs ebak))
theorem fork3_8 (l : P.r 3 8 → False) (r : P.b 3 8 → False) : False :=
  (P.casesAt 3 8 (by decide) (by decide) (by decide)).elim l r
theorem cybabijhgfedck (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhj : P.b 7 9) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 12383841458721 0 1 8 9 7 6 5 4 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbi ebij (P.bs ebhj) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebck (P.bs ebak))
theorem fork1_8 (l : P.r 1 8 → False) (r : P.b 1 8 → False) : False :=
  (P.casesAt 1 8 (by decide) (by decide) (by decide)).elim l r
theorem fork2_9 (l : P.r 2 9 → False) (r : P.b 2 9 → False) : False :=
  (P.casesAt 2 9 (by decide) (by decide) (by decide)).elim l r
theorem cybabcdgfemhij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 2252601184174881 0 1 2 3 6 5 4 12 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdg (P.bs ebfg) (P.bs ebef) ebem (P.bs ebhm) ebhi ebij (P.bs ebaj))
theorem fork3_6 (l : P.r 3 6 → False) (r : P.b 3 6 → False) : False :=
  (P.casesAt 3 6 (by decide) (by decide) (by decide)).elim l r
theorem cybajihmefgbck (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebck : P.b 2 10) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1419621051009681 0 9 8 7 12 4 5 6 1 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) (P.bs ebhi) ebhm (P.bs ebem) ebef ebfg (P.bs ebbg) ebbc ebck (P.bs ebak))
theorem fork1_6 (l : P.r 1 6 → False) (r : P.b 1 6 → False) : False :=
  (P.casesAt 1 6 (by decide) (by decide) (by decide)).elim l r
theorem cyrbjdfhmcgk (erbj : P.r 1 9) (erbk : P.r 1 10) (ercg : P.r 2 6) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdj : P.r 3 9) (erfh : P.r 5 7) (ergk : P.r 6 10) (erhm : P.r 7 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1698884384470800 1 9 3 5 7 12 2 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbj (P.rs erdj) erdf erfh erhm (P.rs ercm) ercg ergk (P.rs erbk))
theorem cyrbgkimhfdj (erbg : P.r 1 6) (erbj : P.r 1 9) (erdf : P.r 3 5) (erdj : P.r 3 9) (erfh : P.r 5 7) (ergk : P.r 6 10) (erhm : P.r 7 12) (erik : P.r 8 10) (erim : P.r 8 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1411310725136400 1 6 10 8 12 7 5 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbg ergk (P.rs erik) erim (P.rs erhm) (P.rs erfh) (P.rs erdf) erdj (P.rs erbj))
theorem cyrbfhmikgdj (erbf : P.r 1 5) (erbj : P.r 1 9) (erdg : P.r 3 6) (erdj : P.r 3 9) (erfh : P.r 5 7) (ergk : P.r 6 10) (erhm : P.r 7 12) (erik : P.r 8 10) (erim : P.r 8 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1133137851613200 1 5 7 12 8 10 6 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf erfh erhm (P.rs erim) erik (P.rs ergk) (P.rs erdg) erdj (P.rs erbj))
theorem cyrbjdfhmigk (erbj : P.r 1 9) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdj : P.r 3 9) (erfh : P.r 5 7) (ergi : P.r 6 8) (ergk : P.r 6 10) (erhm : P.r 7 12) (erim : P.r 8 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1698914449240080 1 9 3 5 7 12 8 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbj (P.rs erdj) erdf erfh erhm (P.rs erim) (P.rs ergi) ergk (P.rs erbk))
theorem cyrbdfhkimcj (erbd : P.r 1 3) (erbj : P.r 1 9) (ercj : P.r 2 9) (ercm : P.r 2 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (erim : P.r 8 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1976467717105680 1 3 5 7 10 8 12 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhk (P.rs erik) erim (P.rs ercm) ercj (P.rs erbj))
theorem cyradbjfhkim (erad : P.r 0 3) (eram : P.r 0 12) (erbd : P.r 1 3) (erbj : P.r 1 9) (erfh : P.r 5 7) (erfj : P.r 5 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erim : P.r 8 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2541282225299505 0 3 1 9 5 7 10 8 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erad (P.rs erbd) erbj (P.rs erfj) erfh erhk (P.rs erik) erim (P.rs eram))
theorem cyrafbjdhkim (eraf : P.r 0 5) (eram : P.r 0 12) (erbf : P.r 1 5) (erbj : P.r 1 9) (erdh : P.r 3 7) (erdj : P.r 3 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erim : P.r 8 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2541282222166065 0 5 1 9 3 7 10 8 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl eraf (P.rs erbf) erbj (P.rs erdj) erdh erhk (P.rs erik) erim (P.rs eram))
theorem cyrbfcmikhdj (erbf : P.r 1 5) (erbj : P.r 1 9) (ercf : P.r 2 5) (ercm : P.r 2 12) (erdh : P.r 3 7) (erdj : P.r 3 9) (erhk : P.r 7 10) (erik : P.r 8 10) (erim : P.r 8 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1133138807915280 1 5 2 12 8 10 7 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf (P.rs ercf) ercm (P.rs erim) erik (P.rs erhk) (P.rs erdh) erdj (P.rs erbj))
theorem cyrahdbfjkim (erah : P.r 0 7) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (erfj : P.r 5 9) (erik : P.r 8 10) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2541418590515265 0 7 3 1 5 9 10 8 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erah (P.rs erdh) (P.rs erbd) erbf erfj erjk (P.rs erik) erim (P.rs eram))
theorem cyrbdlfjmikh (erbd : P.r 1 3) (erbh : P.r 1 7) (erdl : P.r 3 11) (erfj : P.r 5 9) (erfl : P.r 5 11) (erhk : P.r 7 10) (erik : P.r 8 10) (erim : P.r 8 12) (erjm : P.r 9 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1750798593695760 1 3 11 5 9 12 8 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdl (P.rs erfl) erfj erjm (P.rs erim) erik (P.rs erhk) (P.rs erbh))
theorem cyraldbfhkim (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdl : P.r 3 11) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (erim : P.r 8 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2576191719485505 0 11 3 1 5 7 10 8 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl eral (P.rs erdl) (P.rs erbd) erbf erfh erhk (P.rs erik) erim (P.rs eram))
theorem cyrbjmikhfdl (erbj : P.r 1 9) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdl : P.r 3 11) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (erim : P.r 8 12) (erjm : P.r 9 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1008408399478800 1 9 12 8 10 7 5 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbj erjm (P.rs erim) erik (P.rs erhk) (P.rs erfh) (P.rs erdf) erdl (P.rs erbl))
theorem cyrbdlcmikhf (erbd : P.r 1 3) (erbf : P.r 1 5) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdl : P.r 3 11) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (erim : P.r 8 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1467875949814800 1 3 11 2 12 8 10 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdl (P.rs ercl) ercm (P.rs erim) erik (P.rs erhk) (P.rs erfh) (P.rs erbf))
theorem cybafldckemgih (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebdl : P.b 3 11) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfl : P.b 5 11) (ebgi : P.b 6 8) (ebgm : P.b 6 12) (ebhi : P.b 7 8) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 2311219497616641 0 5 11 3 2 10 4 12 6 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaf ebfl (P.bs ebdl) (P.bs ebcd) ebck (P.bs ebek) ebem (P.bs ebgm) ebgi (P.bs ebhi) (P.bs ebah))
theorem cybabghijcdelf (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebel : P.b 4 11) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 176356788373281 0 1 6 7 8 9 2 3 4 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbg ebgh ebhi ebij (P.bs ebcj) ebcd ebde ebel (P.bs ebfl) (P.bs ebaf))
theorem cyrbdlgkimhf (erbd : P.r 1 3) (erbf : P.r 1 5) (erdl : P.r 3 11) (erfh : P.r 5 7) (ergk : P.r 6 10) (ergl : P.r 6 11) (erhm : P.r 7 12) (erik : P.r 8 10) (erim : P.r 8 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2028626947088400 1 3 11 6 10 8 12 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdl (P.rs ergl) ergk (P.rs erik) erim (P.rs erhm) (P.rs erfh) (P.rs erbf))
theorem cyrbhldfjkim (erbh : P.r 1 7) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdl : P.r 3 11) (erfj : P.r 5 9) (erhl : P.r 7 11) (erik : P.r 8 10) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2594195148652560 1 7 11 3 5 9 10 8 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbh erhl (P.rs erdl) erdf erfj erjk (P.rs erik) erim (P.rs erbm))
theorem cyrbdlikjmhf (erbd : P.r 1 3) (erbf : P.r 1 5) (erdl : P.r 3 11) (erfh : P.r 5 7) (erhm : P.r 7 12) (erik : P.r 8 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2029030606905360 1 3 11 8 10 9 12 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdl (P.rs eril) erik (P.rs erjk) erjm (P.rs erhm) (P.rs erfh) (P.rs erbf))
theorem cyrbjldfhkim (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdl : P.r 3 11) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (erim : P.r 8 12) (erjl : P.r 9 11) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2593921344487440 1 9 11 3 5 7 10 8 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbj erjl (P.rs erdl) erdf erfh erhk (P.rs erik) erim (P.rs erbm))
theorem cyrbdlkimjfh (erbd : P.r 1 3) (erbh : P.r 1 7) (erdl : P.r 3 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erik : P.r 8 10) (erim : P.r 8 12) (erjm : P.r 9 12) (erkl : P.r 10 11) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1746529400397840 1 3 11 10 8 12 9 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdl (P.rs erkl) (P.rs erik) erim (P.rs erjm) (P.rs erfj) erfh (P.rs erbh))
theorem cyrbdlmikjfh (erbd : P.r 1 3) (erbh : P.r 1 7) (erdl : P.r 3 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erik : P.r 8 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erlm : P.r 11 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1185778470232080 1 3 11 12 8 10 9 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdl erlm (P.rs erim) erik (P.rs erjk) (P.rs erfj) erfh (P.rs erbh))
theorem star11
    (h0 : P.r 0 11 → P.b 0 11 → False)
    (h1 : P.r 1 11 → P.b 1 11 → False)
    (h2 : P.r 2 11 → P.b 2 11 → False)
    (h3 : P.r 3 11 → P.b 3 11 → False)
    (h4 : P.r 4 11 → P.b 4 11 → False)
    (h5 : P.r 5 11 → P.b 5 11 → False)
    (h6 : P.r 6 11 → P.b 6 11 → False)
    (h7 : P.r 7 11 → P.b 7 11 → False)
    (h8 : P.r 8 11 → P.b 8 11 → False)
    (h9 : P.r 9 11 → P.b 9 11 → False)
    (h10 : P.r 10 11 → P.b 10 11 → False)
    (h12 : P.r 11 12 → P.b 11 12 → False) : False := by
  obtain ⟨j,hi,ne,r,b⟩ := P.matched 11 (by decide)
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=12 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
  · exact h12 r b
theorem fork5_11 (l : P.r 5 11 → False) (r : P.b 5 11 → False) : False :=
  (P.casesAt 5 11 (by decide) (by decide) (by decide)).elim l r
theorem cyralfbdhkim (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (erfl : P.r 5 11) (erhk : P.r 7 10) (erik : P.r 8 10) (erim : P.r 8 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2576191717396545 0 11 5 1 3 7 10 8 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl eral (P.rs erfl) (P.rs erbf) erbd erdh erhk (P.rs erik) erim (P.rs eram))
theorem cyrbjmikhdfl (erbj : P.r 1 9) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erfl : P.r 5 11) (erhk : P.r 7 10) (erik : P.r 8 10) (erim : P.r 8 12) (erjm : P.r 9 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1008408400523280 1 9 12 8 10 7 3 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbj erjm (P.rs erim) erik (P.rs erhk) (P.rs erdh) erdf erfl (P.rs erbl))
theorem cyrbdhkimclf (erbd : P.r 1 3) (erbf : P.r 1 5) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdh : P.r 3 7) (erfl : P.r 5 11) (erhk : P.r 7 10) (erik : P.r 8 10) (erim : P.r 8 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1834007684720400 1 3 7 10 8 12 2 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdh erhk (P.rs erik) erim (P.rs ercm) ercl (P.rs erfl) (P.rs erbf))
theorem cyrbfldjmikh (erbf : P.r 1 5) (erbh : P.r 1 7) (erdj : P.r 3 9) (erdl : P.r 3 11) (erfl : P.r 5 11) (erhk : P.r 7 10) (erik : P.r 8 10) (erim : P.r 8 12) (erjm : P.r 9 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1750798591606800 1 5 11 3 9 12 8 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf erfl (P.rs erdl) erdj erjm (P.rs erim) erik (P.rs erhk) (P.rs erbh))
theorem cybabghijcfeld (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbg : P.b 1 6) (ebcf : P.b 2 5) (ebcj : P.b 2 9) (ebdl : P.b 3 11) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 176356785239841 0 1 6 7 8 9 2 5 4 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbg ebgh ebhi ebij (P.bs ebcj) ebcf (P.bs ebef) ebel (P.bs ebdl) (P.bs ebad))
theorem cybadlfckemgih (ebad : P.b 0 3) (ebah : P.b 0 7) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebdl : P.b 3 11) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebfl : P.b 5 11) (ebgi : P.b 6 8) (ebgm : P.b 6 12) (ebhi : P.b 7 8) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 2311219499705601 0 3 11 5 2 10 4 12 6 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebad ebdl (P.bs ebfl) (P.bs ebcf) ebck (P.bs ebek) ebem (P.bs ebgm) ebgi (P.bs ebhi) (P.bs ebah))
theorem cyrbdhmikglf (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (erfl : P.r 5 11) (ergk : P.r 6 10) (ergl : P.r 6 11) (erhm : P.r 7 12) (erik : P.r 8 10) (erim : P.r 8 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1273256871993360 1 3 7 12 8 10 6 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdh erhm (P.rs erim) erik (P.rs ergk) ergl (P.rs erfl) (P.rs erbf))
theorem cyrbhlfdjkim (erbh : P.r 1 7) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdj : P.r 3 9) (erfl : P.r 5 11) (erhl : P.r 7 11) (erik : P.r 8 10) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2594195147608080 1 7 11 5 3 9 10 8 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbh erhl (P.rs erfl) (P.rs erdf) erdj erjk (P.rs erik) erim (P.rs erbm))
theorem cyrbdhmjkilf (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (erfl : P.r 5 11) (erhm : P.r 7 12) (erik : P.r 8 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1273608941871120 1 3 7 12 9 10 8 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdh erhm (P.rs erjm) erjk (P.rs erik) eril (P.rs erfl) (P.rs erbf))
theorem cyrbjlfdhkim (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdh : P.r 3 7) (erfl : P.r 5 11) (erhk : P.r 7 10) (erik : P.r 8 10) (erim : P.r 8 12) (erjl : P.r 9 11) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2593921343442960 1 9 11 5 3 7 10 8 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbj erjl (P.rs erfl) (P.rs erdf) erdh erhk (P.rs erik) erim (P.rs erbm))
theorem cyrbflkimjdh (erbf : P.r 1 5) (erbh : P.r 1 7) (erdh : P.r 3 7) (erdj : P.r 3 9) (erfl : P.r 5 11) (erik : P.r 8 10) (erim : P.r 8 12) (erjm : P.r 9 12) (erkl : P.r 10 11) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1746529394130960 1 5 11 10 8 12 9 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf erfl (P.rs erkl) (P.rs erik) erim (P.rs erjm) (P.rs erdj) erdh (P.rs erbh))
theorem cyrbflmikjdh (erbf : P.r 1 5) (erbh : P.r 1 7) (erdh : P.r 3 7) (erdj : P.r 3 9) (erfl : P.r 5 11) (erik : P.r 8 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erlm : P.r 11 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1185778463965200 1 5 11 12 8 10 9 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf erfl erlm (P.rs erim) erik (P.rs erjk) (P.rs erdj) erdh (P.rs erbh))
theorem cybabhijcdemgf (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebbh : P.b 1 7) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 2533636552816161 0 1 7 8 9 2 3 4 12 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbh ebhi ebij (P.bs ebcj) ebcd ebde ebem (P.bs ebgm) (P.bs ebfg) (P.bs ebaf))
theorem fork0_7 (l : P.r 0 7 → False) (r : P.b 0 7 → False) : False :=
  (P.casesAt 0 7 (by decide) (by decide) (by decide)).elim l r
theorem cybabckefgdhij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebck : P.b 2 10) (ebdg : P.b 3 6) (ebdh : P.b 3 7) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 5199450440481 0 1 2 10 4 5 6 3 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebck (P.bs ebek) ebef ebfg (P.bs ebdg) ebdh ebhi ebij (P.bs ebaj))
theorem cybabghijfedck (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 12529551579681 0 1 6 7 8 9 5 4 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbg ebgh ebhi ebij (P.bs ebfj) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebck (P.bs ebak))
theorem cyralbdfhjkm (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbl : P.r 1 11) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2577737907716145 0 11 1 3 5 7 9 10 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl eral (P.rs erbl) erbd erdf erfh erhj erjk erkm (P.rs eram))
theorem cyrbdfhjkmcl (erbd : P.r 1 3) (erbl : P.r 1 11) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2135596255422480 1 3 5 7 9 10 12 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj erjk erkm (P.rs ercm) ercl (P.rs erbl))
theorem cyrbdfhjmkil (erbd : P.r 1 3) (erbl : P.r 1 11) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erik : P.r 8 10) (eril : P.r 8 11) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1855255150075920 1 3 5 7 9 12 10 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj erjm (P.rs erkm) (P.rs erik) eril (P.rs erbl))
theorem cyrbdfhklmcj (erbd : P.r 1 3) (erbj : P.r 1 9) (ercj : P.r 2 9) (ercm : P.r 2 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhk : P.r 7 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2081995063568400 1 3 5 7 10 11 12 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhk erkl erlm (P.rs ercm) ercj (P.rs erbj))
theorem cyrbdfhlmkgj (erbd : P.r 1 3) (erbj : P.r 1 9) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergj : P.r 6 9) (ergk : P.r 6 10) (erhl : P.r 7 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1785127058284560 1 3 5 7 11 12 10 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhl erlm (P.rs erkm) (P.rs ergk) ergj (P.rs erbj))
theorem cyrbdfjklmch (erbd : P.r 1 3) (erbh : P.r 1 7) (erch : P.r 2 7) (ercm : P.r 2 12) (erdf : P.r 3 5) (erfj : P.r 5 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2081652808362000 1 3 5 9 10 11 12 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfj erjk erkl erlm (P.rs ercm) erch (P.rs erbh))
theorem cyrbdhjklmcf (erbd : P.r 1 3) (erbf : P.r 1 5) (ercf : P.r 2 5) (ercm : P.r 2 12) (erdh : P.r 3 7) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2081651204040720 1 3 7 9 10 11 12 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdh erhj erjk erkl erlm (P.rs ercm) ercf (P.rs erbf))
theorem cyrafbdhjklm (eraf : P.r 0 5) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2682122521296945 0 5 1 3 7 9 10 11 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl eraf (P.rs erbf) erbd erdh erhj erjk erkl erlm (P.rs eram))
theorem cyrahbdfjklm (erah : P.r 0 7) (eram : P.r 0 12) (erbd : P.r 1 3) (erbh : P.r 1 7) (erdf : P.r 3 5) (erfj : P.r 5 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2682121719136305 0 7 1 3 5 9 10 11 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erah (P.rs erbh) erbd erdf erfj erjk erkl erlm (P.rs eram))
theorem cyradbfhjklm (erad : P.r 0 3) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2682122523385905 0 3 1 5 7 9 10 11 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erad (P.rs erbd) erbf erfh erhj erjk erkl erlm (P.rs eram))
theorem cyrabdfhjklm (erab : P.r 0 1) (eram : P.r 0 12) (erbd : P.r 1 3) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2682122523389985 0 1 3 5 7 9 10 11 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erab erbd erdf erfh erhj erjk erkl erlm (P.rs eram))
theorem cyrbcmlkjhfd (erbc : P.r 1 2) (erbd : P.r 1 3) (ercm : P.r 2 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 920705436783120 1 2 12 11 10 9 7 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbc ercm (P.rs erlm) (P.rs erkl) (P.rs erjk) (P.rs erhj) (P.rs erfh) (P.rs erdf) (P.rs erbd))
theorem cybabdcjihgmef (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebbd : P.b 1 3) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 2533646183052321 0 1 3 2 9 8 7 6 12 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbd (P.bs ebcd) ebcj (P.bs ebij) (P.bs ebhi) (P.bs ebgh) ebgm (P.bs ebem) ebef (P.bs ebaf))
theorem cybadbcjihgmef (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebbd : P.b 1 3) (ebcj : P.b 2 9) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 2533646183048241 0 3 1 2 9 8 7 6 12 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebad (P.bs ebbd) ebbc ebcj (P.bs ebij) (P.bs ebhi) (P.bs ebgh) ebgm (P.bs ebem) ebef (P.bs ebaf))
theorem cyrbdcmlkjhf (erbd : P.r 1 3) (erbf : P.r 1 5) (ercd : P.r 2 3) (ercm : P.r 2 12) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1220941100098320 1 3 2 12 11 10 9 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd (P.rs ercd) ercm (P.rs erlm) (P.rs erkl) (P.rs erjk) (P.rs erhj) (P.rs erfh) (P.rs erbf))
theorem cyrbedfhjkml (erbe : P.r 1 4) (erbl : P.r 1 11) (erde : P.r 3 4) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2418239732854800 1 4 3 5 7 9 10 12 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbe (P.rs erde) erdf erfh erhj erjk erkm (P.rs erlm) (P.rs erbl))
theorem cybabemghijcfd (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbe : P.b 1 4) (ebcf : P.b 2 5) (ebcj : P.b 2 9) (ebdf : P.b 3 5) (ebem : P.b 4 12) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1126481432656161 0 1 4 12 6 7 8 9 2 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbe ebem (P.bs ebgm) ebgh ebhi ebij (P.bs ebcj) ebcf (P.bs ebdf) (P.bs ebad))
theorem cyrbdgkmljhf (erbd : P.r 1 3) (erbf : P.r 1 5) (erdg : P.r 3 6) (erfh : P.r 5 7) (ergk : P.r 6 10) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1517809289928720 1 3 6 10 12 11 9 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdg ergk erkm (P.rs erlm) (P.rs erjl) (P.rs erhj) (P.rs erfh) (P.rs erbf))
theorem cybahdcbefgjil (ebah : P.b 0 7) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebdh : P.b 3 7) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgj : P.b 6 9) (ebij : P.b 8 9) (ebil : P.b 8 11) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 194176150287441 0 7 3 2 1 4 5 6 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebah (P.bs ebdh) (P.bs ebcd) (P.bs ebbc) ebbe ebef ebfg ebgj (P.bs ebij) ebil (P.bs ebal))
theorem cyrbdikmljhf (erbd : P.r 1 3) (erbf : P.r 1 5) (erdi : P.r 3 8) (erfh : P.r 5 7) (erhj : P.r 7 9) (erik : P.r 8 10) (erjl : P.r 9 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1517822124498960 1 3 8 10 12 11 9 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdi erik erkm (P.rs erlm) (P.rs erjl) (P.rs erhj) (P.rs erfh) (P.rs erbf))
theorem cybajdcbefghil (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebdj : P.b 3 9) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebil : P.b 8 11) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 193696992998481 0 9 3 2 1 4 5 6 7 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebdj) (P.bs ebcd) (P.bs ebbc) ebbe ebef ebfg ebgh ebhi ebil (P.bs ebal))
theorem cybajihgfebcdk (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebdk : P.b 3 10) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 12246116182401 0 9 8 7 6 5 4 1 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebbe) ebbc ebcd ebdk (P.bs ebak))
theorem cybajihgfebcdl (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebdl : P.b 3 11) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 193665534765441 0 9 8 7 6 5 4 1 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebbe) ebbc ebcd ebdl (P.bs ebal))
theorem cybadmebcjihgf (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcj : P.b 2 9) (ebdm : P.b 3 12) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 844942921705041 0 3 12 4 1 2 9 8 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebad ebdm (P.bs ebem) (P.bs ebbe) ebbc ebcj (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebaf))
theorem cybabfcjihgmed (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbf : P.b 1 5) (ebcf : P.b 2 5) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebem : P.b 4 12) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 2533646174696481 0 1 5 2 9 8 7 6 12 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbf (P.bs ebcf) ebcj (P.bs ebij) (P.bs ebhi) (P.bs ebgh) ebgm (P.bs ebem) (P.bs ebde) (P.bs ebad))
theorem cyrbdfhjlmkg (erbd : P.r 1 3) (erbg : P.r 1 6) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergk : P.r 6 10) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2085018871537680 1 3 5 7 9 11 12 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj erjl erlm (P.rs erkm) (P.rs ergk) (P.rs erbg))
theorem cybabhclijgfed (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbh : P.b 1 7) (ebch : P.b 2 7) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgj : P.b 6 9) (ebij : P.b 8 9) (ebil : P.b 8 11) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 88468686025761 0 1 7 2 11 8 9 6 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbh (P.bs ebch) ebcl (P.bs ebil) ebij (P.bs ebgj) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebad))
theorem cyrbdfhjlmki (erbd : P.r 1 3) (erbi : P.r 1 8) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erik : P.r 8 10) (erjl : P.r 9 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2085057375248400 1 3 5 7 9 11 12 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj erjl erlm (P.rs erkm) (P.rs erik) (P.rs erbi))
theorem cybabjclihgfed (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbj : P.b 1 9) (ebcj : P.b 2 9) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebil : P.b 8 11) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 88194881860641 0 1 9 2 11 8 7 6 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbj (P.bs ebcj) ebcl (P.bs ebil) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebad))
theorem cybajihgfedcbk (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbk : P.b 1 10) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 12246116174241 0 9 8 7 6 5 4 3 2 1 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) (P.bs ebbc) ebbk (P.bs ebak))
theorem cybablcjihgfed (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbl : P.b 1 11) (ebcj : P.b 2 9) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 53147948725281 0 1 11 2 9 8 7 6 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl (P.bs ebcl) ebcj (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebad))
theorem fork2_7 (l : P.r 2 7 → False) (r : P.b 2 7 → False) : False :=
  (P.casesAt 2 7 (by decide) (by decide) (by decide)).elim l r
theorem cybajihgfedclk (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebkl : P.b 10 11) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 188167976618241 0 9 8 7 6 5 4 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcl (P.bs ebkl) (P.bs ebak))
theorem fork10_11 (l : P.r 10 11 → False) (r : P.b 10 11 → False) : False :=
  (P.casesAt 10 11 (by decide) (by decide) (by decide)).elim l r
theorem cybabcdemlghij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebem : P.b 4 12) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (eblm : P.b 11 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1812796576973601 0 1 2 3 4 12 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebem (P.bs eblm) (P.bs ebgl) ebgh ebhi ebij (P.bs ebaj))
theorem fork8_11 (l : P.r 8 11 → False) (r : P.b 8 11 → False) : False :=
  (P.casesAt 8 11 (by decide) (by decide) (by decide)).elim l r
theorem fork2_11 (l : P.r 2 11 → False) (r : P.b 2 11 → False) : False :=
  (P.casesAt 2 11 (by decide) (by decide) (by decide)).elim l r
theorem cybabcdefgmihl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebim : P.b 8 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 2445355323310881 0 1 2 3 4 5 6 12 8 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgm (P.bs ebim) (P.bs ebhi) ebhl (P.bs ebal))
theorem cybabldcgfemij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebcg : P.b 2 6) (ebdl : P.b 3 11) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebij : P.b 8 9) (ebim : P.b 8 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 2586850320991521 0 1 11 3 2 6 5 4 12 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl (P.bs ebdl) (P.bs ebcd) ebcg (P.bs ebfg) (P.bs ebef) ebem (P.bs ebim) ebij (P.bs ebaj))
theorem cybabcdhgfemij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdh : P.b 3 7) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebij : P.b 8 9) (ebim : P.b 8 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 2534075105035041 0 1 2 3 7 6 5 4 12 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdh (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebem (P.bs ebim) ebij (P.bs ebaj))
theorem cybajimefghbck (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbh : P.b 1 7) (ebck : P.b 2 10) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebij : P.b 8 9) (ebim : P.b 8 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1138147130149521 0 9 8 12 4 5 6 7 1 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) ebim (P.bs ebem) ebef ebfg ebgh (P.bs ebbh) ebbc ebck (P.bs ebak))
theorem cybabcdemihgfj (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebim : P.b 8 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1689638148588321 0 1 2 3 4 12 8 7 6 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebem (P.bs ebim) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) ebfj (P.bs ebaj))
theorem cybabcdemgfhij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfh : P.b 5 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1689651266274081 0 1 2 3 4 12 6 5 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebem (P.bs ebgm) (P.bs ebfg) ebfh ebhi ebij (P.bs ebaj))
theorem cybabckmefghij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebck : P.b 2 10) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebkm : P.b 10 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1412574351852321 0 1 2 10 12 4 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebck ebkm (P.bs ebem) ebef ebfg ebgh ebhi ebij (P.bs ebaj))
theorem fork4_12 (l : P.r 4 12 → False) (r : P.b 4 12 → False) : False :=
  (P.casesAt 4 12 (by decide) (by decide) (by decide)).elim l r
theorem cyrbfidjmgkh (erbf : P.r 1 5) (erbh : P.r 1 7) (erdi : P.r 3 8) (erdj : P.r 3 9) (erfi : P.r 5 8) (ergk : P.r 6 10) (ergm : P.r 6 12) (erhk : P.r 7 10) (erjm : P.r 9 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1698004971044880 1 5 8 3 9 12 6 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf erfi (P.rs erdi) erdj erjm (P.rs ergm) ergk (P.rs erhk) (P.rs erbh))
theorem cyrbifdhkgmj (erbi : P.r 1 8) (erbj : P.r 1 9) (erdf : P.r 3 5) (erdh : P.r 3 7) (erfi : P.r 5 8) (ergk : P.r 6 10) (ergm : P.r 6 12) (erhk : P.r 7 10) (erjm : P.r 9 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2259025411457040 1 8 5 3 7 10 6 12 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbi (P.rs erfi) (P.rs erdf) erdh erhk (P.rs ergk) ergm (P.rs erjm) (P.rs erbj))
theorem cyrbfhkgmjdi (erbf : P.r 1 5) (erbi : P.r 1 8) (erdi : P.r 3 8) (erdj : P.r 3 9) (erfh : P.r 5 7) (ergk : P.r 6 10) (ergm : P.r 6 12) (erhk : P.r 7 10) (erjm : P.r 9 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1693768489140240 1 5 7 10 6 12 9 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf erfh erhk (P.rs ergk) ergm (P.rs erjm) (P.rs erdj) erdi (P.rs erbi))
theorem cyrbdfimgkhj (erbd : P.r 1 3) (erbj : P.r 1 9) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergk : P.r 6 10) (ergm : P.r 6 12) (erhj : P.r 7 9) (erhk : P.r 7 10) (erim : P.r 8 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1415709371408400 1 3 5 8 12 6 10 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfi erim (P.rs ergm) ergk (P.rs erhk) erhj (P.rs erbj))
theorem cyrbemjkgdif (erbe : P.r 1 4) (erbf : P.r 1 5) (erdg : P.r 3 6) (erdi : P.r 3 8) (erem : P.r 4 12) (erfi : P.r 5 8) (ergk : P.r 6 10) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 850231836176400 1 4 12 9 10 6 3 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbe erem (P.rs erjm) erjk (P.rs ergk) (P.rs erdg) erdi (P.rs erfi) (P.rs erbf))
theorem cyradfibgkjm (erad : P.r 0 3) (eram : P.r 0 12) (erbg : P.r 1 6) (erbi : P.r 1 8) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergk : P.r 6 10) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2541538411290705 0 3 5 8 1 6 10 9 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erad erdf erfi (P.rs erbi) erbg ergk (P.rs erjk) erjm (P.rs eram))
theorem cyrbdfigkmej (erbd : P.r 1 3) (erbj : P.r 1 9) (erdf : P.r 3 5) (erej : P.r 4 9) (erem : P.r 4 12) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1977557649465360 1 3 5 8 6 10 12 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfi (P.rs ergi) ergk erkm (P.rs erem) erej (P.rs erbj))
theorem cyrbdfkgjmei (erbd : P.r 1 3) (erbi : P.r 1 8) (erdf : P.r 3 5) (erei : P.r 4 8) (erem : P.r 4 12) (erfk : P.r 5 10) (ergj : P.r 6 9) (ergk : P.r 6 10) (erjm : P.r 9 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1975173942616080 1 3 5 10 6 9 12 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfk (P.rs ergk) ergj erjm (P.rs erem) erei (P.rs erbi))
theorem cyrbdfikjmeg (erbd : P.r 1 3) (erbg : P.r 1 6) (erdf : P.r 3 5) (ereg : P.r 4 6) (erem : P.r 4 12) (erfi : P.r 5 8) (erik : P.r 8 10) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1976252046516240 1 3 5 8 10 9 12 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfi erik (P.rs erjk) erjm (P.rs erem) ereg (P.rs erbg))
theorem cyraibdfjgkm (erai : P.r 0 8) (eram : P.r 0 12) (erbd : P.r 1 3) (erbi : P.r 1 8) (erdf : P.r 3 5) (erfj : P.r 5 9) (ergj : P.r 6 9) (ergk : P.r 6 10) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2542491912912945 0 8 1 3 5 9 6 10 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erai (P.rs erbi) erbd erdf erfj (P.rs ergj) ergk erkm (P.rs eram))
theorem cyrbcjdfigkm (erbc : P.r 1 2) (erbm : P.r 1 12) (ercj : P.r 2 9) (erdf : P.r 3 5) (erdj : P.r 3 9) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2542302934352400 1 2 9 3 5 8 6 10 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbc ercj (P.rs erdj) erdf erfi (P.rs ergi) ergk erkm (P.rs erbm))
theorem cyrbcidfjgkm (erbc : P.r 1 2) (erbm : P.r 1 12) (erci : P.r 2 8) (erdf : P.r 3 5) (erdi : P.r 3 8) (erfj : P.r 5 9) (ergj : P.r 6 9) (ergk : P.r 6 10) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2542496207880720 1 2 8 3 5 9 6 10 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbc erci (P.rs erdi) erdf erfj (P.rs ergj) ergk erkm (P.rs erbm))
theorem cyrbcgdfikmj (erbc : P.r 1 2) (erbj : P.r 1 9) (ercg : P.r 2 6) (erdf : P.r 3 5) (erdg : P.r 3 6) (erfi : P.r 5 8) (erik : P.r 8 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2260140695765520 1 2 6 3 5 8 10 12 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbc ercg (P.rs erdg) erdf erfi erik erkm (P.rs erjm) (P.rs erbj))
theorem cyrbcfdgikmj (erbc : P.r 1 2) (erbj : P.r 1 9) (ercf : P.r 2 5) (erdf : P.r 3 5) (erdg : P.r 3 6) (ergi : P.r 6 8) (erik : P.r 8 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2260140727222800 1 2 5 3 6 8 10 12 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbc ercf (P.rs erdf) erdg ergi erik erkm (P.rs erjm) (P.rs erbj))
theorem cybadbcmhjiegf (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebbd : P.b 1 3) (ebcm : P.b 2 12) (ebeg : P.b 4 6) (ebei : P.b 4 8) (ebfg : P.b 5 6) (ebhj : P.b 7 9) (ebhm : P.b 7 12) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1407892070147121 0 3 1 2 12 7 9 8 4 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebad (P.bs ebbd) ebbc ebcm (P.bs ebhm) ebhj (P.bs ebij) (P.bs ebei) ebeg (P.bs ebfg) (P.bs ebaf))
theorem cyrbcdfigjkm (erbc : P.r 1 2) (erbm : P.r 1 12) (ercd : P.r 2 3) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2542573499462160 1 2 3 5 8 6 9 10 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbc ercd erdf erfi (P.rs ergi) ergj erjk erkm (P.rs erbm))
theorem cyrbdemkjgif (erbd : P.r 1 3) (erbf : P.r 1 5) (erde : P.r 3 4) (erem : P.r 4 12) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1131844268662800 1 3 4 12 10 9 6 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erde erem (P.rs erkm) (P.rs erjk) (P.rs ergj) ergi (P.rs erfi) (P.rs erbf))
theorem cybabeijhmcgfd (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbe : P.b 1 4) (ebcg : P.b 2 6) (ebcm : P.b 2 12) (ebdf : P.b 3 5) (ebei : P.b 4 8) (ebfg : P.b 5 6) (ebhj : P.b 7 9) (ebhm : P.b 7 12) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1970687386564641 0 1 4 8 9 7 12 2 6 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbe ebei ebij (P.bs ebhj) ebhm (P.bs ebcm) ebcg (P.bs ebfg) (P.bs ebdf) (P.bs ebad))
theorem cybabeijhmcfgd (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbe : P.b 1 4) (ebcf : P.b 2 5) (ebcm : P.b 2 12) (ebdg : P.b 3 6) (ebei : P.b 4 8) (ebfg : P.b 5 6) (ebhj : P.b 7 9) (ebhm : P.b 7 12) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1970687402293281 0 1 4 8 9 7 12 2 5 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbe ebei ebij (P.bs ebhj) ebhm (P.bs ebcm) ebcf ebfg (P.bs ebdg) (P.bs ebad))
theorem cybabefghmcjid (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbe : P.b 1 4) (ebcj : P.b 2 9) (ebcm : P.b 2 12) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhm : P.b 7 12) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1970987960875041 0 1 4 5 6 7 12 2 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbe ebef ebfg ebgh ebhm (P.bs ebcm) ebcj (P.bs ebij) (P.bs ebdi) (P.bs ebad))
theorem cybabefghmcijd (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbe : P.b 1 4) (ebci : P.b 2 8) (ebcm : P.b 2 12) (ebdj : P.b 3 9) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhm : P.b 7 12) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1971052385384481 0 1 4 5 6 7 12 2 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbe ebef ebfg ebgh ebhm (P.bs ebcm) ebci ebij (P.bs ebdj) (P.bs ebad))
theorem cybabefghjicdk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebci : P.b 2 8) (ebdk : P.b 3 10) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhj : P.b 7 9) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 12611722914081 0 1 4 5 6 7 9 8 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbe ebef ebfg ebgh ebhj (P.bs ebij) (P.bs ebci) ebcd ebdk (P.bs ebak))
theorem cybabeihgfcmld (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbe : P.b 1 4) (ebcf : P.b 2 5) (ebcm : P.b 2 12) (ebdl : P.b 3 11) (ebei : P.b 4 8) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (eblm : P.b 11 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 2709215281133601 0 1 4 8 7 6 5 2 12 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbe ebei (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebcf) ebcm (P.bs eblm) (P.bs ebdl) (P.bs ebad))
theorem cybabefghijcmd (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbe : P.b 1 4) (ebcj : P.b 2 9) (ebcm : P.b 2 12) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 2815331286628641 0 1 4 5 6 7 8 9 2 12 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbe ebef ebfg ebgh ebhi ebij (P.bs ebcj) ebcm (P.bs ebdm) (P.bs ebad))
theorem cybabdckeijhgf (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebbd : P.b 1 3) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebei : P.b 4 8) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhj : P.b 7 9) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 6079974356001 0 1 3 2 10 4 8 9 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbd (P.bs ebcd) ebck (P.bs ebek) ebei ebij (P.bs ebhj) (P.bs ebgh) (P.bs ebfg) (P.bs ebaf))
theorem cyrbdfigjkme (erbd : P.r 1 3) (erbe : P.r 1 4) (erdf : P.r 3 5) (erem : P.r 4 12) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2259925979439120 1 3 5 8 6 9 10 12 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfi (P.rs ergi) ergj erjk erkm (P.rs erem) (P.rs erbe))
theorem cybabfgejihmcd (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbf : P.b 1 5) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebeg : P.b 4 6) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 2533719390140961 0 1 5 6 4 9 8 7 12 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbf ebfg (P.bs ebeg) ebej (P.bs ebij) (P.bs ebhi) ebhm (P.bs ebcm) ebcd (P.bs ebad))
theorem cybabgfejihmcd (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 2533719374412321 0 1 6 5 4 9 8 7 12 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbg (P.bs ebfg) (P.bs ebef) ebej (P.bs ebij) (P.bs ebhi) ebhm (P.bs ebcm) ebcd (P.bs ebad))
theorem cybabijegfhmcd (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebeg : P.b 4 6) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfh : P.b 5 7) (ebhm : P.b 7 12) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 2533564809067041 0 1 8 9 4 6 5 7 12 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbi ebij (P.bs ebej) ebeg (P.bs ebfg) ebfh ebhm (P.bs ebcm) ebcd (P.bs ebad))
theorem cybabjiegfhmcd (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebeg : P.b 4 6) (ebei : P.b 4 8) (ebfg : P.b 5 6) (ebfh : P.b 5 7) (ebhm : P.b 7 12) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 2533500384557601 0 1 9 8 4 6 5 7 12 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbj (P.bs ebij) (P.bs ebei) ebeg (P.bs ebfg) ebfh ebhm (P.bs ebcm) ebcd (P.bs ebad))
theorem cybaijhgfedcbk (ebai : P.b 0 8) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbk : P.b 1 10) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhj : P.b 7 9) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 12310540683681 0 8 9 7 6 5 4 3 2 1 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebai ebij (P.bs ebhj) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) (P.bs ebbc) ebbk (P.bs ebak))
theorem cybadcmlbeihgf (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebbe : P.b 1 4) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebei : P.b 4 8) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (eblm : P.b 11 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1213897792496481 0 3 2 12 11 1 4 8 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebad (P.bs ebcd) ebcm (P.bs eblm) (P.bs ebbl) ebbe ebei (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebaf))
theorem cybabmcdejihgf (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 844942921847841 0 1 12 2 3 4 9 8 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbm (P.bs ebcm) ebcd ebde ebej (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebaf))
theorem cybabeijfghmcd (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebei : P.b 4 8) (ebfg : P.b 5 6) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebhm : P.b 7 12) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 2533637839108641 0 1 4 8 9 5 6 7 12 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbe ebei ebij (P.bs ebfj) ebfg ebgh ebhm (P.bs ebcm) ebcd (P.bs ebad))
theorem cybabcmhdefgij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdh : P.b 3 7) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgi : P.b 6 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1126700272804641 0 1 2 12 7 3 4 5 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcm (P.bs ebhm) (P.bs ebdh) ebde ebef ebfg ebgi ebij (P.bs ebaj))
theorem cybabhijgfekcd (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbh : P.b 1 7) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 10257295784481 0 1 7 8 9 6 5 4 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbh ebhi ebij (P.bs ebgj) (P.bs ebfg) (P.bs ebef) ebek (P.bs ebck) ebcd (P.bs ebad))
theorem fork1_4 (l : P.r 1 4 → False) (r : P.b 1 4 → False) : False :=
  (P.casesAt 1 4 (by decide) (by decide) (by decide)).elim l r
theorem cybajihbcdgfek (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbh : P.b 1 7) (ebcd : P.b 2 3) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 12246169843281 0 9 8 7 1 2 3 6 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) (P.bs ebhi) (P.bs ebbh) ebbc ebcd ebdg (P.bs ebfg) (P.bs ebef) ebek (P.bs ebak))
theorem cybajihbgfedck (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbg : P.b 1 6) (ebbh : P.b 1 7) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 12246134069841 0 9 8 7 1 6 5 4 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) (P.bs ebhi) (P.bs ebbh) ebbg (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebck (P.bs ebak))
theorem cybajifghmcdek (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhm : P.b 7 12) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1982571488122881 0 9 8 5 6 7 12 2 3 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) (P.bs ebfi) ebfg ebgh ebhm (P.bs ebcm) ebcd ebde ebek (P.bs ebak))
theorem cybabcmhgfedij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhm : P.b 7 12) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1126700221502241 0 1 2 12 7 6 5 4 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcm (P.bs ebhm) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) ebdi ebij (P.bs ebaj))
theorem cybajibcmhgfek (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcm : P.b 2 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhm : P.b 7 12) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1701096835384641 0 9 8 1 2 12 7 6 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) (P.bs ebbi) ebbc ebcm (P.bs ebhm) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebek (P.bs ebak))
theorem cyraikbdhfjm (erai : P.r 0 8) (eram : P.r 0 12) (erbd : P.r 1 3) (erbk : P.r 1 10) (erdh : P.r 3 7) (erfh : P.r 5 7) (erfj : P.r 5 9) (erik : P.r 8 10) (erjm : P.r 9 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2537133289001025 0 8 10 1 3 7 5 9 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erai erik (P.rs erbk) erbd erdh (P.rs erfh) erfj erjm (P.rs eram))
theorem cyrbdhfjmigk (erbd : P.r 1 3) (erbk : P.r 1 10) (erdh : P.r 3 7) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergi : P.r 6 8) (ergk : P.r 6 10) (erim : P.r 8 12) (erjm : P.r 9 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1699120070795280 1 3 7 5 9 12 8 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdh (P.rs erfh) erfj erjm (P.rs erim) (P.rs ergi) ergk (P.rs erbk))
theorem cyrbdhfjkime (erbd : P.r 1 3) (erbe : P.r 1 4) (erdh : P.r 3 7) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (erik : P.r 8 10) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2258771355705360 1 3 7 5 9 10 8 12 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdh (P.rs erfh) erfj erjk (P.rs erik) erim (P.rs erem) (P.rs erbe))
theorem cyrbdfhkimej (erbd : P.r 1 3) (erbj : P.r 1 9) (erdf : P.r 3 5) (erej : P.r 4 9) (erem : P.r 4 12) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (erim : P.r 8 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1976467717627920 1 3 5 7 10 8 12 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhk (P.rs erik) erim (P.rs erem) erej (P.rs erbj))
theorem cyrbdfjkimeh (erbd : P.r 1 3) (erbh : P.r 1 7) (erdf : P.r 3 5) (ereh : P.r 4 7) (erem : P.r 4 12) (erfj : P.r 5 9) (erik : P.r 8 10) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1976125462421520 1 3 5 9 10 8 12 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfj erjk (P.rs erik) erim (P.rs erem) ereh (P.rs erbh))
theorem cyradbhfjkim (erad : P.r 0 3) (eram : P.r 0 12) (erbd : P.r 1 3) (erbh : P.r 1 7) (erfh : P.r 5 7) (erfj : P.r 5 9) (erik : P.r 8 10) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2541419127382065 0 3 1 7 5 9 10 8 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erad (P.rs erbd) erbh (P.rs erfh) erfj erjk (P.rs erik) erim (P.rs eram))
theorem cyrafbhdjkim (eraf : P.r 0 5) (eram : P.r 0 12) (erbf : P.r 1 5) (erbh : P.r 1 7) (erdh : P.r 3 7) (erdj : P.r 3 9) (erik : P.r 8 10) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2541419124248625 0 5 1 7 3 9 10 8 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl eraf (P.rs erbf) erbh (P.rs erdh) erdj erjk (P.rs erik) erim (P.rs eram))
theorem cyrbfhkimjdl (erbf : P.r 1 5) (erbl : P.r 1 11) (erdj : P.r 3 9) (erdl : P.r 3 11) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (erim : P.r 8 12) (erjm : P.r 9 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1852080899784720 1 5 7 10 8 12 9 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf erfh erhk (P.rs erik) erim (P.rs erjm) (P.rs erdj) erdl (P.rs erbl))
theorem cyralbdfhkim (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbl : P.r 1 11) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (erim : P.r 8 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2576191719489585 0 11 1 3 5 7 10 8 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl eral (P.rs erbl) erbd erdf erfh erhk (P.rs erik) erim (P.rs eram))
theorem cybadlbckehigf (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebck : P.b 2 10) (ebdl : P.b 3 11) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgi : P.b 6 8) (ebhi : P.b 7 8) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 59414609864001 0 3 11 1 2 10 4 7 8 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebad ebdl (P.bs ebbl) ebbc ebck (P.bs ebek) ebeh ebhi (P.bs ebgi) (P.bs ebfg) (P.bs ebaf))
theorem cybadlcbejihgf (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcl : P.b 2 11) (ebdl : P.b 3 11) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 53294549836881 0 3 11 2 1 4 9 8 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebad ebdl (P.bs ebcl) (P.bs ebbc) ebbe ebej (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebaf))
theorem cyrbdfhkimel (erbd : P.r 1 3) (erbl : P.r 1 11) (erdf : P.r 3 5) (erel : P.r 4 11) (erem : P.r 4 12) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (erim : P.r 8 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2134178916737040 1 3 5 7 10 8 12 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhk (P.rs erik) erim (P.rs erem) erel (P.rs erbl))
theorem cyrbdhkimjfl (erbd : P.r 1 3) (erbl : P.r 1 11) (erdh : P.r 3 7) (erfj : P.r 5 9) (erfl : P.r 5 11) (erhk : P.r 7 10) (erik : P.r 8 10) (erim : P.r 8 12) (erjm : P.r 9 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1852080906051600 1 3 7 10 8 12 9 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdh erhk (P.rs erik) erim (P.rs erjm) (P.rs erfj) erfl (P.rs erbl))
theorem cyrbdfhmikgl (erbd : P.r 1 3) (erbl : P.r 1 11) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergk : P.r 6 10) (ergl : P.r 6 11) (erhm : P.r 7 12) (erik : P.r 8 10) (erim : P.r 8 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1573428120264720 1 3 5 7 12 8 10 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhm (P.rs erim) erik (P.rs ergk) ergl (P.rs erbl))
theorem cyrbfjkimdhl (erbf : P.r 1 5) (erbl : P.r 1 11) (erdh : P.r 3 7) (erdm : P.r 3 12) (erfj : P.r 5 9) (erhl : P.r 7 11) (erik : P.r 8 10) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1851807364050960 1 5 9 10 8 12 3 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf erfj erjk (P.rs erik) erim (P.rs erdm) erdh erhl (P.rs erbl))
theorem cyrbdfhmjkil (erbd : P.r 1 3) (erbl : P.r 1 11) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhm : P.r 7 12) (erik : P.r 8 10) (eril : P.r 8 11) (erjk : P.r 9 10) (erjm : P.r 9 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1573848892842000 1 3 5 7 12 9 10 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhm (P.rs erjm) erjk (P.rs erik) eril (P.rs erbl))
theorem cyrbfhkimdjl (erbf : P.r 1 5) (erbl : P.r 1 11) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (erim : P.r 8 12) (erjl : P.r 9 11) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1852149619257360 1 5 7 10 8 12 3 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf erfh erhk (P.rs erik) erim (P.rs erdm) erdj erjl (P.rs erbl))
theorem cyrbdhfjmikl (erbd : P.r 1 3) (erbl : P.r 1 11) (erdh : P.r 3 7) (erfh : P.r 5 7) (erfj : P.r 5 9) (erik : P.r 8 10) (erim : P.r 8 12) (erjm : P.r 9 12) (erkl : P.r 10 11) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1856350099349520 1 3 7 5 9 12 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdh (P.rs erfh) erfj erjm (P.rs erim) erik erkl (P.rs erbl))
theorem cyrbdhfjkiml (erbd : P.r 1 3) (erbl : P.r 1 11) (erdh : P.r 3 7) (erfh : P.r 5 7) (erfj : P.r 5 9) (erik : P.r 8 10) (erim : P.r 8 12) (erjk : P.r 9 10) (erlm : P.r 11 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2417101029515280 1 3 7 5 9 10 8 12 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdh (P.rs erfh) erfj erjk (P.rs erik) erim (P.rs erlm) (P.rs erbl))
theorem cybablcdejihgf (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 53294549849121 0 1 11 2 3 4 9 8 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl (P.bs ebcl) ebcd ebde ebej (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebaf))
theorem cybabldckehigf (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebdl : P.b 3 11) (ebeh : P.b 4 7) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgi : P.b 6 8) (ebhi : P.b 7 8) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 59414609872161 0 1 11 3 2 10 4 7 8 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl (P.bs ebdl) (P.bs ebcd) ebck (P.bs ebek) ebeh ebhi (P.bs ebgi) (P.bs ebfg) (P.bs ebaf))
theorem cyrbdlemikhf (erbd : P.r 1 3) (erbf : P.r 1 5) (erdl : P.r 3 11) (erel : P.r 4 11) (erem : P.r 4 12) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (erim : P.r 8 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1467875950075920 1 3 11 4 12 8 10 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdl (P.rs erel) erem (P.rs erim) erik (P.rs erhk) (P.rs erfh) (P.rs erbf))
theorem fork4_7 (l : P.r 4 7 → False) (r : P.b 4 7 → False) : False :=
  (P.casesAt 4 7 (by decide) (by decide) (by decide)).elim l r
theorem cyrbdfhjkmel (erbd : P.r 1 3) (erbl : P.r 1 11) (erdf : P.r 3 5) (erel : P.r 4 11) (erem : P.r 4 12) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2135596255944720 1 3 5 7 9 10 12 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj erjk erkm (P.rs erem) erel (P.rs erbl))
theorem cyrbdfhklmej (erbd : P.r 1 3) (erbj : P.r 1 9) (erdf : P.r 3 5) (erej : P.r 4 9) (erem : P.r 4 12) (erfh : P.r 5 7) (erhk : P.r 7 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2081995064090640 1 3 5 7 10 11 12 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhk erkl erlm (P.rs erem) erej (P.rs erbj))
theorem cyrbdfjklmeh (erbd : P.r 1 3) (erbh : P.r 1 7) (erdf : P.r 3 5) (ereh : P.r 4 7) (erem : P.r 4 12) (erfj : P.r 5 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2081652808884240 1 3 5 9 10 11 12 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfj erjk erkl erlm (P.rs erem) ereh (P.rs erbh))
theorem cyrbdfhjklme (erbd : P.r 1 3) (erbe : P.r 1 4) (erdf : P.r 3 5) (erem : P.r 4 12) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2381886860632080 1 3 5 7 9 10 11 12 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj erjk erkl erlm (P.rs erem) (P.rs erbe))
theorem cybadbckejihgf (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebbd : P.b 1 3) (ebck : P.b 2 10) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 6015549842481 0 3 1 2 10 4 9 8 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebad (P.bs ebbd) ebbc ebck (P.bs ebek) ebej (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebaf))
theorem cyrbcdfhjkml (erbc : P.r 1 2) (erbl : P.r 1 11) (ercd : P.r 2 3) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2418239732724240 1 2 3 5 7 9 10 12 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbc ercd erdf erfh erhj erjk erkm (P.rs erlm) (P.rs erbl))
theorem cyrbdemlkjhf (erbd : P.r 1 3) (erbf : P.r 1 5) (erde : P.r 3 4) (erem : P.r 4 12) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) (erlm : P.r 11 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1220941100294160 1 3 4 12 11 10 9 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erde erem (P.rs erlm) (P.rs erkl) (P.rs erjk) (P.rs erhj) (P.rs erfh) (P.rs erbf))
theorem cybafdcbehgjil (ebaf : P.b 0 5) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebdf : P.b 3 5) (ebeh : P.b 4 7) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebij : P.b 8 9) (ebil : P.b 8 11) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 194177487221841 0 5 3 2 1 4 7 6 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaf (P.bs ebdf) (P.bs ebcd) (P.bs ebbc) ebbe ebeh (P.bs ebgh) ebgj (P.bs ebij) ebil (P.bs ebal))
theorem cybadmcbejihgf (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcm : P.b 2 12) (ebdm : P.b 3 12) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 844942921835601 0 3 12 2 1 4 9 8 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebad ebdm (P.bs ebcm) (P.bs ebbc) ebbe ebej (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebaf))
theorem cybabdckejihgf (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebbd : P.b 1 3) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 6015549846561 0 1 3 2 10 4 9 8 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbd (P.bs ebcd) ebck (P.bs ebek) ebej (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebaf))
theorem cybafbcdehgjil (ebaf : P.b 0 5) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbf : P.b 1 5) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebeh : P.b 4 7) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebij : P.b 8 9) (ebil : P.b 8 11) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 194177487230001 0 5 1 2 3 4 7 6 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaf (P.bs ebbf) ebbc ebcd ebde ebeh (P.bs ebgh) ebgj (P.bs ebij) ebil (P.bs ebal))
theorem cybahbcdefgjil (ebah : P.b 0 7) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbh : P.b 1 7) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgj : P.b 6 9) (ebij : P.b 8 9) (ebil : P.b 8 11) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 194176150295601 0 7 1 2 3 4 5 6 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebah (P.bs ebbh) ebbc ebcd ebde ebef ebfg ebgj (P.bs ebij) ebil (P.bs ebal))
theorem cybajbcdefghil (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebil : P.b 8 11) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 193696993006641 0 9 1 2 3 4 5 6 7 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebbj) ebbc ebcd ebde ebef ebfg ebgh ebhi ebil (P.bs ebal))
theorem cybajihgmcdelk (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebel : P.b 4 11) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebkl : P.b 10 11) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1877017830721281 0 9 8 7 6 12 2 3 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) (P.bs ebhi) (P.bs ebgh) ebgm (P.bs ebcm) ebcd ebde ebel (P.bs ebkl) (P.bs ebak))
theorem cybabcmlefghij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcm : P.b 2 12) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (eblm : P.b 11 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1214662258852641 0 1 2 12 11 4 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcm (P.bs eblm) (P.bs ebel) ebef ebfg ebgh ebhi ebij (P.bs ebaj))
theorem fork4_11 (l : P.r 4 11 → False) (r : P.b 4 11 → False) : False :=
  (P.casesAt 4 11 (by decide) (by decide) (by decide)).elim l r
theorem cybajimcdefghl (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebim : P.b 8 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1319567121409281 0 9 8 12 2 3 4 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) ebim (P.bs ebcm) ebcd ebde ebef ebfg ebgh ebhl (P.bs ebal))
theorem cybabldckefghi (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebdl : P.b 3 11) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 59423716754721 0 1 11 3 2 10 4 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl (P.bs ebdl) (P.bs ebcd) ebck (P.bs ebek) ebef ebfg ebgh ebhi (P.bs ebai))
theorem cybajihfgmcdek (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfh : P.b 5 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1982570969077761 0 9 8 7 5 6 12 2 3 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) (P.bs ebhi) (P.bs ebfh) ebfg ebgm (P.bs ebcm) ebcd ebde ebek (P.bs ebak))
theorem cybabcmgfedhij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdh : P.b 3 7) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1126701277348641 0 1 2 12 6 5 4 3 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcm (P.bs ebgm) (P.bs ebfg) (P.bs ebef) (P.bs ebde) ebdh ebhi ebij (P.bs ebaj))
theorem cybajihbcmgfek (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbh : P.b 1 7) (ebcm : P.b 2 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1982571006789201 0 9 8 7 1 2 12 6 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) (P.bs ebhi) (P.bs ebbh) ebbc ebcm (P.bs ebgm) (P.bs ebfg) (P.bs ebef) ebek (P.bs ebak))
theorem cybabcmghijfek (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcm : P.b 2 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1138576059925281 0 1 2 12 6 7 8 9 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcm (P.bs ebgm) ebgh ebhi ebij (P.bs ebfj) (P.bs ebef) ebek (P.bs ebak))
theorem cyralgkjdfbm (eral : P.r 0 11) (eram : P.r 0 12) (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdj : P.r 3 9) (ergk : P.r 6 10) (ergl : P.r 6 11) (erjk : P.r 9 10) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2573200864075905 0 11 6 10 9 3 5 1 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl eral (P.rs ergl) ergk (P.rs erjk) (P.rs erdj) erdf (P.rs erbf) erbm (P.rs eram))
theorem cyraibdfkjgm (erai : P.r 0 8) (eram : P.r 0 12) (erbd : P.r 1 3) (erbi : P.r 1 8) (erdf : P.r 3 5) (erfk : P.r 5 10) (ergj : P.r 6 9) (ergm : P.r 6 12) (erjk : P.r 9 10) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2540361625911345 0 8 1 3 5 10 9 6 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erai (P.rs erbi) erbd erdf erfk (P.rs erjk) (P.rs ergj) ergm (P.rs eram))
theorem cyrbldfigjkm (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdl : P.r 3 11) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2577757871550480 1 11 3 5 8 6 9 10 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbl (P.rs erdl) erdf erfi (P.rs ergi) ergj erjk erkm (P.rs erbm))
theorem cyraldbfigjm (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdl : P.r 3 11) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erjm : P.r 9 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2569034810798145 0 11 3 1 5 8 6 9 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl eral (P.rs erdl) (P.rs erbd) erbf erfi (P.rs ergi) ergj erjm (P.rs eram))
theorem cybablcdefghji (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhj : P.b 7 9) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 53513555432481 0 1 11 2 3 4 5 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl (P.bs ebcl) ebcd ebde ebef ebfg ebgh ebhj (P.bs ebij) (P.bs ebai))
theorem cybadcblefghji (ebad : P.b 0 3) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhj : P.b 7 9) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 88697927508801 0 3 2 1 11 4 5 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebad (P.bs ebcd) (P.bs ebbc) ebbl (P.bs ebel) ebef ebfg ebgh ebhj (P.bs ebij) (P.bs ebai))
theorem cyrbfldgikmj (erbf : P.r 1 5) (erbj : P.r 1 9) (erdg : P.r 3 6) (erdl : P.r 3 11) (erfl : P.r 5 11) (ergi : P.r 6 8) (erik : P.r 8 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2312917284306960 1 5 11 3 6 8 10 12 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf erfl (P.rs erdl) erdg ergi erik erkm (P.rs erjm) (P.rs erbj))
theorem cyrbgldfikmj (erbg : P.r 1 6) (erbj : P.r 1 9) (erdf : P.r 3 5) (erdl : P.r 3 11) (erfi : P.r 5 8) (ergl : P.r 6 11) (erik : P.r 8 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2312917237121040 1 6 11 3 5 8 10 12 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbg ergl (P.rs erdl) erdf erfi erik erkm (P.rs erjm) (P.rs erbj))
theorem cyrbdlhkjgif (erbd : P.r 1 3) (erbf : P.r 1 5) (erdl : P.r 3 11) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erjk : P.r 9 10) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 58721993498640 1 3 11 7 10 9 6 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdl (P.rs erhl) erhk (P.rs erjk) (P.rs ergj) ergi (P.rs erfi) (P.rs erbf))
theorem cyrbildfjgkm (erbi : P.r 1 8) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdl : P.r 3 11) (erfj : P.r 5 9) (ergj : P.r 6 9) (ergk : P.r 6 10) (eril : P.r 8 11) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2595268471046160 1 8 11 3 5 9 6 10 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbi eril (P.rs erdl) erdf erfj (P.rs ergj) ergk erkm (P.rs erbm))
theorem cyrbjldfigkm (erbj : P.r 1 9) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdl : P.r 3 11) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erjl : P.r 9 11) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2595010773008400 1 9 11 3 5 8 6 10 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbj erjl (P.rs erdl) erdf erfi (P.rs ergi) ergk erkm (P.rs erbm))
theorem cyrbdlkmjgif (erbd : P.r 1 3) (erbf : P.r 1 5) (erdl : P.r 3 11) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erjm : P.r 9 12) (erkl : P.r 10 11) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1464996291682320 1 3 11 10 12 9 6 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdl (P.rs erkl) erkm (P.rs erjm) (P.rs ergj) ergi (P.rs erfi) (P.rs erbf))
theorem cyralbdfigjm (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbl : P.r 1 11) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erjm : P.r 9 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2569034810802225 0 11 1 3 5 8 6 9 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl eral (P.rs erbl) erbd erdf erfi (P.rs ergi) ergj erjm (P.rs eram))
theorem cybadlckefghji (ebad : P.b 0 3) (ebai : P.b 0 8) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebdl : P.b 3 11) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhj : P.b 7 9) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 59011113559041 0 3 11 2 10 4 5 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebad ebdl (P.bs ebcl) ebck (P.bs ebek) ebef ebfg ebgh ebhj (P.bs ebij) (P.bs ebai))
theorem cyrbfigjkmdl (erbf : P.r 1 5) (erbl : P.r 1 11) (erdl : P.r 3 11) (erdm : P.r 3 12) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2135608132665360 1 5 8 6 9 10 12 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf erfi (P.rs ergi) ergj erjk erkm (P.rs erdm) erdl (P.rs erbl))
theorem cybabcdlefghji (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdl : P.b 3 11) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhj : P.b 7 9) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 88697927516961 0 1 2 3 11 4 5 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdl (P.bs ebel) ebef ebfg ebgh ebhj (P.bs ebij) (P.bs ebai))
theorem cyrbgikmjdfl (erbg : P.r 1 6) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdj : P.r 3 9) (erfl : P.r 5 11) (ergi : P.r 6 8) (erik : P.r 8 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1570527848198160 1 6 8 10 12 9 3 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbg ergi erik erkm (P.rs erjm) (P.rs erdj) erdf erfl (P.rs erbl))
theorem cyrbfikmjdgl (erbf : P.r 1 5) (erbl : P.r 1 11) (erdg : P.r 3 6) (erdj : P.r 3 9) (erfi : P.r 5 8) (ergl : P.r 6 11) (erik : P.r 8 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1570527942570000 1 5 8 10 12 9 3 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf erfi erik erkm (P.rs erjm) (P.rs erdj) erdg ergl (P.rs erbl))
theorem cyrbdfigjkhl (erbd : P.r 1 3) (erbl : P.r 1 11) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (erjk : P.r 9 10) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 166457987047440 1 3 5 8 6 9 10 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfi (P.rs ergi) ergj erjk (P.rs erhk) erhl (P.rs erbl))
theorem cyrbfjgkmdil (erbf : P.r 1 5) (erbl : P.r 1 11) (erdi : P.r 3 8) (erdm : P.r 3 12) (erfj : P.r 5 9) (ergj : P.r 6 9) (ergk : P.r 6 10) (eril : P.r 8 11) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1852917680205840 1 5 9 6 10 12 3 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf erfj (P.rs ergj) ergk erkm (P.rs erdm) erdi eril (P.rs erbl))
theorem cyrbfigkmdjl (erbf : P.r 1 5) (erbl : P.r 1 11) (erdj : P.r 3 9) (erdm : P.r 3 12) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erjl : P.r 9 11) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1853239802753040 1 5 8 6 10 12 3 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf erfi (P.rs ergi) ergk erkm (P.rs erdm) erdj erjl (P.rs erbl))
theorem cyrbdfigjmkl (erbd : P.r 1 3) (erbl : P.r 1 11) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erjm : P.r 9 12) (erkl : P.r 10 11) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2137880188166160 1 3 5 8 6 9 12 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfi (P.rs ergi) ergj erjm (P.rs erkm) erkl (P.rs erbl))
theorem cyraikjfhdbm (erai : P.r 0 8) (eram : P.r 0 12) (erbd : P.r 1 3) (erbm : P.r 1 12) (erdh : P.r 3 7) (erfh : P.r 5 7) (erfj : P.r 5 9) (erik : P.r 8 10) (erjk : P.r 9 10) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2536858409005185 0 8 10 9 5 7 3 1 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erai erik (P.rs erjk) (P.rs erfj) erfh (P.rs erdh) (P.rs erbd) erbm (P.rs eram))
theorem cyrahbdfjkim (erah : P.r 0 7) (eram : P.r 0 12) (erbd : P.r 1 3) (erbh : P.r 1 7) (erdf : P.r 3 5) (erfj : P.r 5 9) (erik : P.r 8 10) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2541418590519345 0 7 1 3 5 9 10 8 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erah (P.rs erbh) erbd erdf erfj erjk (P.rs erik) erim (P.rs eram))
theorem cyrbdhfjmikg (erbd : P.r 1 3) (erbg : P.r 1 6) (erdh : P.r 3 7) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergk : P.r 6 10) (erik : P.r 8 10) (erim : P.r 8 12) (erjm : P.r 9 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1698020575944720 1 3 7 5 9 12 8 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdh (P.rs erfh) erfj erjm (P.rs erim) erik (P.rs ergk) (P.rs erbg))
theorem cyrbdfhmikgj (erbd : P.r 1 3) (erbj : P.r 1 9) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergj : P.r 6 9) (ergk : P.r 6 10) (erhm : P.r 7 12) (erik : P.r 8 10) (erim : P.r 8 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1415716921155600 1 3 5 7 12 8 10 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhm (P.rs erim) erik (P.rs ergk) ergj (P.rs erbj))
theorem cybajihgfedcml (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (eblm : P.b 11 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 3008415301863681 0 9 8 7 6 5 4 3 2 12 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcm (P.bs eblm) (P.bs ebal))
theorem cybahijgfekcdl (ebah : P.b 0 7) (ebal : P.b 0 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebdl : P.b 3 11) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 202598529870081 0 7 8 9 6 5 4 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebah ebhi ebij (P.bs ebgj) (P.bs ebfg) (P.bs ebef) ebek (P.bs ebck) ebcd ebdl (P.bs ebal))
theorem cybadlckefgjih (ebad : P.b 0 3) (ebah : P.b 0 7) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebdl : P.b 3 11) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 58938635985921 0 3 11 2 10 4 5 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebad ebdl (P.bs ebcl) ebck (P.bs ebek) ebef ebfg ebgj (P.bs ebij) (P.bs ebhi) (P.bs ebah))
theorem cybadlekcbgjih (ebad : P.b 0 3) (ebah : P.b 0 7) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebck : P.b 2 10) (ebdl : P.b 3 11) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 58938628515441 0 3 11 4 10 2 1 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebad ebdl (P.bs ebel) ebek (P.bs ebck) (P.bs ebbc) ebbg ebgj (P.bs ebij) (P.bs ebhi) (P.bs ebah))
theorem cyralgkhfdbm (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbm : P.r 1 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergk : P.r 6 10) (ergl : P.r 6 11) (erhk : P.r 7 10) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2572858607825025 0 11 6 10 7 5 3 1 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl eral (P.rs ergl) ergk (P.rs erhk) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbm (P.rs eram))
theorem cyralhbdfjkm (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbh : P.r 1 7) (erdf : P.r 3 5) (erfj : P.r 5 9) (erhl : P.r 7 11) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2577737103462465 0 11 7 1 3 5 9 10 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl eral (P.rs erhl) (P.rs erbh) erbd erdf erfj erjk erkm (P.rs eram))
theorem cyralikhfdbm (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbm : P.r 1 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2572871442395265 0 11 8 10 7 5 3 1 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl eral (P.rs eril) erik (P.rs erhk) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbm (P.rs eram))
theorem cyraljbdfhkm (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbj : P.r 1 9) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhk : P.r 7 10) (erjl : P.r 9 11) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2577463299297345 0 11 9 1 3 5 7 10 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl eral (P.rs erjl) (P.rs erbj) erbd erdf erfh erhk erkm (P.rs eram))
theorem cyralkjfhdbm (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbm : P.r 1 12) (erdh : P.r 3 7) (erfh : P.r 5 7) (erfj : P.r 5 9) (erjk : P.r 9 10) (erkl : P.r 10 11) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2572034191159425 0 11 10 9 5 7 3 1 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl eral (P.rs erkl) (P.rs erjk) (P.rs erfj) erfh (P.rs erdh) (P.rs erbd) erbm (P.rs eram))
theorem cybabcmldefghi (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdl : P.b 3 11) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (eblm : P.b 11 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1213910925927201 0 1 2 12 11 3 4 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcm (P.bs eblm) (P.bs ebdl) ebde ebef ebfg ebgh ebhi (P.bs ebai))
theorem cyrbdhjlmkif (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (erfi : P.r 5 8) (erhj : P.r 7 9) (erik : P.r 8 10) (erjl : P.r 9 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1784817424277520 1 3 7 9 11 12 10 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdh erhj erjl erlm (P.rs erkm) (P.rs erik) (P.rs erfi) (P.rs erbf))
theorem cyrbcfdhjkml (erbc : P.r 1 2) (erbl : P.r 1 11) (ercf : P.r 2 5) (erdf : P.r 3 5) (erdh : P.r 3 7) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2418239731679760 1 2 5 3 7 9 10 12 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbc ercf (P.rs erdf) erdh erhj erjk erkm (P.rs erlm) (P.rs erbl))
theorem cyrbcjdfhkml (erbc : P.r 1 2) (erbl : P.r 1 11) (ercj : P.r 2 9) (erdf : P.r 3 5) (erdj : P.r 3 9) (erfh : P.r 5 7) (erhk : P.r 7 10) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2418033843782160 1 2 9 3 5 7 10 12 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbc ercj (P.rs erdj) erdf erfh erhk erkm (P.rs erlm) (P.rs erbl))
theorem cyrbchdfjkml (erbc : P.r 1 2) (erbl : P.r 1 11) (erch : P.r 2 7) (erdf : P.r 3 5) (erdh : P.r 3 7) (erfj : P.r 5 9) (erjk : P.r 9 10) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2418239196906000 1 2 7 3 5 9 10 12 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbc erch (P.rs erdh) erdf erfj erjk erkm (P.rs erlm) (P.rs erbl))
theorem cyradblkjhfm (erad : P.r 0 3) (eram : P.r 0 12) (erbd : P.r 1 3) (erbl : P.r 1 11) (erfh : P.r 5 7) (erfm : P.r 5 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2609555297017905 0 3 1 11 10 9 7 5 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erad (P.rs erbd) erbl (P.rs erkl) (P.rs erjk) (P.rs erhj) (P.rs erfh) erfm (P.rs eram))
theorem cyrafbhjkldm (eraf : P.r 0 5) (eram : P.r 0 12) (erbf : P.r 1 5) (erbh : P.r 1 7) (erdl : P.r 3 11) (erdm : P.r 3 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2663361835728945 0 5 1 7 9 10 11 3 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl eraf (P.rs erbf) erbh erhj erjk erkl (P.rs erdl) erdm (P.rs eram))
theorem cyrbcfdlmkjh (erbc : P.r 1 2) (erbh : P.r 1 7) (ercf : P.r 2 5) (erdf : P.r 3 5) (erdl : P.r 3 11) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1785059546776080 1 2 5 3 11 12 10 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbc ercf (P.rs erdf) erdl erlm (P.rs erkm) (P.rs erjk) (P.rs erhj) (P.rs erbh))
theorem cybabghimekcdf (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebdf : P.b 3 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebim : P.b 8 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1697668564232481 0 1 6 7 8 12 4 10 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbg ebgh ebhi ebim (P.bs ebem) ebek (P.bs ebck) ebcd ebdf (P.bs ebaf))
theorem cyrbfedhjkml (erbf : P.r 1 5) (erbl : P.r 1 11) (erde : P.r 3 4) (erdh : P.r 3 7) (eref : P.r 4 5) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2418239730827280 1 5 4 3 7 9 10 12 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf (P.rs eref) (P.rs erde) erdh erhj erjk erkm (P.rs erlm) (P.rs erbl))
theorem cyrbdhjlmkgf (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (erfg : P.r 5 6) (ergk : P.r 6 10) (erhj : P.r 7 9) (erjl : P.r 9 11) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1784783198756880 1 3 7 9 11 12 10 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdh erhj erjl erlm (P.rs erkm) (P.rs ergk) (P.rs erfg) (P.rs erbf))
theorem cybabgdemijcfh (ebab : P.b 0 1) (ebah : P.b 0 7) (ebbg : P.b 1 6) (ebcf : P.b 2 5) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebem : P.b 4 12) (ebfh : P.b 5 7) (ebij : P.b 8 9) (ebim : P.b 8 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1689432694802721 0 1 6 3 4 12 8 9 2 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbg (P.bs ebdg) ebde ebem (P.bs ebim) ebij (P.bs ebcj) ebcf ebfh (P.bs ebah))
theorem cybabgdemihcfj (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbg : P.b 1 6) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebem : P.b 4 12) (ebfj : P.b 5 9) (ebhi : P.b 7 8) (ebim : P.b 8 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1689638047926561 0 1 6 3 4 12 8 7 2 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbg (P.bs ebdg) ebde ebem (P.bs ebim) (P.bs ebhi) (P.bs ebch) ebcf ebfj (P.bs ebaj))
theorem cybabgdemihcfk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbg : P.b 1 6) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebem : P.b 4 12) (ebfk : P.b 5 10) (ebhi : P.b 7 8) (ebim : P.b 8 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1700976761588001 0 1 6 3 4 12 8 7 2 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbg (P.bs ebdg) ebde ebem (P.bs ebim) (P.bs ebhi) (P.bs ebch) ebcf ebfk (P.bs ebak))
theorem cybabgdemihcfl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbg : P.b 1 6) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebem : P.b 4 12) (ebfl : P.b 5 11) (ebhi : P.b 7 8) (ebim : P.b 8 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1882396180171041 0 1 6 3 4 12 8 7 2 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbg (P.bs ebdg) ebde ebem (P.bs ebim) (P.bs ebhi) (P.bs ebch) ebcf ebfl (P.bs ebal))
theorem cybabghidekcmf (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebbg : P.b 1 6) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebek : P.b 4 10) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebhi : P.b 7 8) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 2823568471058721 0 1 6 7 8 3 4 10 2 12 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbg ebgh ebhi (P.bs ebdi) ebde ebek (P.bs ebck) ebcm (P.bs ebfm) (P.bs ebaf))
theorem star5
    (h0 : P.r 0 5 → P.b 0 5 → False)
    (h1 : P.r 1 5 → P.b 1 5 → False)
    (h2 : P.r 2 5 → P.b 2 5 → False)
    (h3 : P.r 3 5 → P.b 3 5 → False)
    (h4 : P.r 4 5 → P.b 4 5 → False)
    (h6 : P.r 5 6 → P.b 5 6 → False)
    (h7 : P.r 5 7 → P.b 5 7 → False)
    (h8 : P.r 5 8 → P.b 5 8 → False)
    (h9 : P.r 5 9 → P.b 5 9 → False)
    (h10 : P.r 5 10 → P.b 5 10 → False)
    (h11 : P.r 5 11 → P.b 5 11 → False)
    (h12 : P.r 5 12 → P.b 5 12 → False) : False := by
  obtain ⟨j,hi,ne,r,b⟩ := P.matched 5 (by decide)
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h0 (P.rs r) (P.bs b)
  · exact h1 (P.rs r) (P.bs b)
  · exact h2 (P.rs r) (P.bs b)
  · exact h3 (P.rs r) (P.bs b)
  · exact h4 (P.rs r) (P.bs b)
  · exact h6 r b
  · exact h7 r b
  · exact h8 r b
  · exact h9 r b
  · exact h10 r b
  · exact h11 r b
  · exact h12 r b
theorem cybabghimekcfd (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbg : P.b 1 6) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebdf : P.b 3 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebim : P.b 8 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1697668563188001 0 1 6 7 8 12 4 10 2 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbg ebgh ebhi ebim (P.bs ebem) ebek (P.bs ebck) ebcf (P.bs ebdf) (P.bs ebad))
theorem cybabgfemijcdh (ebab : P.b 0 1) (ebah : P.b 0 7) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebdh : P.b 3 7) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebij : P.b 8 9) (ebim : P.b 8 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1689432688535841 0 1 6 5 4 12 8 9 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbg (P.bs ebfg) (P.bs ebef) ebem (P.bs ebim) ebij (P.bs ebcj) ebcd ebdh (P.bs ebah))
theorem cybabgfemihcdj (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebdj : P.b 3 9) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (ebim : P.b 8 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1689638041659681 0 1 6 5 4 12 8 7 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbg (P.bs ebfg) (P.bs ebef) ebem (P.bs ebim) (P.bs ebhi) (P.bs ebch) ebcd ebdj (P.bs ebaj))
theorem cybabgfemihcdk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebdk : P.b 3 10) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (ebim : P.b 8 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1700976755321121 0 1 6 5 4 12 8 7 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbg (P.bs ebfg) (P.bs ebef) ebem (P.bs ebim) (P.bs ebhi) (P.bs ebch) ebcd ebdk (P.bs ebak))
theorem cybabgfemihcdl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebdl : P.b 3 11) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (ebim : P.b 8 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1882396173904161 0 1 6 5 4 12 8 7 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbg (P.bs ebfg) (P.bs ebef) ebem (P.bs ebim) (P.bs ebhi) (P.bs ebch) ebcd ebdl (P.bs ebal))
theorem cybabghifekcmd (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbg : P.b 1 6) (ebck : P.b 2 10) (ebcm : P.b 2 12) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 2823568465836321 0 1 6 7 8 5 4 10 2 12 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbg ebgh ebhi (P.bs ebfi) (P.bs ebef) ebek (P.bs ebck) ebcm (P.bs ebdm) (P.bs ebad))
theorem cybabdckefgjih (ebab : P.b 0 1) (ebah : P.b 0 7) (ebbd : P.b 1 3) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 6162077856801 0 1 3 2 10 4 5 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbd (P.bs ebcd) ebck (P.bs ebek) ebef ebfg ebgj (P.bs ebij) (P.bs ebhi) (P.bs ebah))
theorem cyrbeldfhjkm (erbe : P.r 1 4) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdl : P.r 3 11) (erel : P.r 4 11) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2595330093891600 1 4 11 3 5 7 9 10 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbe erel (P.rs erdl) erdf erfh erhj erjk erkm (P.rs erbm))
theorem cyrbejdfhkml (erbe : P.r 1 4) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdj : P.r 3 9) (erej : P.r 4 9) (erfh : P.r 5 7) (erhk : P.r 7 10) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2418033843912720 1 4 9 3 5 7 10 12 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbe erej (P.rs erdj) erdf erfh erhk erkm (P.rs erlm) (P.rs erbl))
theorem cyrbehdfjkml (erbe : P.r 1 4) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (ereh : P.r 4 7) (erfj : P.r 5 9) (erjk : P.r 9 10) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2418239197036560 1 4 7 3 5 9 10 12 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbe ereh (P.rs erdh) erdf erfj erjk erkm (P.rs erlm) (P.rs erbl))
theorem cybafbcdelijgh (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebbc : P.b 1 2) (ebbf : P.b 1 5) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebel : P.b 4 11) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebij : P.b 8 9) (ebil : P.b 8 11) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 123801260414001 0 5 1 2 3 4 11 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaf (P.bs ebbf) ebbc ebcd ebde ebel (P.bs ebil) ebij (P.bs ebgj) ebgh (P.bs ebah))
theorem cyrbfcdhjkml (erbf : P.r 1 5) (erbl : P.r 1 11) (ercd : P.r 2 3) (ercf : P.r 2 5) (erdh : P.r 3 7) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2418239730631440 1 5 2 3 7 9 10 12 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf (P.rs ercf) ercd erdh erhj erjk erkm (P.rs erlm) (P.rs erbl))
theorem cybafdcbelijgh (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebdf : P.b 3 5) (ebel : P.b 4 11) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebij : P.b 8 9) (ebil : P.b 8 11) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 123801260405841 0 5 3 2 1 4 11 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaf (P.bs ebdf) (P.bs ebcd) (P.bs ebbc) ebbe ebel (P.bs ebil) ebij (P.bs ebgj) ebgh (P.bs ebah))
theorem cyrbefdlmkjh (erbe : P.r 1 4) (erbh : P.r 1 7) (erdf : P.r 3 5) (erdl : P.r 3 11) (eref : P.r 4 5) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1785059546906640 1 4 5 3 11 12 10 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbe eref (P.rs erdf) erdl erlm (P.rs erkm) (P.rs erjk) (P.rs erhj) (P.rs erbh))
theorem cybabcdgjilehf (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdg : P.b 3 6) (ebeh : P.b 4 7) (ebel : P.b 4 11) (ebfh : P.b 5 7) (ebgj : P.b 6 9) (ebij : P.b 8 9) (ebil : P.b 8 11) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 141182650368801 0 1 2 3 6 9 8 11 4 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdg ebgj (P.bs ebij) ebil (P.bs ebel) ebeh (P.bs ebfh) (P.bs ebaf))
theorem cybabcdghilejf (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdg : P.b 3 6) (ebej : P.b 4 9) (ebel : P.b 4 11) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebil : P.b 8 11) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 141456454533921 0 1 2 3 6 7 8 11 4 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdg ebgh ebhi ebil (P.bs ebel) ebej (P.bs ebfj) (P.bs ebaf))
theorem cybabcdghijefk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfk : P.b 5 10) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 12676154082081 0 1 2 3 6 7 8 9 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdg ebgh ebhi ebij (P.bs ebej) ebef ebfk (P.bs ebak))
theorem cybabcdghijelf (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdg : P.b 3 6) (ebej : P.b 4 9) (ebel : P.b 4 11) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 176503387669281 0 1 2 3 6 7 8 9 4 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdg ebgh ebhi ebij (P.bs ebej) ebel (P.bs ebfl) (P.bs ebaf))
theorem cybadghijebcmf (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcm : P.b 2 12) (ebdg : P.b 3 6) (ebej : P.b 4 9) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 2815184694880641 0 3 6 7 8 9 4 1 2 12 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebad ebdg ebgh ebhi ebij (P.bs ebej) (P.bs ebbe) ebbc ebcm (P.bs ebfm) (P.bs ebaf))
theorem cybafgjilebcdh (ebaf : P.b 0 5) (ebah : P.b 0 7) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebdh : P.b 3 7) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgj : P.b 6 9) (ebij : P.b 8 9) (ebil : P.b 8 11) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 105852474730881 0 5 6 9 8 11 4 1 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaf ebfg ebgj (P.bs ebij) ebil (P.bs ebel) (P.bs ebbe) ebbc ebcd ebdh (P.bs ebah))
theorem cybafghilebcdj (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebdj : P.b 3 9) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebil : P.b 8 11) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 106331632019841 0 5 6 7 8 11 4 1 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaf ebfg ebgh ebhi ebil (P.bs ebel) (P.bs ebbe) ebbc ebcd ebdj (P.bs ebaj))
theorem cybafghijebcdk (ebaf : P.b 0 5) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebdk : P.b 3 10) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 12529546275201 0 5 6 7 8 9 4 1 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaf ebfg ebgh ebhi ebij (P.bs ebej) (P.bs ebbe) ebbc ebcd ebdk (P.bs ebak))
theorem cybafghijebcdl (ebaf : P.b 0 5) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebdl : P.b 3 11) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 193948964858241 0 5 6 7 8 9 4 1 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaf ebfg ebgh ebhi ebij (P.bs ebej) (P.bs ebbe) ebbc ebcd ebdl (P.bs ebal))
theorem cybabfedcmghij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbf : P.b 1 5) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1971126254458401 0 1 5 4 3 2 12 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbf (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcm (P.bs ebgm) ebgh ebhi ebij (P.bs ebaj))
theorem cybabmcdefghij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 845226351940641 0 1 12 2 3 4 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbm (P.bs ebcm) ebcd ebde ebef ebfg ebgh ebhi ebij (P.bs ebaj))
theorem cybajihgfedckl (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebkl : P.b 10 11) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 204660651034881 0 9 8 7 6 5 4 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebck ebkl (P.bs ebal))
theorem cybabcmkefghij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcm : P.b 2 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (ebkm : P.b 10 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1132198886769441 0 1 2 12 10 4 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcm (P.bs ebkm) (P.bs ebek) ebef ebfg ebgh ebhi ebij (P.bs ebaj))
theorem fork2_12 (l : P.r 2 12 → False) (r : P.b 2 12 → False) : False :=
  (P.casesAt 2 12 (by decide) (by decide) (by decide)).elim l r
theorem cyrbfdjmclgk (erbf : P.r 1 5) (erbk : P.r 1 10) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdj : P.r 3 9) (ergk : P.r 6 10) (ergl : P.r 6 11) (erjm : P.r 9 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1540690804749840 1 5 3 9 12 2 11 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf (P.rs erdf) erdj erjm (P.rs ercm) ercl (P.rs ergl) ergk (P.rs erbk))
theorem cybablcdefghij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 53577979941921 0 1 11 2 3 4 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl (P.bs ebcl) ebcd ebde ebef ebfg ebgh ebhi ebij (P.bs ebaj))
theorem cyrbfdikgmcj (erbf : P.r 1 5) (erbj : P.r 1 9) (ercj : P.r 2 9) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdi : P.r 3 8) (ergk : P.r 6 10) (ergm : P.r 6 12) (erik : P.r 8 10) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1976458153048080 1 5 3 8 10 6 12 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf (P.rs erdf) erdi erik (P.rs ergk) ergm (P.rs ercm) ercj (P.rs erbj))
theorem cyrbfdjkgmci (erbf : P.r 1 5) (erbi : P.r 1 8) (erci : P.r 2 8) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdj : P.r 3 9) (ergk : P.r 6 10) (ergm : P.r 6 12) (erjk : P.r 9 10) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1976136030500880 1 5 3 9 10 6 12 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf (P.rs erdf) erdj erjk (P.rs ergk) ergm (P.rs ercm) erci (P.rs erbi))
theorem cyrbfcmgkjdi (erbf : P.r 1 5) (erbi : P.r 1 8) (ercf : P.r 2 5) (ercm : P.r 2 12) (erdi : P.r 3 8) (erdj : P.r 3 9) (ergk : P.r 6 10) (ergm : P.r 6 12) (erjk : P.r 9 10) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1133016753668880 1 5 2 12 6 10 9 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf (P.rs ercf) ercm (P.rs ergm) ergk (P.rs erjk) (P.rs erdj) erdi (P.rs erbi))
theorem cyrbdifjmgkh (erbd : P.r 1 3) (erbh : P.r 1 7) (erdi : P.r 3 8) (erfi : P.r 5 8) (erfj : P.r 5 9) (ergk : P.r 6 10) (ergm : P.r 6 12) (erhk : P.r 7 10) (erjm : P.r 9 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1698004973133840 1 3 8 5 9 12 6 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdi (P.rs erfi) erfj erjm (P.rs ergm) ergk (P.rs erhk) (P.rs erbh))
theorem cyrbdhkgmjfi (erbd : P.r 1 3) (erbi : P.r 1 8) (erdh : P.r 3 7) (erfi : P.r 5 8) (erfj : P.r 5 9) (ergk : P.r 6 10) (ergm : P.r 6 12) (erhk : P.r 7 10) (erjm : P.r 9 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1693768495407120 1 3 7 10 6 12 9 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdh erhk (P.rs ergk) ergm (P.rs erjm) (P.rs erfj) erfi (P.rs erbi))
theorem cyrbdfikgmej (erbd : P.r 1 3) (erbj : P.r 1 9) (erdf : P.r 3 5) (erej : P.r 4 9) (erem : P.r 4 12) (erfi : P.r 5 8) (ergk : P.r 6 10) (ergm : P.r 6 12) (erik : P.r 8 10) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1976458154614800 1 3 5 8 10 6 12 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfi erik (P.rs ergk) ergm (P.rs erem) erej (P.rs erbj))
theorem cyrbdfikjgme (erbd : P.r 1 3) (erbe : P.r 1 4) (erdf : P.r 3 5) (erem : P.r 4 12) (erfi : P.r 5 8) (ergj : P.r 6 9) (ergm : P.r 6 12) (erik : P.r 8 10) (erjk : P.r 9 10) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2257726989738000 1 3 5 8 10 9 6 12 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfi erik (P.rs erjk) (P.rs ergj) ergm (P.rs erem) (P.rs erbe))
theorem cyrbdfjgkmei (erbd : P.r 1 3) (erbi : P.r 1 8) (erdf : P.r 3 5) (erei : P.r 4 8) (erem : P.r 4 12) (erfj : P.r 5 9) (ergj : P.r 6 9) (ergk : P.r 6 10) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1977235526918160 1 3 5 9 6 10 12 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfj (P.rs ergj) ergk erkm (P.rs erem) erei (P.rs erbi))
theorem cyrabjmkigdf (erab : P.r 0 1) (eraf : P.r 0 5) (erbj : P.r 1 9) (erdf : P.r 3 5) (erdg : P.r 3 6) (ergi : P.r 6 8) (erik : P.r 8 10) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1131629520125985 0 1 9 12 10 8 6 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl erab erbj erjm (P.rs erkm) (P.rs erik) (P.rs ergi) (P.rs erdg) erdf (P.rs eraf))
theorem cyrabmkjgifd (erab : P.r 0 1) (erad : P.r 0 3) (erbm : P.r 1 12) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 849196747886625 0 1 12 10 9 6 8 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl erab erbm (P.rs erkm) (P.rs erjk) (P.rs ergj) ergi (P.rs erfi) (P.rs erdf) (P.rs erad))
theorem cybadbcfgeijhm (ebad : P.b 0 3) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbd : P.b 1 3) (ebcf : P.b 2 5) (ebeg : P.b 4 6) (ebei : P.b 4 8) (ebfg : P.b 5 6) (ebhj : P.b 7 9) (ebhm : P.b 7 12) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 3096880369574961 0 3 1 2 5 6 4 8 9 7 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebad (P.bs ebbd) ebbc ebcf ebfg (P.bs ebeg) ebei ebij (P.bs ebhj) ebhm (P.bs ebam))
theorem cybadfgcbeijhm (ebad : P.b 0 3) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcg : P.b 2 6) (ebdf : P.b 3 5) (ebei : P.b 4 8) (ebfg : P.b 5 6) (ebhj : P.b 7 9) (ebhm : P.b 7 12) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 3096880333923681 0 3 5 6 2 1 4 8 9 7 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebad ebdf ebfg (P.bs ebcg) (P.bs ebbc) ebbe ebei ebij (P.bs ebhj) ebhm (P.bs ebam))
theorem cybadgfcbeijhm (ebad : P.b 0 3) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcf : P.b 2 5) (ebdg : P.b 3 6) (ebei : P.b 4 8) (ebfg : P.b 5 6) (ebhj : P.b 7 9) (ebhm : P.b 7 12) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 3096880318195041 0 3 6 5 2 1 4 8 9 7 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebad ebdg (P.bs ebfg) (P.bs ebcf) (P.bs ebbc) ebbe ebei ebij (P.bs ebhj) ebhm (P.bs ebam))
theorem cybadijcbefghm (ebad : P.b 0 3) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcj : P.b 2 9) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhm : P.b 7 12) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 3096515350832481 0 3 8 9 2 1 4 5 6 7 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebad ebdi ebij (P.bs ebcj) (P.bs ebbc) ebbe ebef ebfg ebgh ebhm (P.bs ebam))
theorem cybadjicbefghm (ebad : P.b 0 3) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebci : P.b 2 8) (ebdj : P.b 3 9) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhm : P.b 7 12) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 3096450926323041 0 3 9 8 2 1 4 5 6 7 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebad ebdj (P.bs ebij) (P.bs ebci) (P.bs ebbc) ebbe ebef ebfg ebgh ebhm (P.bs ebam))
theorem cybafghiebcdlm (ebaf : P.b 0 5) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebdl : P.b 3 11) (ebei : P.b 4 8) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (eblm : P.b 11 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 3272169205700721 0 5 6 7 8 4 1 2 3 11 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaf ebfg ebgh ebhi (P.bs ebei) (P.bs ebbe) ebbc ebcd ebdl eblm (P.bs ebam))
theorem cybajihgfebcdm (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 3096376232094081 0 9 8 7 6 5 4 1 2 3 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebbe) ebbc ebcd ebdm (P.bs ebam))
theorem cybabfghdekcij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbf : P.b 1 5) (ebci : P.b 2 8) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdh : P.b 3 7) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 9596369856801 0 1 5 6 7 3 4 10 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbf ebfg ebgh (P.bs ebdh) ebde ebek (P.bs ebck) ebci ebij (P.bs ebaj))
theorem cybabgfhdekcij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbg : P.b 1 6) (ebci : P.b 2 8) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdh : P.b 3 7) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfh : P.b 5 7) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 9596354128161 0 1 6 5 7 3 4 10 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbg (P.bs ebfg) ebfh (P.bs ebdh) ebde ebek (P.bs ebck) ebci ebij (P.bs ebaj))
theorem cybabijefghdck (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebdh : P.b 3 7) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 12384662297121 0 1 8 9 4 5 6 7 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbi ebij (P.bs ebej) ebef ebfg ebgh (P.bs ebdh) (P.bs ebcd) ebck (P.bs ebak))
theorem cybabjiefghdck (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebdh : P.b 3 7) (ebef : P.b 4 5) (ebei : P.b 4 8) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 12320237787681 0 1 9 8 4 5 6 7 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbj (P.bs ebij) (P.bs ebei) ebef ebfg ebgh (P.bs ebdh) (P.bs ebcd) ebck (P.bs ebak))
theorem cybajiefghdcbk (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbk : P.b 1 10) (ebcd : P.b 2 3) (ebdh : P.b 3 7) (ebef : P.b 4 5) (ebei : P.b 4 8) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 12246937012641 0 9 8 4 5 6 7 3 2 1 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) (P.bs ebei) ebef ebfg ebgh (P.bs ebdh) (P.bs ebcd) (P.bs ebbc) ebbk (P.bs ebak))
theorem cybajedhfgcblm (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcg : P.b 2 6) (ebde : P.b 3 4) (ebdh : P.b 3 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfh : P.b 5 7) (eblm : P.b 11 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 3272285509339281 0 9 4 3 7 5 6 2 1 11 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebej) (P.bs ebde) ebdh (P.bs ebfh) ebfg (P.bs ebcg) (P.bs ebbc) ebbl eblm (P.bs ebam))
theorem cybajiegfhdcbm (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebdh : P.b 3 7) (ebeg : P.b 4 6) (ebei : P.b 4 8) (ebfg : P.b 5 6) (ebfh : P.b 5 7) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 3096377037195681 0 9 8 4 6 5 7 3 2 1 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) (P.bs ebei) ebeg (P.bs ebfg) ebfh (P.bs ebdh) (P.bs ebcd) (P.bs ebbc) ebbm (P.bs ebam))
theorem cybabcfgdejihm (ebab : P.b 0 1) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcf : P.b 2 5) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 3096815927255841 0 1 2 5 6 3 4 9 8 7 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcf ebfg (P.bs ebdg) ebde ebej (P.bs ebij) (P.bs ebhi) ebhm (P.bs ebam))
theorem cybabhdekcfgij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbh : P.b 1 7) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdh : P.b 3 7) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgi : P.b 6 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 7396898719521 0 1 7 3 4 10 2 5 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbh (P.bs ebdh) ebde ebek (P.bs ebck) ebcf ebfg ebgi ebij (P.bs ebaj))
theorem cybabgfckedhij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbg : P.b 1 6) (ebcf : P.b 2 5) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdh : P.b 3 7) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 7398404621601 0 1 6 5 2 10 4 3 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbg (P.bs ebfg) (P.bs ebcf) ebck (P.bs ebek) (P.bs ebde) ebdh ebhi ebij (P.bs ebaj))
theorem cybabhijgfcdek (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbh : P.b 1 7) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebde : P.b 3 4) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 12456319162401 0 1 7 8 9 6 5 2 3 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbh ebhi ebij (P.bs ebgj) (P.bs ebfg) (P.bs ebcf) ebcd ebde ebek (P.bs ebak))
theorem cybakedcijfghm (ebak : P.b 0 10) (ebam : P.b 0 12) (ebcd : P.b 2 3) (ebci : P.b 2 8) (ebde : P.b 3 4) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebhm : P.b 7 12) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 3098933417166081 0 10 4 3 2 8 9 5 6 7 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebek) (P.bs ebde) (P.bs ebcd) ebci ebij (P.bs ebfj) ebfg ebgh ebhm (P.bs ebam))
theorem cybakedcjifghm (ebak : P.b 0 10) (ebam : P.b 0 12) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhm : P.b 7 12) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 3098868992656641 0 10 4 3 2 9 8 5 6 7 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebek) (P.bs ebde) (P.bs ebcd) ebcj (P.bs ebij) (P.bs ebfi) ebfg ebgh ebhm (P.bs ebam))
theorem cybajidckefghm (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhm : P.b 7 12) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 3102974981653761 0 9 8 3 2 10 4 5 6 7 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) (P.bs ebdi) (P.bs ebcd) ebck (P.bs ebek) ebef ebfg ebgh ebhm (P.bs ebam))
theorem cybajibcdefghm (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbi : P.b 1 8) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhm : P.b 7 12) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 3096377911895361 0 9 8 1 2 3 4 5 6 7 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) (P.bs ebbi) ebbc ebcd ebde ebef ebfg ebgh ebhm (P.bs ebam))
theorem cyrbfjdhmegk (erbf : P.r 1 5) (erbk : P.r 1 10) (erdh : P.r 3 7) (erdj : P.r 3 9) (ereg : P.r 4 6) (erem : P.r 4 12) (erfj : P.r 5 9) (ergk : P.r 6 10) (erhm : P.r 7 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1698953102311440 1 5 9 3 7 12 4 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf erfj (P.rs erdj) erdh erhm (P.rs erem) ereg ergk (P.rs erbk))
theorem cyrbfjdhmikg (erbf : P.r 1 5) (erbg : P.r 1 6) (erdh : P.r 3 7) (erdj : P.r 3 9) (erfj : P.r 5 9) (ergk : P.r 6 10) (erhm : P.r 7 12) (erik : P.r 8 10) (erim : P.r 8 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1697883671773200 1 5 9 3 7 12 8 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf erfj (P.rs erdj) erdh erhm (P.rs erim) erik (P.rs ergk) (P.rs erbg))
theorem cyrbhmikgdfj (erbh : P.r 1 7) (erbj : P.r 1 9) (erdf : P.r 3 5) (erdg : P.r 3 6) (erfj : P.r 5 9) (ergk : P.r 6 10) (erhm : P.r 7 12) (erik : P.r 8 10) (erim : P.r 8 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 850558789382160 1 7 12 8 10 6 3 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbh erhm (P.rs erim) erik (P.rs ergk) (P.rs erdg) erdf erfj (P.rs erbj))
theorem cyrbfjdhmigk (erbf : P.r 1 5) (erbk : P.r 1 10) (erdh : P.r 3 7) (erdj : P.r 3 9) (erfj : P.r 5 9) (ergi : P.r 6 8) (ergk : P.r 6 10) (erhm : P.r 7 12) (erim : P.r 8 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1698983166623760 1 5 9 3 7 12 8 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf erfj (P.rs erdj) erdh erhm (P.rs erim) (P.rs ergi) ergk (P.rs erbk))
theorem cyrbfdhkimej (erbf : P.r 1 5) (erbj : P.r 1 9) (erdf : P.r 3 5) (erdh : P.r 3 7) (erej : P.r 4 9) (erem : P.r 4 12) (erhk : P.r 7 10) (erik : P.r 8 10) (erim : P.r 8 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1976467716583440 1 5 3 7 10 8 12 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf (P.rs erdf) erdh erhk (P.rs erik) erim (P.rs erem) erej (P.rs erbj))
theorem cyrbdfjkimch (erbd : P.r 1 3) (erbh : P.r 1 7) (erch : P.r 2 7) (ercm : P.r 2 12) (erdf : P.r 3 5) (erfj : P.r 5 9) (erik : P.r 8 10) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1976125461899280 1 3 5 9 10 8 12 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfj erjk (P.rs erik) erim (P.rs ercm) erch (P.rs erbh))
theorem cybabcdejihglm (ebab : P.b 0 1) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebej : P.b 4 9) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) (eblm : P.b 11 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 3272591284716321 0 1 2 3 4 9 8 7 6 11 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebej (P.bs ebij) (P.bs ebhi) (P.bs ebgh) ebgl eblm (P.bs ebam))
theorem cybajihefgdcbl (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 193665568180641 0 9 8 7 4 5 6 3 2 1 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) (P.bs ebhi) (P.bs ebeh) ebef ebfg (P.bs ebdg) (P.bs ebcd) (P.bs ebbc) ebbl (P.bs ebal))
theorem cyrbdfhmclgk (erbd : P.r 1 3) (erbk : P.r 1 10) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergk : P.r 6 10) (ergl : P.r 6 11) (erhm : P.r 7 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1540417001629200 1 3 5 7 12 2 11 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhm (P.rs ercm) ercl (P.rs ergl) ergk (P.rs erbk))
theorem cyrbdfhmelgk (erbd : P.r 1 3) (erbk : P.r 1 10) (erdf : P.r 3 5) (erel : P.r 4 11) (erem : P.r 4 12) (erfh : P.r 5 7) (ergk : P.r 6 10) (ergl : P.r 6 11) (erhm : P.r 7 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1540417002020880 1 3 5 7 12 4 11 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhm (P.rs erem) erel (P.rs ergl) ergk (P.rs erbk))
theorem cybablgfedchij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 53577910745121 0 1 11 6 5 4 3 2 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl (P.bs ebgl) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebch ebhi ebij (P.bs ebaj))
theorem cyrbdfjmkglh (erbd : P.r 1 3) (erbh : P.r 1 7) (erdf : P.r 3 5) (erfj : P.r 5 9) (ergk : P.r 6 10) (ergl : P.r 6 11) (erhl : P.r 7 11) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1554986856095760 1 3 5 9 12 10 6 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfj erjm (P.rs erkm) (P.rs ergk) ergl (P.rs erhl) (P.rs erbh))
theorem cyrbdfhmilgk (erbd : P.r 1 3) (erbk : P.r 1 10) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergk : P.r 6 10) (ergl : P.r 6 11) (erhm : P.r 7 12) (eril : P.r 8 11) (erim : P.r 8 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1540442771431440 1 3 5 7 12 8 11 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhm (P.rs erim) eril (P.rs ergl) ergk (P.rs erbk))
theorem cyrbdfhmkglj (erbd : P.r 1 3) (erbj : P.r 1 9) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergk : P.r 6 10) (ergl : P.r 6 11) (erhm : P.r 7 12) (erjl : P.r 9 11) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1555329111302160 1 3 5 7 12 10 6 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhm (P.rs erkm) (P.rs ergk) ergl (P.rs erjl) (P.rs erbj))
theorem cybajehigdcblk (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebdg : P.b 3 6) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebgi : P.b 6 8) (ebhi : P.b 7 8) (ebkl : P.b 10 11) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 188176576772241 0 9 4 7 8 6 3 2 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebej) ebeh ebhi (P.bs ebgi) (P.bs ebdg) (P.bs ebcd) (P.bs ebbc) ebbl (P.bs ebkl) (P.bs ebak))
theorem cyrbdhfjmlgk (erbd : P.r 1 3) (erbk : P.r 1 10) (erdh : P.r 3 7) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergk : P.r 6 10) (ergl : P.r 6 11) (erjm : P.r 9 12) (erlm : P.r 11 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1822235308335120 1 3 7 5 9 12 11 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdh (P.rs erfh) erfj erjm (P.rs erlm) (P.rs ergl) ergk (P.rs erbk))
theorem cybabgdckefhij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfh : P.b 5 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 7398408799521 0 1 6 3 2 10 4 5 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbg (P.bs ebdg) (P.bs ebcd) ebck (P.bs ebek) ebef ebfh ebhi ebij (P.bs ebaj))
theorem cyrablmkjhfd (erab : P.r 0 1) (erad : P.r 0 3) (erbl : P.r 1 11) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1184588227448865 0 1 11 12 10 9 7 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl erab erbl erlm (P.rs erkm) (P.rs erjk) (P.rs erhj) (P.rs erfh) (P.rs erdf) (P.rs erad))
theorem cybabdcfghilej (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbd : P.b 1 3) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebej : P.b 4 9) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebil : P.b 8 11) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 159121934005281 0 1 3 2 5 6 7 8 11 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbd (P.bs ebcd) ebcf ebfg ebgh ebhi ebil (P.bs ebel) ebej (P.bs ebaj))
theorem cybabcdfelihgj (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdf : P.b 3 5) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebil : P.b 8 11) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 123938165637921 0 1 2 3 5 4 11 8 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdf (P.bs ebef) ebel (P.bs ebil) (P.bs ebhi) (P.bs ebgh) ebgj (P.bs ebaj))
theorem cybabcdhelifgj (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdh : P.b 3 7) (ebeh : P.b 4 7) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgj : P.b 6 9) (ebil : P.b 8 11) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 123937096090401 0 1 2 3 7 4 11 8 5 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdh (P.bs ebeh) ebel (P.bs ebil) (P.bs ebfi) ebfg ebgj (P.bs ebaj))
theorem cybabelihgfcdj (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebdj : P.b 3 9) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebil : P.b 8 11) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 71147869940001 0 1 4 11 8 7 6 5 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbe ebel (P.bs ebil) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebcf) ebcd ebdj (P.bs ebaj))
theorem cybabejihgfcdk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebdk : P.b 3 10) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 12392717330721 0 1 4 9 8 7 6 5 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbe ebej (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebcf) ebcd ebdk (P.bs ebak))
theorem cybabcdlehifgj (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdl : P.b 3 11) (ebeh : P.b 4 7) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgj : P.b 6 9) (ebhi : P.b 7 8) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 88753260872481 0 1 2 3 11 4 7 8 5 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdl (P.bs ebel) ebeh ebhi (P.bs ebfi) ebfg ebgj (P.bs ebaj))
theorem cybabejihgfcdm (ebab : P.b 0 1) (ebam : P.b 0 12) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebdm : P.b 3 12) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 3096522833242401 0 1 4 9 8 7 6 5 2 3 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbe ebej (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebcf) ebcd ebdm (P.bs ebam))
theorem cybabdclihgfej (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbd : P.b 1 3) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebil : P.b 8 11) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 88744637641761 0 1 3 2 11 8 7 6 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbd (P.bs ebcd) ebcl (P.bs ebil) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebej (P.bs ebaj))
theorem cybabfclihgdej (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbf : P.b 1 5) (ebcf : P.b 2 5) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebej : P.b 4 9) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebil : P.b 8 11) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 88744631374881 0 1 5 2 11 8 7 6 3 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbf (P.bs ebcf) ebcl (P.bs ebil) (P.bs ebhi) (P.bs ebgh) (P.bs ebdg) ebde ebej (P.bs ebaj))
theorem cybabhclifgdej (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbh : P.b 1 7) (ebch : P.b 2 7) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebil : P.b 8 11) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 88743561827361 0 1 7 2 11 8 5 6 3 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbh (P.bs ebch) ebcl (P.bs ebil) (P.bs ebfi) ebfg (P.bs ebdg) ebde ebej (P.bs ebaj))
theorem cybabjehifgdck (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebdg : P.b 3 6) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebhi : P.b 7 8) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 12328040176161 0 1 9 4 7 8 5 6 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbj (P.bs ebej) ebeh ebhi (P.bs ebfi) ebfg (P.bs ebdg) (P.bs ebcd) ebck (P.bs ebak))
theorem cybajehifgdcbk (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbk : P.b 1 10) (ebcd : P.b 2 3) (ebdg : P.b 3 6) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebhi : P.b 7 8) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 12254739401121 0 9 4 7 8 5 6 3 2 1 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebej) ebeh ebhi (P.bs ebfi) ebfg (P.bs ebdg) (P.bs ebcd) (P.bs ebbc) ebbk (P.bs ebak))
theorem cybablchifgdej (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbl : P.b 1 11) (ebch : P.b 2 7) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebhi : P.b 7 8) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 53559726609441 0 1 11 2 7 8 5 6 3 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl (P.bs ebcl) ebch ebhi (P.bs ebfi) ebfg (P.bs ebdg) ebde ebej (P.bs ebaj))
theorem cybajehifgdcbm (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebdg : P.b 3 6) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebhi : P.b 7 8) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 3096384855312801 0 9 4 7 8 5 6 3 2 1 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebej) ebeh ebhi (P.bs ebfi) ebfg (P.bs ebdg) (P.bs ebcd) (P.bs ebbc) ebbm (P.bs ebam))
theorem cybabcdefghilk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebil : P.b 8 11) (ebkl : P.b 10 11) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 188057414615841 0 1 2 3 4 5 6 7 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgh ebhi ebil (P.bs ebkl) (P.bs ebak))
theorem cybabcdefghilm (ebab : P.b 0 1) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebil : P.b 8 11) (eblm : P.b 11 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 3272187530527521 0 1 2 3 4 5 6 7 8 11 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgh ebhi ebil eblm (P.bs ebam))
theorem cybajlcdefghim (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebim : P.b 8 12) (ebjl : P.b 9 11) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 3149184248468481 0 9 11 2 3 4 5 6 7 8 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj ebjl (P.bs ebcl) ebcd ebde ebef ebfg ebgh ebhi ebim (P.bs ebam))
theorem cybajimghlcdek (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebek : P.b 4 10) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebim : P.b 8 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1261291856107521 0 9 8 12 6 7 11 2 3 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) ebim (P.bs ebgm) ebgh ebhl (P.bs ebcl) ebcd ebde ebek (P.bs ebak))
theorem cyrbdlcmkjhf (erbd : P.r 1 3) (erbf : P.r 1 5) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdl : P.r 3 11) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1467231704720400 1 3 11 2 12 10 9 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdl (P.rs ercl) ercm (P.rs erkm) (P.rs erjk) (P.rs erhj) (P.rs erfh) (P.rs erbf))
theorem cybabldckeghij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebdl : P.b 3 11) (ebeg : P.b 4 6) (ebek : P.b 4 10) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 60175042430241 0 1 11 3 2 10 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl (P.bs ebdl) (P.bs ebcd) ebck (P.bs ebek) ebeg ebgh ebhi ebij (P.bs ebaj))
theorem cybajihdckefgm (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebdh : P.b 3 7) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 3104072900564481 0 9 8 7 3 2 10 4 5 6 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) (P.bs ebhi) (P.bs ebdh) (P.bs ebcd) ebck (P.bs ebek) ebef ebfg ebgm (P.bs ebam))
theorem cybajihbcdefgm (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbh : P.b 1 7) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 3096376319178321 0 9 8 7 1 2 3 4 5 6 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) (P.bs ebhi) (P.bs ebbh) ebbc ebcd ebde ebef ebfg ebgm (P.bs ebam))
theorem cybabcdefjihgm (ebab : P.b 0 1) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 3096742730220321 0 1 2 3 4 5 9 8 7 6 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfj (P.bs ebij) (P.bs ebhi) (P.bs ebgh) ebgm (P.bs ebam))
theorem cyrbfdjkglcm (erbf : P.r 1 5) (erbm : P.r 1 12) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdj : P.r 3 9) (ergk : P.r 6 10) (ergl : P.r 6 11) (erjk : P.r 9 10) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2662192631527440 1 5 3 9 10 6 11 2 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf (P.rs erdf) erdj erjk (P.rs ergk) ergl (P.rs ercl) ercm (P.rs erbm))
theorem cyrbdfigkmcj (erbd : P.r 1 3) (erbj : P.r 1 9) (ercj : P.r 2 9) (ercm : P.r 2 12) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1977557648943120 1 3 5 8 6 10 12 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfi (P.rs ergi) ergk erkm (P.rs ercm) ercj (P.rs erbj))
theorem cyrbdfkjgmci (erbd : P.r 1 3) (erbi : P.r 1 8) (erci : P.r 2 8) (ercm : P.r 2 12) (erdf : P.r 3 5) (erfk : P.r 5 10) (ergj : P.r 6 9) (ergm : P.r 6 12) (erjk : P.r 9 10) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1975105239394320 1 3 5 10 9 6 12 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfk (P.rs erjk) (P.rs ergj) ergm (P.rs ercm) erci (P.rs erbi))
theorem cybajihmefgcdl (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebcd : P.b 2 3) (ebcg : P.b 2 6) (ebdl : P.b 3 11) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (ebhm : P.b 7 12) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1601040469633281 0 9 8 7 12 4 5 6 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) (P.bs ebhi) ebhm (P.bs ebem) ebef ebfg (P.bs ebcg) ebcd ebdl (P.bs ebal))
theorem cybabldcgfemhj (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebcg : P.b 2 6) (ebdl : P.b 3 11) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebhj : P.b 7 9) (ebhm : P.b 7 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 2586810055673121 0 1 11 3 2 6 5 4 12 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl (P.bs ebdl) (P.bs ebcd) ebcg (P.bs ebfg) (P.bs ebef) ebem (P.bs ebhm) ebhj (P.bs ebaj))
theorem cyrbdfigjmcl (erbd : P.r 1 3) (erbl : P.r 1 11) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erjm : P.r 9 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2129084095146000 1 3 5 8 6 9 12 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfi (P.rs ergi) ergj erjm (P.rs ercm) ercl (P.rs erbl))
theorem cybabcdlefghij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdl : P.b 3 11) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 88762352026401 0 1 2 3 11 4 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdl (P.bs ebel) ebef ebfg ebgh ebhi ebij (P.bs ebaj))
theorem cyrbdlcmjgif (erbd : P.r 1 3) (erbf : P.r 1 5) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdl : P.r 3 11) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erjm : P.r 9 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1460598245172240 1 3 11 2 12 9 6 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdl (P.rs ercl) ercm (P.rs erjm) (P.rs ergj) ergi (P.rs erfi) (P.rs erbf))
theorem cybabldefghicj (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbl : P.b 1 11) (ebci : P.b 2 8) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdl : P.b 3 11) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 53573398645281 0 1 11 3 4 5 6 7 8 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl (P.bs ebdl) ebde ebef ebfg ebgh ebhi (P.bs ebci) ebcj (P.bs ebaj))
theorem cybabledhgfcij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbl : P.b 1 11) (ebcf : P.b 2 5) (ebci : P.b 2 8) (ebde : P.b 3 4) (ebdh : P.b 3 7) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 53577158777121 0 1 11 4 3 7 6 5 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl (P.bs ebel) (P.bs ebde) ebdh (P.bs ebgh) (P.bs ebfg) (P.bs ebcf) ebci ebij (P.bs ebaj))
theorem cybabcijfghdek (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebci : P.b 2 8) (ebde : P.b 3 4) (ebdh : P.b 3 7) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 12457677067041 0 1 2 8 9 5 6 7 3 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebci ebij (P.bs ebfj) ebfg ebgh (P.bs ebdh) ebde ebek (P.bs ebak))
theorem cyrbdhfjkgcm (erbd : P.r 1 3) (erbm : P.r 1 12) (ercg : P.r 2 6) (ercm : P.r 2 12) (erdh : P.r 3 7) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergk : P.r 6 10) (erjk : P.r 9 10) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2540216384497680 1 3 7 5 9 10 6 2 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdh (P.rs erfh) erfj erjk (P.rs ergk) (P.rs ercg) ercm (P.rs erbm))
theorem cyrbdhfjkicm (erbd : P.r 1 3) (erbm : P.r 1 12) (erci : P.r 2 8) (ercm : P.r 2 12) (erdh : P.r 3 7) (erfh : P.r 5 7) (erfj : P.r 5 9) (erik : P.r 8 10) (erjk : P.r 9 10) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2540246331828240 1 3 7 5 9 10 8 2 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdh (P.rs erfh) erfj erjk (P.rs erik) (P.rs erci) ercm (P.rs erbm))
theorem cyrbfcmikjdh (erbf : P.r 1 5) (erbh : P.r 1 7) (ercf : P.r 2 5) (ercm : P.r 2 12) (erdh : P.r 3 7) (erdj : P.r 3 9) (erik : P.r 8 10) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1133001905832720 1 5 2 12 8 10 9 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf (P.rs ercf) ercm (P.rs erim) erik (P.rs erjk) (P.rs erdj) erdh (P.rs erbh))
theorem cyrbdgkimjfh (erbd : P.r 1 3) (erbh : P.r 1 7) (erdg : P.r 3 6) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergk : P.r 6 10) (erik : P.r 8 10) (erim : P.r 8 12) (erjm : P.r 9 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1693752892596240 1 3 6 10 8 12 9 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdg ergk (P.rs erik) erim (P.rs erjm) (P.rs erfj) erfh (P.rs erbh))
theorem cyrbdfhkimcl (erbd : P.r 1 3) (erbl : P.r 1 11) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (erim : P.r 8 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2134178916214800 1 3 5 7 10 8 12 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhk (P.rs erik) erim (P.rs ercm) ercl (P.rs erbl))
theorem cybajihgdefclm (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebcf : P.b 2 5) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (eblm : P.b 11 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 3272298094618881 0 9 8 7 6 3 4 5 2 11 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebdg) ebde ebef (P.bs ebcf) ebcl eblm (P.bs ebam))
theorem cybablcfedghij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbl : P.b 1 11) (ebcf : P.b 2 5) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 53577977852961 0 1 11 2 5 4 3 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl (P.bs ebcl) ebcf (P.bs ebef) (P.bs ebde) ebdg ebgh ebhi ebij (P.bs ebaj))
theorem cybablefgdchij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 53577944168481 0 1 11 4 5 6 3 2 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl (P.bs ebel) ebef ebfg (P.bs ebdg) (P.bs ebcd) ebch ebhi ebij (P.bs ebaj))
theorem cyrbdfhkglcm (erbd : P.r 1 3) (erbm : P.r 1 12) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergk : P.r 6 10) (ergl : P.r 6 11) (erhk : P.r 7 10) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2661918828406800 1 3 5 7 10 6 11 2 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhk (P.rs ergk) ergl (P.rs ercl) ercm (P.rs erbm))
theorem cyrbdfjkmclh (erbd : P.r 1 3) (erbh : P.r 1 7) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erfj : P.r 5 9) (erhl : P.r 7 11) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1835362203739920 1 3 5 9 10 12 2 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfj erjk erkm (P.rs ercm) ercl (P.rs erhl) (P.rs erbh))
theorem cyrbdfhkilcm (erbd : P.r 1 3) (erbm : P.r 1 12) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhk : P.r 7 10) (erik : P.r 8 10) (eril : P.r 8 11) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2661944497547280 1 3 5 7 10 8 11 2 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhk (P.rs erik) eril (P.rs ercl) ercm (P.rs erbm))
theorem cyrbdfhkmclj (erbd : P.r 1 3) (erbj : P.r 1 9) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhk : P.r 7 10) (erjl : P.r 9 11) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1835704458946320 1 3 5 7 10 12 2 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhk erkm (P.rs ercm) ercl (P.rs erjl) (P.rs erbj))
theorem cyrbdhfjklcm (erbd : P.r 1 3) (erbm : P.r 1 12) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdh : P.r 3 7) (erfh : P.r 5 7) (erfj : P.r 5 9) (erjk : P.r 9 10) (erkl : P.r 10 11) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2663361569368080 1 3 7 5 9 10 11 2 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdh (P.rs erfh) erfj erjk erkl (P.rs ercl) ercm (P.rs erbm))
theorem cybablmedghicj (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbl : P.b 1 11) (ebci : P.b 2 8) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebem : P.b 4 12) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (eblm : P.b 11 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1179473299204641 0 1 11 12 4 3 6 7 8 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl eblm (P.bs ebem) (P.bs ebde) ebdg ebgh ebhi (P.bs ebci) ebcj (P.bs ebaj))
theorem cyrabmkjhfdl (erab : P.r 0 1) (eral : P.r 0 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdl : P.r 3 11) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1007497866412065 0 1 12 10 9 7 5 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erab erbm (P.rs erkm) (P.rs erjk) (P.rs erhj) (P.rs erfh) (P.rs erdf) erdl (P.rs eral))
theorem cyrablmkjhdf (erab : P.r 0 1) (eraf : P.r 0 5) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1184588228493345 0 1 11 12 10 9 7 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl erab erbl erlm (P.rs erkm) (P.rs erjk) (P.rs erhj) (P.rs erdh) erdf (P.rs eraf))
theorem cyrablmkjfdh (erab : P.r 0 1) (erah : P.r 0 7) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdh : P.r 3 7) (erfj : P.r 5 9) (erjk : P.r 9 10) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1184588763267105 0 1 11 12 10 9 5 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl erab erbl erlm (P.rs erkm) (P.rs erjk) (P.rs erfj) (P.rs erdf) erdh (P.rs erah))
theorem cybabdcfemghij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbd : P.b 1 3) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1971126256677921 0 1 3 2 5 4 12 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbd (P.bs ebcd) ebcf (P.bs ebef) ebem (P.bs ebgm) ebgh ebhi ebij (P.bs ebaj))
theorem cyrbdcmfhjkl (erbd : P.r 1 3) (erbl : P.r 1 11) (ercd : P.r 2 3) (ercm : P.r 2 12) (erfh : P.r 5 7) (erfm : P.r 5 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1293508326466320 1 3 2 12 5 7 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd (P.rs ercd) ercm (P.rs erfm) erfh erhj erjk erkl (P.rs erbl))
theorem cyrabhjkmldf (erab : P.r 0 1) (eraf : P.r 0 5) (erbh : P.r 1 7) (erdf : P.r 3 5) (erdl : P.r 3 11) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1817768413397025 0 1 7 9 10 12 11 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl erab erbh erhj erjk erkm (P.rs erlm) (P.rs erdl) erdf (P.rs eraf))
theorem cybabfcdemghij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbf : P.b 1 5) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebde : P.b 3 4) (ebem : P.b 4 12) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1971126254588961 0 1 5 2 3 4 12 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbf (P.bs ebcf) ebcd ebde ebem (P.bs ebgm) ebgh ebhi ebij (P.bs ebaj))
theorem cyrbfcmdlkjh (erbf : P.r 1 5) (erbh : P.r 1 7) (ercf : P.r 2 5) (ercm : P.r 2 12) (erdl : P.r 3 11) (erdm : P.r 3 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1239701778354960 1 5 2 12 3 11 10 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf (P.rs ercf) ercm (P.rs erdm) erdl (P.rs erkl) (P.rs erjk) (P.rs erhj) (P.rs erbh))
theorem cybafdcbghimek (ebaf : P.b 0 5) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebdf : P.b 3 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebim : P.b 8 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 2545405760517201 0 5 3 2 1 6 7 8 12 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaf (P.bs ebdf) (P.bs ebcd) (P.bs ebbc) ebbg ebgh ebhi ebim (P.bs ebem) ebek (P.bs ebak))
theorem cybahfcbgdemij (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcf : P.b 2 5) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebem : P.b 4 12) (ebfh : P.b 5 7) (ebij : P.b 8 9) (ebim : P.b 8 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 2534074295546961 0 7 5 2 1 6 3 4 12 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebah (P.bs ebfh) (P.bs ebcf) (P.bs ebbc) ebbg (P.bs ebdg) ebde ebem (P.bs ebim) ebij (P.bs ebaj))
theorem cybahimedgbcfj (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcf : P.b 2 5) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebem : P.b 4 12) (ebfj : P.b 5 9) (ebhi : P.b 7 8) (ebim : P.b 8 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1126669371140481 0 7 8 12 4 3 6 1 2 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebah ebhi ebim (P.bs ebem) (P.bs ebde) ebdg (P.bs ebbg) ebbc ebcf ebfj (P.bs ebaj))
theorem cybahimedgbcfk (ebah : P.b 0 7) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcf : P.b 2 5) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebem : P.b 4 12) (ebfk : P.b 5 10) (ebhi : P.b 7 8) (ebim : P.b 8 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1138008084801921 0 7 8 12 4 3 6 1 2 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebah ebhi ebim (P.bs ebem) (P.bs ebde) ebdg (P.bs ebbg) ebbc ebcf ebfk (P.bs ebak))
theorem cybahimedgbcfl (ebah : P.b 0 7) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcf : P.b 2 5) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebem : P.b 4 12) (ebfl : P.b 5 11) (ebhi : P.b 7 8) (ebim : P.b 8 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1319427503384961 0 7 8 12 4 3 6 1 2 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebah ebhi ebim (P.bs ebem) (P.bs ebde) ebdg (P.bs ebbg) ebbc ebcf ebfl (P.bs ebal))
theorem cybakedihgbcfm (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcf : P.b 2 5) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebek : P.b 4 10) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebhi : P.b 7 8) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 3098446980663681 0 10 4 3 8 7 6 1 2 5 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebek) (P.bs ebde) ebdi (P.bs ebhi) (P.bs ebgh) (P.bs ebbg) ebbc ebcf ebfm (P.bs ebam))
theorem cybadfcbghimek (ebad : P.b 0 3) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcf : P.b 2 5) (ebdf : P.b 3 5) (ebek : P.b 4 10) (ebem : P.b 4 12) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebim : P.b 8 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 2545405761561681 0 3 5 2 1 6 7 8 12 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebad ebdf (P.bs ebcf) (P.bs ebbc) ebbg ebgh ebhi ebim (P.bs ebem) ebek (P.bs ebak))
theorem cybahdcbgfemij (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebdh : P.b 3 7) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebij : P.b 8 9) (ebim : P.b 8 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 2534074299724881 0 7 3 2 1 6 5 4 12 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebah (P.bs ebdh) (P.bs ebcd) (P.bs ebbc) ebbg (P.bs ebfg) (P.bs ebef) ebem (P.bs ebim) ebij (P.bs ebaj))
theorem cybahimefgbcdj (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebdj : P.b 3 9) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (ebim : P.b 8 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1126669366962561 0 7 8 12 4 5 6 1 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebah ebhi ebim (P.bs ebem) ebef ebfg (P.bs ebbg) ebbc ebcd ebdj (P.bs ebaj))
theorem cybahimefgbcdk (ebah : P.b 0 7) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebdk : P.b 3 10) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (ebim : P.b 8 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1138008080624001 0 7 8 12 4 5 6 1 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebah ebhi ebim (P.bs ebem) ebef ebfg (P.bs ebbg) ebbc ebcd ebdk (P.bs ebak))
theorem cybahimefgbcdl (ebah : P.b 0 7) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebdl : P.b 3 11) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (ebim : P.b 8 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1319427499207041 0 7 8 12 4 5 6 1 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebah ebhi ebim (P.bs ebem) ebef ebfg (P.bs ebbg) ebbc ebcd ebdl (P.bs ebal))
theorem cybakefihgbcdm (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 3098446974396801 0 10 4 5 8 7 6 1 2 3 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebek) ebef ebfi (P.bs ebhi) (P.bs ebgh) (P.bs ebbg) ebbc ebcd ebdm (P.bs ebam))
theorem cybabdefghilcj (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbd : P.b 1 3) (ebcj : P.b 2 9) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebil : P.b 8 11) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 159121933613601 0 1 3 4 5 6 7 8 11 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbd ebde ebef ebfg ebgh ebhi ebil (P.bs ebcl) ebcj (P.bs ebaj))
theorem cyradhjkmlbf (erad : P.r 0 3) (eraf : P.r 0 5) (erbf : P.r 1 5) (erbl : P.r 1 11) (erdh : P.r 3 7) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1817768413372545 0 3 7 9 10 12 11 1 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl erad erdh erhj erjk erkm (P.rs erlm) (P.rs erbl) erbf (P.rs eraf))
theorem cybabfchgjiled (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbf : P.b 1 5) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebel : P.b 4 11) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebij : P.b 8 9) (ebil : P.b 8 11) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 158846517163041 0 1 5 2 7 6 9 8 11 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbf (P.bs ebcf) ebch (P.bs ebgh) ebgj (P.bs ebij) ebil (P.bs ebel) (P.bs ebde) (P.bs ebad))
theorem cybabelijghcfd (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbe : P.b 1 4) (ebcf : P.b 2 5) (ebch : P.b 2 7) (ebdf : P.b 3 5) (ebel : P.b 4 11) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebij : P.b 8 9) (ebil : P.b 8 11) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 70804811528481 0 1 4 11 8 9 6 7 2 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbe ebel (P.bs ebil) ebij (P.bs ebgj) ebgh (P.bs ebch) ebcf (P.bs ebdf) (P.bs ebad))
theorem cybabcfhelijgd (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbc : P.b 1 2) (ebcf : P.b 2 5) (ebdg : P.b 3 6) (ebeh : P.b 4 7) (ebel : P.b 4 11) (ebfh : P.b 5 7) (ebgj : P.b 6 9) (ebij : P.b 8 9) (ebil : P.b 8 11) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 123799651922721 0 1 2 5 7 4 11 8 9 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcf ebfh (P.bs ebeh) ebel (P.bs ebil) ebij (P.bs ebgj) (P.bs ebdg) (P.bs ebad))
theorem cybabelihgdcfj (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebdg : P.b 3 6) (ebel : P.b 4 11) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebil : P.b 8 11) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 71147872028961 0 1 4 11 8 7 6 3 2 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbe ebel (P.bs ebil) (P.bs ebhi) (P.bs ebgh) (P.bs ebdg) (P.bs ebcd) ebcf ebfj (P.bs ebaj))
theorem cybabejihgdcfk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebdg : P.b 3 6) (ebej : P.b 4 9) (ebfk : P.b 5 10) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 12392719419681 0 1 4 9 8 7 6 3 2 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbe ebej (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebdg) (P.bs ebcd) ebcf ebfk (P.bs ebak))
theorem cybabcflejihgd (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbc : P.b 1 2) (ebcf : P.b 2 5) (ebdg : P.b 3 6) (ebej : P.b 4 9) (ebel : P.b 4 11) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 88478914622241 0 1 2 5 11 4 9 8 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcf ebfl (P.bs ebel) ebej (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebdg) (P.bs ebad))
theorem cybabejihgdcfm (ebab : P.b 0 1) (ebam : P.b 0 12) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebdg : P.b 3 6) (ebej : P.b 4 9) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 3096522835331361 0 1 4 9 8 7 6 3 2 5 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbe ebej (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebdg) (P.bs ebcd) ebcf ebfm (P.bs ebam))
theorem cybabfedghilcj (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbf : P.b 1 5) (ebcj : P.b 2 9) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebil : P.b 8 11) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 159121931524641 0 1 5 4 3 6 7 8 11 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbf (P.bs ebef) (P.bs ebde) ebdg ebgh ebhi ebil (P.bs ebcl) ebcj (P.bs ebaj))
theorem cybabhclifedgj (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbh : P.b 1 7) (ebch : P.b 2 7) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebfi : P.b 5 8) (ebgj : P.b 6 9) (ebil : P.b 8 11) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 88743595250721 0 1 7 2 11 8 5 4 3 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbh (P.bs ebch) ebcl (P.bs ebil) (P.bs ebfi) (P.bs ebef) (P.bs ebde) ebdg ebgj (P.bs ebaj))
theorem cybabjghifedck (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 12327973329441 0 1 9 6 7 8 5 4 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbj (P.bs ebgj) ebgh ebhi (P.bs ebfi) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebck (P.bs ebak))
theorem cybajghifedcbk (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbk : P.b 1 10) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 12254672554401 0 9 6 7 8 5 4 3 2 1 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebgj) ebgh ebhi (P.bs ebfi) (P.bs ebef) (P.bs ebde) (P.bs ebcd) (P.bs ebbc) ebbk (P.bs ebak))
theorem cybablchifedgj (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbl : P.b 1 11) (ebch : P.b 2 7) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebfi : P.b 5 8) (ebgj : P.b 6 9) (ebhi : P.b 7 8) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 53559760032801 0 1 11 2 7 8 5 4 3 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl (P.bs ebcl) ebch ebhi (P.bs ebfi) (P.bs ebef) (P.bs ebde) ebdg ebgj (P.bs ebaj))
theorem cybabmedgfihcj (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbm : P.b 1 12) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebhi : P.b 7 8) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 845217728322081 0 1 12 4 3 6 5 8 7 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbm (P.bs ebem) (P.bs ebde) ebdg (P.bs ebfg) ebfi (P.bs ebhi) (P.bs ebch) ebcj (P.bs ebaj))
theorem cybajihgfedclm (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) (eblm : P.b 11 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 3272298092529921 0 9 8 7 6 5 4 3 2 11 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcl eblm (P.bs ebam))
theorem cybabclhgfemij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcl : P.b 2 11) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebim : P.b 8 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 2604443849196321 0 1 2 11 7 6 5 4 12 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcl (P.bs ebhl) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebem (P.bs ebim) ebij (P.bs ebaj))
theorem cybabcldefghij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdl : P.b 3 11) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 71170165986081 0 1 2 11 3 4 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcl (P.bs ebdl) ebde ebef ebfg ebgh ebhi ebij (P.bs ebaj))
theorem cyrbfdjkglem (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdj : P.r 3 9) (erel : P.r 4 11) (erem : P.r 4 12) (ergk : P.r 6 10) (ergl : P.r 6 11) (erjk : P.r 9 10) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2662192632049680 1 5 3 9 10 6 11 4 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf (P.rs erdf) erdj erjk (P.rs ergk) ergl (P.rs erel) erem (P.rs erbm))
theorem cybajihgfelbck (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebck : P.b 2 10) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 152983604497041 0 9 8 7 6 5 4 11 1 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebel (P.bs ebbl) ebbc ebck (P.bs ebak))
theorem cyrbemfidgkj (erbe : P.r 1 4) (erbj : P.r 1 9) (erdg : P.r 3 6) (erdi : P.r 3 8) (erem : P.r 4 12) (erfi : P.r 5 8) (erfm : P.r 5 12) (ergk : P.r 6 10) (erjk : P.r 9 10) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 853861095071760 1 4 12 5 8 3 6 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbe erem (P.rs erfm) erfi (P.rs erdi) erdg ergk (P.rs erjk) (P.rs erbj))
theorem cyrbdfkjgmei (erbd : P.r 1 3) (erbi : P.r 1 8) (erdf : P.r 3 5) (erei : P.r 4 8) (erem : P.r 4 12) (erfk : P.r 5 10) (ergj : P.r 6 9) (ergm : P.r 6 12) (erjk : P.r 9 10) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1975105239916560 1 3 5 10 9 6 12 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfk (P.rs erjk) (P.rs ergj) ergm (P.rs erem) erei (P.rs erbi))
theorem cybajhgfebldck (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbe : P.b 1 4) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebdl : P.b 3 11) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhj : P.b 7 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 152970433305201 0 9 7 6 5 4 1 11 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebhj) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebbe) ebbl (P.bs ebdl) (P.bs ebcd) ebck (P.bs ebak))
theorem cyrbdfigjmel (erbd : P.r 1 3) (erbl : P.r 1 11) (erdf : P.r 3 5) (erel : P.r 4 11) (erem : P.r 4 12) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erjm : P.r 9 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2129084095668240 1 3 5 8 6 9 12 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfi (P.rs ergi) ergj erjm (P.rs erem) erel (P.rs erbl))
theorem cybablcdhgfeij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebdh : P.b 3 7) (ebef : P.b 4 5) (ebei : P.b 4 8) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 53577159103521 0 1 11 2 3 7 6 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl (P.bs ebcl) ebcd ebdh (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebei ebij (P.bs ebaj))
theorem cyrbdlemjgif (erbd : P.r 1 3) (erbf : P.r 1 5) (erdl : P.r 3 11) (erel : P.r 4 11) (erem : P.r 4 12) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erjm : P.r 9 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1460598245433360 1 3 11 4 12 9 6 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdl (P.rs erel) erem (P.rs erjm) (P.rs ergj) ergi (P.rs erfi) (P.rs erbf))
theorem cybabeijfghdck (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebdh : P.b 3 7) (ebei : P.b 4 8) (ebfg : P.b 5 6) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 12457676610081 0 1 4 8 9 5 6 7 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbe ebei ebij (P.bs ebfj) ebfg ebgh (P.bs ebdh) (P.bs ebcd) ebck (P.bs ebak))
theorem cybajidcmhgfek (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebdi : P.b 3 8) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhm : P.b 7 12) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1701096835400961 0 9 8 3 2 12 7 6 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) (P.bs ebdi) (P.bs ebcd) ebcm (P.bs ebhm) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebek (P.bs ebak))
theorem cyrbdhfjkgem (erbd : P.r 1 3) (erbm : P.r 1 12) (erdh : P.r 3 7) (ereg : P.r 4 6) (erem : P.r 4 12) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergk : P.r 6 10) (erjk : P.r 9 10) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2540216385019920 1 3 7 5 9 10 6 4 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdh (P.rs erfh) erfj erjk (P.rs ergk) (P.rs ereg) erem (P.rs erbm))
theorem cybajgihebldck (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbe : P.b 1 4) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebdl : P.b 3 11) (ebeh : P.b 4 7) (ebgi : P.b 6 8) (ebgj : P.b 6 9) (ebhi : P.b 7 8) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 152988128025201 0 9 6 8 7 4 1 11 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebgj) ebgi (P.bs ebhi) (P.bs ebeh) (P.bs ebbe) ebbl (P.bs ebdl) (P.bs ebcd) ebck (P.bs ebak))
theorem cybablcdgfehij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 53577946518561 0 1 11 2 3 6 5 4 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl (P.bs ebcl) ebcd ebdg (P.bs ebfg) (P.bs ebef) ebeh ebhi ebij (P.bs ebaj))
theorem cyrbemdfhjkl (erbe : P.r 1 4) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdm : P.r 3 12) (erem : P.r 4 12) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1012033349894160 1 4 12 3 5 7 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbe erem (P.rs erdm) erdf erfh erhj erjk erkl (P.rs erbl))
theorem cybadbckefghij (ebad : P.b 0 3) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbd : P.b 1 3) (ebck : P.b 2 10) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 6298979935281 0 3 1 2 10 4 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebad (P.bs ebbd) ebbc ebck (P.bs ebek) ebef ebfg ebgh ebhi ebij (P.bs ebaj))
theorem cyrbfemdlkjh (erbf : P.r 1 5) (erbh : P.r 1 7) (erdl : P.r 3 11) (erdm : P.r 3 12) (eref : P.r 4 5) (erem : P.r 4 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1239701778550800 1 5 4 12 3 11 10 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf (P.rs eref) erem (P.rs erdm) erdl (P.rs erkl) (P.rs erjk) (P.rs erhj) (P.rs erbh))
theorem cybafhebcdgjil (ebaf : P.b 0 5) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebdg : P.b 3 6) (ebeh : P.b 4 7) (ebfh : P.b 5 7) (ebgj : P.b 6 9) (ebij : P.b 8 9) (ebil : P.b 8 11) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 194176413365841 0 5 7 4 1 2 3 6 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaf ebfh (P.bs ebeh) (P.bs ebbe) ebbc ebcd ebdg ebgj (P.bs ebij) ebil (P.bs ebal))
theorem cybafjebcdghil (ebaf : P.b 0 5) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebdg : P.b 3 6) (ebej : P.b 4 9) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebil : P.b 8 11) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 193765707118161 0 5 9 4 1 2 3 6 7 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaf ebfj (P.bs ebej) (P.bs ebbe) ebbc ebcd ebdg ebgh ebhi ebil (P.bs ebal))
theorem cybajihgdcbefk (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebfk : P.b 5 10) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 12246120490881 0 9 8 7 6 3 2 1 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebdg) (P.bs ebcd) (P.bs ebbc) ebbe ebef ebfk (P.bs ebak))
theorem cybaflebcdghij (ebaf : P.b 0 5) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebdg : P.b 3 6) (ebel : P.b 4 11) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 53577974576721 0 5 11 4 1 2 3 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaf ebfl (P.bs ebel) (P.bs ebbe) ebbc ebcd ebdg ebgh ebhi ebij (P.bs ebaj))
theorem cyrbdemfhjkl (erbd : P.r 1 3) (erbl : P.r 1 11) (erde : P.r 3 4) (erem : P.r 4 12) (erfh : P.r 5 7) (erfm : P.r 5 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkl : P.r 10 11) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1293508326662160 1 3 4 12 5 7 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erde erem (P.rs erfm) erfh erhj erjk erkl (P.rs erbl))
theorem cyrbcldfhjkm (erbc : P.r 1 2) (erbm : P.r 1 12) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdl : P.r 3 11) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2595330093761040 1 2 11 3 5 7 9 10 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbc ercl (P.rs erdl) erdf erfh erhj erjk erkm (P.rs erbm))
theorem cybabfclijghed (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbf : P.b 1 5) (ebcf : P.b 2 5) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebeh : P.b 4 7) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebij : P.b 8 9) (ebil : P.b 8 11) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 88470290347041 0 1 5 2 11 8 9 6 7 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbf (P.bs ebcf) ebcl (P.bs ebil) ebij (P.bs ebgj) ebgh (P.bs ebeh) (P.bs ebde) (P.bs ebad))
theorem cybabehgjilcfd (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbe : P.b 1 4) (ebcf : P.b 2 5) (ebcl : P.b 2 11) (ebdf : P.b 3 5) (ebeh : P.b 4 7) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebij : P.b 8 9) (ebil : P.b 8 11) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 141181038344481 0 1 4 7 6 9 8 11 2 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbe ebeh (P.bs ebgh) ebgj (P.bs ebij) ebil (P.bs ebcl) ebcf (P.bs ebdf) (P.bs ebad))
theorem cybabehfclijgd (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbe : P.b 1 4) (ebcf : P.b 2 5) (ebcl : P.b 2 11) (ebdg : P.b 3 6) (ebeh : P.b 4 7) (ebfh : P.b 5 7) (ebgj : P.b 6 9) (ebij : P.b 8 9) (ebil : P.b 8 11) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 123799384340001 0 1 4 7 5 2 11 8 9 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbe ebeh (P.bs ebfh) (P.bs ebcf) ebcl (P.bs ebil) ebij (P.bs ebgj) (P.bs ebdg) (P.bs ebad))
theorem cybabedghilcfj (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbe : P.b 1 4) (ebcf : P.b 2 5) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebfj : P.b 5 9) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebil : P.b 8 11) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 141525172570401 0 1 4 3 6 7 8 11 2 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbe (P.bs ebde) ebdg ebgh ebhi ebil (P.bs ebcl) ebcf ebfj (P.bs ebaj))
theorem cybabedghijcfk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbe : P.b 1 4) (ebcf : P.b 2 5) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebfk : P.b 5 10) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 12676153690401 0 1 4 3 6 7 8 9 2 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbe (P.bs ebde) ebdg ebgh ebhi ebij (P.bs ebcj) ebcf ebfk (P.bs ebak))
theorem cybabelfcjihgd (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbe : P.b 1 4) (ebcf : P.b 2 5) (ebcj : P.b 2 9) (ebdg : P.b 3 6) (ebel : P.b 4 11) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 70886729430561 0 1 4 11 5 2 9 8 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbe ebel (P.bs ebfl) (P.bs ebcf) ebcj (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebdg) (P.bs ebad))
theorem cybabefdclihgj (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebdf : P.b 3 5) (ebef : P.b 4 5) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebil : P.b 8 11) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 123938164397601 0 1 4 5 3 2 11 8 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbe ebef (P.bs ebdf) (P.bs ebcd) ebcl (P.bs ebil) (P.bs ebhi) (P.bs ebgh) ebgj (P.bs ebaj))
theorem cybabehdclifgj (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebdh : P.b 3 7) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgj : P.b 6 9) (ebil : P.b 8 11) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 123936827463201 0 1 4 7 3 2 11 8 5 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbe ebeh (P.bs ebdh) (P.bs ebcd) ebcl (P.bs ebil) (P.bs ebfi) ebfg ebgj (P.bs ebaj))
theorem cybabefghilcdj (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebdj : P.b 3 9) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebil : P.b 8 11) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 141525166303521 0 1 4 5 6 7 8 11 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbe ebef ebfg ebgh ebhi ebil (P.bs ebcl) ebcd ebdj (P.bs ebaj))
theorem cybabefghijcdk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebdk : P.b 3 10) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 12676147423521 0 1 4 5 6 7 8 9 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbe ebef ebfg ebgh ebhi ebij (P.bs ebcj) ebcd ebdk (P.bs ebak))
theorem cybabeldchifgj (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebdl : P.b 3 11) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgj : P.b 6 9) (ebhi : P.b 7 8) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 71161074636321 0 1 4 11 3 2 7 8 5 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbe ebel (P.bs ebdl) (P.bs ebcd) ebch ebhi (P.bs ebfi) ebfg ebgj (P.bs ebaj))
theorem cybajghifebdck (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbd : P.b 1 3) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebef : P.b 4 5) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 12254672558721 0 9 6 7 8 5 4 1 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebgj) ebgh ebhi (P.bs ebfi) (P.bs ebef) (P.bs ebbe) ebbd (P.bs ebcd) ebck (P.bs ebak))
theorem cybabfehimcdgj (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbf : P.b 1 5) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebgj : P.b 6 9) (ebhi : P.b 7 8) (ebim : P.b 8 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1971108034418721 0 1 5 4 7 8 12 2 3 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbf (P.bs ebef) ebeh ebhi ebim (P.bs ebcm) ebcd ebdg ebgj (P.bs ebaj))
theorem cybabhefimcdgj (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbh : P.b 1 7) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfi : P.b 5 8) (ebgj : P.b 6 9) (ebim : P.b 8 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1971107499644961 0 1 7 4 5 8 12 2 3 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbh (P.bs ebeh) ebef ebfi ebim (P.bs ebcm) ebcd ebdg ebgj (P.bs ebaj))
theorem cybajbefihgdck (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebbe : P.b 1 4) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 12259855473201 0 9 1 4 5 8 7 6 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebbj) ebbe ebef ebfi (P.bs ebhi) (P.bs ebgh) (P.bs ebdg) (P.bs ebcd) ebck (P.bs ebak))
theorem cybablefimcdgj (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfi : P.b 5 8) (ebgj : P.b 6 9) (ebim : P.b 8 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 2023883252471841 0 1 11 4 5 8 12 2 3 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl (P.bs ebel) ebef ebfi ebim (P.bs ebcm) ebcd ebdg ebgj (P.bs ebaj))
theorem cybabcmihgfelk (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebcm : P.b 2 12) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebim : P.b 8 12) (ebkl : P.b 10 11) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1313939607061281 0 1 2 12 8 7 6 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcm (P.bs ebim) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebel (P.bs ebkl) (P.bs ebak))
theorem cybabcmihgfelj (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcm : P.b 2 12) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebim : P.b 8 12) (ebjl : P.b 9 11) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1302600893399841 0 1 2 12 8 7 6 5 4 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcm (P.bs ebim) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebel (P.bs ebjl) (P.bs ebaj))
theorem cybabcdelhgmij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebel : P.b 4 11) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhl : P.b 7 11) (ebij : P.b 8 9) (ebim : P.b 8 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 2639628784190241 0 1 2 3 4 11 7 6 12 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebel (P.bs ebhl) (P.bs ebgh) ebgm (P.bs ebim) ebij (P.bs ebaj))
theorem cyrbdlemkjhf (erbd : P.r 1 3) (erbf : P.r 1 5) (erdl : P.r 3 11) (erel : P.r 4 11) (erem : P.r 4 12) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1467231704981520 1 3 11 4 12 10 9 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdl (P.rs erel) erem (P.rs erkm) (P.rs erjk) (P.rs erhj) (P.rs erfh) (P.rs erbf))
theorem cybabledcmghij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebel : P.b 4 11) (ebgh : P.b 6 7) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 2023902809445921 0 1 11 4 3 2 12 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl (P.bs ebel) (P.bs ebde) (P.bs ebcd) ebcm (P.bs ebgm) ebgh ebhi ebij (P.bs ebaj))
theorem cybajihdcmgfek (ebaj : P.b 0 9) (ebak : P.b 0 10) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebdh : P.b 3 7) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgm : P.b 6 12) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1982571006809601 0 9 8 7 3 2 12 6 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebij) (P.bs ebhi) (P.bs ebdh) (P.bs ebcd) ebcm (P.bs ebgm) (P.bs ebfg) (P.bs ebef) ebek (P.bs ebak))
theorem cyrbfdjkilgm (erbf : P.r 1 5) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdj : P.r 3 9) (ergl : P.r 6 11) (ergm : P.r 6 12) (erik : P.r 8 10) (eril : P.r 8 11) (erjk : P.r 9 10) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2662218434883600 1 5 3 9 10 8 11 6 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf (P.rs erdf) erdj erjk (P.rs erik) eril (P.rs ergl) ergm (P.rs erbm))
theorem cybablihgfedck (ebab : P.b 0 1) (ebak : P.b 0 10) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebil : P.b 8 11) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 64889816652321 0 1 11 8 7 6 5 4 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl (P.bs ebil) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebck (P.bs ebak))
theorem cybakcdlbhgfem (ebak : P.b 0 10) (ebam : P.b 0 12) (ebbh : P.b 1 7) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebdl : P.b 3 11) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 3186386720670561 0 10 2 3 11 1 7 6 5 4 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebak (P.bs ebck) ebcd ebdl (P.bs ebbl) ebbh (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebem (P.bs ebam))
theorem cyrbfkmjgdil (erbf : P.r 1 5) (erbl : P.r 1 11) (erdg : P.r 3 6) (erdi : P.r 3 8) (erfk : P.r 5 10) (ergj : P.r 6 9) (eril : P.r 8 11) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1287906176036880 1 5 10 12 9 6 3 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf erfk erkm (P.rs erjm) (P.rs ergj) (P.rs erdg) erdi eril (P.rs erbl))
theorem cybabldckefghj (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebdl : P.b 3 11) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhj : P.b 7 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 60132386358561 0 1 11 3 2 10 4 5 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl (P.bs ebdl) (P.bs ebcd) ebck (P.bs ebek) ebef ebfg ebgh ebhj (P.bs ebaj))
theorem cyrbgjmkfdli (erbg : P.r 1 6) (erbi : P.r 1 8) (erdf : P.r 3 5) (erdl : P.r 3 11) (erfk : P.r 5 10) (ergj : P.r 6 9) (eril : P.r 8 11) (erjm : P.r 9 12) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1272379806347280 1 6 9 12 10 5 3 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbg ergj erjm (P.rs erkm) (P.rs erfk) (P.rs erdf) erdl (P.rs eril) (P.rs erbi))
theorem cyrbdhfjkgim (erbd : P.r 1 3) (erbm : P.r 1 12) (erdh : P.r 3 7) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergi : P.r 6 8) (ergk : P.r 6 10) (erim : P.r 8 12) (erjk : P.r 9 10) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2540250744234000 1 3 7 5 9 10 6 8 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdh (P.rs erfh) erfj erjk (P.rs ergk) ergi erim (P.rs erbm))
theorem cybabldckefgij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebdl : P.b 3 11) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgi : P.b 6 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 60172651676961 0 1 11 3 2 10 4 5 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl (P.bs ebdl) (P.bs ebcd) ebck (P.bs ebek) ebef ebfg ebgi ebij (P.bs ebaj))
theorem cybablckedghij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbl : P.b 1 11) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 59075530748961 0 1 11 2 10 4 3 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl (P.bs ebcl) ebck (P.bs ebek) (P.bs ebde) ebdg ebgh ebhi ebij (P.bs ebaj))
theorem cybablekcdghij (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebdg : P.b 3 6) (ebek : P.b 4 10) (ebel : P.b 4 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 59075530618401 0 1 11 4 10 2 3 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl (P.bs ebel) ebek (P.bs ebck) ebcd ebdg ebgh ebhi ebij (P.bs ebaj))
theorem cyradbfhjkml (erad : P.r 0 3) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2418239732719665 0 3 1 5 7 9 10 12 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erad (P.rs erbd) erbf erfh erhj erjk erkm (P.rs erlm) (P.rs eral))
theorem cyrafbdhjkml (eraf : P.r 0 5) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2418239730630705 0 5 1 3 7 9 10 12 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl eraf (P.rs erbf) erbd erdh erhj erjk erkm (P.rs erlm) (P.rs eral))
theorem cyrahbdfjkml (erah : P.r 0 7) (eral : P.r 0 11) (erbd : P.r 1 3) (erbh : P.r 1 7) (erdf : P.r 3 5) (erfj : P.r 5 9) (erjk : P.r 9 10) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2418238928470065 0 7 1 3 5 9 10 12 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erah (P.rs erbh) erbd erdf erfj erjk erkm (P.rs erlm) (P.rs eral))
theorem cyrabdfhjkml (erab : P.r 0 1) (eral : P.r 0 11) (erbd : P.r 1 3) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2418239732723745 0 1 3 5 7 9 10 12 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erab erbd erdf erfh erhj erjk erkm (P.rs erlm) (P.rs eral))
theorem cyrbclmkjhfd (erbc : P.r 1 2) (erbd : P.r 1 3) (ercl : P.r 2 11) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1184588227449360 1 2 11 12 10 9 7 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbc ercl erlm (P.rs erkm) (P.rs erjk) (P.rs erhj) (P.rs erfh) (P.rs erdf) (P.rs erbd))
theorem cyradbmkjhfl (erad : P.r 0 3) (eral : P.r 0 11) (erbd : P.r 1 3) (erbm : P.r 1 12) (erfh : P.r 5 7) (erfl : P.r 5 11) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1290141343686705 0 3 1 12 10 9 7 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl erad (P.rs erbd) erbm (P.rs erkm) (P.rs erjk) (P.rs erhj) (P.rs erfh) erfl (P.rs eral))
theorem cyrafbhjkmdl (eraf : P.r 0 5) (eral : P.r 0 11) (erbf : P.r 1 5) (erbh : P.r 1 7) (erdl : P.r 3 11) (erdm : P.r 3 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2135596254396465 0 5 1 7 9 10 12 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl eraf (P.rs erbf) erbh erhj erjk erkm (P.rs erdm) erdl (P.rs eral))
theorem cybabgdemihclf (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebbg : P.b 1 6) (ebch : P.b 2 7) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebem : P.b 4 12) (ebfl : P.b 5 11) (ebhi : P.b 7 8) (ebim : P.b 8 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1864803995175201 0 1 6 3 4 12 8 7 2 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbg (P.bs ebdg) ebde ebem (P.bs ebim) (P.bs ebhi) (P.bs ebch) ebcl (P.bs ebfl) (P.bs ebaf))
theorem cybabgfemihcld (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbg : P.b 1 6) (ebch : P.b 2 7) (ebcl : P.b 2 11) (ebdl : P.b 3 11) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (ebim : P.b 8 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1864803987863841 0 1 6 5 4 12 8 7 2 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbg (P.bs ebfg) (P.bs ebef) ebem (P.bs ebim) (P.bs ebhi) (P.bs ebch) ebcl (P.bs ebdl) (P.bs ebad))
theorem cyrbdfhjkmle (erbd : P.r 1 3) (erbe : P.r 1 4) (erdf : P.r 3 5) (erel : P.r 4 11) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2118004069965840 1 3 5 7 9 10 12 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj erjk erkm (P.rs erlm) (P.rs erel) (P.rs erbe))
theorem cybabcmgfiheld (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbc : P.b 1 2) (ebcm : P.b 2 12) (ebdl : P.b 3 11) (ebeh : P.b 4 7) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgm : P.b 6 12) (ebhi : P.b 7 8) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 1301854070354721 0 1 2 12 6 5 8 7 4 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcm (P.bs ebgm) (P.bs ebfg) ebfi (P.bs ebhi) (P.bs ebeh) ebel (P.bs ebdl) (P.bs ebad))
theorem cybahbcdefgjim (ebah : P.b 0 7) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbh : P.b 1 7) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgj : P.b 6 9) (ebij : P.b 8 9) (ebim : P.b 8 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 3096886847624241 0 7 1 2 3 4 5 6 9 8 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebah (P.bs ebbh) ebbc ebcd ebde ebef ebfg ebgj (P.bs ebij) ebim (P.bs ebam))
theorem cybajbcdefghim (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbj : P.b 1 9) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebim : P.b 8 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 3096407690335281 0 9 1 2 3 4 5 6 7 8 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebbj) ebbc ebcd ebde ebef ebfg ebgh ebhi ebim (P.bs ebam))
theorem cybablgdckefih (ebab : P.b 0 1) (ebah : P.b 0 7) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfi : P.b 5 8) (ebgl : P.b 6 11) (ebhi : P.b 7 8) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 60519119083041 0 1 11 6 3 2 10 4 5 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl (P.bs ebgl) (P.bs ebdg) (P.bs ebcd) ebck (P.bs ebek) ebef ebfi (P.bs ebhi) (P.bs ebah))
theorem cyrbdfhkmlcj (erbd : P.r 1 3) (erbj : P.r 1 9) (ercj : P.r 2 9) (ercl : P.r 2 11) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhk : P.r 7 10) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1818112272902160 1 3 5 7 10 12 11 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhk erkm (P.rs erlm) (P.rs ercl) ercj (P.rs erbj))
theorem cyrbdhjkmlcf (erbd : P.r 1 3) (erbf : P.r 1 5) (ercf : P.r 2 5) (ercl : P.r 2 11) (erdh : P.r 3 7) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1817768413374480 1 3 7 9 10 12 11 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdh erhj erjk erkm (P.rs erlm) (P.rs ercl) ercf (P.rs erbf))
theorem cyrbdfjkmlch (erbd : P.r 1 3) (erbh : P.r 1 7) (erch : P.r 2 7) (ercl : P.r 2 11) (erdf : P.r 3 5) (erfj : P.r 5 9) (erjk : P.r 9 10) (erkm : P.r 10 12) (erlm : P.r 11 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1817770017695760 1 3 5 9 10 12 11 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfj erjk erkm (P.rs erlm) (P.rs ercl) erch (P.rs erbh))
theorem cyrbdclfhjkm (erbd : P.r 1 3) (erbm : P.r 1 12) (ercd : P.r 2 3) (ercl : P.r 2 11) (erfh : P.r 5 7) (erfl : P.r 5 11) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 2612922279797520 1 3 2 11 5 7 9 10 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd (P.rs ercd) ercl (P.rs erfl) erfh erhj erjk erkm (P.rs erbm))
theorem cyrbfcldmkjh (erbf : P.r 1 5) (erbh : P.r 1 7) (ercf : P.r 2 5) (ercl : P.r 2 11) (erdl : P.r 3 11) (erdm : P.r 3 12) (erhj : P.r 7 9) (erjk : P.r 9 10) (erkm : P.r 10 12) : False :=
  P.nr (fast9 (n:=13) (E:=P.r) 1767467359687440 1 5 2 11 3 12 10 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf (P.rs ercf) ercl (P.rs erdl) erdm (P.rs erkm) (P.rs erjk) (P.rs erhj) (P.rs erbh))
theorem cybafmcbghidek (ebaf : P.b 0 5) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdi : P.b 3 8) (ebek : P.b 4 10) (ebfm : P.b 5 12) (ebgh : P.b 6 7) (ebhi : P.b 7 8) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 856555900277841 0 5 12 2 1 6 7 8 3 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaf ebfm (P.bs ebcm) (P.bs ebbc) ebbg ebgh ebhi (P.bs ebdi) ebde ebek (P.bs ebak))
theorem cybadmcbghifek (ebad : P.b 0 3) (ebak : P.b 0 10) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcm : P.b 2 12) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 856555907589201 0 3 12 2 1 6 7 8 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebad ebdm (P.bs ebcm) (P.bs ebbc) ebbg ebgh ebhi (P.bs ebfi) (P.bs ebef) ebek (P.bs ebak))
theorem cybabdefghimcj (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbd : P.b 1 3) (ebcj : P.b 2 9) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebim : P.b 8 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 2534067049609761 0 1 3 4 5 6 7 8 12 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbd ebde ebef ebfg ebgh ebhi ebim (P.bs ebcm) ebcj (P.bs ebaj))
theorem cybabejihgdcfl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebdg : P.b 3 6) (ebej : P.b 4 9) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 193812138002721 0 1 4 9 8 7 6 3 2 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbe ebej (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebdg) (P.bs ebcd) ebcf ebfl (P.bs ebal))
theorem cybabejihgfcdl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebdl : P.b 3 11) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebij : P.b 8 9) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 193812135913761 0 1 4 9 8 7 6 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbe ebej (P.bs ebij) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebcf) ebcd ebdl (P.bs ebal))
theorem cybabfedghimcj (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbf : P.b 1 5) (ebcj : P.b 2 9) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebim : P.b 8 12) : False :=
  P.nb (fast11 (n:=13) (E:=P.b) 2534067047520801 0 1 5 4 3 6 7 8 12 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbf (P.bs ebef) (P.bs ebde) ebdg ebgh ebhi ebim (P.bs ebcm) ebcj (P.bs ebaj))
end WildCycles.Ring.G10
