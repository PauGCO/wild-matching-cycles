import DeskXI
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Table.Ten
variable (P : Desk 13 9 10 3)
theorem cyrakhjgidfbl (erak : P.r 0 10) (eral : P.r 0 11) (erbf : P.r 1 5) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdi : P.r 3 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erhj : P.r 7 9) (erhk : P.r 7 10) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 178422429020305 0 10 7 9 6 8 3 5 1 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erhk) erhj (P.rs ergj) ergi (P.rs erdi) erdf (P.rs erbf) erbl (P.rs eral))
theorem cyrakgjhbidfl (erak : P.r 0 10) (eral : P.r 0 11) (erbh : P.r 1 7) (erbi : P.r 1 8) (erdf : P.r 3 5) (erdi : P.r 3 8) (erfl : P.r 5 11) (ergj : P.r 6 9) (ergk : P.r 6 10) (erhj : P.r 7 9) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 178427228356705 0 10 6 9 7 1 8 3 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs ergk) ergj (P.rs erhj) (P.rs erbh) erbi (P.rs erdi) erdf erfl (P.rs eral))
theorem cyrakhbidfjgl (erak : P.r 0 10) (eral : P.r 0 11) (erbh : P.r 1 7) (erbi : P.r 1 8) (erdf : P.r 3 5) (erdi : P.r 3 8) (erfj : P.r 5 9) (ergj : P.r 6 9) (ergl : P.r 6 11) (erhk : P.r 7 10) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 178693078016065 0 10 7 1 8 3 5 9 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erhk) (P.rs erbh) erbi (P.rs erdi) erdf erfj (P.rs ergj) ergl (P.rs eral))
theorem cybabcdeflghi (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 123190808757025 0 1 2 3 4 5 11 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfl (P.bs ebgl) ebgh ebhi (P.bs ebai))
theorem fork6_11 (l : P.r 6 11 → False) (r : P.b 6 11 → False) : False :=
  (P.casesAt 6 11 (by decide) (by decide) (by decide)).elim l r
theorem fork5_11 (l : P.r 5 11 → False) (r : P.b 5 11 → False) : False :=
  (P.casesAt 5 11 (by decide) (by decide) (by decide)).elim l r
theorem cybabhigfedcj (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbh : P.b 1 7) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgi : P.b 6 8) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 705270614305 0 1 7 8 6 5 4 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbh ebhi (P.bs ebgi) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcj (P.bs ebaj))
theorem fork1_7 (l : P.r 1 7 → False) (r : P.b 1 7 → False) : False :=
  (P.casesAt 1 7 (by decide) (by decide) (by decide)).elim l r
theorem fork6_8 (l : P.r 6 8 → False) (r : P.b 6 8 → False) : False :=
  (P.casesAt 6 8 (by decide) (by decide) (by decide)).elim l r
theorem cyrakfdbigjhl (erak : P.r 0 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbi : P.r 1 8) (erdf : P.r 3 5) (erfk : P.r 5 10) (ergi : P.r 6 8) (ergj : P.r 6 9) (erhj : P.r 7 9) (erhl : P.r 7 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 178698945839185 0 10 5 3 1 8 6 9 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erfk) (P.rs erdf) (P.rs erbd) erbi (P.rs ergi) ergj (P.rs erhj) erhl (P.rs eral))
theorem cyrakgjhbfdil (erak : P.r 0 10) (eral : P.r 0 11) (erbf : P.r 1 5) (erbh : P.r 1 7) (erdf : P.r 3 5) (erdi : P.r 3 8) (ergj : P.r 6 9) (ergk : P.r 6 10) (erhj : P.r 7 9) (eril : P.r 8 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 178435816194145 0 10 6 9 7 1 5 3 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs ergk) ergj (P.rs erhj) (P.rs erbh) erbf (P.rs erdf) erdi eril (P.rs eral))
theorem cybabligfedcj (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgi : P.b 6 8) (ebil : P.b 8 11) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 53481023441185 0 1 11 8 6 5 4 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl (P.bs ebil) (P.bs ebgi) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcj (P.bs ebaj))
theorem fork8_11 (l : P.r 8 11 → False) (r : P.b 8 11 → False) : False :=
  (P.casesAt 8 11 (by decide) (by decide) (by decide)).elim l r
theorem cybablhgfedcj (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhl : P.b 7 11) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 53464917313825 0 1 11 7 6 5 4 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl (P.bs ebhl) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcj (P.bs ebaj))
theorem fork7_11 (l : P.r 7 11 → False) (r : P.b 7 11 → False) : False :=
  (P.casesAt 7 11 (by decide) (by decide) (by decide)).elim l r
theorem fork1_11 (l : P.r 1 11 → False) (r : P.b 1 11 → False) : False :=
  (P.casesAt 1 11 (by decide) (by decide) (by decide)).elim l r
theorem cyrbfdlckhjgi (erbf : P.r 1 5) (erbi : P.r 1 8) (erck : P.r 2 10) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdl : P.r 3 11) (ergi : P.r 6 8) (ergj : P.r 6 9) (erhj : P.r 7 9) (erhk : P.r 7 10) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 77560551585040 1 5 3 11 2 10 7 9 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf (P.rs erdf) erdl (P.rs ercl) erck (P.rs erhk) erhj (P.rs ergj) ergi (P.rs erbi))
theorem cyrbfdilckgjh (erbf : P.r 1 5) (erbh : P.r 1 7) (erck : P.r 2 10) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdi : P.r 3 8) (ergj : P.r 6 9) (ergk : P.r 6 10) (erhj : P.r 7 9) (eril : P.r 8 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 96295987459600 1 5 3 8 11 2 10 6 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf (P.rs erdf) erdi eril (P.rs ercl) erck (P.rs ergk) ergj (P.rs erhj) (P.rs erbh))
theorem cyrbdflekhjgi (erbd : P.r 1 3) (erbi : P.r 1 8) (erdf : P.r 3 5) (erek : P.r 4 10) (erel : P.r 4 11) (erfl : P.r 5 11) (ergi : P.r 6 8) (ergj : P.r 6 9) (erhj : P.r 7 9) (erhk : P.r 7 10) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 77560552955920 1 3 5 11 4 10 7 9 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfl (P.rs erel) erek (P.rs erhk) erhj (P.rs ergj) ergi (P.rs erbi))
theorem cyrbfdilekgjh (erbf : P.r 1 5) (erbh : P.r 1 7) (erdf : P.r 3 5) (erdi : P.r 3 8) (erek : P.r 4 10) (erel : P.r 4 11) (ergj : P.r 6 9) (ergk : P.r 6 10) (erhj : P.r 7 9) (eril : P.r 8 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 96295987851280 1 5 3 8 11 4 10 6 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf (P.rs erdf) erdi eril (P.rs erel) erek (P.rs ergk) ergj (P.rs erhj) (P.rs erbh))
theorem cyrbdfjglhkci (erbd : P.r 1 3) (erbi : P.r 1 8) (erci : P.r 2 8) (erck : P.r 2 10) (erdf : P.r 3 5) (erfj : P.r 5 9) (ergj : P.r 6 9) (ergl : P.r 6 11) (erhk : P.r 7 10) (erhl : P.r 7 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 114669002959120 1 3 5 9 6 11 7 10 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfj (P.rs ergj) ergl (P.rs erhl) erhk (P.rs erck) erci (P.rs erbi))
theorem cyrbfdilhkegj (erbf : P.r 1 5) (erbj : P.r 1 9) (erdf : P.r 3 5) (erdi : P.r 3 8) (ereg : P.r 4 6) (erek : P.r 4 10) (ergj : P.r 6 9) (erhk : P.r 7 10) (erhl : P.r 7 11) (eril : P.r 8 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 96363650494480 1 5 3 8 11 7 10 4 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf (P.rs erdf) erdi eril (P.rs erhl) erhk (P.rs erek) ereg ergj (P.rs erbj))
theorem cyrafbdijglhk (eraf : P.r 0 5) (erak : P.r 0 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdi : P.r 3 8) (ergj : P.r 6 9) (ergl : P.r 6 11) (erhk : P.r 7 10) (erhl : P.r 7 11) (erij : P.r 8 9) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 152168931803185 0 5 1 3 8 9 6 11 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eraf (P.rs erbf) erbd erdi erij (P.rs ergj) ergl (P.rs erhl) erhk (P.rs erak))
theorem cyrbekhlgjidf (erbe : P.r 1 4) (erbf : P.r 1 5) (erdf : P.r 3 5) (erdi : P.r 3 8) (erek : P.r 4 10) (ergj : P.r 6 9) (ergl : P.r 6 11) (erhk : P.r 7 10) (erhl : P.r 7 11) (erij : P.r 8 9) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 91776046239760 1 4 10 7 11 6 9 8 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbe erek (P.rs erhk) erhl (P.rs ergl) ergj (P.rs erij) (P.rs erdi) erdf (P.rs erbf))
theorem cyradfbijglhk (erad : P.r 0 3) (erak : P.r 0 10) (erbf : P.r 1 5) (erbi : P.r 1 8) (erdf : P.r 3 5) (ergj : P.r 6 9) (ergl : P.r 6 11) (erhk : P.r 7 10) (erhl : P.r 7 11) (erij : P.r 8 9) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 152168932843585 0 3 5 1 8 9 6 11 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erad erdf (P.rs erbf) erbi erij (P.rs ergj) ergl (P.rs erhl) erhk (P.rs erak))
theorem cyrakhlgjfdbm (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbm : P.r 1 12) (erdf : P.r 3 5) (erfj : P.r 5 9) (ergj : P.r 6 9) (ergl : P.r 6 11) (erhk : P.r 7 10) (erhl : P.r 7 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 2887730747965585 0 10 7 11 6 9 5 3 1 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erhk) erhl (P.rs ergl) ergj (P.rs erfj) (P.rs erdf) (P.rs erbd) erbm (P.rs eram))
theorem cyrakhlgjfbdm (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdm : P.r 3 12) (erfj : P.r 5 9) (ergj : P.r 6 9) (ergl : P.r 6 11) (erhk : P.r 7 10) (erhl : P.r 7 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 2887730747969665 0 10 7 11 6 9 5 1 3 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erhk) erhl (P.rs ergl) ergj (P.rs erfj) (P.rs erbf) erbd erdm (P.rs eram))
theorem cybadmbcihgef (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebci : P.b 2 8) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebeg : P.b 4 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 844452724286785 0 3 12 1 2 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebad ebdm (P.bs ebbm) ebbc ebci (P.bs ebhi) (P.bs ebgh) (P.bs ebeg) ebef (P.bs ebaf))
theorem fork3_12 (l : P.r 3 12 → False) (r : P.b 3 12 → False) : False :=
  (P.casesAt 3 12 (by decide) (by decide) (by decide)).elim l r
theorem fork1_12 (l : P.r 1 12 → False) (r : P.b 1 12 → False) : False :=
  (P.casesAt 1 12 (by decide) (by decide) (by decide)).elim l r
theorem cyrbilhkgjfdm (erbi : P.r 1 8) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdm : P.r 3 12) (erfj : P.r 5 9) (ergj : P.r 6 9) (ergk : P.r 6 10) (erhk : P.r 7 10) (erhl : P.r 7 11) (eril : P.r 8 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 2873514692481040 1 8 11 7 10 6 9 5 3 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbi eril (P.rs erhl) erhk (P.rs ergk) ergj (P.rs erfj) (P.rs erdf) erdm (P.rs erbm))
theorem cybaihgfebcdm (ebai : P.b 0 8) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 2814759235131505 0 8 7 6 5 4 1 2 3 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebai (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebbe) ebbc ebcd ebdm (P.bs ebam))
theorem cybaihgfedcbm (ebai : P.b 0 8) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 2814759235123345 0 8 7 6 5 4 3 2 1 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebai (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) (P.bs ebbc) ebbm (P.bs ebam))
theorem fork0_12 (l : P.r 0 12 → False) (r : P.b 0 12 → False) : False :=
  (P.casesAt 0 12 (by decide) (by decide) (by decide)).elim l r
theorem fork0_3 (l : P.r 0 3 → False) (r : P.b 0 3 → False) : False :=
  (P.casesAt 0 3 (by decide) (by decide) (by decide)).elim l r
theorem fork1_4 (l : P.r 1 4 → False) (r : P.b 1 4 → False) : False :=
  (P.casesAt 1 4 (by decide) (by decide) (by decide)).elim l r
theorem fork0_5 (l : P.r 0 5 → False) (r : P.b 0 5 → False) : False :=
  (P.casesAt 0 5 (by decide) (by decide) (by decide)).elim l r
theorem fork4_6 (l : P.r 4 6 → False) (r : P.b 4 6 → False) : False :=
  (P.casesAt 4 6 (by decide) (by decide) (by decide)).elim l r
theorem fork2_8 (l : P.r 2 8 → False) (r : P.b 2 8 → False) : False :=
  (P.casesAt 2 8 (by decide) (by decide) (by decide)).elim l r
theorem deg11_0247 (ebal : P.b 0 11) (ebcl : P.b 2 11) (ebel : P.b 4 11) (ebhl : P.b 7 11) : False :=
  forbid4 P 11 0 2 4 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebal) (P.bs ebcl) (P.bs ebel) (P.bs ebhl)
theorem deg11_0246 (ebal : P.b 0 11) (ebcl : P.b 2 11) (ebel : P.b 4 11) (ebgl : P.b 6 11) : False :=
  forbid4 P 11 0 2 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebal) (P.bs ebcl) (P.bs ebel) (P.bs ebgl)
theorem fork4_11 (l : P.r 4 11 → False) (r : P.b 4 11 → False) : False :=
  (P.casesAt 4 11 (by decide) (by decide) (by decide)).elim l r
theorem cybaihgflcdej (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 106249779250945 0 8 7 6 5 11 2 3 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebai (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) ebfl (P.bs ebcl) ebcd ebde ebej (P.bs ebaj))
theorem fork2_11 (l : P.r 2 11 → False) (r : P.b 2 11 → False) : False :=
  (P.casesAt 2 11 (by decide) (by decide) (by decide)).elim l r
theorem cybabcdefghil (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebil : P.b 8 11) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 175962786710305 0 1 2 3 4 5 6 7 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgh ebhi ebil (P.bs ebal))
theorem cybaihgfejcdl (ebai : P.b 0 8) (ebal : P.b 0 11) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebdl : P.b 3 11) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 176412364806145 0 8 7 6 5 4 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebai (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebej (P.bs ebcj) ebcd ebdl (P.bs ebal))
theorem fork3_11 (l : P.r 3 11 → False) (r : P.b 3 11 → False) : False :=
  (P.casesAt 3 11 (by decide) (by decide) (by decide)).elim l r
theorem fork0_11 (l : P.r 0 11 → False) (r : P.b 0 11 → False) : False :=
  (P.casesAt 0 11 (by decide) (by decide) (by decide)).elim l r
theorem cyrakgjhfdibl (erak : P.r 0 10) (eral : P.r 0 11) (erbi : P.r 1 8) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdi : P.r 3 8) (erfh : P.r 5 7) (ergj : P.r 6 9) (ergk : P.r 6 10) (erhj : P.r 7 9) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 178431520174225 0 10 6 9 7 5 3 8 1 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs ergk) ergj (P.rs erhj) (P.rs erfh) (P.rs erdf) erdi (P.rs erbi) erbl (P.rs eral))
theorem cyrakgbidfjhl (erak : P.r 0 10) (eral : P.r 0 11) (erbg : P.r 1 6) (erbi : P.r 1 8) (erdf : P.r 3 5) (erdi : P.r 3 8) (erfj : P.r 5 9) (ergk : P.r 6 10) (erhj : P.r 7 9) (erhl : P.r 7 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 178694587965505 0 10 6 1 8 3 5 9 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs ergk) (P.rs erbg) erbi (P.rs erdi) erdf erfj (P.rs erhj) erhl (P.rs eral))
theorem cyrakeibdfjgl (erak : P.r 0 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbi : P.r 1 8) (erdf : P.r 3 5) (erei : P.r 4 8) (erek : P.r 4 10) (erfj : P.r 5 9) (ergj : P.r 6 9) (ergl : P.r 6 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 178687977939025 0 10 4 8 1 3 5 9 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erek) erei (P.rs erbi) erbd erdf erfj (P.rs ergj) ergl (P.rs eral))
theorem cyrakidfbhjgl (erak : P.r 0 10) (eral : P.r 0 11) (erbf : P.r 1 5) (erbh : P.r 1 7) (erdf : P.r 3 5) (erdi : P.r 3 8) (ergj : P.r 6 9) (ergl : P.r 6 11) (erhj : P.r 7 9) (erik : P.r 8 10) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 178685559717985 0 10 8 3 5 1 7 9 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erik) (P.rs erdi) erdf (P.rs erbf) erbh erhj (P.rs ergj) ergl (P.rs eral))
theorem cyrakgifbdhjl (erak : P.r 0 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erhj : P.r 7 9) (erjl : P.r 9 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 178758741946465 0 10 6 8 5 1 3 7 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs ergk) ergi (P.rs erfi) (P.rs erbf) erbd erdh erhj erjl (P.rs eral))
theorem cyrakcgbdfijl (erak : P.r 0 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbg : P.r 1 6) (ercg : P.r 2 6) (erck : P.r 2 10) (erdf : P.r 3 5) (erfi : P.r 5 8) (erij : P.r 8 9) (erjl : P.r 9 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 178773793203025 0 10 2 6 1 3 5 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erck) ercg (P.rs erbg) erbd erdf erfi erij erjl (P.rs eral))
theorem cyrakegbdfijl (erak : P.r 0 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbg : P.r 1 6) (erdf : P.r 3 5) (ereg : P.r 4 6) (erek : P.r 4 10) (erfi : P.r 5 8) (erij : P.r 8 9) (erjl : P.r 9 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 178773793398865 0 10 4 6 1 3 5 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erek) ereg (P.rs erbg) erbd erdf erfi erij erjl (P.rs eral))
theorem cyrakcfbdgijl (erak : P.r 0 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (ercf : P.r 2 5) (erck : P.r 2 10) (erdg : P.r 3 6) (ergi : P.r 6 8) (erij : P.r 8 9) (erjl : P.r 9 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 178773840388945 0 10 2 5 1 3 6 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erck) ercf (P.rs erbf) erbd erdg ergi erij erjl (P.rs eral))
theorem cyrakebdfigjl (erak : P.r 0 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbe : P.r 1 4) (erdf : P.r 3 5) (erek : P.r 4 10) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erjl : P.r 9 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 178769564487745 0 10 4 1 3 5 8 6 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erek) (P.rs erbe) erbd erdf erfi (P.rs ergi) ergj erjl (P.rs eral))
theorem cyrakclgifdbm (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbm : P.r 1 12) (erck : P.r 2 10) (ercl : P.r 2 11) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergl : P.r 6 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 2887343395603345 0 10 2 11 6 8 5 3 1 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erck) ercl (P.rs ergl) ergi (P.rs erfi) (P.rs erdf) (P.rs erbd) erbm (P.rs eram))
theorem cyralgifdbkcm (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbk : P.r 1 10) (erck : P.r 2 10) (ercm : P.r 2 12) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergl : P.r 6 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 2858747467688305 0 11 6 8 5 3 1 10 2 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eral (P.rs ergl) ergi (P.rs erfi) (P.rs erdf) (P.rs erbd) erbk (P.rs erck) ercm (P.rs eram))
theorem cybabmcdefghi (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 844470437696545 0 1 12 2 3 4 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbm (P.bs ebcm) ebcd ebde ebef ebfg ebgh ebhi (P.bs ebai))
theorem fork2_12 (l : P.r 2 12 → False) (r : P.b 2 12 → False) : False :=
  (P.casesAt 2 12 (by decide) (by decide) (by decide)).elim l r
theorem cyrakbmdfigjl (erak : P.r 0 10) (eral : P.r 0 11) (erbk : P.r 1 10) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdm : P.r 3 12) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erjl : P.r 9 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 1304669471133745 0 10 1 12 3 5 8 6 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erbk) erbm (P.rs erdm) erdf erfi (P.rs ergi) ergj erjl (P.rs eral))
theorem cyrakljgifdbm (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbm : P.r 1 12) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erjl : P.r 9 11) (erkl : P.r 10 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 2870026087465105 0 10 11 9 6 8 5 3 1 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak erkl (P.rs erjl) (P.rs ergj) ergi (P.rs erfi) (P.rs erdf) (P.rs erbd) erbm (P.rs eram))
theorem cyralbdfigkcm (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbl : P.r 1 11) (erck : P.r 2 10) (ercm : P.r 2 12) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 2858756124723505 0 11 1 3 5 8 6 10 2 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eral (P.rs erbl) erbd erdf erfi (P.rs ergi) ergk (P.rs erck) ercm (P.rs eram))
theorem cybabmcdhfgei (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebdh : P.b 3 7) (ebeg : P.b 4 6) (ebei : P.b 4 8) (ebfg : P.b 5 6) (ebfh : P.b 5 7) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 844469632586785 0 1 12 2 3 7 5 6 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbm (P.bs ebcm) ebcd ebdh (P.bs ebfh) ebfg (P.bs ebeg) ebei (P.bs ebai))
theorem cybabeihgfcdm (ebab : P.b 0 1) (ebam : P.b 0 12) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebdm : P.b 3 12) (ebei : P.b 4 8) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 2814768397391905 0 1 4 8 7 6 5 2 3 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbe ebei (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebcf) ebcd ebdm (P.bs ebam))
theorem cybaiegfhdcbm (ebai : P.b 0 8) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebdh : P.b 3 7) (ebeg : P.b 4 6) (ebei : P.b 4 8) (ebfg : P.b 5 6) (ebfh : P.b 5 7) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 2814760040233105 0 8 4 6 5 7 3 2 1 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebai (P.bs ebei) ebeg (P.bs ebfg) ebfh (P.bs ebdh) (P.bs ebcd) (P.bs ebbc) ebbm (P.bs ebam))
theorem cybabhklcgfei (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbh : P.b 1 7) (ebcg : P.b 2 6) (ebcl : P.b 2 11) (ebef : P.b 4 5) (ebei : P.b 4 8) (ebfg : P.b 5 6) (ebhk : P.b 7 10) (ebkl : P.b 10 11) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 92402858133025 0 1 7 10 11 2 6 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbh ebhk ebkl (P.bs ebcl) ebcg (P.bs ebfg) (P.bs ebef) ebei (P.bs ebai))
theorem fork10_11 (l : P.r 10 11 → False) (r : P.b 10 11 → False) : False :=
  (P.casesAt 10 11 (by decide) (by decide) (by decide)).elim l r
theorem fork2_5 (l : P.r 2 5 → False) (r : P.b 2 5 → False) : False :=
  (P.casesAt 2 5 (by decide) (by decide) (by decide)).elim l r
theorem cybabhiefgdcj (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbh : P.b 1 7) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebei : P.b 4 8) (ebfg : P.b 5 6) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 705304037665 0 1 7 8 4 5 6 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbh ebhi (P.bs ebei) ebef ebfg (P.bs ebdg) (P.bs ebcd) ebcj (P.bs ebaj))
theorem fork3_6 (l : P.r 3 6 → False) (r : P.b 3 6 → False) : False :=
  (P.casesAt 3 6 (by decide) (by decide) (by decide)).elim l r
theorem fork2_6 (l : P.r 2 6 → False) (r : P.b 2 6 → False) : False :=
  (P.casesAt 2 6 (by decide) (by decide) (by decide)).elim l r
theorem fork3_7 (l : P.r 3 7 → False) (r : P.b 3 7 → False) : False :=
  (P.casesAt 3 7 (by decide) (by decide) (by decide)).elim l r
theorem cybaifghbcdej (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbh : P.b 1 7) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 697197758305 0 8 5 6 7 1 2 3 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebai (P.bs ebfi) ebfg ebgh (P.bs ebbh) ebbc ebcd ebde ebej (P.bs ebaj))
theorem fork5_8 (l : P.r 5 8 → False) (r : P.b 5 8 → False) : False :=
  (P.casesAt 5 8 (by decide) (by decide) (by decide)).elim l r
theorem fork4_8 (l : P.r 4 8 → False) (r : P.b 4 8 → False) : False :=
  (P.casesAt 4 8 (by decide) (by decide) (by decide)).elim l r
theorem cybabcdefghlj (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhl : P.b 7 11) (ebjl : P.b 9 11) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 159019140727585 0 1 2 3 4 5 6 7 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgh ebhl (P.bs ebjl) (P.bs ebaj))
theorem fork9_11 (l : P.r 9 11 → False) (r : P.b 9 11 → False) : False :=
  (P.casesAt 9 11 (by decide) (by decide) (by decide)).elim l r
theorem cybabcdefglhi (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebhl : P.b 7 11) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 140782978024225 0 1 2 3 4 5 6 11 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgl (P.bs ebhl) ebhi (P.bs ebai))
theorem cybaihfgbcdej (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfh : P.b 5 7) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 696678713185 0 8 7 5 6 1 2 3 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebai (P.bs ebhi) (P.bs ebfh) ebfg (P.bs ebbg) ebbc ebcd ebde ebej (P.bs ebaj))
theorem fork1_6 (l : P.r 1 6 → False) (r : P.b 1 6 → False) : False :=
  (P.casesAt 1 6 (by decide) (by decide) (by decide)).elim l r
theorem fork5_7 (l : P.r 5 7 → False) (r : P.b 5 7 → False) : False :=
  (P.casesAt 5 7 (by decide) (by decide) (by decide)).elim l r
theorem cybaihglbcdej (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebej : P.b 4 9) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 88657587963745 0 8 7 6 11 1 2 3 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebai (P.bs ebhi) (P.bs ebgh) ebgl (P.bs ebbl) ebbc ebcd ebde ebej (P.bs ebaj))
theorem cyrbdfigjlcke (erbd : P.r 1 3) (erbe : P.r 1 4) (erck : P.r 2 10) (ercl : P.r 2 11) (erdf : P.r 3 5) (erek : P.r 4 10) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erjl : P.r 9 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 133470491387920 1 3 5 8 6 9 11 2 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfi (P.rs ergi) ergj erjl (P.rs ercl) erck (P.rs erek) (P.rs erbe))
theorem cyrakgifdblcm (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbl : P.r 1 11) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 2957703514188145 0 10 6 8 5 3 1 11 2 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs ergk) ergi (P.rs erfi) (P.rs erdf) (P.rs erbd) erbl (P.rs ercl) ercm (P.rs eram))
theorem cyrbkcljgifdm (erbk : P.r 1 10) (erbm : P.r 1 12) (erck : P.r 2 10) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdm : P.r 3 12) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erjl : P.r 9 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 2887691305784080 1 10 2 11 9 6 8 5 3 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbk (P.rs erck) ercl (P.rs erjl) (P.rs ergj) ergi (P.rs erfi) (P.rs erdf) erdm (P.rs erbm))
theorem cyrbdfigjkcel (erbd : P.r 1 3) (erbl : P.r 1 11) (erce : P.r 2 4) (erck : P.r 2 10) (erdf : P.r 3 5) (erel : P.r 4 11) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erjk : P.r 9 10) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 184048026200080 1 3 5 8 6 9 10 2 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfi (P.rs ergi) ergj erjk (P.rs erck) erce erel (P.rs erbl))
theorem cyrakljgifbdm (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdm : P.r 3 12) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erjl : P.r 9 11) (erkl : P.r 10 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 2870026087469185 0 10 11 9 6 8 5 1 3 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak erkl (P.rs erjl) (P.rs ergj) ergi (P.rs erfi) (P.rs erbf) erbd erdm (P.rs eram))
theorem cybabmdcefghi (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebce : P.b 2 4) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 844470437692705 0 1 12 3 2 4 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbm (P.bs ebdm) (P.bs ebcd) ebce ebef ebfg ebgh ebhi (P.bs ebai))
theorem cyrbkeljgifdm (erbk : P.r 1 10) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdm : P.r 3 12) (erek : P.r 4 10) (erel : P.r 4 11) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erjl : P.r 9 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 2887691305979920 1 10 4 11 9 6 8 5 3 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbk (P.rs erek) erel (P.rs erjl) (P.rs ergj) ergi (P.rs erfi) (P.rs erdf) erdm (P.rs erbm))
theorem cybajefghbcdm (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbh : P.b 1 7) (ebcd : P.b 2 3) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 2814888904988785 0 9 4 5 6 7 1 2 3 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebej) ebef ebfg ebgh (P.bs ebbh) ebbc ebcd ebdm (P.bs ebam))
theorem fork2_4 (l : P.r 2 4 → False) (r : P.b 2 4 → False) : False :=
  (P.casesAt 2 4 (by decide) (by decide) (by decide)).elim l r
theorem cyrbdfjhlgkci (erbd : P.r 1 3) (erbi : P.r 1 8) (erci : P.r 2 8) (erck : P.r 2 10) (erdf : P.r 3 5) (erfj : P.r 5 9) (ergk : P.r 6 10) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhl : P.r 7 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 114668499642640 1 3 5 9 7 11 6 10 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfj (P.rs erhj) erhl (P.rs ergl) ergk (P.rs erck) erci (P.rs erbi))
theorem cyrbfdikegjhl (erbf : P.r 1 5) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdi : P.r 3 8) (ereg : P.r 4 6) (erek : P.r 4 10) (ergj : P.r 6 9) (erhj : P.r 7 9) (erhl : P.r 7 11) (erik : P.r 8 10) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 181988890128400 1 5 3 8 10 4 6 9 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf (P.rs erdf) erdi erik (P.rs erek) ereg ergj (P.rs erhj) erhl (P.rs erbl))
theorem cyrafbdijhlgk (eraf : P.r 0 5) (erak : P.r 0 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdi : P.r 3 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhl : P.r 7 11) (erij : P.r 8 9) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 152168428486705 0 5 1 3 8 9 7 11 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eraf (P.rs erbf) erbd erdi erij (P.rs erhj) erhl (P.rs ergl) ergk (P.rs erak))
theorem cyrbekglhjidf (erbe : P.r 1 4) (erbf : P.r 1 5) (erdf : P.r 3 5) (erdi : P.r 3 8) (erek : P.r 4 10) (ergk : P.r 6 10) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhl : P.r 7 11) (erij : P.r 8 9) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 91776549556240 1 4 10 6 11 7 9 8 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbe erek (P.rs ergk) ergl (P.rs erhl) erhj (P.rs erij) (P.rs erdi) erdf (P.rs erbf))
theorem cyradfbijhlgk (erad : P.r 0 3) (erak : P.r 0 10) (erbf : P.r 1 5) (erbi : P.r 1 8) (erdf : P.r 3 5) (ergk : P.r 6 10) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhl : P.r 7 11) (erij : P.r 8 9) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 152168429527105 0 3 5 1 8 9 7 11 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erad erdf (P.rs erbf) erbi erij (P.rs erhj) erhl (P.rs ergl) ergk (P.rs erak))
theorem cyrakilgjfdbm (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbm : P.r 1 12) (erdf : P.r 3 5) (erfj : P.r 5 9) (ergj : P.r 6 9) (ergl : P.r 6 11) (erik : P.r 8 10) (eril : P.r 8 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 2887742827561105 0 10 8 11 6 9 5 3 1 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erik) eril (P.rs ergl) ergj (P.rs erfj) (P.rs erdf) (P.rs erbd) erbm (P.rs eram))
theorem cyrakilgjfbdm (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdm : P.r 3 12) (erfj : P.r 5 9) (ergj : P.r 6 9) (ergl : P.r 6 11) (erik : P.r 8 10) (eril : P.r 8 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 2887742827565185 0 10 8 11 6 9 5 1 3 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erik) eril (P.rs ergl) ergj (P.rs erfj) (P.rs erbf) erbd erdm (P.rs eram))
theorem cyrbikglhjfdm (erbi : P.r 1 8) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdm : P.r 3 12) (erfj : P.r 5 9) (ergk : P.r 6 10) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhl : P.r 7 11) (erik : P.r 8 10) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 2906500544630800 1 8 10 6 11 7 9 5 3 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbi erik (P.rs ergk) ergl (P.rs erhl) erhj (P.rs erfj) (P.rs erdf) erdm (P.rs erbm))
theorem cybabcdefghkl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhk : P.b 7 10) (ebkl : P.b 10 11) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 185819736654625 0 1 2 3 4 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgh ebhk ebkl (P.bs ebal))
theorem cybaihgfedcjl (ebai : P.b 0 8) (ebal : P.b 0 11) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebjl : P.b 9 11) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 176549803751425 0 8 7 6 5 4 3 2 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebai (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcj ebjl (P.bs ebal))
theorem cybaihgfedcbl (ebai : P.b 0 8) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 175931328460945 0 8 7 6 5 4 3 2 1 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebai (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) (P.bs ebbc) ebbl (P.bs ebal))
theorem cybabcdefghkj (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhk : P.b 7 10) (ebjk : P.b 9 10) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 10585070977825 0 1 2 3 4 5 6 7 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgh ebhk (P.bs ebjk) (P.bs ebaj))
theorem fork9_10 (l : P.r 9 10 → False) (r : P.b 9 10 → False) : False :=
  (P.casesAt 9 10 (by decide) (by decide) (by decide)).elim l r
theorem cybabcdefghki (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhk : P.b 7 10) (ebik : P.b 8 10) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 9940825883425 0 1 2 3 4 5 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgh ebhk (P.bs ebik) (P.bs ebai))
theorem fork8_10 (l : P.r 8 10 → False) (r : P.b 8 10 → False) : False :=
  (P.casesAt 8 10 (by decide) (by decide) (by decide)).elim l r
theorem fork7_10 (l : P.r 7 10 → False) (r : P.b 7 10 → False) : False :=
  (P.casesAt 7 10 (by decide) (by decide) (by decide)).elim l r
theorem cyrakeibdfjhl (erak : P.r 0 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbi : P.r 1 8) (erdf : P.r 3 5) (erei : P.r 4 8) (erek : P.r 4 10) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhl : P.r 7 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 178690242863185 0 10 4 8 1 3 5 9 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erek) erei (P.rs erbi) erbd erdf erfj (P.rs erhj) erhl (P.rs eral))
theorem cyrakchbdijfl (erak : P.r 0 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbh : P.r 1 7) (erch : P.r 2 7) (erck : P.r 2 10) (erdi : P.r 3 8) (erfj : P.r 5 9) (erfl : P.r 5 11) (erij : P.r 8 9) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 178701787489105 0 10 2 7 1 3 8 9 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erck) erch (P.rs erbh) erbd erdi erij (P.rs erfj) erfl (P.rs eral))
theorem cyrakehbdfjil (erak : P.r 0 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbh : P.r 1 7) (erdf : P.r 3 5) (ereh : P.r 4 7) (erek : P.r 4 10) (erfj : P.r 5 9) (erij : P.r 8 9) (eril : P.r 8 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 178710375522385 0 10 4 7 1 3 5 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erek) ereh (P.rs erbh) erbd erdf erfj (P.rs erij) eril (P.rs eral))
theorem cyrakhdfbgjil (erak : P.r 0 10) (eral : P.r 0 11) (erbf : P.r 1 5) (erbg : P.r 1 6) (erdf : P.r 3 5) (erdh : P.r 3 7) (ergj : P.r 6 9) (erhk : P.r 7 10) (erij : P.r 8 9) (eril : P.r 8 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 178710222225505 0 10 7 3 5 1 6 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erhk) (P.rs erdh) erdf (P.rs erbf) erbg ergj (P.rs erij) eril (P.rs eral))
theorem cyrakhfbdgjil (erak : P.r 0 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdg : P.r 3 6) (erfh : P.r 5 7) (ergj : P.r 6 9) (erhk : P.r 7 10) (erij : P.r 8 9) (eril : P.r 8 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 178710221185105 0 10 7 5 1 3 6 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erhk) (P.rs erfh) (P.rs erbf) erbd erdg ergj (P.rs erij) eril (P.rs eral))
theorem cyrakcfbdhjil (erak : P.r 0 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (ercf : P.r 2 5) (erck : P.r 2 10) (erdh : P.r 3 7) (erhj : P.r 7 9) (erij : P.r 8 9) (eril : P.r 8 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 178711177487185 0 10 2 5 1 3 7 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erck) ercf (P.rs erbf) erbd erdh erhj (P.rs erij) eril (P.rs eral))
theorem cyrakebdfhjil (erak : P.r 0 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbe : P.r 1 4) (erdf : P.r 3 5) (erek : P.r 4 10) (erfh : P.r 5 7) (erhj : P.r 7 9) (erij : P.r 8 9) (eril : P.r 8 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 178711179776065 0 10 4 1 3 5 7 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erek) (P.rs erbe) erbd erdf erfh erhj (P.rs erij) eril (P.rs eral))
theorem cyrahbdfijlck (erah : P.r 0 7) (erak : P.r 0 10) (erbd : P.r 1 3) (erbh : P.r 1 7) (erck : P.r 2 10) (ercl : P.r 2 11) (erdf : P.r 3 5) (erfi : P.r 5 8) (erij : P.r 8 9) (erjl : P.r 9 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 152239952906545 0 7 1 3 5 8 9 11 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erah (P.rs erbh) erbd erdf erfi erij erjl (P.rs ercl) erck (P.rs erak))
theorem cyrakcljhfdbm (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbm : P.r 1 12) (erck : P.r 2 10) (ercl : P.r 2 11) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 2887662749909905 0 10 2 11 9 7 5 3 1 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erck) ercl (P.rs erjl) (P.rs erhj) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbm (P.rs eram))
theorem cyraljhfdbkcm (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbk : P.r 1 10) (erck : P.r 2 10) (ercm : P.r 2 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 2858937469659505 0 11 9 7 5 3 1 10 2 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eral (P.rs erjl) (P.rs erhj) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbk (P.rs erck) ercm (P.rs eram))
theorem cybabmcdefgih (ebab : P.b 0 1) (ebah : P.b 0 7) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgi : P.b 6 8) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 844466411164705 0 1 12 2 3 4 5 6 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbm (P.bs ebcm) ebcd ebde ebef ebfg ebgi (P.bs ebhi) (P.bs ebah))
theorem cyrakibmdfhjl (erak : P.r 0 10) (eral : P.r 0 11) (erbi : P.r 1 8) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdm : P.r 3 12) (erfh : P.r 5 7) (erhj : P.r 7 9) (erik : P.r 8 10) (erjl : P.r 9 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 1586129282293825 0 10 8 1 12 3 5 7 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erik) (P.rs erbi) erbm (P.rs erdm) erdf erfh erhj erjl (P.rs eral))
theorem cybahigfebcdm (ebah : P.b 0 7) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgi : P.b 6 8) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 2814763261663345 0 7 8 6 5 4 1 2 3 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebah ebhi (P.bs ebgi) (P.bs ebfg) (P.bs ebef) (P.bs ebbe) ebbc ebcd ebdm (P.bs ebam))
theorem cybahigfedcbm (ebah : P.b 0 7) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgi : P.b 6 8) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 2814763261655185 0 7 8 6 5 4 3 2 1 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebah ebhi (P.bs ebgi) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) (P.bs ebbc) ebbm (P.bs ebam))
theorem fork0_7 (l : P.r 0 7 → False) (r : P.b 0 7 → False) : False :=
  (P.casesAt 0 7 (by decide) (by decide) (by decide)).elim l r
theorem cyraklijhfdbm (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbm : P.r 1 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erij : P.r 8 9) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 2870087743733905 0 10 11 8 9 7 5 3 1 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak erkl (P.rs eril) erij (P.rs erhj) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbm (P.rs eram))
theorem cyralbdfhjkcm (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbl : P.r 1 11) (erck : P.r 2 10) (ercm : P.r 2 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjk : P.r 9 10) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 2859212884429105 0 11 1 3 5 7 9 10 2 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eral (P.rs erbl) erbd erdf erfh erhj erjk (P.rs erck) ercm (P.rs eram))
theorem cybabmcdgfehi (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 844470404273185 0 1 12 2 3 6 5 4 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbm (P.bs ebcm) ebcd ebdg (P.bs ebfg) (P.bs ebef) ebeh ebhi (P.bs ebai))
theorem cybaihefgdcbm (ebai : P.b 0 8) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 2814759268546705 0 8 7 4 5 6 3 2 1 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebai (P.bs ebhi) (P.bs ebeh) ebef ebfg (P.bs ebdg) (P.bs ebcd) (P.bs ebbc) ebbm (P.bs ebam))
theorem cybabgklcdehi (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebeh : P.b 4 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebkl : P.b 10 11) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 92404393211425 0 1 6 10 11 2 3 4 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbg ebgk ebkl (P.bs ebcl) ebcd ebde ebeh ebhi (P.bs ebai))
theorem cybabgihfedcj (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfh : P.b 5 7) (ebgi : P.b 6 8) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 705773930785 0 1 6 8 7 5 4 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbg ebgi (P.bs ebhi) (P.bs ebfh) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcj (P.bs ebaj))
theorem cybabghifedcj (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 709800462625 0 1 6 7 8 5 4 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbg ebgh ebhi (P.bs ebfi) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcj (P.bs ebaj))
theorem fork4_7 (l : P.r 4 7 → False) (r : P.b 4 7 → False) : False :=
  (P.casesAt 4 7 (by decide) (by decide) (by decide)).elim l r
theorem cybabcdhigfej (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdh : P.b 3 7) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgi : P.b 6 8) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 714433184545 0 1 2 3 7 8 6 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdh ebhi (P.bs ebgi) (P.bs ebfg) (P.bs ebef) ebej (P.bs ebaj))
theorem cybabchilgfej (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebch : P.b 2 7) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebil : P.b 8 11) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 106262986031905 0 1 2 7 8 11 6 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebch ebhi ebil (P.bs ebgl) (P.bs ebfg) (P.bs ebef) ebej (P.bs ebaj))
theorem fork2_7 (l : P.r 2 7 → False) (r : P.b 2 7 → False) : False :=
  (P.casesAt 2 7 (by decide) (by decide) (by decide)).elim l r
theorem cybabcdejlghi (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebej : P.b 4 9) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebjl : P.b 9 11) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 123603119325985 0 1 2 3 4 9 11 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebej ebjl (P.bs ebgl) ebgh ebhi (P.bs ebai))
theorem cyrbdfjhlckei (erbd : P.r 1 3) (erbi : P.r 1 8) (erck : P.r 2 10) (ercl : P.r 2 11) (erdf : P.r 3 5) (erei : P.r 4 8) (erek : P.r 4 10) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhl : P.r 7 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 114668382791440 1 3 5 9 7 11 2 10 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfj (P.rs erhj) erhl (P.rs ercl) erck (P.rs erek) erei (P.rs erbi))
theorem cyrbhkclgjfdi (erbh : P.r 1 7) (erbi : P.r 1 8) (erck : P.r 2 10) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdi : P.r 3 8) (erfj : P.r 5 9) (ergj : P.r 6 9) (ergl : P.r 6 11) (erhk : P.r 7 10) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 91784097076240 1 7 10 2 11 6 9 5 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbh erhk (P.rs erck) ercl (P.rs ergl) ergj (P.rs erfj) (P.rs erdf) erdi (P.rs erbi))
theorem cyrbdfhjilcke (erbd : P.r 1 3) (erbe : P.r 1 4) (erck : P.r 2 10) (ercl : P.r 2 11) (erdf : P.r 3 5) (erek : P.r 4 10) (erfh : P.r 5 7) (erhj : P.r 7 9) (erij : P.r 8 9) (eril : P.r 8 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 133411351701520 1 3 5 7 9 8 11 2 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj (P.rs erij) eril (P.rs ercl) erck (P.rs erek) (P.rs erbe))
theorem cyrakjhfdblcm (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbl : P.r 1 11) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjk : P.r 9 10) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 2957893516159345 0 10 9 7 5 3 1 11 2 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erjk) (P.rs erhj) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbl (P.rs ercl) ercm (P.rs eram))
theorem cyrbikcljhfdm (erbi : P.r 1 8) (erbm : P.r 1 12) (erck : P.r 2 10) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdm : P.r 3 12) (erfh : P.r 5 7) (erhj : P.r 7 9) (erik : P.r 8 10) (erjl : P.r 9 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 2906432026481680 1 8 10 2 11 9 7 5 3 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbi erik (P.rs erck) ercl (P.rs erjl) (P.rs erhj) (P.rs erfh) (P.rs erdf) erdm (P.rs erbm))
theorem cybabcdefhigl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfh : P.b 5 7) (ebgi : P.b 6 8) (ebgl : P.b 6 11) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 175958256861985 0 1 2 3 4 5 7 8 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfh ebhi (P.bs ebgi) ebgl (P.bs ebal))
theorem cybabcdeihgkl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebei : P.b 4 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebkl : P.b 10 11) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 185845248508705 0 1 2 3 4 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebei (P.bs ebhi) (P.bs ebgh) ebgk ebkl (P.bs ebal))
theorem cybabcdefgihl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgi : P.b 6 8) (ebhi : P.b 7 8) (ebhl : P.b 7 11) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 175958760178465 0 1 2 3 4 5 6 8 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgi (P.bs ebhi) ebhl (P.bs ebal))
theorem cyrbhkelgjfdi (erbh : P.r 1 7) (erbi : P.r 1 8) (erdf : P.r 3 5) (erdi : P.r 3 8) (erek : P.r 4 10) (erel : P.r 4 11) (erfj : P.r 5 9) (ergj : P.r 6 9) (ergl : P.r 6 11) (erhk : P.r 7 10) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 91784097337360 1 7 10 4 11 6 9 5 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbh erhk (P.rs erek) erel (P.rs ergl) ergj (P.rs erfj) (P.rs erdf) erdi (P.rs erbi))
theorem cyrbdfijlekch (erbd : P.r 1 3) (erbh : P.r 1 7) (erch : P.r 2 7) (erck : P.r 2 10) (erdf : P.r 3 5) (erek : P.r 4 10) (erel : P.r 4 11) (erfi : P.r 5 8) (erij : P.r 8 9) (erjl : P.r 9 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 114712674511120 1 3 5 8 9 11 4 10 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfi erij erjl (P.rs erel) erek (P.rs erck) erch (P.rs erbh))
theorem cyrbdfhjikcel (erbd : P.r 1 3) (erbl : P.r 1 11) (erce : P.r 2 4) (erck : P.r 2 10) (erdf : P.r 3 5) (erel : P.r 4 11) (erfh : P.r 5 7) (erhj : P.r 7 9) (erij : P.r 8 9) (erik : P.r 8 10) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 183988886513680 1 3 5 7 9 8 10 2 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj (P.rs erij) erik (P.rs erck) erce erel (P.rs erbl))
theorem cyraklijhfbdm (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdm : P.r 3 12) (erfh : P.r 5 7) (erhj : P.r 7 9) (erij : P.r 8 9) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 2870087743737985 0 10 11 8 9 7 5 1 3 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak erkl (P.rs eril) erij (P.rs erhj) (P.rs erfh) (P.rs erbf) erbd erdm (P.rs eram))
theorem cyrbikeljhfdm (erbi : P.r 1 8) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdm : P.r 3 12) (erek : P.r 4 10) (erel : P.r 4 11) (erfh : P.r 5 7) (erhj : P.r 7 9) (erik : P.r 8 10) (erjl : P.r 9 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 2906432026742800 1 8 10 4 11 9 7 5 3 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbi erik (P.rs erek) erel (P.rs erjl) (P.rs erhj) (P.rs erfh) (P.rs erdf) erdm (P.rs erbm))
theorem cybajefgihcdm (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgi : P.b 6 8) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 2814914943227905 0 9 4 5 6 8 7 2 3 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebej) ebef ebfg ebgi (P.bs ebhi) (P.bs ebch) ebcd ebdm (P.bs ebam))
theorem cybabcdefihgl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 175954230330145 0 1 2 3 4 5 8 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfi (P.bs ebhi) (P.bs ebgh) ebgl (P.bs ebal))
theorem cyrbikhlgjfdm (erbi : P.r 1 8) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdm : P.r 3 12) (erfj : P.r 5 9) (ergj : P.r 6 9) (ergl : P.r 6 11) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 2906500041314320 1 8 10 7 11 6 9 5 3 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbi erik (P.rs erhk) erhl (P.rs ergl) ergj (P.rs erfj) (P.rs erdf) erdm (P.rs erbm))
theorem cybaihgklcdej (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebej : P.b 4 9) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebkl : P.b 10 11) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 111747332146945 0 8 7 6 10 11 2 3 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebai (P.bs ebhi) (P.bs ebgh) ebgk ebkl (P.bs ebcl) ebcd ebde ebej (P.bs ebaj))
theorem cyrahckfjidbl (erah : P.r 0 7) (eral : P.r 0 11) (erbd : P.r 1 3) (erbl : P.r 1 11) (erch : P.r 2 7) (erck : P.r 2 10) (erdi : P.r 3 8) (erfj : P.r 5 9) (erfk : P.r 5 10) (erij : P.r 8 9) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 180762830734225 0 7 2 10 5 9 8 3 1 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erah (P.rs erch) erck (P.rs erfk) erfj (P.rs erij) (P.rs erdi) (P.rs erbd) erbl (P.rs eral))
theorem cyrakfjidbhcl (erak : P.r 0 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbh : P.r 1 7) (erch : P.r 2 7) (ercl : P.r 2 11) (erdi : P.r 3 8) (erfj : P.r 5 9) (erfk : P.r 5 10) (erij : P.r 8 9) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 178419387099505 0 10 5 9 8 3 1 7 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erfk) erfj (P.rs erij) (P.rs erdi) (P.rs erbd) erbh (P.rs erch) ercl (P.rs eral))
theorem cybablcdefghi (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbl : P.b 1 11) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 52822065697825 0 1 11 2 3 4 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbl (P.bs ebcl) ebcd ebde ebef ebfg ebgh ebhi (P.bs ebai))
theorem cyrahclbijfdk (erah : P.r 0 7) (erak : P.r 0 10) (erbi : P.r 1 8) (erbl : P.r 1 11) (erch : P.r 2 7) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdk : P.r 3 10) (erfj : P.r 5 9) (erij : P.r 8 9) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 81871211893585 0 7 2 11 1 8 9 5 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erah (P.rs erch) ercl (P.rs erbl) erbi erij (P.rs erfj) (P.rs erdf) erdk (P.rs erak))
theorem cyrahfjidblek (erah : P.r 0 7) (erak : P.r 0 10) (erbd : P.r 1 3) (erbl : P.r 1 11) (erdi : P.r 3 8) (erek : P.r 4 10) (erel : P.r 4 11) (erfh : P.r 5 7) (erfj : P.r 5 9) (erij : P.r 8 9) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 152029498007665 0 7 5 9 8 3 1 11 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erah (P.rs erfh) erfj (P.rs erij) (P.rs erdi) (P.rs erbd) erbl (P.rs erel) erek (P.rs erak))
theorem cyrahfjglbidk (erah : P.r 0 7) (erak : P.r 0 10) (erbi : P.r 1 8) (erbl : P.r 1 11) (erdi : P.r 3 8) (erdk : P.r 3 10) (erfh : P.r 5 7) (erfj : P.r 5 9) (ergj : P.r 6 9) (ergl : P.r 6 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 116858094129265 0 7 5 9 6 11 1 8 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erah (P.rs erfh) erfj (P.rs ergj) ergl (P.rs erbl) erbi (P.rs erdi) erdk (P.rs erak))
theorem cybabcdefhgki (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfh : P.b 5 7) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebik : P.b 8 10) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 9940574225185 0 1 2 3 4 5 7 6 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfh (P.bs ebgh) ebgk (P.bs ebik) (P.bs ebai))
theorem cybabchikgfej (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebch : P.b 2 7) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebik : P.b 8 10) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 7306939532065 0 1 2 7 8 10 6 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebch ebhi ebik (P.bs ebgk) (P.bs ebfg) (P.bs ebef) ebej (P.bs ebaj))
theorem cybaikghbcdej (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbh : P.b 1 7) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebej : P.b 4 9) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebik : P.b 8 10) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 3995729495905 0 8 10 6 7 1 2 3 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebai ebik (P.bs ebgk) ebgh (P.bs ebbh) ebbc ebcd ebde ebej (P.bs ebaj))
theorem cybabcdefgkih (ebab : P.b 0 1) (ebah : P.b 0 7) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebik : P.b 8 10) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 8837556159265 0 1 2 3 4 5 6 10 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgk (P.bs ebik) (P.bs ebhi) (P.bs ebah))
theorem cybabcdejkghi (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebej : P.b 4 9) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebjk : P.b 9 10) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 8154398409505 0 1 2 3 4 9 10 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebej ebjk (P.bs ebgk) ebgh ebhi (P.bs ebai))
theorem cybabcdefgkhi (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhk : P.b 7 10) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 8841582691105 0 1 2 3 4 5 6 10 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfg ebgk (P.bs ebhk) ebhi (P.bs ebai))
theorem fork6_10 (l : P.r 6 10 → False) (r : P.b 6 10 → False) : False :=
  (P.casesAt 6 10 (by decide) (by decide) (by decide)).elim l r
theorem cyrakdfbigjhl (erak : P.r 0 10) (eral : P.r 0 11) (erbf : P.r 1 5) (erbi : P.r 1 8) (erdf : P.r 3 5) (erdk : P.r 3 10) (ergi : P.r 6 8) (ergj : P.r 6 9) (erhj : P.r 7 9) (erhl : P.r 7 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 178698946883665 0 10 3 5 1 8 6 9 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erdk) erdf (P.rs erbf) erbi (P.rs ergi) ergj (P.rs erhj) erhl (P.rs eral))
theorem cyrbfdjgkchei (erbf : P.r 1 5) (erbi : P.r 1 8) (erch : P.r 2 7) (erck : P.r 2 10) (erdf : P.r 3 5) (erdj : P.r 3 9) (ereh : P.r 4 7) (erei : P.r 4 8) (ergj : P.r 6 9) (ergk : P.r 6 10) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 6917131417360 1 5 3 9 6 10 2 7 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf (P.rs erdf) erdj (P.rs ergj) ergk (P.rs erck) erch (P.rs ereh) erei (P.rs erbi))
theorem cyragjfbidkch (erag : P.r 0 6) (erah : P.r 0 7) (erbf : P.r 1 5) (erbi : P.r 1 8) (erch : P.r 2 7) (erck : P.r 2 10) (erdi : P.r 3 8) (erdk : P.r 3 10) (erfj : P.r 5 9) (ergj : P.r 6 9) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 9030743390545 0 6 9 5 1 8 3 10 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erag ergj (P.rs erfj) (P.rs erbf) erbi (P.rs erdi) erdk (P.rs erck) erch (P.rs erah))
theorem cybabcdefkihg (ebab : P.b 0 1) (ebag : P.b 0 6) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfk : P.b 5 10) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebik : P.b 8 10) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 7733531460385 0 1 2 3 4 5 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfk (P.bs ebik) (P.bs ebhi) (P.bs ebgh) (P.bs ebag))
theorem fork0_6 (l : P.r 0 6 → False) (r : P.b 0 6 → False) : False :=
  (P.casesAt 0 6 (by decide) (by decide) (by decide)).elim l r
theorem cybabcdeikfgh (ebab : P.b 0 1) (ebah : P.b 0 7) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebei : P.b 4 8) (ebfg : P.b 5 6) (ebfk : P.b 5 10) (ebgh : P.b 6 7) (ebik : P.b 8 10) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 7725195281185 0 1 2 3 4 8 10 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebei ebik (P.bs ebfk) ebfg ebgh (P.bs ebah))
theorem cybabcdehgfki (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebeh : P.b 4 7) (ebfg : P.b 5 6) (ebfk : P.b 5 10) (ebgh : P.b 6 7) (ebik : P.b 8 10) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 9940291109665 0 1 2 3 4 7 6 5 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebeh (P.bs ebgh) (P.bs ebfg) ebfk (P.bs ebik) (P.bs ebai))
theorem cybaikfghcdej (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfk : P.b 5 10) (ebgh : P.b 6 7) (ebik : P.b 8 10) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 3996018902785 0 8 10 5 6 7 2 3 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebai ebik (P.bs ebfk) ebfg ebgh (P.bs ebch) ebcd ebde ebej (P.bs ebaj))
theorem cyrbfdigckehj (erbf : P.r 1 5) (erbj : P.r 1 9) (ercg : P.r 2 6) (erck : P.r 2 10) (erdf : P.r 3 5) (erdi : P.r 3 8) (ereh : P.r 4 7) (erek : P.r 4 10) (ergi : P.r 6 8) (erhj : P.r 7 9) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 8403458471440 1 5 3 8 6 2 10 4 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf (P.rs erdf) erdi (P.rs ergi) (P.rs ercg) erck (P.rs erek) ereh erhj (P.rs erbj))
theorem cyrakcgijfdbl (erak : P.r 0 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbl : P.r 1 11) (ercg : P.r 2 6) (erck : P.r 2 10) (erdf : P.r 3 5) (erfj : P.r 5 9) (ergi : P.r 6 8) (erij : P.r 8 9) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 178554749879185 0 10 2 6 8 9 5 3 1 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erck) ercg ergi erij (P.rs erfj) (P.rs erdf) (P.rs erbd) erbl (P.rs eral))
theorem cyrakijfdbgcl (erak : P.r 0 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbg : P.r 1 6) (ercg : P.r 2 6) (ercl : P.r 2 11) (erdf : P.r 3 5) (erfj : P.r 5 9) (erij : P.r 8 9) (erik : P.r 8 10) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 178408785996145 0 10 8 9 5 3 1 6 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erik) erij (P.rs erfj) (P.rs erdf) (P.rs erbd) erbg (P.rs ercg) ercl (P.rs eral))
theorem cyrbijfdkegcl (erbi : P.r 1 8) (erbl : P.r 1 11) (ercg : P.r 2 6) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdk : P.r 3 10) (ereg : P.r 4 6) (erek : P.r 4 10) (erfj : P.r 5 9) (erij : P.r 8 9) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 182733817469200 1 8 9 5 3 10 4 6 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbi erij (P.rs erfj) (P.rs erdf) erdk (P.rs erek) ereg (P.rs ercg) ercl (P.rs erbl))
theorem cyrbijfdkcgel (erbi : P.r 1 8) (erbl : P.r 1 11) (ercg : P.r 2 6) (erck : P.r 2 10) (erdf : P.r 3 5) (erdk : P.r 3 10) (ereg : P.r 4 6) (erel : P.r 4 11) (erfj : P.r 5 9) (erij : P.r 8 9) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 182733817599760 1 8 9 5 3 10 2 6 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbi erij (P.rs erfj) (P.rs erdf) erdk (P.rs erck) ercg (P.rs ereg) erel (P.rs erbl))
theorem cyrbikcgdfjhl (erbi : P.r 1 8) (erbl : P.r 1 11) (ercg : P.r 2 6) (erck : P.r 2 10) (erdf : P.r 3 5) (erdg : P.r 3 6) (erfj : P.r 5 9) (erhj : P.r 7 9) (erhl : P.r 7 11) (erik : P.r 8 10) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 179781248246800 1 8 10 2 6 3 5 9 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbi erik (P.rs erck) ercg (P.rs erdg) erdf erfj (P.rs erhj) erhl (P.rs erbl))
theorem cybabcdegfkhi (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebeg : P.b 4 6) (ebfg : P.b 5 6) (ebfk : P.b 5 10) (ebhi : P.b 7 8) (ebhk : P.b 7 10) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 8841566962465 0 1 2 3 4 6 5 10 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebeg (P.bs ebfg) ebfk (P.bs ebhk) ebhi (P.bs ebai))
theorem cybabcdgfkhej (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdg : P.b 3 6) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfk : P.b 5 10) (ebhk : P.b 7 10) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 8386014429985 0 1 2 3 6 5 10 7 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdg (P.bs ebfg) ebfk (P.bs ebhk) (P.bs ebeh) ebej (P.bs ebaj))
theorem cybaihkfgcdej (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebcd : P.b 2 3) (ebcg : P.b 2 6) (ebde : P.b 3 4) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfk : P.b 5 10) (ebhi : P.b 7 8) (ebhk : P.b 7 10) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 5094743049985 0 8 7 10 5 6 2 3 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebai (P.bs ebhi) ebhk (P.bs ebfk) ebfg (P.bs ebcg) ebcd ebde ebej (P.bs ebaj))
theorem cybabghkfedcj (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfk : P.b 5 10) (ebgh : P.b 6 7) (ebhk : P.b 7 10) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 6185883765025 0 1 6 7 10 5 4 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbg ebgh ebhk (P.bs ebfk) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcj (P.bs ebaj))
theorem cybabcdefkhgi (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfk : P.b 5 10) (ebgh : P.b 6 7) (ebgi : P.b 6 8) (ebhk : P.b 7 10) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 7741836182305 0 1 2 3 4 5 10 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfk (P.bs ebhk) (P.bs ebgh) ebgi (P.bs ebai))
theorem cybabcdefkghi (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfk : P.b 5 10) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 7742087840545 0 1 2 3 4 5 10 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebef ebfk (P.bs ebgk) ebgh ebhi (P.bs ebai))
theorem fork5_10 (l : P.r 5 10 → False) (r : P.b 5 10 → False) : False :=
  (P.casesAt 5 10 (by decide) (by decide) (by decide)).elim l r
theorem cyraelbfdijgk (erae : P.r 0 4) (erak : P.r 0 10) (erbf : P.r 1 5) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdi : P.r 3 8) (erel : P.r 4 11) (ergj : P.r 6 9) (ergk : P.r 6 10) (erij : P.r 8 9) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 64351651389505 0 4 11 1 5 3 8 9 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erae erel (P.rs erbl) erbf (P.rs erdf) erdi erij (P.rs ergj) ergk (P.rs erak))
theorem cyrbdflgjhkci (erbd : P.r 1 3) (erbi : P.r 1 8) (erci : P.r 2 8) (erck : P.r 2 10) (erdf : P.r 3 5) (erfl : P.r 5 11) (ergj : P.r 6 9) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 79622069823760 1 3 5 11 6 9 7 10 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfl (P.rs ergl) ergj (P.rs erhj) erhk (P.rs erck) erci (P.rs erbi))
theorem cyraglbfdijhk (erag : P.r 0 6) (erak : P.r 0 10) (erbf : P.r 1 5) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdi : P.r 3 8) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erij : P.r 8 9) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 64353949737025 0 6 11 1 5 3 8 9 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erag ergl (P.rs erbl) erbf (P.rs erdf) erdi erij (P.rs erhj) erhk (P.rs erak))
theorem cyrafbdilgjhk (eraf : P.r 0 5) (erak : P.r 0 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdi : P.r 3 8) (ergj : P.r 6 9) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 117121998667825 0 5 1 3 8 11 6 9 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eraf (P.rs erbf) erbd erdi eril (P.rs ergl) ergj (P.rs erhj) erhk (P.rs erak))
theorem cyrbelgkhjidf (erbe : P.r 1 4) (erbf : P.r 1 5) (erdf : P.r 3 5) (erdi : P.r 3 8) (erel : P.r 4 11) (ergk : P.r 6 10) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erij : P.r 8 9) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 58791200722960 1 4 11 6 10 7 9 8 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbe erel (P.rs ergl) ergk (P.rs erhk) erhj (P.rs erij) (P.rs erdi) erdf (P.rs erbf))
theorem cyradfbilgjhk (erad : P.r 0 3) (erak : P.r 0 10) (erbf : P.r 1 5) (erbi : P.r 1 8) (erdf : P.r 3 5) (ergj : P.r 6 9) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 117121999708225 0 3 5 1 8 11 6 9 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erad erdf (P.rs erbf) erbi eril (P.rs ergl) ergj (P.rs erhj) erhk (P.rs erak))
theorem cybadmbcihgfe (ebad : P.b 0 3) (ebae : P.b 0 4) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebci : P.b 2 8) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 844452723303745 0 3 12 1 2 8 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebad ebdm (P.bs ebbm) ebbc ebci (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebae))
theorem cyrakhjgifdbm (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbm : P.r 1 12) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erhj : P.r 7 9) (erhk : P.r 7 10) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 2817250334638225 0 10 7 9 6 8 5 3 1 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erhk) erhj (P.rs ergj) ergi (P.rs erfi) (P.rs erdf) (P.rs erbd) erbm (P.rs eram))
theorem cyrakhjgifbdm (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdm : P.r 3 12) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erhj : P.r 7 9) (erhk : P.r 7 10) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 2817250334642305 0 10 7 9 6 8 5 1 3 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erhk) erhj (P.rs ergj) ergi (P.rs erfi) (P.rs erbf) erbd erdm (P.rs eram))
theorem cyrblkhjgifdm (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdm : P.r 3 12) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erkl : P.r 10 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 2853607519064080 1 11 10 7 9 6 8 5 3 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbl (P.rs erkl) (P.rs erhk) erhj (P.rs ergj) ergi (P.rs erfi) (P.rs erdf) erdm (P.rs erbm))
theorem cybabedclhigf (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebfg : P.b 5 6) (ebgi : P.b 6 8) (ebhi : P.b 7 8) (ebhl : P.b 7 11) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 105589516748065 0 1 4 3 2 11 7 8 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbe (P.bs ebde) (P.bs ebcd) ebcl (P.bs ebhl) ebhi (P.bs ebgi) (P.bs ebfg) (P.bs ebaf))
theorem cybabedclhifg (ebab : P.b 0 1) (ebag : P.b 0 6) (ebbe : P.b 1 4) (ebcd : P.b 2 3) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebhi : P.b 7 8) (ebhl : P.b 7 11) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 105589532476705 0 1 4 3 2 11 7 8 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbe (P.bs ebde) (P.bs ebcd) ebcl (P.bs ebhl) ebhi (P.bs ebfi) ebfg (P.bs ebag))
theorem cyrbdflhjgkci (erbd : P.r 1 3) (erbi : P.r 1 8) (erci : P.r 2 8) (erck : P.r 2 10) (erdf : P.r 3 5) (erfl : P.r 5 11) (ergj : P.r 6 9) (ergk : P.r 6 10) (erhj : P.r 7 9) (erhl : P.r 7 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 79621566507280 1 3 5 11 7 9 6 10 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfl (P.rs erhl) erhj (P.rs ergj) ergk (P.rs erck) erci (P.rs erbi))
theorem cyrbdfhjgkile (erbd : P.r 1 3) (erbe : P.r 1 4) (erdf : P.r 3 5) (erel : P.r 4 11) (erfh : P.r 5 7) (ergj : P.r 6 9) (ergk : P.r 6 10) (erhj : P.r 7 9) (erik : P.r 8 10) (eril : P.r 8 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 166405391130640 1 3 5 7 9 6 10 8 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj (P.rs ergj) ergk (P.rs erik) eril (P.rs erel) (P.rs erbe))
theorem cyradbfhlijgk (erad : P.r 0 3) (erak : P.r 0 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfh : P.r 5 7) (ergj : P.r 6 9) (ergk : P.r 6 10) (erhl : P.r 7 11) (erij : P.r 8 9) (eril : P.r 8 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 117129550503985 0 3 1 5 7 11 8 9 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erad (P.rs erbd) erbf erfh erhl (P.rs eril) erij (P.rs ergj) ergk (P.rs erak))
theorem cyrbilkgjhfdm (erbi : P.r 1 8) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdm : P.r 3 12) (erfh : P.r 5 7) (ergj : P.r 6 9) (ergk : P.r 6 10) (erhj : P.r 7 9) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 2872347249905680 1 8 11 10 6 9 7 5 3 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbi eril (P.rs erkl) (P.rs ergk) ergj (P.rs erhj) (P.rs erfh) (P.rs erdf) erdm (P.rs erbm))
theorem cybajedcihfgl (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebcd : P.b 2 3) (ebci : P.b 2 8) (ebde : P.b 3 4) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfh : P.b 5 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 176087107847425 0 9 4 3 2 8 7 5 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebej) (P.bs ebde) (P.bs ebcd) ebci (P.bs ebhi) (P.bs ebfh) ebfg ebgl (P.bs ebal))
theorem deg11_0267 (ebal : P.b 0 11) (ebcl : P.b 2 11) (ebgl : P.b 6 11) (ebhl : P.b 7 11) : False :=
  forbid4 P 11 0 2 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebal) (P.bs ebcl) (P.bs ebgl) (P.bs ebhl)
theorem fork0_4 (l : P.r 0 4 → False) (r : P.b 0 4 → False) : False :=
  (P.casesAt 0 4 (by decide) (by decide) (by decide)).elim l r
theorem cyrbfdilgkchj (erbf : P.r 1 5) (erbj : P.r 1 9) (erch : P.r 2 7) (erck : P.r 2 10) (erdf : P.r 3 5) (erdi : P.r 3 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (erhj : P.r 7 9) (eril : P.r 8 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 96364404946960 1 5 3 8 11 6 10 2 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf (P.rs erdf) erdi eril (P.rs ergl) ergk (P.rs erck) erch erhj (P.rs erbj))
theorem cybabmdchgfej (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 845113861948705 0 1 12 3 2 7 6 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbm (P.bs ebdm) (P.bs ebcd) ebch (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebej (P.bs ebaj))
theorem cybajefghicdm (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebcd : P.b 2 3) (ebci : P.b 2 8) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 2814918969759745 0 9 4 5 6 7 8 2 3 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebej) ebef ebfg ebgh ebhi (P.bs ebci) ebcd ebdm (P.bs ebam))
theorem cybabclkefghi (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebcl : P.b 2 11) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebkl : P.b 10 11) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 75911809860385 0 1 2 11 10 4 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcl (P.bs ebkl) (P.bs ebek) ebef ebfg ebgh ebhi (P.bs ebai))
theorem cyrafdgjibhck (eraf : P.r 0 5) (erak : P.r 0 10) (erbh : P.r 1 7) (erbi : P.r 1 8) (erch : P.r 2 7) (erck : P.r 2 10) (erdf : P.r 3 5) (erdg : P.r 3 6) (ergj : P.r 6 9) (erij : P.r 8 9) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 11366700169585 0 5 3 6 9 8 1 7 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eraf (P.rs erdf) erdg ergj (P.rs erij) (P.rs erbi) erbh (P.rs erch) erck (P.rs erak))
theorem cyrafdhjibgck (eraf : P.r 0 5) (erak : P.r 0 10) (erbg : P.r 1 6) (erbi : P.r 1 8) (ercg : P.r 2 6) (erck : P.r 2 10) (erdf : P.r 3 5) (erdh : P.r 3 7) (erhj : P.r 7 9) (erij : P.r 8 9) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 11365693536625 0 5 3 7 9 8 1 6 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eraf (P.rs erdf) erdh erhj (P.rs erij) (P.rs erbi) erbg (P.rs ercg) erck (P.rs erak))
theorem cyrafckdgjibh (eraf : P.r 0 5) (erah : P.r 0 7) (erbh : P.r 1 7) (erbi : P.r 1 8) (ercf : P.r 2 5) (erck : P.r 2 10) (erdg : P.r 3 6) (erdk : P.r 3 10) (ergj : P.r 6 9) (erij : P.r 8 9) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 4916229723025 0 5 2 10 3 6 9 8 1 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eraf (P.rs ercf) erck (P.rs erdk) erdg ergj (P.rs erij) (P.rs erbi) erbh (P.rs erah))
theorem cyrafckhjgdbl (eraf : P.r 0 5) (eral : P.r 0 11) (erbd : P.r 1 3) (erbl : P.r 1 11) (ercf : P.r 2 5) (erck : P.r 2 10) (erdg : P.r 3 6) (ergj : P.r 6 9) (erhj : P.r 7 9) (erhk : P.r 7 10) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 180733685564305 0 5 2 10 7 9 6 3 1 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eraf (P.rs ercf) erck (P.rs erhk) erhj (P.rs ergj) (P.rs erdg) (P.rs erbd) erbl (P.rs eral))
theorem cyrakdhjgbfcl (erak : P.r 0 10) (eral : P.r 0 11) (erbf : P.r 1 5) (erbg : P.r 1 6) (ercf : P.r 2 5) (ercl : P.r 2 11) (erdh : P.r 3 7) (erdk : P.r 3 10) (ergj : P.r 6 9) (erhj : P.r 7 9) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 178465663891825 0 10 3 7 9 6 1 5 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erdk) erdh erhj (P.rs ergj) (P.rs erbg) erbf (P.rs ercf) ercl (P.rs eral))
theorem cyrafibldgjhk (eraf : P.r 0 5) (erak : P.r 0 10) (erbi : P.r 1 8) (erbl : P.r 1 11) (erdg : P.r 3 6) (erdl : P.r 3 11) (erfi : P.r 5 8) (ergj : P.r 6 9) (erhj : P.r 7 9) (erhk : P.r 7 10) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 99521222697025 0 5 8 1 11 3 6 9 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eraf erfi (P.rs erbi) erbl (P.rs erdl) erdg ergj (P.rs erhj) erhk (P.rs erak))
theorem cybahikefgcdl (ebah : P.b 0 7) (ebal : P.b 0 11) (ebcd : P.b 2 3) (ebcg : P.b 2 6) (ebdl : P.b 3 11) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (ebik : P.b 8 10) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 180333452826625 0 7 8 10 4 5 6 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebah ebhi ebik (P.bs ebek) ebef ebfg (P.bs ebcg) ebcd ebdl (P.bs ebal))
theorem cybabcfghikej (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcf : P.b 2 5) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebik : P.b 8 10) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 9515051844385 0 1 2 5 6 7 8 10 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcf ebfg ebgh ebhi ebik (P.bs ebek) ebej (P.bs ebaj))
theorem cybabchgfikej (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebch : P.b 2 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebik : P.b 8 10) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 9514517070625 0 1 2 7 6 5 8 10 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebch (P.bs ebgh) (P.bs ebfg) ebfi ebik (P.bs ebek) ebej (P.bs ebaj))
theorem cybabcdekihgf (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebik : P.b 8 10) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 6629443846945 0 1 2 3 4 10 8 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebek (P.bs ebik) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebaf))
theorem cybabcdghikej (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdg : P.b 3 6) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebik : P.b 8 10) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 9515047666465 0 1 2 3 6 7 8 10 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdg ebgh ebhi ebik (P.bs ebek) ebej (P.bs ebaj))
theorem cybabghikedcj (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebek : P.b 4 10) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebik : P.b 8 10) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 7306863937825 0 1 6 7 8 10 4 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbg ebgh ebhi ebik (P.bs ebek) (P.bs ebde) (P.bs ebcd) ebcj (P.bs ebaj))
theorem cybabcdhgfeki (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdh : P.b 3 7) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebik : P.b 8 10) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 9940005045025 0 1 2 3 7 6 5 4 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdh (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebek (P.bs ebik) (P.bs ebai))
theorem cybaikefghbcj (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbh : P.b 1 7) (ebcj : P.b 2 9) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebik : P.b 8 10) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 3996304804225 0 8 10 4 5 6 7 1 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebai ebik (P.bs ebek) ebef ebfg ebgh (P.bs ebbh) ebbc ebcj (P.bs ebaj))
theorem cyrakgdifbjhl (erak : P.r 0 10) (eral : P.r 0 11) (erbf : P.r 1 5) (erbj : P.r 1 9) (erdg : P.r 3 6) (erdi : P.r 3 8) (erfi : P.r 5 8) (ergk : P.r 6 10) (erhj : P.r 7 9) (erhl : P.r 7 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 178694586908785 0 10 6 3 8 5 1 9 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs ergk) (P.rs erdg) erdi (P.rs erfi) (P.rs erbf) erbj (P.rs erhj) erhl (P.rs eral))
theorem cyrakifdbhjgl (erak : P.r 0 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbh : P.r 1 7) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergj : P.r 6 9) (ergl : P.r 6 11) (erhj : P.r 7 9) (erik : P.r 8 10) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 178685558673505 0 10 8 5 3 1 7 9 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erik) (P.rs erfi) (P.rs erdf) (P.rs erbd) erbh erhj (P.rs ergj) ergl (P.rs eral))
theorem cyrakcgbjifdl (erak : P.r 0 10) (eral : P.r 0 11) (erbg : P.r 1 6) (erbj : P.r 1 9) (ercg : P.r 2 6) (erck : P.r 2 10) (erdf : P.r 3 5) (erdl : P.r 3 11) (erfi : P.r 5 8) (erij : P.r 8 9) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 178563340866385 0 10 2 6 1 9 8 5 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erck) ercg (P.rs erbg) erbj (P.rs erij) (P.rs erfi) (P.rs erdf) erdl (P.rs eral))
theorem cybabhkefgcdm (ebab : P.b 0 1) (ebam : P.b 0 12) (ebbh : P.b 1 7) (ebcd : P.b 2 3) (ebcg : P.b 2 6) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebhk : P.b 7 10) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 2819148743022625 0 1 7 10 4 5 6 2 3 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbh ebhk (P.bs ebek) ebef ebfg (P.bs ebcg) ebcd ebdm (P.bs ebam))
theorem cybabcgfeklhi (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebcg : P.b 2 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (ebhl : P.b 7 11) (ebkl : P.b 10 11) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 148479508087585 0 1 2 6 5 4 10 11 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcg (P.bs ebfg) (P.bs ebef) ebek ebkl (P.bs ebhl) ebhi (P.bs ebai))
theorem cybabcdlhgfej (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdl : P.b 3 11) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhl : P.b 7 11) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 88649862038305 0 1 2 3 11 7 6 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdl (P.bs ebhl) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebej (P.bs ebaj))
theorem cyrbfidgkclhj (erbf : P.r 1 5) (erbj : P.r 1 9) (erck : P.r 2 10) (ercl : P.r 2 11) (erdg : P.r 3 6) (erdi : P.r 3 8) (erfi : P.r 5 8) (ergk : P.r 6 10) (erhj : P.r 7 9) (erhl : P.r 7 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 148037139711760 1 5 8 3 6 10 2 11 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf erfi (P.rs erdi) erdg ergk (P.rs erck) ercl (P.rs erhl) erhj (P.rs erbj))
theorem cyrbdfigkcljh (erbd : P.r 1 3) (erbh : P.r 1 7) (erck : P.r 2 10) (ercl : P.r 2 11) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erhj : P.r 7 9) (erjl : P.r 9 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 147972984678160 1 3 5 8 6 10 2 11 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfi (P.rs ergi) ergk (P.rs erck) ercl (P.rs erjl) (P.rs erhj) (P.rs erbh))
theorem cyraelbdfijgk (erae : P.r 0 4) (erak : P.r 0 10) (erbd : P.r 1 3) (erbl : P.r 1 11) (erdf : P.r 3 5) (erel : P.r 4 11) (erfi : P.r 5 8) (ergj : P.r 6 9) (ergk : P.r 6 10) (erij : P.r 8 9) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 64351652433985 0 4 11 1 3 5 8 9 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erae erel (P.rs erbl) erbd erdf erfi erij (P.rs ergj) ergk (P.rs erak))
theorem cyrbdfijgkcel (erbd : P.r 1 3) (erbl : P.r 1 11) (erce : P.r 2 4) (erck : P.r 2 10) (erdf : P.r 3 5) (erel : P.r 4 11) (erfi : P.r 5 8) (ergj : P.r 6 9) (ergk : P.r 6 10) (erij : P.r 8 9) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 183979323500560 1 3 5 8 9 6 10 2 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfi erij (P.rs ergj) ergk (P.rs erck) erce erel (P.rs erbl))
theorem cyrafbdgjhlik (eraf : P.r 0 5) (erak : P.r 0 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdg : P.r 3 6) (ergj : P.r 6 9) (erhj : P.r 7 9) (erhl : P.r 7 11) (erik : P.r 8 10) (eril : P.r 8 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 152185541247025 0 5 1 3 6 9 7 11 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eraf (P.rs erbf) erbd erdg ergj (P.rs erhj) erhl (P.rs eril) erik (P.rs erak))
theorem cyrbdfigkjhle (erbd : P.r 1 3) (erbe : P.r 1 4) (erdf : P.r 3 5) (erel : P.r 4 11) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erhj : P.r 7 9) (erhl : P.r 7 11) (erjk : P.r 9 10) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 165427195551760 1 3 5 8 6 10 9 7 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfi (P.rs ergi) ergk (P.rs erjk) (P.rs erhj) erhl (P.rs erel) (P.rs erbe))
theorem cyradbfigjhlk (erad : P.r 0 3) (erak : P.r 0 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erhj : P.r 7 9) (erhl : P.r 7 11) (erkl : P.r 10 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 169829554200625 0 3 1 5 8 6 9 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erad (P.rs erbd) erbf erfi (P.rs ergi) ergj (P.rs erhj) erhl (P.rs erkl) (P.rs erak))
theorem cyrbklhjgifdm (erbk : P.r 1 10) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdm : P.r 3 12) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erhj : P.r 7 9) (erhl : P.r 7 11) (erkl : P.r 10 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 2870100193480720 1 10 11 7 9 6 8 5 3 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbk erkl (P.rs erhl) erhj (P.rs ergj) ergi (P.rs erfi) (P.rs erdf) erdm (P.rs erbm))
theorem cybabcdekhigf (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgi : P.b 6 8) (ebhi : P.b 7 8) (ebhk : P.b 7 10) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 6633470378785 0 1 2 3 4 10 7 8 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebek (P.bs ebhk) ebhi (P.bs ebgi) (P.bs ebfg) (P.bs ebaf))
theorem cyrbdfigjlkcm (erbd : P.r 1 3) (erbm : P.r 1 12) (erck : P.r 2 10) (ercm : P.r 2 12) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erjl : P.r 9 11) (erkl : P.r 10 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 2947120746211600 1 3 5 8 6 9 11 10 2 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfi (P.rs ergi) ergj erjl (P.rs erkl) (P.rs erck) ercm (P.rs erbm))
theorem cyrbkjgifdlem (erbk : P.r 1 10) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdl : P.r 3 11) (erel : P.r 4 11) (erem : P.r 4 12) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erjk : P.r 9 10) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 2957913986002960 1 10 9 6 8 5 3 11 4 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbk (P.rs erjk) (P.rs ergj) ergi (P.rs erfi) (P.rs erdf) erdl (P.rs erel) erem (P.rs erbm))
theorem cyrblkgifdjhm (erbl : P.r 1 11) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdj : P.r 3 9) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erhj : P.r 7 9) (erhm : P.r 7 12) (erkl : P.r 10 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 2853806394077200 1 11 10 6 8 5 3 9 7 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbl (P.rs erkl) (P.rs ergk) ergi (P.rs erfi) (P.rs erdf) erdj (P.rs erhj) erhm (P.rs erbm))
theorem deg12_0247 (ebam : P.b 0 12) (ebcm : P.b 2 12) (ebem : P.b 4 12) (ebhm : P.b 7 12) : False :=
  forbid4 P 12 0 2 4 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebam) (P.bs ebcm) (P.bs ebem) (P.bs ebhm)
theorem fork7_12 (l : P.r 7 12 → False) (r : P.b 7 12 → False) : False :=
  (P.casesAt 7 12 (by decide) (by decide) (by decide)).elim l r
theorem fork4_12 (l : P.r 4 12 → False) (r : P.b 4 12 → False) : False :=
  (P.casesAt 4 12 (by decide) (by decide) (by decide)).elim l r
theorem cybabclhkefgi (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebcl : P.b 2 11) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgi : P.b 6 8) (ebhk : P.b 7 10) (ebhl : P.b 7 11) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 77010265637665 0 1 2 11 7 10 4 5 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcl (P.bs ebhl) ebhk (P.bs ebek) ebef ebfg ebgi (P.bs ebai))
theorem cyragbdfijhlk (erag : P.r 0 6) (erak : P.r 0 10) (erbd : P.r 1 3) (erbg : P.r 1 6) (erdf : P.r 3 5) (erfi : P.r 5 8) (erhj : P.r 7 9) (erhl : P.r 7 11) (erij : P.r 8 9) (erkl : P.r 10 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 169833783115825 0 6 1 3 5 8 9 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erag (P.rs erbg) erbd erdf erfi erij (P.rs erhj) erhl (P.rs erkl) (P.rs erak))
theorem cyrbdgijhlkcf (erbd : P.r 1 3) (erbf : P.r 1 5) (ercf : P.r 2 5) (erck : P.r 2 10) (erdg : P.r 3 6) (ergi : P.r 6 8) (erhj : P.r 7 9) (erhl : P.r 7 11) (erij : P.r 8 9) (erkl : P.r 10 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 132303844026640 1 3 6 8 9 7 11 10 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdg ergi erij (P.rs erhj) erhl (P.rs erkl) (P.rs erck) ercf (P.rs erbf))
theorem cybabmdcfekhg (ebab : P.b 0 1) (ebag : P.b 0 6) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebgh : P.b 6 7) (ebhk : P.b 7 10) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 853223613613345 0 1 12 3 2 5 4 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbm (P.bs ebdm) (P.bs ebcd) ebcf (P.bs ebef) ebek (P.bs ebhk) (P.bs ebgh) (P.bs ebag))
theorem cybajekhgfcdm (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebdm : P.b 3 12) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhk : P.b 7 10) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 2819286702987265 0 9 4 10 7 6 5 2 3 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebej) ebek (P.bs ebhk) (P.bs ebgh) (P.bs ebfg) (P.bs ebcf) ebcd ebdm (P.bs ebam))
theorem cybabclgfekhi (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebcl : P.b 2 11) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebhk : P.b 7 10) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 79210293429025 0 1 2 11 6 5 4 10 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcl (P.bs ebgl) (P.bs ebfg) (P.bs ebef) ebek (P.bs ebhk) ebhi (P.bs ebai))
theorem cybabcdgfekhi (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (ebhk : P.b 7 10) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 8841549267745 0 1 2 3 6 5 4 10 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdg (P.bs ebfg) (P.bs ebef) ebek (P.bs ebhk) ebhi (P.bs ebai))
theorem cybaihkefgbcj (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbg : P.b 1 6) (ebcj : P.b 2 9) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (ebhk : P.b 7 10) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 5094760581505 0 8 7 10 4 5 6 1 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebai (P.bs ebhi) ebhk (P.bs ebek) ebef ebfg (P.bs ebbg) ebbc ebcj (P.bs ebaj))
theorem cybabcdekhgfi (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhk : P.b 7 10) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 6642042487585 0 1 2 3 4 10 7 6 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebek (P.bs ebhk) (P.bs ebgh) (P.bs ebfg) ebfi (P.bs ebai))
theorem cyrakhfdibjgl (erak : P.r 0 10) (eral : P.r 0 11) (erbi : P.r 1 8) (erbj : P.r 1 9) (erdf : P.r 3 5) (erdi : P.r 3 8) (erfh : P.r 5 7) (ergj : P.r 6 9) (ergl : P.r 6 11) (erhk : P.r 7 10) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 178697369833585 0 10 7 5 3 8 1 9 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erhk) (P.rs erfh) (P.rs erdf) erdi (P.rs erbi) erbj (P.rs ergj) ergl (P.rs eral))
theorem cyrakhjgibdfl (erak : P.r 0 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbi : P.r 1 8) (erdf : P.r 3 5) (erfl : P.r 5 11) (ergi : P.r 6 8) (ergj : P.r 6 9) (erhj : P.r 7 9) (erhk : P.r 7 10) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 178422430072945 0 10 7 9 6 8 1 3 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erhk) erhj (P.rs ergj) ergi (P.rs erbi) erbd erdf erfl (P.rs eral))
theorem cybaihgkefcdm (ebai : P.b 0 8) (ebam : P.b 0 12) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 2820256795367425 0 8 7 6 10 4 5 2 3 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebai (P.bs ebhi) (P.bs ebgh) ebgk (P.bs ebek) ebef (P.bs ebcf) ebcd ebdm (P.bs ebam))
theorem cybabcdeklghi (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebek : P.b 4 10) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebkl : P.b 10 11) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 129787872232225 0 1 2 3 4 10 11 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebek ebkl (P.bs ebgl) ebgh ebhi (P.bs ebai))
theorem cyrbidfhkclgj (erbi : P.r 1 8) (erbj : P.r 1 9) (erck : P.r 2 10) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdi : P.r 3 8) (erfh : P.r 5 7) (ergj : P.r 6 9) (ergl : P.r 6 11) (erhk : P.r 7 10) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 148031840204560 1 8 3 5 7 10 2 11 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbi (P.rs erdi) erdf erfh erhk (P.rs erck) ercl (P.rs ergl) ergj (P.rs erbj))
theorem cyrbdflckhjgi (erbd : P.r 1 3) (erbi : P.r 1 8) (erck : P.r 2 10) (ercl : P.r 2 11) (erdf : P.r 3 5) (erfl : P.r 5 11) (ergi : P.r 6 8) (ergj : P.r 6 9) (erhj : P.r 7 9) (erhk : P.r 7 10) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 77560552629520 1 3 5 11 2 10 7 9 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfl (P.rs ercl) erck (P.rs erhk) erhj (P.rs ergj) ergi (P.rs erbi))
theorem cyrahfbdijlck (erah : P.r 0 7) (erak : P.r 0 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erck : P.r 2 10) (ercl : P.r 2 11) (erdi : P.r 3 8) (erfh : P.r 5 7) (erij : P.r 8 9) (erjl : P.r 9 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 152239950813505 0 7 5 1 3 8 9 11 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erah (P.rs erfh) (P.rs erbf) erbd erdi erij erjl (P.rs ercl) erck (P.rs erak))
theorem cybahigfejcdm (ebah : P.b 0 7) (ebam : P.b 0 12) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgi : P.b 6 8) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 2815244298000385 0 7 8 6 5 4 9 2 3 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebah ebhi (P.bs ebgi) (P.bs ebfg) (P.bs ebef) ebej (P.bs ebcj) ebcd ebdm (P.bs ebam))
theorem cyrbdfhjlikcm (erbd : P.r 1 3) (erbm : P.r 1 12) (erck : P.r 2 10) (ercm : P.r 2 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erik : P.r 8 10) (eril : P.r 8 11) (erjl : P.r 9 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 2929473715448080 1 3 5 7 9 11 8 10 2 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj erjl (P.rs eril) erik (P.rs erck) ercm (P.rs erbm))
theorem cyrbikjhfdlem (erbi : P.r 1 8) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdl : P.r 3 11) (erel : P.r 4 11) (erem : P.r 4 12) (erfh : P.r 5 7) (erhj : P.r 7 9) (erik : P.r 8 10) (erjk : P.r 9 10) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 2959070607274000 1 8 10 9 7 5 3 11 4 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbi erik (P.rs erjk) (P.rs erhj) (P.rs erfh) (P.rs erdf) erdl (P.rs erel) erem (P.rs erbm))
theorem cyrbilkhfdjgm (erbi : P.r 1 8) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdj : P.r 3 9) (erfh : P.r 5 7) (ergj : P.r 6 9) (ergm : P.r 6 12) (erhk : P.r 7 10) (eril : P.r 8 11) (erkl : P.r 10 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 2872484216991760 1 8 11 10 7 5 3 9 6 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbi eril (P.rs erkl) (P.rs erhk) (P.rs erfh) (P.rs erdf) erdj (P.rs ergj) ergm (P.rs erbm))
theorem deg12_0246 (ebam : P.b 0 12) (ebcm : P.b 2 12) (ebem : P.b 4 12) (ebgm : P.b 6 12) : False :=
  forbid4 P 12 0 2 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebam) (P.bs ebcm) (P.bs ebem) (P.bs ebgm)
theorem fork6_12 (l : P.r 6 12 → False) (r : P.b 6 12 → False) : False :=
  (P.casesAt 6 12 (by decide) (by decide) (by decide)).elim l r
theorem cyrahfbdijglk (erah : P.r 0 7) (erak : P.r 0 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdi : P.r 3 8) (erfh : P.r 5 7) (ergj : P.r 6 9) (ergl : P.r 6 11) (erij : P.r 8 9) (erkl : P.r 10 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 169832271073345 0 7 5 1 3 8 9 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erah (P.rs erfh) (P.rs erbf) erbd erdi erij (P.rs ergj) ergl (P.rs erkl) (P.rs erak))
theorem cyrbdhjglikcf (erbd : P.r 1 3) (erbf : P.r 1 5) (ercf : P.r 2 5) (erck : P.r 2 10) (erdh : P.r 3 7) (ergj : P.r 6 9) (ergl : P.r 6 11) (erhj : P.r 7 9) (erik : P.r 8 10) (eril : P.r 8 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 114655051655440 1 3 7 9 6 11 8 10 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdh erhj (P.rs ergj) ergl (P.rs eril) erik (P.rs erck) ercf (P.rs erbf))
theorem cyraklgjhfdbm (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbm : P.r 1 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergj : P.r 6 9) (ergl : P.r 6 11) (erhj : P.r 7 9) (erkl : P.r 10 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 2870070630973585 0 10 11 6 9 7 5 3 1 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak erkl (P.rs ergl) ergj (P.rs erhj) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbm (P.rs eram))
theorem cyraklgjhfbdm (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdm : P.r 3 12) (erfh : P.r 5 7) (ergj : P.r 6 9) (ergl : P.r 6 11) (erhj : P.r 7 9) (erkl : P.r 10 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 2870070630977665 0 10 11 6 9 7 5 1 3 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak erkl (P.rs ergl) ergj (P.rs erhj) (P.rs erfh) (P.rs erbf) erbd erdm (P.rs eram))
theorem cybabmdcfekgh (ebab : P.b 0 1) (ebah : P.b 0 7) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebgh : P.b 6 7) (ebgk : P.b 6 10) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 853223865271585 0 1 12 3 2 5 4 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbm (P.bs ebdm) (P.bs ebcd) ebcf (P.bs ebef) ebek (P.bs ebgk) ebgh (P.bs ebah))
theorem cyrbiklgjhfdm (erbi : P.r 1 8) (erbm : P.r 1 12) (erdf : P.r 3 5) (erdm : P.r 3 12) (erfh : P.r 5 7) (ergj : P.r 6 9) (ergl : P.r 6 11) (erhj : P.r 7 9) (erik : P.r 8 10) (erkl : P.r 10 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 2888839924322320 1 8 10 11 6 9 7 5 3 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbi erik erkl (P.rs ergl) ergj (P.rs erhj) (P.rs erfh) (P.rs erdf) erdm (P.rs erbm))
theorem cybafgkejcdhi (ebaf : P.b 0 5) (ebai : P.b 0 8) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebdh : P.b 3 7) (ebej : P.b 4 9) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgk : P.b 6 10) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 4855781754625 0 5 6 10 4 9 2 3 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaf ebfg ebgk (P.bs ebek) ebej (P.bs ebcj) ebcd ebdh ebhi (P.bs ebai))
theorem cyrafbijgdkch (eraf : P.r 0 5) (erah : P.r 0 7) (erbf : P.r 1 5) (erbi : P.r 1 8) (erch : P.r 2 7) (erck : P.r 2 10) (erdg : P.r 3 6) (erdk : P.r 3 10) (ergj : P.r 6 9) (erij : P.r 8 9) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 9159657421105 0 5 1 8 9 6 3 10 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eraf (P.rs erbf) erbi erij (P.rs ergj) (P.rs erdg) erdk (P.rs erck) erch (P.rs erah))
theorem cybabcdekgfhi (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfh : P.b 5 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 6642561532705 0 1 2 3 4 10 6 5 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebek (P.bs ebgk) (P.bs ebfg) ebfh ebhi (P.bs ebai))
theorem cybabcjkefghi (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebcj : P.b 2 9) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebjk : P.b 9 10) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 5817943589665 0 1 2 9 10 4 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcj ebjk (P.bs ebek) ebef ebfg ebgh ebhi (P.bs ebai))
theorem cybabcdekfghi (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebfk : P.b 5 10) (ebgh : P.b 6 7) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 6642577261345 0 1 2 3 4 10 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebek (P.bs ebfk) ebfg ebgh ebhi (P.bs ebai))
theorem fork4_10 (l : P.r 4 10 → False) (r : P.b 4 10 → False) : False :=
  (P.casesAt 4 10 (by decide) (by decide) (by decide)).elim l r
theorem cyrbdijglhkcf (erbd : P.r 1 3) (erbf : P.r 1 5) (ercf : P.r 2 5) (erck : P.r 2 10) (erdi : P.r 3 8) (ergj : P.r 6 9) (ergl : P.r 6 11) (erhk : P.r 7 10) (erhl : P.r 7 11) (erij : P.r 8 9) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 114638945528080 1 3 8 9 6 11 7 10 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdi erij (P.rs ergj) ergl (P.rs erhl) erhk (P.rs erck) ercf (P.rs erbf))
theorem cybabmdcfeghi (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebeg : P.b 4 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 844470436709665 0 1 12 3 2 5 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbm (P.bs ebdm) (P.bs ebcd) ebcf (P.bs ebef) ebeg ebgh ebhi (P.bs ebai))
theorem cyragibjdfkch (erag : P.r 0 6) (erah : P.r 0 7) (erbi : P.r 1 8) (erbj : P.r 1 9) (erch : P.r 2 7) (erck : P.r 2 10) (erdf : P.r 3 5) (erdj : P.r 3 9) (erfk : P.r 5 10) (ergi : P.r 6 8) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 9155300583745 0 6 8 1 9 3 5 10 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erag ergi (P.rs erbi) erbj (P.rs erdj) erdf erfk (P.rs erck) erch (P.rs erah))
theorem cybabcjedkihg (ebab : P.b 0 1) (ebag : P.b 0 6) (ebbc : P.b 1 2) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdk : P.b 3 10) (ebej : P.b 4 9) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebik : P.b 8 10) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 8008403084065 0 1 2 9 4 3 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcj (P.bs ebej) (P.bs ebde) ebdk (P.bs ebik) (P.bs ebhi) (P.bs ebgh) (P.bs ebag))
theorem cybabchgfedki (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebdk : P.b 3 10) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebik : P.b 8 10) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 9939718734625 0 1 2 7 6 5 4 3 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebch (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) ebdk (P.bs ebik) (P.bs ebai))
theorem cybahgfejcdki (ebah : P.b 0 7) (ebai : P.b 0 8) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebdk : P.b 3 10) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebik : P.b 8 10) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 10351462942465 0 7 6 5 4 9 2 3 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebah (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebej (P.bs ebcj) ebcd ebdk (P.bs ebik) (P.bs ebai))
theorem cybabcdkigfej (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdk : P.b 3 10) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgi : P.b 6 8) (ebik : P.b 8 10) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 6210649146145 0 1 2 3 10 8 6 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdk (P.bs ebik) (P.bs ebgi) (P.bs ebfg) (P.bs ebef) ebej (P.bs ebaj))
theorem cyrahbdfjgiek (erah : P.r 0 7) (erak : P.r 0 10) (erbd : P.r 1 3) (erbh : P.r 1 7) (erdf : P.r 3 5) (erei : P.r 4 8) (erek : P.r 4 10) (erfj : P.r 5 9) (ergi : P.r 6 8) (ergj : P.r 6 9) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 11442453037105 0 7 1 3 5 9 6 8 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erah (P.rs erbh) erbd erdf erfj (P.rs ergj) ergi (P.rs erei) erek (P.rs erak))
theorem cyragidfjbkch (erag : P.r 0 6) (erah : P.r 0 7) (erbj : P.r 1 9) (erbk : P.r 1 10) (erch : P.r 2 7) (erck : P.r 2 10) (erdf : P.r 3 5) (erdi : P.r 3 8) (erfj : P.r 5 9) (ergi : P.r 6 8) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 9224017955185 0 6 8 3 5 9 1 10 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erag ergi (P.rs erdi) erdf erfj (P.rs erbj) erbk (P.rs erck) erch (P.rs erah))
theorem cybabcdkfeihg (ebab : P.b 0 1) (ebag : P.b 0 6) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdk : P.b 3 10) (ebef : P.b 4 5) (ebei : P.b 4 8) (ebfk : P.b 5 10) (ebgh : P.b 6 7) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 5534508335905 0 1 2 3 10 5 4 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdk (P.bs ebfk) (P.bs ebef) ebei (P.bs ebhi) (P.bs ebgh) (P.bs ebag))
theorem cybabchgfkdei (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebdk : P.b 3 10) (ebei : P.b 4 8) (ebfg : P.b 5 6) (ebfk : P.b 5 10) (ebgh : P.b 6 7) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 7740695610145 0 1 2 7 6 5 10 3 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebch (P.bs ebgh) (P.bs ebfg) ebfk (P.bs ebdk) ebde ebei (P.bs ebai))
theorem cybaihbcdkfej (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbh : P.b 1 7) (ebcd : P.b 2 3) (ebdk : P.b 3 10) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfk : P.b 5 10) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 8393180407105 0 8 7 1 2 3 10 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebai (P.bs ebhi) (P.bs ebbh) ebbc ebcd ebdk (P.bs ebfk) (P.bs ebef) ebej (P.bs ebaj))
theorem cybabcjedkfgh (ebab : P.b 0 1) (ebah : P.b 0 7) (ebbc : P.b 1 2) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdk : P.b 3 10) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfk : P.b 5 10) (ebgh : P.b 6 7) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 7974303392545 0 1 2 9 4 3 10 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcj (P.bs ebej) (P.bs ebde) ebdk (P.bs ebfk) ebfg ebgh (P.bs ebah))
theorem cybabcjedkfgi (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdk : P.b 3 10) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfk : P.b 5 10) (ebgi : P.b 6 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 8014568710945 0 1 2 9 4 3 10 5 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcj (P.bs ebej) (P.bs ebde) ebdk (P.bs ebfk) ebfg ebgi (P.bs ebai))
theorem cybabcdkhgfej (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdk : P.b 3 10) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhk : P.b 7 10) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 6186489955105 0 1 2 3 10 7 6 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdk (P.bs ebhk) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebej (P.bs ebaj))
theorem cybabcjedkghi (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdk : P.b 3 10) (ebej : P.b 4 9) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 8016959464225 0 1 2 9 4 3 10 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcj (P.bs ebej) (P.bs ebde) ebdk (P.bs ebgk) ebgh ebhi (P.bs ebai))
theorem cybabcdkefghi (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdk : P.b 3 10) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 5543065699105 0 1 2 3 10 4 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdk (P.bs ebek) ebef ebfg ebgh ebhi (P.bs ebai))
theorem fork3_10 (l : P.r 3 10 → False) (r : P.b 3 10 → False) : False :=
  (P.casesAt 3 10 (by decide) (by decide) (by decide)).elim l r
theorem cyrbdfjgkelci (erbd : P.r 1 3) (erbi : P.r 1 8) (erci : P.r 2 8) (ercl : P.r 2 11) (erdf : P.r 3 5) (erek : P.r 4 10) (erel : P.r 4 11) (erfj : P.r 5 9) (ergj : P.r 6 9) (ergk : P.r 6 10) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 147652473202960 1 3 5 9 6 10 4 11 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfj (P.rs ergj) ergk (P.rs erek) erel (P.rs ercl) erci (P.rs erbi))
theorem cybajedcihgfl (ebaj : P.b 0 9) (ebal : P.b 0 11) (ebcd : P.b 2 3) (ebci : P.b 2 8) (ebde : P.b 3 4) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 176087092118785 0 9 4 3 2 8 7 6 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebej) (P.bs ebde) (P.bs ebcd) ebci (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) ebfl (P.bs ebal))
theorem cyrbdflgjhkei (erbd : P.r 1 3) (erbi : P.r 1 8) (erdf : P.r 3 5) (erei : P.r 4 8) (erek : P.r 4 10) (erfl : P.r 5 11) (ergj : P.r 6 9) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 79622070411280 1 3 5 11 6 9 7 10 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfl (P.rs ergl) ergj (P.rs erhj) erhk (P.rs erek) erei (P.rs erbi))
theorem cyrbdijhkglcf (erbd : P.r 1 3) (erbf : P.r 1 5) (ercf : P.r 2 5) (ercl : P.r 2 11) (erdi : P.r 3 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erij : P.r 8 9) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 147623791044880 1 3 8 9 7 10 6 11 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdi erij (P.rs erhj) erhk (P.rs ergk) ergl (P.rs ercl) ercf (P.rs erbf))
theorem cyrbekhjglidf (erbe : P.r 1 4) (erbf : P.r 1 5) (erdf : P.r 3 5) (erdi : P.r 3 8) (erek : P.r 4 10) (ergj : P.r 6 9) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 126822979375120 1 4 10 7 9 6 11 8 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbe erek (P.rs erhk) erhj (P.rs ergj) ergl (P.rs eril) (P.rs erdi) erdf (P.rs erbf))
theorem cyrakgjfdblcm (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbl : P.r 1 11) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erfj : P.r 5 9) (ergj : P.r 6 9) (ergk : P.r 6 10) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 2957961212225905 0 10 6 9 5 3 1 11 2 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs ergk) ergj (P.rs erfj) (P.rs erdf) (P.rs erbd) erbl (P.rs ercl) ercm (P.rs eram))
theorem cybabmcfghied (ebab : P.b 0 1) (ebad : P.b 0 3) (ebbm : P.b 1 12) (ebcf : P.b 2 5) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebei : P.b 4 8) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 844461275456545 0 1 12 2 5 6 7 8 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbm (P.bs ebcm) ebcf ebfg ebgh ebhi (P.bs ebei) (P.bs ebde) (P.bs ebad))
theorem cybadeihgfcbm (ebad : P.b 0 3) (ebam : P.b 0 12) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcf : P.b 2 5) (ebde : P.b 3 4) (ebei : P.b 4 8) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 2814768397363345 0 3 4 8 7 6 5 2 1 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebad ebde ebei (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebcf) (P.bs ebbc) ebbm (P.bs ebam))
theorem cybabcdelhigf (ebab : P.b 0 1) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgi : P.b 6 8) (ebhi : P.b 7 8) (ebhl : P.b 7 11) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 105589516878625 0 1 2 3 4 11 7 8 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebel (P.bs ebhl) ebhi (P.bs ebgi) (P.bs ebfg) (P.bs ebaf))
theorem cybabcdelhifg (ebab : P.b 0 1) (ebag : P.b 0 6) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebhi : P.b 7 8) (ebhl : P.b 7 11) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 105589532607265 0 1 2 3 4 11 7 8 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebel (P.bs ebhl) ebhi (P.bs ebfi) ebfg (P.bs ebag))
theorem cyrbdfjgkhlci (erbd : P.r 1 3) (erbi : P.r 1 8) (erci : P.r 2 8) (ercl : P.r 2 11) (erdf : P.r 3 5) (erfj : P.r 5 9) (ergj : P.r 6 9) (ergk : P.r 6 10) (erhk : P.r 7 10) (erhl : P.r 7 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 147654351792400 1 3 5 9 6 10 7 11 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfj (P.rs ergj) ergk (P.rs erhk) erhl (P.rs ercl) erci (P.rs erbi))
theorem cyrbdflhjgkei (erbd : P.r 1 3) (erbi : P.r 1 8) (erdf : P.r 3 5) (erei : P.r 4 8) (erek : P.r 4 10) (erfl : P.r 5 11) (ergj : P.r 6 9) (ergk : P.r 6 10) (erhj : P.r 7 9) (erhl : P.r 7 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 79621567094800 1 3 5 11 7 9 6 10 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfl (P.rs erhl) erhj (P.rs ergj) ergk (P.rs erek) erei (P.rs erbi))
theorem cyrbdhjgkifcl (erbd : P.r 1 3) (erbl : P.r 1 11) (ercf : P.r 2 5) (ercl : P.r 2 11) (erdh : P.r 3 7) (erfi : P.r 5 8) (ergj : P.r 6 9) (ergk : P.r 6 10) (erhj : P.r 7 9) (erik : P.r 8 10) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 182824770480400 1 3 7 9 6 10 8 5 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdh erhj (P.rs ergj) ergk (P.rs erik) (P.rs erfi) (P.rs ercf) ercl (P.rs erbl))
theorem cyrbdfhlijgke (erbd : P.r 1 3) (erbe : P.r 1 4) (erdf : P.r 3 5) (erek : P.r 4 10) (erfh : P.r 5 7) (ergj : P.r 6 9) (ergk : P.r 6 10) (erhl : P.r 7 11) (erij : P.r 8 9) (eril : P.r 8 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 98364552781840 1 3 5 7 11 8 9 6 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhl (P.rs eril) erij (P.rs ergj) ergk (P.rs erek) (P.rs erbe))
theorem cybaihdcjefgl (ebai : P.b 0 8) (ebal : P.b 0 11) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebdh : P.b 3 7) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgl : P.b 6 11) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 176343732405505 0 8 7 3 2 9 4 5 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebai (P.bs ebhi) (P.bs ebdh) (P.bs ebcd) ebcj (P.bs ebej) ebef ebfg ebgl (P.bs ebal))
theorem deg11_0467 (ebal : P.b 0 11) (ebel : P.b 4 11) (ebgl : P.b 6 11) (ebhl : P.b 7 11) : False :=
  forbid4 P 11 0 4 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebal) (P.bs ebel) (P.bs ebgl) (P.bs ebhl)
theorem cybabcdelfghi (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfl : P.b 5 11) (ebgh : P.b 6 7) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 105598623761185 0 1 2 3 4 11 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebel (P.bs ebfl) ebfg ebgh ebhi (P.bs ebai))
theorem cyrbfdilgkehj (erbf : P.r 1 5) (erbj : P.r 1 9) (erdf : P.r 3 5) (erdi : P.r 3 8) (ereh : P.r 4 7) (erek : P.r 4 10) (ergk : P.r 6 10) (ergl : P.r 6 11) (erhj : P.r 7 9) (eril : P.r 8 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 96364405469200 1 5 3 8 11 6 10 4 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf (P.rs erdf) erdi eril (P.rs ergl) ergk (P.rs erek) ereh erhj (P.rs erbj))
theorem cybadmbcjehgf (ebad : P.b 0 3) (ebaf : P.b 0 5) (ebbc : P.b 1 2) (ebbm : P.b 1 12) (ebcj : P.b 2 9) (ebdm : P.b 3 12) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 844839556425025 0 3 12 1 2 9 4 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebad ebdm (P.bs ebbm) ebbc ebcj (P.bs ebej) ebeh (P.bs ebgh) (P.bs ebfg) (P.bs ebaf))
theorem cybaihgfedckl (ebai : P.b 0 8) (ebal : P.b 0 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebkl : P.b 10 11) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 185826933110785 0 8 7 6 5 4 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebai (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebck ebkl (P.bs ebal))
theorem cyrakgifdbjhl (erak : P.r 0 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbj : P.r 1 9) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erhj : P.r 7 9) (erhl : P.r 7 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 178690290901105 0 10 6 8 5 3 1 9 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs ergk) ergi (P.rs erfi) (P.rs erdf) (P.rs erbd) erbj (P.rs erhj) erhl (P.rs eral))
theorem cyrahjbdfiglk (erah : P.r 0 7) (erak : P.r 0 10) (erbd : P.r 1 3) (erbj : P.r 1 9) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergl : P.r 6 11) (erhj : P.r 7 9) (erkl : P.r 10 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 169561691279425 0 7 9 1 3 5 8 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erah erhj (P.rs erbj) erbd erdf erfi (P.rs ergi) ergl (P.rs erkl) (P.rs erak))
theorem cybahgfebmdcj (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbe : P.b 1 4) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 1971012623501665 0 7 6 5 4 1 12 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebah (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebbe) ebbm (P.bs ebdm) (P.bs ebcd) ebcj (P.bs ebaj))
theorem cybabcklhgfej (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebck : P.b 2 10) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhl : P.b 7 11) (ebkl : P.b 10 11) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 93047908533025 0 1 2 10 11 7 6 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebck ebkl (P.bs ebhl) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebej (P.bs ebaj))
theorem cyrbdfiglkehj (erbd : P.r 1 3) (erbj : P.r 1 9) (erdf : P.r 3 5) (ereh : P.r 4 7) (erek : P.r 4 10) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergl : P.r 6 11) (erhj : P.r 7 9) (erkl : P.r 10 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 113956575780880 1 3 5 8 6 11 10 4 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfi (P.rs ergi) ergl (P.rs erkl) (P.rs erek) ereh erhj (P.rs erbj))
theorem cyrbkjgifdlcm (erbk : P.r 1 10) (erbm : P.r 1 12) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdl : P.r 3 11) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erjk : P.r 9 10) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 2957913985415440 1 10 9 6 8 5 3 11 2 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbk (P.rs erjk) (P.rs ergj) ergi (P.rs erfi) (P.rs erdf) erdl (P.rs ercl) ercm (P.rs erbm))
theorem cyrbdfigjlkem (erbd : P.r 1 3) (erbm : P.r 1 12) (erdf : P.r 3 5) (erek : P.r 4 10) (erem : P.r 4 12) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erjl : P.r 9 11) (erkl : P.r 10 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 2947120746799120 1 3 5 8 6 9 11 10 4 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfi (P.rs ergi) ergj erjl (P.rs erkl) (P.rs erek) erem (P.rs erbm))
theorem cyrbdfigkeljh (erbd : P.r 1 3) (erbh : P.r 1 7) (erdf : P.r 3 5) (erek : P.r 4 10) (erel : P.r 4 11) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erhj : P.r 7 9) (erjl : P.r 9 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 147972985135120 1 3 5 8 6 10 4 11 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfi (P.rs ergi) ergk (P.rs erek) erel (P.rs erjl) (P.rs erhj) (P.rs erbh))
theorem cybabmdcjefgh (ebab : P.b 0 1) (ebah : P.b 0 7) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 844840091206945 0 1 12 3 2 9 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbm (P.bs ebdm) (P.bs ebcd) ebcj (P.bs ebej) ebef ebfg ebgh (P.bs ebah))
theorem cyrafbdgijhlk (eraf : P.r 0 5) (erak : P.r 0 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdg : P.r 3 6) (ergi : P.r 6 8) (erhj : P.r 7 9) (erhl : P.r 7 11) (erij : P.r 8 9) (erkl : P.r 10 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 169833830301745 0 5 1 3 6 8 9 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eraf (P.rs erbf) erbd erdg ergi erij (P.rs erhj) erhl (P.rs erkl) (P.rs erak))
theorem cyrbdfigjhlke (erbd : P.r 1 3) (erbe : P.r 1 4) (erdf : P.r 3 5) (erek : P.r 4 10) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erhj : P.r 7 9) (erhl : P.r 7 11) (erkl : P.r 10 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 151064556478480 1 3 5 8 6 9 7 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfi (P.rs ergi) ergj (P.rs erhj) erhl (P.rs erkl) (P.rs erek) (P.rs erbe))
theorem cybaihkcdefgl (ebai : P.b 0 8) (ebal : P.b 0 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebhk : P.b 7 10) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 180329462064385 0 8 7 10 2 3 4 5 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebai (P.bs ebhi) ebhk (P.bs ebck) ebcd ebde ebef ebfg ebgl (P.bs ebal))
theorem cybaihkcdgfej (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebdg : P.b 3 6) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (ebhk : P.b 7 10) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 5094762964225 0 8 7 10 2 3 6 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebai (P.bs ebhi) ebhk (P.bs ebck) ebcd ebdg (P.bs ebfg) (P.bs ebef) ebej (P.bs ebaj))
theorem cybabckhigfej (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebck : P.b 2 10) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgi : P.b 6 8) (ebhi : P.b 7 8) (ebhk : P.b 7 10) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 5112479679265 0 1 2 10 7 8 6 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebck (P.bs ebhk) ebhi (P.bs ebgi) (P.bs ebfg) (P.bs ebef) ebej (P.bs ebaj))
theorem cybaifghkcdej (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhk : P.b 7 10) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 7294267524865 0 8 5 6 7 10 2 3 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebai (P.bs ebfi) ebfg ebgh ebhk (P.bs ebck) ebcd ebde ebej (P.bs ebaj))
theorem cyrakifhdbjgl (erak : P.r 0 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbj : P.r 1 9) (erdh : P.r 3 7) (erfh : P.r 5 7) (erfi : P.r 5 8) (ergj : P.r 6 9) (ergl : P.r 6 11) (erik : P.r 8 10) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 178685021806705 0 10 8 5 7 3 1 9 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erik) (P.rs erfi) erfh (P.rs erdh) (P.rs erbd) erbj (P.rs ergj) ergl (P.rs eral))
theorem cyrakhfdjgibl (erak : P.r 0 10) (eral : P.r 0 11) (erbi : P.r 1 8) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdj : P.r 3 9) (erfh : P.r 5 7) (ergi : P.r 6 8) (ergj : P.r 6 9) (erhk : P.r 7 10) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 178568487260305 0 10 7 5 3 9 6 8 1 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erhk) (P.rs erfh) (P.rs erdf) erdj (P.rs ergj) ergi (P.rs erbi) erbl (P.rs eral))
theorem cyrakehbdfijl (erak : P.r 0 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbh : P.r 1 7) (erdf : P.r 3 5) (ereh : P.r 4 7) (erek : P.r 4 10) (erfi : P.r 5 8) (erij : P.r 8 9) (erjl : P.r 9 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 178774800031825 0 10 4 7 1 3 5 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erek) ereh (P.rs erbh) erbd erdf erfi erij erjl (P.rs eral))
theorem cyragjbdfhlik (erag : P.r 0 6) (erak : P.r 0 10) (erbd : P.r 1 3) (erbj : P.r 1 9) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergj : P.r 6 9) (erhl : P.r 7 11) (erik : P.r 8 10) (eril : P.r 8 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 151979336683585 0 6 9 1 3 5 7 11 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erag ergj (P.rs erbj) erbd erdf erfh erhl (P.rs eril) erik (P.rs erak))
theorem cybagihebmdcj (ebag : P.b 0 6) (ebaj : P.b 0 9) (ebbe : P.b 1 4) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebdm : P.b 3 12) (ebeh : P.b 4 7) (ebgi : P.b 6 8) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 1971026024302945 0 6 8 7 4 1 12 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebag ebgi (P.bs ebhi) (P.bs ebeh) (P.bs ebbe) ebbm (P.bs ebdm) (P.bs ebcd) ebcj (P.bs ebaj))
theorem cybabckglihej (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebck : P.b 2 10) (ebeh : P.b 4 7) (ebej : P.b 4 9) (ebgk : P.b 6 10) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebil : P.b 8 11) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 110670654276385 0 1 2 10 6 11 8 7 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebck (P.bs ebgk) ebgl (P.bs ebil) (P.bs ebhi) (P.bs ebeh) ebej (P.bs ebaj))
theorem cybaihglkcdej (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebej : P.b 4 9) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebkl : P.b 10 11) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 95254657730305 0 8 7 6 11 10 2 3 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebai (P.bs ebhi) (P.bs ebgh) ebgl (P.bs ebkl) (P.bs ebck) ebcd ebde ebej (P.bs ebaj))
theorem cyrbikjhfdlcm (erbi : P.r 1 8) (erbm : P.r 1 12) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erdl : P.r 3 11) (erfh : P.r 5 7) (erhj : P.r 7 9) (erik : P.r 8 10) (erjk : P.r 9 10) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 2959070606686480 1 8 10 9 7 5 3 11 2 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbi erik (P.rs erjk) (P.rs erhj) (P.rs erfh) (P.rs erdf) erdl (P.rs ercl) ercm (P.rs erbm))
theorem cyrbdfhjlikem (erbd : P.r 1 3) (erbm : P.r 1 12) (erdf : P.r 3 5) (erek : P.r 4 10) (erem : P.r 4 12) (erfh : P.r 5 7) (erhj : P.r 7 9) (erik : P.r 8 10) (eril : P.r 8 11) (erjl : P.r 9 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 2929473716035600 1 3 5 7 9 11 8 10 4 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj erjl (P.rs eril) erik (P.rs erek) erem (P.rs erbm))
theorem cyrbigjdfhkel (erbi : P.r 1 8) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdj : P.r 3 9) (erek : P.r 4 10) (erel : P.r 4 11) (erfh : P.r 5 7) (ergi : P.r 6 8) (ergj : P.r 6 9) (erhk : P.r 7 10) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 185003357589520 1 8 6 9 3 5 7 10 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbi (P.rs ergi) ergj (P.rs erdj) erdf erfh erhk (P.rs erek) erel (P.rs erbl))
theorem cyrahbdfijlek (erah : P.r 0 7) (erak : P.r 0 10) (erbd : P.r 1 3) (erbh : P.r 1 7) (erdf : P.r 3 5) (erek : P.r 4 10) (erel : P.r 4 11) (erfi : P.r 5 8) (erij : P.r 8 9) (erjl : P.r 9 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 152239953494065 0 7 1 3 5 8 9 11 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erah (P.rs erbh) erbd erdf erfi erij erjl (P.rs erel) erek (P.rs erak))
theorem cyrbdfijglkeh (erbd : P.r 1 3) (erbh : P.r 1 7) (erdf : P.r 3 5) (ereh : P.r 4 7) (erek : P.r 4 10) (erfi : P.r 5 8) (ergj : P.r 6 9) (ergl : P.r 6 11) (erij : P.r 8 9) (erkl : P.r 10 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 132304961347600 1 3 5 8 9 6 11 10 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfi erij (P.rs ergj) ergl (P.rs erkl) (P.rs erek) ereh (P.rs erbh))
theorem cyrafbdhjglik (eraf : P.r 0 5) (erak : P.r 0 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (ergj : P.r 6 9) (ergl : P.r 6 11) (erhj : P.r 7 9) (erik : P.r 8 10) (eril : P.r 8 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 152185037930545 0 5 1 3 7 9 6 11 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eraf (P.rs erbf) erbd erdh erhj (P.rs ergj) ergl (P.rs eril) erik (P.rs erak))
theorem cyrbdfhjglike (erbd : P.r 1 3) (erbe : P.r 1 4) (erdf : P.r 3 5) (erek : P.r 4 10) (erfh : P.r 5 7) (ergj : P.r 6 9) (ergl : P.r 6 11) (erhj : P.r 7 9) (erik : P.r 8 10) (eril : P.r 8 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 133420042297360 1 3 5 7 9 6 11 8 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj (P.rs ergj) ergl (P.rs eril) erik (P.rs erek) (P.rs erbe))
theorem cyradbfhjglik (erad : P.r 0 3) (erak : P.r 0 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erfh : P.r 5 7) (ergj : P.r 6 9) (ergl : P.r 6 11) (erhj : P.r 7 9) (erik : P.r 8 10) (eril : P.r 8 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 152185040019505 0 3 1 5 7 9 6 11 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erad (P.rs erbd) erbf erfh erhj (P.rs ergj) ergl (P.rs eril) erik (P.rs erak))
theorem cybaihfgkcdej (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfh : P.b 5 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 7293748479745 0 8 7 5 6 10 2 3 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebai (P.bs ebhi) (P.bs ebfh) ebfg ebgk (P.bs ebck) ebcd ebde ebej (P.bs ebaj))
theorem cybaihdckgfej (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebdh : P.b 3 7) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgk : P.b 6 10) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 7293786211585 0 8 7 3 2 10 6 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebai (P.bs ebhi) (P.bs ebdh) (P.bs ebcd) ebck (P.bs ebgk) (P.bs ebfg) (P.bs ebef) ebej (P.bs ebaj))
theorem cybaihbckgfej (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbh : P.b 1 7) (ebck : P.b 2 10) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgk : P.b 6 10) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 7293786195265 0 8 7 1 2 10 6 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebai (P.bs ebhi) (P.bs ebbh) ebbc ebck (P.bs ebgk) (P.bs ebfg) (P.bs ebef) ebej (P.bs ebaj))
theorem cybabckghifej (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebck : P.b 2 10) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 5117009527585 0 1 2 10 6 7 8 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebck (P.bs ebgk) ebgh ebhi (P.bs ebfi) (P.bs ebef) ebej (P.bs ebaj))
theorem cyrbfdikhjgcl (erbf : P.r 1 5) (erbl : P.r 1 11) (ercg : P.r 2 6) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdi : P.r 3 8) (ergj : P.r 6 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 181919381731600 1 5 3 8 10 7 9 6 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf (P.rs erdf) erdi erik (P.rs erhk) erhj (P.rs ergj) (P.rs ercg) ercl (P.rs erbl))
theorem cyrakbdfjglcm (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbk : P.r 1 10) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erfj : P.r 5 9) (ergj : P.r 6 9) (ergl : P.r 6 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 2958098718279985 0 10 1 3 5 9 6 11 2 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erbk) erbd erdf erfj (P.rs ergj) ergl (P.rs ercl) ercm (P.rs eram))
theorem cybadebcfgihl (ebad : P.b 0 3) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcf : P.b 2 5) (ebde : P.b 3 4) (ebfg : P.b 5 6) (ebgi : P.b 6 8) (ebhi : P.b 7 8) (ebhl : P.b 7 11) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 175958760039745 0 3 4 1 2 5 6 8 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebad ebde (P.bs ebbe) ebbc ebcf ebfg ebgi (P.bs ebhi) ebhl (P.bs ebal))
theorem cybadebcgfihl (ebad : P.b 0 3) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebbe : P.b 1 4) (ebcg : P.b 2 6) (ebde : P.b 3 4) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebhi : P.b 7 8) (ebhl : P.b 7 11) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 175958744311105 0 3 4 1 2 6 5 8 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebad ebde (P.bs ebbe) ebbc ebcg (P.bs ebfg) ebfi (P.bs ebhi) ebhl (P.bs ebal))
theorem cyrbdfjhkglci (erbd : P.r 1 3) (erbi : P.r 1 8) (erci : P.r 2 8) (ercl : P.r 2 11) (erdf : P.r 3 5) (erfj : P.r 5 9) (ergk : P.r 6 10) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 147653848475920 1 3 5 9 7 10 6 11 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfj (P.rs erhj) erhk (P.rs ergk) ergl (P.rs ercl) erci (P.rs erbi))
theorem cybajelhgfcdm (ebaj : P.b 0 9) (ebam : P.b 0 12) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebdm : P.b 3 12) (ebej : P.b 4 9) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhl : P.b 7 11) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 2885257400653825 0 9 4 11 7 6 5 2 3 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebaj (P.bs ebej) ebel (P.bs ebhl) (P.bs ebgh) (P.bs ebfg) (P.bs ebcf) ebcd ebdm (P.bs ebam))
theorem cybabcdelhgfi (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebfi : P.b 5 8) (ebgh : P.b 6 7) (ebhl : P.b 7 11) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 105598088987425 0 1 2 3 4 11 7 6 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebel (P.bs ebhl) (P.bs ebgh) (P.bs ebfg) ebfi (P.bs ebai))
theorem cybaihglefcdm (ebai : P.b 0 8) (ebam : P.b 0 12) (ebcd : P.b 2 3) (ebcf : P.b 2 5) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebgh : P.b 6 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 2902720167450625 0 8 7 6 11 4 5 2 3 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebai (P.bs ebhi) (P.bs ebgh) ebgl (P.bs ebel) ebef (P.bs ebcf) ebcd ebdm (P.bs ebam))
theorem cyrbfdikgjhel (erbf : P.r 1 5) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdi : P.r 3 8) (ereh : P.r 4 7) (erel : P.r 4 11) (ergj : P.r 6 9) (ergk : P.r 6 10) (erhj : P.r 7 9) (erik : P.r 8 10) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 181919885635600 1 5 3 8 10 6 9 7 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf (P.rs erdf) erdi erik (P.rs ergk) ergj (P.rs erhj) (P.rs ereh) erel (P.rs erbl))
theorem cyraglidfbjhk (erag : P.r 0 6) (erak : P.r 0 10) (erbf : P.r 1 5) (erbj : P.r 1 9) (erdf : P.r 3 5) (erdi : P.r 3 8) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (eril : P.r 8 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 64341065879665 0 6 11 8 3 5 1 9 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erag ergl (P.rs eril) (P.rs erdi) erdf (P.rs erbf) erbj (P.rs erhj) erhk (P.rs erak))
theorem cyrbdfjgkhlei (erbd : P.r 1 3) (erbi : P.r 1 8) (erdf : P.r 3 5) (erei : P.r 4 8) (erel : P.r 4 11) (erfj : P.r 5 9) (ergj : P.r 6 9) (ergk : P.r 6 10) (erhk : P.r 7 10) (erhl : P.r 7 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 147654352379920 1 3 5 9 6 10 7 11 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfj (P.rs ergj) ergk (P.rs erhk) erhl (P.rs erel) erei (P.rs erbi))
theorem cyrafbdhlijgk (eraf : P.r 0 5) (erak : P.r 0 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdh : P.r 3 7) (ergj : P.r 6 9) (ergk : P.r 6 10) (erhl : P.r 7 11) (erij : P.r 8 9) (eril : P.r 8 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 117129548415025 0 5 1 3 7 11 8 9 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eraf (P.rs erbf) erbd erdh erhl (P.rs eril) erij (P.rs ergj) ergk (P.rs erak))
theorem cybabcdeihfgl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebei : P.b 4 8) (ebfg : P.b 5 6) (ebfh : P.b 5 7) (ebgl : P.b 6 11) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 175949669024545 0 1 2 3 4 8 7 5 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebde ebei (P.bs ebhi) (P.bs ebfh) ebfg ebgl (P.bs ebal))
theorem cybabcdhiefgl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebcd : P.b 2 3) (ebdh : P.b 3 7) (ebef : P.b 4 5) (ebei : P.b 4 8) (ebfg : P.b 5 6) (ebgl : P.b 6 11) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 175949132284705 0 1 2 3 7 8 4 5 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcd ebdh ebhi (P.bs ebei) ebef ebfg ebgl (P.bs ebal))
theorem cyrahjglidfbk (erah : P.r 0 7) (erak : P.r 0 10) (erbf : P.r 1 5) (erbk : P.r 1 10) (erdf : P.r 3 5) (erdi : P.r 3 8) (ergj : P.r 6 9) (ergl : P.r 6 11) (erhj : P.r 7 9) (eril : P.r 8 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 99188587131025 0 7 9 6 11 8 3 5 1 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erah erhj (P.rs ergj) ergl (P.rs eril) (P.rs erdi) erdf (P.rs erbf) erbk (P.rs erak))
theorem cybaihgfejcdm (ebai : P.b 0 8) (ebam : P.b 0 12) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 2815240271468545 0 8 7 6 5 4 9 2 3 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebai (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebej (P.bs ebcj) ebcd ebdm (P.bs ebam))
theorem cyrahjlgifdbk (erah : P.r 0 7) (erak : P.r 0 10) (erbd : P.r 1 3) (erbk : P.r 1 10) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergl : P.r 6 11) (erhj : P.r 7 9) (erjl : P.r 9 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 81596416819345 0 7 9 11 6 8 5 3 1 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erah erhj erjl (P.rs ergl) ergi (P.rs erfi) (P.rs erdf) (P.rs erbd) erbk (P.rs erak))
theorem cyrakgifdbhjl (erak : P.r 0 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbh : P.r 1 7) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergk : P.r 6 10) (erhj : P.r 7 9) (erjl : P.r 9 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 178758741942385 0 10 6 8 5 3 1 7 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs ergk) ergi (P.rs erfi) (P.rs erdf) (P.rs erbd) erbh erhj erjl (P.rs eral))
theorem cyrablmjgifdk (erab : P.r 0 1) (erak : P.r 0 10) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdk : P.r 3 10) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erjm : P.r 9 12) (erlm : P.r 11 12) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 1190045352497185 0 1 11 12 9 6 8 5 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erab erbl erlm (P.rs erjm) (P.rs ergj) ergi (P.rs erfi) (P.rs erdf) erdk (P.rs erak))
theorem cyracljgifdbk (erac : P.r 0 2) (erak : P.r 0 10) (erbd : P.r 1 3) (erbk : P.r 1 10) (ercl : P.r 2 11) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erjl : P.r 9 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 64072413381265 0 2 11 9 6 8 5 3 1 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erac ercl (P.rs erjl) (P.rs ergj) ergi (P.rs erfi) (P.rs erdf) (P.rs erbd) erbk (P.rs erak))
theorem cyradlmjgifbk (erad : P.r 0 3) (erak : P.r 0 10) (erbf : P.r 1 5) (erbk : P.r 1 10) (erdl : P.r 3 11) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erjm : P.r 9 12) (erlm : P.r 11 12) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 1190045352468625 0 3 11 12 9 6 8 5 1 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erad erdl erlm (P.rs erjm) (P.rs ergj) ergi (P.rs erfi) (P.rs erbf) erbk (P.rs erak))
theorem cyraemjgifdbk (erae : P.r 0 4) (erak : P.r 0 10) (erbd : P.r 1 3) (erbk : P.r 1 10) (erdf : P.r 3 5) (erem : P.r 4 12) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erjm : P.r 9 12) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 855720785510545 0 4 12 9 6 8 5 3 1 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erae erem (P.rs erjm) (P.rs ergj) ergi (P.rs erfi) (P.rs erdf) (P.rs erbd) erbk (P.rs erak))
theorem cyrafblmjigdk (eraf : P.r 0 5) (erak : P.r 0 10) (erbf : P.r 1 5) (erbl : P.r 1 11) (erdg : P.r 3 6) (erdk : P.r 3 10) (ergi : P.r 6 8) (erij : P.r 8 9) (erjm : P.r 9 12) (erlm : P.r 11 12) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 1489181261991985 0 5 1 11 12 9 8 6 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eraf (P.rs erbf) erbl erlm (P.rs erjm) (P.rs erij) (P.rs ergi) (P.rs erdg) erdk (P.rs erak))
theorem cyragblmjifdk (erag : P.r 0 6) (erak : P.r 0 10) (erbg : P.r 1 6) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdk : P.r 3 10) (erfi : P.r 5 8) (erij : P.r 8 9) (erjm : P.r 9 12) (erlm : P.r 11 12) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 1489181167620145 0 6 1 11 12 9 8 5 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erag (P.rs erbg) erbl erlm (P.rs erjm) (P.rs erij) (P.rs erfi) (P.rs erdf) erdk (P.rs erak))
theorem cyraiglmjfdbk (erai : P.r 0 8) (erak : P.r 0 10) (erbd : P.r 1 3) (erbk : P.r 1 10) (erdf : P.r 3 5) (erfj : P.r 5 9) (ergi : P.r 6 8) (ergl : P.r 6 11) (erjm : P.r 9 12) (erlm : P.r 11 12) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 1489159708508305 0 8 6 11 12 9 5 3 1 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erai (P.rs ergi) ergl erlm (P.rs erjm) (P.rs erfj) (P.rs erdf) (P.rs erbd) erbk (P.rs erak))
theorem cyrajmlgifdbk (eraj : P.r 0 9) (erak : P.r 0 10) (erbd : P.r 1 3) (erbk : P.r 1 10) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergl : P.r 6 11) (erjm : P.r 9 12) (erlm : P.r 11 12) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 925952090603665 0 9 12 11 6 8 5 3 1 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eraj erjm (P.rs erlm) (P.rs ergl) ergi (P.rs erfi) (P.rs erdf) (P.rs erbd) erbk (P.rs erak))
theorem deg10_0247 (ebak : P.b 0 10) (ebck : P.b 2 10) (ebek : P.b 4 10) (ebhk : P.b 7 10) : False :=
  forbid4 P 10 0 2 4 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebak) (P.bs ebck) (P.bs ebek) (P.bs ebhk)
theorem cyrakbdfigjml (erak : P.r 0 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbk : P.r 1 10) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erjm : P.r 9 12) (erlm : P.r 11 12) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 2711971322413105 0 10 1 3 5 8 6 9 12 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erbk) erbd erdf erfi (P.rs ergi) ergj erjm (P.rs erlm) (P.rs eral))
theorem cyrakbdfigjlm (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbk : P.r 1 10) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erjl : P.r 9 11) (erlm : P.r 11 12) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 2975854113079345 0 10 1 3 5 8 6 9 11 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erbk) erbd erdf erfi (P.rs ergi) ergj erjl erlm (P.rs eram))
theorem star0
    (h1 : P.r 0 1 → P.b 0 1 → False)
    (h2 : P.r 0 2 → P.b 0 2 → False)
    (h3 : P.r 0 3 → P.b 0 3 → False)
    (h4 : P.r 0 4 → P.b 0 4 → False)
    (h5 : P.r 0 5 → P.b 0 5 → False)
    (h6 : P.r 0 6 → P.b 0 6 → False)
    (h7 : P.r 0 7 → P.b 0 7 → False)
    (h8 : P.r 0 8 → P.b 0 8 → False)
    (h9 : P.r 0 9 → P.b 0 9 → False)
    (h10 : P.r 0 10 → P.b 0 10 → False)
    (h11 : P.r 0 11 → P.b 0 11 → False)
    (h12 : P.r 0 12 → P.b 0 12 → False) : False := by
  obtain ⟨j,hi,ne,r,b⟩ := P.matched 0 (by decide)
  have cases : j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h1 r b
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
theorem cybaihgfedcml (ebai : P.b 0 8) (ebal : P.b 0 11) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (eblm : P.b 11 12) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 2709206118856705 0 8 7 6 5 4 3 2 12 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebai (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcm (P.bs eblm) (P.bs ebal))
theorem fork11_12 (l : P.r 11 12 → False) (r : P.b 11 12 → False) : False :=
  (P.casesAt 11 12 (by decide) (by decide) (by decide)).elim l r
theorem cybaihgfedcmj (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebcd : P.b 2 3) (ebcm : P.b 2 12) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebjm : P.b 9 12) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 2533971453179905 0 8 7 6 5 4 3 2 12 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebai (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcm (P.bs ebjm) (P.bs ebaj))
theorem fork9_12 (l : P.r 9 12 → False) (r : P.b 9 12 → False) : False :=
  (P.casesAt 9 12 (by decide) (by decide) (by decide)).elim l r
theorem cyracmjgifdbk (erac : P.r 0 2) (erak : P.r 0 10) (erbd : P.r 1 3) (erbk : P.r 1 10) (ercm : P.r 2 12) (erdf : P.r 3 5) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erjm : P.r 9 12) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 855720785379985 0 2 12 9 6 8 5 3 1 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erac ercm (P.rs erjm) (P.rs ergj) ergi (P.rs erfi) (P.rs erdf) (P.rs erbd) erbk (P.rs erak))
theorem cyraeljgifdbk (erae : P.r 0 4) (erak : P.r 0 10) (erbd : P.r 1 3) (erbk : P.r 1 10) (erdf : P.r 3 5) (erel : P.r 4 11) (erfi : P.r 5 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erjl : P.r 9 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 64072413511825 0 4 11 9 6 8 5 3 1 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erae erel (P.rs erjl) (P.rs ergj) ergi (P.rs erfi) (P.rs erdf) (P.rs erbd) erbk (P.rs erak))
theorem cybabckhgfeml (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbc : P.b 1 2) (ebck : P.b 2 10) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhk : P.b 7 10) (eblm : P.b 11 12) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 2713596148056865 0 1 2 10 7 6 5 4 12 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebck (P.bs ebhk) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebem (P.bs eblm) (P.bs ebal))
theorem cybabckhgfemj (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebck : P.b 2 10) (ebef : P.b 4 5) (ebem : P.b 4 12) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhk : P.b 7 10) (ebjm : P.b 9 12) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 2538361482380065 0 1 2 10 7 6 5 4 12 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebck (P.bs ebhk) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebem (P.bs ebjm) (P.bs ebaj))
theorem cybabgfedckhi (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbg : P.b 1 6) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebhi : P.b 7 8) (ebhk : P.b 7 10) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 8841513494305 0 1 6 5 4 3 2 10 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbg (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebck (P.bs ebhk) ebhi (P.bs ebai))
theorem cyrakijgdbfhl (erak : P.r 0 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdg : P.r 3 6) (erfh : P.r 5 7) (ergj : P.r 6 9) (erhl : P.r 7 11) (erij : P.r 8 9) (erik : P.r 8 10) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 178411154727025 0 10 8 9 6 3 1 5 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erik) erij (P.rs ergj) (P.rs erdg) (P.rs erbd) erbf erfh erhl (P.rs eral))
theorem cyrakdfijbhcl (erak : P.r 0 10) (eral : P.r 0 11) (erbh : P.r 1 7) (erbj : P.r 1 9) (erch : P.r 2 7) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdk : P.r 3 10) (erfi : P.r 5 8) (erij : P.r 8 9) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 178556827089265 0 10 3 5 8 9 1 7 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erdk) erdf erfi erij (P.rs erbj) erbh (P.rs erch) ercl (P.rs eral))
theorem cyrakijhdbfcl (erak : P.r 0 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (ercf : P.r 2 5) (ercl : P.r 2 11) (erdh : P.r 3 7) (erhj : P.r 7 9) (erij : P.r 8 9) (erik : P.r 8 10) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 178409997101425 0 10 8 9 7 3 1 5 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erik) erij (P.rs erhj) (P.rs erdh) (P.rs erbd) erbf (P.rs ercf) ercl (P.rs eral))
theorem cyrakiljhfdbm (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbm : P.r 1 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erik : P.r 8 10) (eril : P.r 8 11) (erjl : P.r 9 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 2887675634811025 0 10 8 11 9 7 5 3 1 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erik) eril (P.rs erjl) (P.rs erhj) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbm (P.rs eram))
theorem cybabchilgdej (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebej : P.b 4 9) (ebgl : P.b 6 11) (ebhi : P.b 7 8) (ebil : P.b 8 11) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 106262977676065 0 1 2 7 8 11 6 3 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebch ebhi ebil (P.bs ebgl) (P.bs ebdg) ebde ebej (P.bs ebaj))
theorem cyrakiljhfbdm (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdm : P.r 3 12) (erfh : P.r 5 7) (erhj : P.r 7 9) (erik : P.r 8 10) (eril : P.r 8 11) (erjl : P.r 9 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 2887675634815105 0 10 8 11 9 7 5 1 3 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erik) eril (P.rs erjl) (P.rs erhj) (P.rs erfh) (P.rs erbf) erbd erdm (P.rs eram))
theorem cybabmdcjefgi (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgi : P.b 6 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 844880356525345 0 1 12 3 2 9 4 5 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbm (P.bs ebdm) (P.bs ebcd) ebcj (P.bs ebej) ebef ebfg ebgi (P.bs ebai))
theorem cybabclihgdej (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebcl : P.b 2 11) (ebde : P.b 3 4) (ebdg : P.b 3 6) (ebej : P.b 4 9) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebil : P.b 8 11) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 71079142458145 0 1 2 11 8 7 6 3 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebcl (P.bs ebil) (P.bs ebhi) (P.bs ebgh) (P.bs ebdg) ebde ebej (P.bs ebaj))
theorem cyrakbdfhjlcm (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbk : P.r 1 10) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjl : P.r 9 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 2958168930928945 0 10 1 3 5 7 9 11 2 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erbk) erbd erdf erfh erhj erjl (P.rs ercl) ercm (P.rs eram))
theorem cyrbdfhjkilcm (erbd : P.r 1 3) (erbm : P.r 1 12) (ercl : P.r 2 11) (ercm : P.r 2 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erik : P.r 8 10) (eril : P.r 8 11) (erjk : P.r 9 10) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 2962459064281360 1 3 5 7 9 10 8 11 2 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj erjk (P.rs erik) eril (P.rs ercl) ercm (P.rs erbm))
theorem cyrbdfhjkilem (erbd : P.r 1 3) (erbm : P.r 1 12) (erdf : P.r 3 5) (erel : P.r 4 11) (erem : P.r 4 12) (erfh : P.r 5 7) (erhj : P.r 7 9) (erik : P.r 8 10) (eril : P.r 8 11) (erjk : P.r 9 10) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 2962459064868880 1 3 5 7 9 10 8 11 4 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhj erjk (P.rs erik) eril (P.rs erel) erem (P.rs erbm))
theorem cyrabilmjhfdk (erab : P.r 0 1) (erak : P.r 0 10) (erbi : P.r 1 8) (erdf : P.r 3 5) (erdk : P.r 3 10) (erfh : P.r 5 7) (erhj : P.r 7 9) (eril : P.r 8 11) (erjm : P.r 9 12) (erlm : P.r 11 12) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 1489165833244705 0 1 8 11 12 9 7 5 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erab erbi eril erlm (P.rs erjm) (P.rs erhj) (P.rs erfh) (P.rs erdf) erdk (P.rs erak))
theorem cyraclijhfdbk (erac : P.r 0 2) (erak : P.r 0 10) (erbd : P.r 1 3) (erbk : P.r 1 10) (ercl : P.r 2 11) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erij : P.r 8 9) (eril : P.r 8 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 64134069650065 0 2 11 8 9 7 5 3 1 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erac ercl (P.rs eril) erij (P.rs erhj) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbk (P.rs erak))
theorem cyradilmjhfbk (erad : P.r 0 3) (erak : P.r 0 10) (erbf : P.r 1 5) (erbk : P.r 1 10) (erdi : P.r 3 8) (erfh : P.r 5 7) (erhj : P.r 7 9) (eril : P.r 8 11) (erjm : P.r 9 12) (erlm : P.r 11 12) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 1489165833216145 0 3 8 11 12 9 7 5 1 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erad erdi eril erlm (P.rs erjm) (P.rs erhj) (P.rs erfh) (P.rs erbf) erbk (P.rs erak))
theorem cyraemijhfdbk (erae : P.r 0 4) (erak : P.r 0 10) (erbd : P.r 1 3) (erbk : P.r 1 10) (erdf : P.r 3 5) (erem : P.r 4 12) (erfh : P.r 5 7) (erhj : P.r 7 9) (erij : P.r 8 9) (erim : P.r 8 12) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 855782441779345 0 4 12 8 9 7 5 3 1 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erae erem (P.rs erim) erij (P.rs erhj) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbk (P.rs erak))
theorem cyrafilmjhdbk (eraf : P.r 0 5) (erak : P.r 0 10) (erbd : P.r 1 3) (erbk : P.r 1 10) (erdh : P.r 3 7) (erfi : P.r 5 8) (erhj : P.r 7 9) (eril : P.r 8 11) (erjm : P.r 9 12) (erlm : P.r 11 12) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 1489165826949265 0 5 8 11 12 9 7 3 1 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eraf erfi eril erlm (P.rs erjm) (P.rs erhj) (P.rs erdh) (P.rs erbd) erbk (P.rs erak))
theorem cyragjilhfdbk (erag : P.r 0 6) (erak : P.r 0 10) (erbd : P.r 1 3) (erbk : P.r 1 10) (erdf : P.r 3 5) (erfh : P.r 5 7) (ergj : P.r 6 9) (erhl : P.r 7 11) (erij : P.r 8 9) (eril : P.r 8 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 99181036339345 0 6 9 8 11 7 5 3 1 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erag ergj (P.rs erij) eril (P.rs erhl) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbk (P.rs erak))
theorem cyrahblmjifdk (erah : P.r 0 7) (erak : P.r 0 10) (erbh : P.r 1 7) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdk : P.r 3 10) (erfi : P.r 5 8) (erij : P.r 8 9) (erjm : P.r 9 12) (erlm : P.r 11 12) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 1489181670936625 0 7 1 11 12 9 8 5 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erah (P.rs erbh) erbl erlm (P.rs erjm) (P.rs erij) (P.rs erfi) (P.rs erdf) erdk (P.rs erak))
theorem cyraiblmjhfdk (erai : P.r 0 8) (erak : P.r 0 10) (erbi : P.r 1 8) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdk : P.r 3 10) (erfh : P.r 5 7) (erhj : P.r 7 9) (erjm : P.r 9 12) (erlm : P.r 11 12) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 1489161538277425 0 8 1 11 12 9 7 5 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erai (P.rs erbi) erbl erlm (P.rs erjm) (P.rs erhj) (P.rs erfh) (P.rs erdf) erdk (P.rs erak))
theorem cyrajmilhfdbk (eraj : P.r 0 9) (erak : P.r 0 10) (erbd : P.r 1 3) (erbk : P.r 1 10) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhl : P.r 7 11) (eril : P.r 8 11) (erim : P.r 8 12) (erjm : P.r 9 12) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 943537213440145 0 9 12 8 11 7 5 3 1 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eraj erjm (P.rs erim) eril (P.rs erhl) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbk (P.rs erak))
theorem deg10_0246 (ebak : P.b 0 10) (ebck : P.b 2 10) (ebek : P.b 4 10) (ebgk : P.b 6 10) : False :=
  forbid4 P 10 0 2 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebak) (P.bs ebck) (P.bs ebek) (P.bs ebgk)
theorem cyrakbdfhjiml (erak : P.r 0 10) (eral : P.r 0 11) (erbd : P.r 1 3) (erbk : P.r 1 10) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erij : P.r 8 9) (erim : P.r 8 12) (erlm : P.r 11 12) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 2711912686043185 0 10 1 3 5 7 9 8 12 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erbk) erbd erdf erfh erhj (P.rs erij) erim (P.rs erlm) (P.rs eral))
theorem cyrakbdfhjilm (erak : P.r 0 10) (eram : P.r 0 12) (erbd : P.r 1 3) (erbk : P.r 1 10) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erij : P.r 8 9) (eril : P.r 8 11) (erlm : P.r 11 12) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 2975795476709425 0 10 1 3 5 7 9 8 11 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erak (P.rs erbk) erbd erdf erfh erhj (P.rs erij) eril erlm (P.rs eram))
theorem deg12_0268 (ebam : P.b 0 12) (ebcm : P.b 2 12) (ebgm : P.b 6 12) (ebim : P.b 8 12) : False :=
  forbid4 P 12 0 2 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebam) (P.bs ebcm) (P.bs ebgm) (P.bs ebim)
theorem fork8_12 (l : P.r 8 12 → False) (r : P.b 8 12 → False) : False :=
  (P.casesAt 8 12 (by decide) (by decide) (by decide)).elim l r
theorem cybabckgfelhi (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebck : P.b 2 10) (ebef : P.b 4 5) (ebel : P.b 4 11) (ebfg : P.b 5 6) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhl : P.b 7 11) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 145180991095585 0 1 2 10 6 5 4 11 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebck (P.bs ebgk) (P.bs ebfg) (P.bs ebef) ebel (P.bs ebhl) ebhi (P.bs ebai))
theorem cyrbdfikjgleh (erbd : P.r 1 3) (erbh : P.r 1 7) (erdf : P.r 3 5) (ereh : P.r 4 7) (erel : P.r 4 11) (erfi : P.r 5 8) (ergj : P.r 6 9) (ergl : P.r 6 11) (erik : P.r 8 10) (erjk : P.r 9 10) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 146667348762640 1 3 5 8 10 9 6 11 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfi erik (P.rs erjk) (P.rs ergj) ergl (P.rs erel) ereh (P.rs erbh))
theorem cyrafilgjhdbk (eraf : P.r 0 5) (erak : P.r 0 10) (erbd : P.r 1 3) (erbk : P.r 1 10) (erdh : P.r 3 7) (erfi : P.r 5 8) (ergj : P.r 6 9) (ergl : P.r 6 11) (erhj : P.r 7 9) (eril : P.r 8 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 81791027282065 0 5 8 11 6 9 7 3 1 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eraf erfi eril (P.rs ergl) ergj (P.rs erhj) (P.rs erdh) (P.rs erbd) erbk (P.rs erak))
theorem cyrbdfhkijgle (erbd : P.r 1 3) (erbe : P.r 1 4) (erdf : P.r 3 5) (erel : P.r 4 11) (erfh : P.r 5 7) (ergj : P.r 6 9) (ergl : P.r 6 11) (erhk : P.r 7 10) (erij : P.r 8 9) (erik : P.r 8 10) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 164335250448400 1 3 5 7 10 8 9 6 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbd erdf erfh erhk (P.rs erik) erij (P.rs ergj) ergl (P.rs erel) (P.rs erbe))
theorem cyradilgjhfbk (erad : P.r 0 3) (erak : P.r 0 10) (erbf : P.r 1 5) (erbk : P.r 1 10) (erdi : P.r 3 8) (erfh : P.r 5 7) (ergj : P.r 6 9) (ergl : P.r 6 11) (erhj : P.r 7 9) (eril : P.r 8 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 81791033548945 0 3 8 11 6 9 7 5 1 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erad erdi eril (P.rs ergl) ergj (P.rs erhj) (P.rs erfh) (P.rs erbf) erbk (P.rs erak))
theorem cybabmdcjefgl (ebab : P.b 0 1) (ebal : P.b 0 11) (ebbm : P.b 1 12) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebdm : P.b 3 12) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgl : P.b 6 11) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 1020759267296545 0 1 12 3 2 9 4 5 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbm (P.bs ebdm) (P.bs ebcd) ebcj (P.bs ebej) ebef ebfg ebgl (P.bs ebal))
theorem cyracmijhfdbk (erac : P.r 0 2) (erak : P.r 0 10) (erbd : P.r 1 3) (erbk : P.r 1 10) (ercm : P.r 2 12) (erdf : P.r 3 5) (erfh : P.r 5 7) (erhj : P.r 7 9) (erij : P.r 8 9) (erim : P.r 8 12) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 855782441648785 0 2 12 8 9 7 5 3 1 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erac ercm (P.rs erim) erij (P.rs erhj) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbk (P.rs erak))
theorem cyraelijhfdbk (erae : P.r 0 4) (erak : P.r 0 10) (erbd : P.r 1 3) (erbk : P.r 1 10) (erdf : P.r 3 5) (erel : P.r 4 11) (erfh : P.r 5 7) (erhj : P.r 7 9) (erij : P.r 8 9) (eril : P.r 8 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 64134069780625 0 4 11 8 9 7 5 3 1 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erae erel (P.rs eril) erij (P.rs erhj) (P.rs erfh) (P.rs erdf) (P.rs erbd) erbk (P.rs erak))
theorem cybaihgkcdeml (ebai : P.b 0 8) (ebal : P.b 0 11) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebem : P.b 4 12) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (eblm : P.b 11 12) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 2714703671883265 0 8 7 6 10 2 3 4 12 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebai (P.bs ebhi) (P.bs ebgh) ebgk (P.bs ebck) ebcd ebde ebem (P.bs eblm) (P.bs ebal))
theorem cybaihgkcdemj (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebem : P.b 4 12) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebjm : P.b 9 12) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 2539469006206465 0 8 7 6 10 2 3 4 12 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebai (P.bs ebhi) (P.bs ebgh) ebgk (P.bs ebck) ebcd ebde ebem (P.bs ebjm) (P.bs ebaj))
theorem deg12_0468 (ebam : P.b 0 12) (ebem : P.b 4 12) (ebgm : P.b 6 12) (ebim : P.b 8 12) : False :=
  forbid4 P 12 0 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebam) (P.bs ebem) (P.bs ebgm) (P.bs ebim)
theorem cyrahblgjifdk (erah : P.r 0 7) (erak : P.r 0 10) (erbh : P.r 1 7) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdk : P.r 3 10) (erfi : P.r 5 8) (ergj : P.r 6 9) (ergl : P.r 6 11) (erij : P.r 8 9) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 81806871269425 0 7 1 11 6 9 8 5 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erah (P.rs erbh) erbl (P.rs ergl) ergj (P.rs erij) (P.rs erfi) (P.rs erdf) erdk (P.rs erak))
theorem cybaihlckgfej (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebck : P.b 2 10) (ebcl : P.b 2 11) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgk : P.b 6 10) (ebhi : P.b 7 8) (ebhl : P.b 7 11) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 77662530372865 0 8 7 11 2 10 6 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebai (P.bs ebhi) ebhl (P.bs ebcl) ebck (P.bs ebgk) (P.bs ebfg) (P.bs ebef) ebej (P.bs ebaj))
theorem deg10_2467 (ebck : P.b 2 10) (ebek : P.b 4 10) (ebgk : P.b 6 10) (ebhk : P.b 7 10) : False :=
  forbid4 P 10 2 4 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (P.bs ebck) (P.bs ebek) (P.bs ebgk) (P.bs ebhk)
theorem cybaihgfedckj (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebjk : P.b 9 10) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 10592267433985 0 8 7 6 5 4 3 2 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebai (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebck (P.bs ebjk) (P.bs ebaj))
theorem cybabckihgfej (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebck : P.b 2 10) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebik : P.b 8 10) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 5108453147425 0 1 2 10 8 7 6 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebck (P.bs ebik) (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebej (P.bs ebaj))
theorem cybaihgfkcdej (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfk : P.b 5 10) (ebgh : P.b 6 7) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 7293732751105 0 8 7 6 5 10 2 3 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebai (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) ebfk (P.bs ebck) ebcd ebde ebej (P.bs ebaj))
theorem cybabckdefghi (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebdk : P.b 3 10) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 4443554075425 0 1 2 10 3 4 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbc ebck (P.bs ebdk) ebde ebef ebfg ebgh ebhi (P.bs ebai))
theorem fork2_10 (l : P.r 2 10 → False) (r : P.b 2 10 → False) : False :=
  (P.casesAt 2 10 (by decide) (by decide) (by decide)).elim l r
theorem cyrbfjglhkidm (erbf : P.r 1 5) (erbm : P.r 1 12) (erdi : P.r 3 8) (erdm : P.r 3 12) (erfj : P.r 5 9) (ergj : P.r 6 9) (ergl : P.r 6 11) (erhk : P.r 7 10) (erhl : P.r 7 11) (erik : P.r 8 10) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 2910649476747280 1 5 9 6 11 7 10 8 3 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf erfj (P.rs ergj) ergl (P.rs erhl) erhk (P.rs erik) (P.rs erdi) erdm (P.rs erbm))
theorem cyragibdjfkch (erag : P.r 0 6) (erah : P.r 0 7) (erbd : P.r 1 3) (erbi : P.r 1 8) (erch : P.r 2 7) (erck : P.r 2 10) (erdj : P.r 3 9) (erfj : P.r 5 9) (erfk : P.r 5 10) (ergi : P.r 6 8) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 9224020056385 0 6 8 1 3 9 5 10 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erag ergi (P.rs erbi) erbd erdj (P.rs erfj) erfk (P.rs erck) erch (P.rs erah))
theorem cybaghikbcdej (ebag : P.b 0 6) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbk : P.b 1 10) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebej : P.b 4 9) (ebgh : P.b 6 7) (ebhi : P.b 7 8) (ebik : P.b 8 10) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 6202772260705 0 6 7 8 10 1 2 3 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebag ebgh ebhi ebik (P.bs ebbk) ebbc ebcd ebde ebej (P.bs ebaj))
theorem cybaikbchgfej (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbk : P.b 1 10) (ebch : P.b 2 7) (ebef : P.b 4 5) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebik : P.b 8 10) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 3996056618305 0 8 10 1 2 7 6 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebai ebik (P.bs ebbk) ebbc ebch (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebej (P.bs ebaj))
theorem cybahgfedcbki (ebah : P.b 0 7) (ebai : P.b 0 8) (ebbc : P.b 1 2) (ebbk : P.b 1 10) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebik : P.b 8 10) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 9939146073985 0 7 6 5 4 3 2 1 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebah (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) (P.bs ebbc) ebbk (P.bs ebik) (P.bs ebai))
theorem cybabkigfedcj (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbk : P.b 1 10) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgi : P.b 6 8) (ebik : P.b 8 10) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 4003000191265 0 1 10 8 6 5 4 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbk (P.bs ebik) (P.bs ebgi) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcj (P.bs ebaj))
theorem cyrahbdfjgick (erah : P.r 0 7) (erak : P.r 0 10) (erbd : P.r 1 3) (erbh : P.r 1 7) (erci : P.r 2 8) (erck : P.r 2 10) (erdf : P.r 3 5) (erfj : P.r 5 9) (ergi : P.r 6 8) (ergj : P.r 6 9) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 11442452449585 0 7 1 3 5 9 6 8 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erah (P.rs erbh) erbd erdf erfj (P.rs ergj) ergi (P.rs erci) erck (P.rs erak))
theorem cyragibfjdkch (erag : P.r 0 6) (erah : P.r 0 7) (erbf : P.r 1 5) (erbi : P.r 1 8) (erch : P.r 2 7) (erck : P.r 2 10) (erdj : P.r 3 9) (erdk : P.r 3 10) (erfj : P.r 5 9) (ergi : P.r 6 8) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 9224017967425 0 6 8 1 5 9 3 10 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erag ergi (P.rs erbi) erbf erfj (P.rs erdj) erdk (P.rs erck) erch (P.rs erah))
theorem cybabkfedcihg (ebab : P.b 0 1) (ebag : P.b 0 6) (ebbk : P.b 1 10) (ebcd : P.b 2 3) (ebci : P.b 2 8) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfk : P.b 5 10) (ebgh : P.b 6 7) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 3335482861345 0 1 10 5 4 3 2 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbk (P.bs ebfk) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebci (P.bs ebhi) (P.bs ebgh) (P.bs ebag))
theorem cybabkfghcdei (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbk : P.b 1 10) (ebcd : P.b 2 3) (ebch : P.b 2 7) (ebde : P.b 3 4) (ebei : P.b 4 8) (ebfg : P.b 5 6) (ebfk : P.b 5 10) (ebgh : P.b 6 7) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 3343183873825 0 1 10 5 6 7 2 3 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbk (P.bs ebfk) ebfg ebgh (P.bs ebch) ebcd ebde ebei (P.bs ebai))
theorem cybaihbkfedcj (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebbh : P.b 1 7) (ebbk : P.b 1 10) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfk : P.b 5 10) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 6194154932545 0 8 7 1 10 5 4 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebai (P.bs ebhi) (P.bs ebbh) ebbk (P.bs ebfk) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcj (P.bs ebaj))
theorem cybahgfkbcdej (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbk : P.b 1 10) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfk : P.b 5 10) (ebgh : P.b 6 7) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 6185344927585 0 7 6 5 10 1 2 3 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebah (P.bs ebgh) (P.bs ebfg) ebfk (P.bs ebbk) ebbc ebcd ebde ebej (P.bs ebaj))
theorem cybaigfkbcdej (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbk : P.b 1 10) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebej : P.b 4 9) (ebfg : P.b 5 6) (ebfk : P.b 5 10) (ebgi : P.b 6 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 6193397991265 0 8 6 5 10 1 2 3 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebai (P.bs ebgi) (P.bs ebfg) ebfk (P.bs ebbk) ebbc ebcd ebde ebej (P.bs ebaj))
theorem cyrahcibfdjgk (erah : P.r 0 7) (erak : P.r 0 10) (erbf : P.r 1 5) (erbi : P.r 1 8) (erch : P.r 2 7) (erci : P.r 2 8) (erdf : P.r 3 5) (erdj : P.r 3 9) (ergj : P.r 6 9) (ergk : P.r 6 10) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 11562746147665 0 7 2 8 1 5 3 9 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erah (P.rs erch) erci (P.rs erbi) erbf (P.rs erdf) erdj (P.rs ergj) ergk (P.rs erak))
theorem cyrahfbdjgiek (erah : P.r 0 7) (erak : P.r 0 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdj : P.r 3 9) (erei : P.r 4 8) (erek : P.r 4 10) (erfh : P.r 5 7) (ergi : P.r 6 8) (ergj : P.r 6 9) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 11442450944065 0 7 5 1 3 9 6 8 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erah (P.rs erfh) (P.rs erbf) erbd erdj (P.rs ergj) ergi (P.rs erei) erek (P.rs erak))
theorem cyragijdbfhck (erag : P.r 0 6) (erak : P.r 0 10) (erbd : P.r 1 3) (erbf : P.r 1 5) (erch : P.r 2 7) (erck : P.r 2 10) (erdj : P.r 3 9) (erfh : P.r 5 7) (ergi : P.r 6 8) (erij : P.r 8 9) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 11285067487585 0 6 8 9 3 1 5 7 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erag ergi erij (P.rs erdj) (P.rs erbd) erbf erfh (P.rs erch) erck (P.rs erak))
theorem cybabkdcjeihg (ebab : P.b 0 1) (ebag : P.b 0 6) (ebbk : P.b 1 10) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebdk : P.b 3 10) (ebei : P.b 4 8) (ebej : P.b 4 9) (ebgh : P.b 6 7) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 3747795649825 0 1 10 3 2 9 4 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbk (P.bs ebdk) (P.bs ebcd) ebcj (P.bs ebej) ebei (P.bs ebhi) (P.bs ebgh) (P.bs ebag))
theorem cybabkdefhicj (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbk : P.b 1 10) (ebci : P.b 2 8) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdk : P.b 3 10) (ebef : P.b 4 5) (ebfh : P.b 5 7) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 4021975075105 0 1 10 3 4 5 7 8 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbk (P.bs ebdk) ebde ebef ebfh ebhi (P.bs ebci) ebcj (P.bs ebaj))
theorem cybabkdefghcj (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbk : P.b 1 10) (ebch : P.b 2 7) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdk : P.b 3 10) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 3988001212705 0 1 10 3 4 5 6 7 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbk (P.bs ebdk) ebde ebef ebfg ebgh (P.bs ebch) ebcj (P.bs ebaj))
theorem cybahgfedkbcj (ebah : P.b 0 7) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbk : P.b 1 10) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdk : P.b 3 10) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 8384367913345 0 7 6 5 4 3 10 1 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebah (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) ebdk (P.bs ebbk) ebbc ebcj (P.bs ebaj))
theorem cybaigfedkbcj (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbk : P.b 1 10) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebdk : P.b 3 10) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgi : P.b 6 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 8392420977025 0 8 6 5 4 3 10 1 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebai (P.bs ebgi) (P.bs ebfg) (P.bs ebef) (P.bs ebde) ebdk (P.bs ebbk) ebbc ebcj (P.bs ebaj))
theorem cybabkhgfedcj (ebab : P.b 0 1) (ebaj : P.b 0 9) (ebbk : P.b 1 10) (ebcd : P.b 2 3) (ebcj : P.b 2 9) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhk : P.b 7 10) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 3986894063905 0 1 10 7 6 5 4 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbk (P.bs ebhk) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) (P.bs ebde) (P.bs ebcd) ebcj (P.bs ebaj))
theorem cybaihgkbcdej (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbk : P.b 1 10) (ebcd : P.b 2 3) (ebde : P.b 3 4) (ebej : P.b 4 9) (ebgh : P.b 6 7) (ebgk : P.b 6 10) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 6194215880545 0 8 7 6 10 1 2 3 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebai (P.bs ebhi) (P.bs ebgh) ebgk (P.bs ebbk) ebbc ebcd ebde ebej (P.bs ebaj))
theorem cybaihgfekbcj (ebai : P.b 0 8) (ebaj : P.b 0 9) (ebbc : P.b 1 2) (ebbk : P.b 1 10) (ebcj : P.b 2 9) (ebef : P.b 4 5) (ebek : P.b 4 10) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 8393244150145 0 8 7 6 5 4 10 1 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebai (P.bs ebhi) (P.bs ebgh) (P.bs ebfg) (P.bs ebef) ebek (P.bs ebbk) ebbc ebcj (P.bs ebaj))
theorem cybabkcdefghi (ebab : P.b 0 1) (ebai : P.b 0 8) (ebbk : P.b 1 10) (ebcd : P.b 2 3) (ebck : P.b 2 10) (ebde : P.b 3 4) (ebef : P.b 4 5) (ebfg : P.b 5 6) (ebgh : P.b 6 7) (ebhi : P.b 7 8) : False :=
  P.nb (fast10 (n:=13) (E:=P.b) 3344042447905 0 1 10 2 3 4 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ebab ebbk (P.bs ebck) ebcd ebde ebef ebfg ebgh ebhi (P.bs ebai))
theorem fork1_10 (l : P.r 1 10 → False) (r : P.b 1 10 → False) : False :=
  (P.casesAt 1 10 (by decide) (by decide) (by decide)).elim l r
theorem cyragjhkidfbl (erag : P.r 0 6) (eral : P.r 0 11) (erbf : P.r 1 5) (erbl : P.r 1 11) (erdf : P.r 3 5) (erdi : P.r 3 8) (ergj : P.r 6 9) (erhj : P.r 7 9) (erhk : P.r 7 10) (erik : P.r 8 10) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 181652462530705 0 6 9 7 10 8 3 5 1 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erag ergj (P.rs erhj) erhk (P.rs erik) (P.rs erdi) erdf (P.rs erbf) erbl (P.rs eral))
theorem cyrbfdigjhkcl (erbf : P.r 1 5) (erbl : P.r 1 11) (erck : P.r 2 10) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdi : P.r 3 8) (ergi : P.r 6 8) (ergj : P.r 6 9) (erhj : P.r 7 9) (erhk : P.r 7 10) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 185149415242000 1 5 3 8 6 9 7 10 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbf (P.rs erdf) erdi (P.rs ergi) ergj (P.rs erhj) erhk (P.rs erck) ercl (P.rs erbl))
theorem cyrbhjgkclfdi (erbh : P.r 1 7) (erbi : P.r 1 8) (erck : P.r 2 10) (ercl : P.r 2 11) (erdf : P.r 3 5) (erdi : P.r 3 8) (erfl : P.r 5 11) (ergj : P.r 6 9) (ergk : P.r 6 10) (erhj : P.r 7 9) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 128892580959760 1 7 9 6 10 2 11 5 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erbh erhj (P.rs ergj) ergk (P.rs erck) ercl (P.rs erfl) (P.rs erdf) erdi (P.rs erbi))
theorem cyrafbdijhkgl (eraf : P.r 0 5) (eral : P.r 0 11) (erbd : P.r 1 3) (erbf : P.r 1 5) (erdi : P.r 3 8) (ergk : P.r 6 10) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erij : P.r 8 9) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 185153777319985 0 5 1 3 8 9 7 10 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eraf (P.rs erbf) erbd erdi erij (P.rs erhj) erhk (P.rs ergk) ergl (P.rs eral))
theorem cyradfbijhkgl (erad : P.r 0 3) (eral : P.r 0 11) (erbf : P.r 1 5) (erbi : P.r 1 8) (erdf : P.r 3 5) (ergk : P.r 6 10) (ergl : P.r 6 11) (erhj : P.r 7 9) (erhk : P.r 7 10) (erij : P.r 8 9) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 185153778360385 0 3 5 1 8 9 7 10 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl erad erdf (P.rs erbf) erbi erij (P.rs erhj) erhk (P.rs ergk) ergl (P.rs eral))
theorem cyralhkgjfdbm (eral : P.r 0 11) (eram : P.r 0 12) (erbd : P.r 1 3) (erbm : P.r 1 12) (erdf : P.r 3 5) (erfj : P.r 5 9) (ergj : P.r 6 9) (ergk : P.r 6 10) (erhk : P.r 7 10) (erhl : P.r 7 11) : False :=
  P.nr (fast10 (n:=13) (E:=P.r) 2854745399132305 0 11 7 10 6 9 5 3 1 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eral (P.rs erhl) erhk (P.rs ergk) ergj (P.rs erfj) (P.rs erdf) (P.rs erbd) erbm (P.rs eram))
end WildCycles.Table.Ten
