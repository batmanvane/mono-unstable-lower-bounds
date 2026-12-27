/-!
  Formal Lean 4 Verification of a Homogeneous-Centroid SOS Refutation Certificate
  for Combinatorial Cube Case 0 (F = 6, V = 8) on the sub-simplex r = 1/4 of Delta_4.

  Auto-generated from exact rational LDL^T decomposition of the 5-corner dual SDP.
  Standalone Lean 4 core (zero Mathlib dependency, zero `sorry`).
-/

structure Q where
  num : Int
  den : Nat
  deriving Repr

def Q.zero : Q := ⟨0, 1⟩
def Q.add (a b : Q) : Q :=
  let n := a.num * b.den + b.num * a.den
  let d := a.den * b.den
  let g := Nat.gcd n.natAbs d
  if g == 0 then Q.zero else ⟨n / g, d / g⟩
def Q.sub (a b : Q) : Q := Q.add a ⟨-b.num, b.den⟩
def Q.mul (a b : Q) : Q :=
  let n := a.num * b.num
  let d := a.den * b.den
  let g := Nat.gcd n.natAbs d
  if g == 0 then Q.zero else ⟨n / g, d / g⟩
def Q.half (a : Q) : Q := Q.mul a ⟨1, 2⟩
def Q.eq (a b : Q) : Bool := a.num * b.den == b.num * a.den
def Q.ge0 (a : Q) : Bool := a.num >= 0 && a.den > 0
def Q.gt0 (a : Q) : Bool := a.num > 0 && a.den > 0

def V : Nat := 8
def T : Nat := 5

-- Vertex ascent parent map for Cube Case 0 (apex = 0): [(1, 0), (2, 0), (3, 1), (4, 0), (5, 1), (6, 2), (7, 3)]
def av : Array Q := #[Q.mk (7) 50, Q.mk (2) 25, Q.mk (27) 100, Q.mk (1) 50, Q.mk (19) 100, Q.mk (9) 50, Q.mk (3) 25]
def nu : Array Q := #[Q.mk (29) 100, Q.mk (1) 2, Q.mk (1) 4, Q.mk (-17) 100, Q.mk (3) 50, Q.mk (-1) 10, Q.mk (-9) 100, Q.mk (7) 100]
def vRows : Array (Nat × Nat) := #[(1, 0), (2, 0), (3, 1), (4, 0), (5, 1), (6, 2), (7, 3)]

def ws : Array (Array Q) := #[
  #[Q.mk (17) 80, Q.mk (3) 80, Q.mk (3) 80, Q.mk (17) 80, Q.mk (3) 80, Q.mk (17) 80, Q.mk (17) 80, Q.mk (3) 80],
  #[Q.mk (17) 80, Q.mk (1) 10, Q.mk (3) 80, Q.mk (17) 80, Q.mk (3) 80, Q.mk (17) 80, Q.mk (3) 20, Q.mk (3) 80],
  #[Q.mk (17) 80, Q.mk (3) 80, Q.mk (1) 10, Q.mk (17) 80, Q.mk (3) 80, Q.mk (3) 20, Q.mk (17) 80, Q.mk (3) 80],
  #[Q.mk (17) 80, Q.mk (3) 80, Q.mk (3) 80, Q.mk (3) 20, Q.mk (1) 10, Q.mk (17) 80, Q.mk (17) 80, Q.mk (3) 80],
  #[Q.mk (3) 20, Q.mk (3) 80, Q.mk (3) 80, Q.mk (17) 80, Q.mk (3) 80, Q.mk (17) 80, Q.mk (17) 80, Q.mk (1) 10]
]

def Ds : Array (Array Q) := #[
  #[Q.mk (493) 8000, Q.mk (2470951) 15776000, Q.mk (5394483) 61773775, Q.mk (379963469) 2157793200, Q.mk (793682299) 37996346900, Q.mk (36398846951) 317472919600, Q.mk (140388723697) 1819942347550, Q.mk (2723620164033) 28077744739400],
  #[Q.mk (493) 8000, Q.mk (748999) 3944000, Q.mk (1608237) 18724975, Q.mk (448345409) 2573179200, Q.mk (467750057) 22417270450, Q.mk (40831372711) 374200045600, Q.mk (172222458867) 2041568635550, Q.mk (362618060137) 3827165752600],
  #[Q.mk (493) 8000, Q.mk (2470951) 15776000, Q.mk (6132878) 61773775, Q.mk (1728875481) 9812604800, Q.mk (902560774) 43221887025, Q.mk (43325935511) 361024309600, Q.mk (133837033117) 2166296775550, Q.mk (654665650887) 6691851655850],
  #[Q.mk (493) 8000, Q.mk (2470951) 15776000, Q.mk (5394483) 61773775, Q.mk (46876453) 269724150, Q.mk (311304927) 18750581200, Q.mk (7414771699) 62260985400, Q.mk (13714548674) 185369292475, Q.mk (33526578207) 342863716850],
  #[Q.mk (87) 2000, Q.mk (1580351) 11136000, Q.mk (3299033) 39508775, Q.mk (926896961) 5278452800, Q.mk (483730459) 23172424025, Q.mk (21038150831) 193492183600, Q.mk (75829139977) 1051907541550, Q.mk (285911073147) 3791456998850]
]

def Ls : Array (Array (Array Q)) := #[
  #[
    #[Q.mk (1) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1],
    #[Q.mk (-183) 986, Q.mk (1) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1],
    #[Q.mk (-64) 493, Q.mk (198426) 2470951, Q.mk (1) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1],
    #[Q.mk (6) 29, Q.mk (-1304614) 2470951, Q.mk (7825739) 21577932, Q.mk (1) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1],
    #[Q.mk (1) 34, Q.mk (170955) 2470951, Q.mk (639679) 10788966, Q.mk (14362556) 379963469, Q.mk (1) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1],
    #[Q.mk (19) 58, Q.mk (-631091) 2470951, Q.mk (1885372) 5394483, Q.mk (-140373410) 379963469, Q.mk (556523163) 1587364598, Q.mk (1) 1, Q.mk (0) 1, Q.mk (0) 1],
    #[Q.mk (10) 29, Q.mk (124814) 352993, Q.mk (-1834371) 2397548, Q.mk (46285371) 379963469, Q.mk (256965947) 1587364598, Q.mk (5424471449) 36398846951, Q.mk (1) 1, Q.mk (0) 1],
    #[Q.mk (103) 493, Q.mk (29472) 352993, Q.mk (818041) 10788966, Q.mk (-116328154) 379963469, Q.mk (106363709) 793682299, Q.mk (-5881986446) 36398846951, Q.mk (38682952345) 280777447394, Q.mk (1) 1]
  ],
  #[
    #[Q.mk (1) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1],
    #[Q.mk (-19) 493, Q.mk (1) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1],
    #[Q.mk (-64) 493, Q.mk (85059) 748999, Q.mk (1) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1],
    #[Q.mk (6) 29, Q.mk (-354501) 748999, Q.mk (5278597) 12865896, Q.mk (1) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1],
    #[Q.mk (1) 34, Q.mk (98165) 1497998, Q.mk (694249) 12865896, Q.mk (17500721) 448345409, Q.mk (1) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1],
    #[Q.mk (19) 58, Q.mk (-363613) 1497998, Q.mk (2437477) 6432948, Q.mk (-175062770) 448345409, Q.mk (701804743) 1871000228, Q.mk (1) 1, Q.mk (0) 1, Q.mk (0) 1],
    #[Q.mk (195) 986, Q.mk (264009) 1497998, Q.mk (-1250933) 1429544, Q.mk (56203731) 448345409, Q.mk (155290071) 935500114, Q.mk (8522672514) 40831372711, Q.mk (1) 1, Q.mk (0) 1],
    #[Q.mk (103) 493, Q.mk (52736) 748999, Q.mk (460853) 6432948, Q.mk (-140520334) 448345409, Q.mk (133706329) 935500114, Q.mk (-7552341166) 40831372711, Q.mk (19881119885) 114814972578, Q.mk (1) 1]
  ],
  #[
    #[Q.mk (1) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1],
    #[Q.mk (-183) 986, Q.mk (1) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1],
    #[Q.mk (1) 58, Q.mk (471461) 2470951, Q.mk (1) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1],
    #[Q.mk (6) 29, Q.mk (-1304614) 2470951, Q.mk (16615273) 49063024, Q.mk (1) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1],
    #[Q.mk (1) 34, Q.mk (170955) 2470951, Q.mk (172616) 3066439, Q.mk (65168464) 1728875481, Q.mk (1) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1],
    #[Q.mk (89) 493, Q.mk (-904126) 2470951, Q.mk (12104231) 49063024, Q.mk (-630263785) 1728875481, Q.mk (1262975561) 3610243096, Q.mk (1) 1, Q.mk (0) 1, Q.mk (0) 1],
    #[Q.mk (10) 29, Q.mk (124814) 352993, Q.mk (-9744287) 12265756, Q.mk (234800804) 1728875481, Q.mk (81445408) 451280387, Q.mk (9356219584) 43325935511, Q.mk (1) 1, Q.mk (0) 1],
    #[Q.mk (103) 493, Q.mk (29472) 352993, Q.mk (1351707) 24531512, Q.mk (-523619306) 1728875481, Q.mk (494037481) 3610243096, Q.mk (-5764390681) 43325935511, Q.mk (24287951750) 133837033117, Q.mk (1) 1]
  ],
  #[
    #[Q.mk (1) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1],
    #[Q.mk (-183) 986, Q.mk (1) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1],
    #[Q.mk (-64) 493, Q.mk (198426) 2470951, Q.mk (1) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1],
    #[Q.mk (59) 986, Q.mk (-1577649) 2470951, Q.mk (1487006) 5394483, Q.mk (1) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1],
    #[Q.mk (3) 17, Q.mk (443990) 2470951, Q.mk (3157073) 21577932, Q.mk (2642287) 46876453, Q.mk (1) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1],
    #[Q.mk (19) 58, Q.mk (-631091) 2470951, Q.mk (1885372) 5394483, Q.mk (-32757875) 93752906, Q.mk (74211712) 311304927, Q.mk (1) 1, Q.mk (0) 1, Q.mk (0) 1],
    #[Q.mk (10) 29, Q.mk (124814) 352993, Q.mk (-1834371) 2397548, Q.mk (7469532) 46876453, Q.mk (-22573259) 103768309, Q.mk (1300289556) 7414771699, Q.mk (1) 1, Q.mk (0) 1],
    #[Q.mk (103) 493, Q.mk (29472) 352993, Q.mk (818041) 10788966, Q.mk (-28150381) 93752906, Q.mk (12349634) 103768309, Q.mk (-1016952249) 7414771699, Q.mk (1238432310) 6857274337, Q.mk (1) 1]
  ],
  #[
    #[Q.mk (1) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1],
    #[Q.mk (-433) 696, Q.mk (1) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1],
    #[Q.mk (-253) 696, Q.mk (47051) 1580351, Q.mk (1) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1],
    #[Q.mk (289) 696, Q.mk (-822119) 1580351, Q.mk (10158113) 26392264, Q.mk (1) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1],
    #[Q.mk (-1) 696, Q.mk (116495) 1580351, Q.mk (216442) 3299033, Q.mk (34557544) 926896961, Q.mk (1) 1, Q.mk (0) 1, Q.mk (0) 1, Q.mk (0) 1],
    #[Q.mk (373) 696, Q.mk (-325691) 1580351, Q.mk (10756651) 26392264, Q.mk (-351971445) 926896961, Q.mk (643514331) 1934921836, Q.mk (1) 1, Q.mk (0) 1, Q.mk (0) 1],
    #[Q.mk (385) 696, Q.mk (739513) 1580351, Q.mk (-9222179) 13196132, Q.mk (102348514) 926896961, Q.mk (271813949) 1934921836, Q.mk (2084701729) 21038150831, Q.mk (1) 1, Q.mk (0) 1],
    #[Q.mk (79) 174, Q.mk (429844) 1580351, Q.mk (3135817) 13196132, Q.mk (-299924446) 926896961, Q.mk (214312251) 1934921836, Q.mk (-5925639561) 21038150831, Q.mk (-3364755210) 75829139977, Q.mk (1) 1]
  ]
]

def get2 (M : Array (Array Q)) (i j : Nat) : Q :=
  (M.getD i #[]).getD j Q.zero

def buildC (i j : Nat) : Q :=
  Id.run do
    let mut acc : Q := Q.zero
    for idx in [0:vRows.size] do
      let (k, q) := vRows.getD idx (0, 0)
      let a := av.getD idx Q.zero
      if i == k && j == q then acc := Q.sub acc (Q.half a)
      if i == q && j == k then acc := Q.sub acc (Q.half a)
      if i == k && j == k then acc := Q.add acc a
    return acc

def buildY (t i j : Nat) : Q :=
  let w := ws.getD t #[]
  let term := Q.half (Q.add (Q.mul (nu.getD i Q.zero) (w.getD j Q.zero))
                            (Q.mul (w.getD i Q.zero) (nu.getD j Q.zero)))
  Q.add (buildC i j) term

def ldltEntry (t i j : Nat) : Q :=
  let L := Ls.getD t #[]
  let D := Ds.getD t #[]
  Id.run do
    let mut acc : Q := Q.zero
    for m in [0:V] do
      let prod := Q.mul (Q.mul (get2 L i m) (D.getD m Q.zero)) (get2 L j m)
      acc := Q.add acc prod
    return acc

def checkNonnegAv : Bool :=
  Id.run do
    let mut s : Q := Q.zero
    for idx in [0:av.size] do
      let a := av.getD idx Q.zero
      if !(Q.ge0 a) then return false
      s := Q.add s a
    return Q.gt0 s

def checkAllDPos : Bool :=
  Id.run do
    for t in [0:T] do
      let D := Ds.getD t #[]
      for m in [0:V] do
        if !(Q.gt0 (D.getD m Q.zero)) then return false
    return true

/-- Every `L` is unit lower triangular. -/
def checkAllLUnitLower : Bool :=
  Id.run do
    for t in [0:T] do
      let L := Ls.getD t #[]
      for i in [0:V] do
        if !(Q.eq (get2 L i i) ⟨1, 1⟩) then return false
        for m in [i+1:V] do
          if !(Q.eq (get2 L i m) Q.zero) then return false
    return true

def checkAllYMatch : Bool :=
  Id.run do
    for t in [0:T] do
      for i in [0:V] do
        for j in [0:V] do
          if !(Q.eq (buildY t i j) (ldltEntry t i j)) then
            return false
    return true

theorem av_valid : checkNonnegAv = true := by decide
theorem all_D_pos : checkAllDPos = true := by decide
theorem all_L_unit_lower : checkAllLUnitLower = true := by decide
theorem all_Y_eq_LDLT : checkAllYMatch = true := by decide

#print axioms av_valid
#print axioms all_D_pos
#print axioms all_L_unit_lower
#print axioms all_Y_eq_LDLT
