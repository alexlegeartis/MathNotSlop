import FanData
noncomputable section
namespace Soifer.Fan
variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem casePPPPPPPPPPPPPPPPPN {x : Data F} (h : Feasible x)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t136 : 0 < -x.d13 + x.d16 - x.d36 - 1)
    : False := by
  exact reject (plus (pp 4 (unitPos x) h.p13)     (add_nonneg (add_nonneg (add_nonneg (nn 7 (unitPos x).le h.p34.le)
    (add_nonneg (nn 3 (unitPos x).le h.p45.le) (nn 2 (unitPos x).le h.p46.le))) (add_nonneg (nn 3 (unitPos x).le
    h.p56.le) (add_nonneg (nn 3 (unitPos x).le h.a123456) (nn 2 (unitPos x).le t134.le)))) (add_nonneg (add_nonneg
    (nn 3 (unitPos x).le t236.le) (add_nonneg (nn 3 (unitPos x).le t126.le) (nn 5 (unitPos x).le t136.le))) (add_nonneg
    (add_nonneg (nn 2 h.p13.le t346.le) (nn 2 h.p34.le t136.le)) (add_nonneg (nn 2 h.p36.le t134.le) (zz (2)
    h.r1346)))))) (by ring1)

theorem casePPPPPPPPPPPN {x : Data F} (h : Feasible x)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t135 : 0 < -x.d13 + x.d15 - x.d35 - 1)
    : False := by
  exact reject (plus (pp 4 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 1 (unitPos x).le
    h.p13.le) (nn 1 (unitPos x).le h.p23.le)) (add_nonneg (nn 3 (unitPos x).le h.p35.le) (nn 1 (unitPos x).le t125.le)))
    (add_nonneg (add_nonneg (nn 2 (unitPos x).le t135.le) (nn 1 h.p15.le t235.le)) (add_nonneg (nn 1 h.p25.le
    t135.le) (add_nonneg (nn 1 h.p35.le t125.le) (zz (1) h.r1235)))))) (by ring1)

theorem casePPPPPPN {x : Data F} (h : Feasible x)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t235 : 0 < -x.d23 + x.d25 - x.d35 - 1)
    : False := by
  exact reject (plus (pp 2 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 1 (unitPos x).le
    h.p23.le) (nn 2 (unitPos x).le h.p34.le)) (add_nonneg (nn 1 (unitPos x).le h.p45.le) (nn 1 (unitPos x).le t234.le)))
    (add_nonneg (add_nonneg (nn 1 (unitPos x).le t235.le) (nn 1 h.p23.le t345.le)) (add_nonneg (nn 1 h.p34.le
    t235.le) (add_nonneg (nn 1 h.p35.le t234.le) (zz (1) h.r2345)))))) (by ring1)

theorem casePPPNPPPPPPPPN {x : Data F} (h : Feasible x)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t145 : 0 < -x.d14 + x.d15 - x.d45 - 1)
    : False := by
  exact reject (plus (pp 3 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 2 (unitPos x).le
    h.p14.le) (add_nonneg (nn 1 (unitPos x).le h.p23.le) (nn 1 (unitPos x).le h.p34.le))) (add_nonneg (add_nonneg
    (nn 4 (unitPos x).le h.p45.le) (nn 1 (unitPos x).le h.p56.le)) (add_nonneg (nn 1 (unitPos x).le h.a12346) (nn 1
    (unitPos x).le t456.le)))) (add_nonneg (add_nonneg (nn 1 (unitPos x).le t245.le) (add_nonneg (nn 2 (unitPos x).le
    t125.le) (nn 3 (unitPos x).le t145.le))) (add_nonneg (add_nonneg (nn 1 h.p15.le t245.le) (nn 1 h.p25.le
    t145.le)) (add_nonneg (nn 1 h.p45.le t125.le) (zz (1) h.r1245)))))) (by ring1)

theorem casePPPNPPPPPNPPPPPPPPN {x : Data F} (h : Feasible x)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t136 : 0 < x.d13 - x.d16 + x.d36 - 1)
    (t146 : 0 < -x.d14 + x.d16 - x.d46 - 1)
    : False := by
  exact reject (plus (pp 5543 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 504 (unitPos x).le
    h.p34.le) (add_nonneg (nn 1512 (unitPos x).le h.p45.le) (nn 1512 (unitPos x).le h.p56.le))) (add_nonneg
    (add_nonneg (nn 1512 (unitPos x).le t456.le) (nn 56 h.p14.le h.p16.le)) (add_nonneg (nn 56 h.p14.le h.a146)
    (nn 88 h.p14.le t146.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 504 h.p16.le t346.le) (nn 63
    h.p16.le t136.le)) (add_nonneg (nn 504 h.p36.le t146.le) (nn 504 h.p46.le t136.le))) (add_nonneg
    (add_nonneg (nn 144 h.p46.le t146.le) (nn 63 h.a16 t136.le)) (add_nonneg (nn 144 h.a146 t146.le) (zz
    (504) h.r1346)))))) (by ring1)

theorem casePPPNPPPPPNPPPPPNPN {x : Data F} (h : Feasible x)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t136 : 0 < -x.d13 + x.d16 - x.d36 - 1)
    : False := by
  exact reject (plus (pp 5 (unitPos x) h.p13)     (add_nonneg (add_nonneg (add_nonneg (nn 7 (unitPos x).le h.p34.le)
    (add_nonneg (nn 6 (unitPos x).le h.p45.le) (nn 6 (unitPos x).le h.p56.le))) (add_nonneg (nn 5 (unitPos x).le
    h.a12346) (add_nonneg (nn 6 (unitPos x).le t456.le) (nn 1 (unitPos x).le t134.le)))) (add_nonneg (add_nonneg (nn
    5 (unitPos x).le t236.le) (add_nonneg (nn 5 (unitPos x).le t126.le) (nn 6 (unitPos x).le t136.le))) (add_nonneg
    (add_nonneg (nn 1 h.p13.le t346.le) (nn 1 h.p34.le t136.le)) (add_nonneg (nn 1 h.p36.le t134.le) (zz (1)
    h.r1346)))))) (by ring1)

theorem casePPPNPPPPPNPPPN {x : Data F} (h : Feasible x)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t236 : 0 < -x.d23 + x.d26 - x.d36 - 1)
    : False := by
  exact reject (plus (pp 14 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 26
    (unitPos x).le h.p34.le) (nn 24 (unitPos x).le h.p45.le)) (add_nonneg (nn 24 (unitPos x).le h.p56.le) (add_nonneg
    (nn 15 (unitPos x).le h.a12346) (nn 24 (unitPos x).le t456.le)))) (add_nonneg (add_nonneg (nn 9 (unitPos x).le
    t236.le) (nn 7 h.p12.le h.p23.le)) (add_nonneg (nn 1 h.p12.le h.p24.le) (add_nonneg (nn 8 h.p23.le
    h.p24.le) (nn 8 h.p23.le h.p45.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 8 h.p23.le h.p56.le) (nn
    7 h.p23.le h.a126)) (add_nonneg (nn 8 h.p23.le t456.le) (add_nonneg (nn 1 h.p23.le t346.le) (nn 1
    h.p24.le h.a126)))) (add_nonneg (add_nonneg (nn 8 h.p24.le t236.le) (add_nonneg (nn 1 h.p26.le h.p34.le)
    (nn 7 h.p26.le t234.le))) (add_nonneg (nn 1 h.p34.le t236.le) (add_nonneg (nn 1 h.p36.le t234.le) (zz
    (9) h.r2346))))))) (by ring1)

theorem casePPPNPPPPN {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t346 : 0 < -x.d34 + x.d36 - x.d46 - 1)
    : False := by
  exact reject (plus (pp 114 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (nn 12 (unitPos x).le h.p15.le) (nn 223 (unitPos x).le h.p45.le)) (add_nonneg (nn 144 (unitPos x).le
    h.p56.le) (nn 78 (unitPos x).le h.a1236))) (add_nonneg (add_nonneg (nn 103 (unitPos x).le t123.le) (nn 30
    (unitPos x).le t234.le)) (add_nonneg (nn 113 (unitPos x).le t345.le) (add_nonneg (nn 152 (unitPos x).le t346.le) (nn
    19 h.p12.le h.p14.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 4 h.p12.le h.p16.le) (nn 37 h.p12.le
    h.p35.le)) (add_nonneg (nn 13 h.p12.le h.p45.le) (nn 49 h.p12.le h.p56.le))) (add_nonneg (add_nonneg (nn
    36 h.p12.le t345.le) (nn 49 h.p12.le t456.le)) (add_nonneg (nn 12 h.p12.le t134.le) (add_nonneg (nn 12
    h.p12.le t346.le) (nn 6 h.p13.le h.p45.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 12
    h.p13.le h.a126) (nn 1 h.p13.le t245.le)) (add_nonneg (nn 12 h.p14.le h.p23.le) (nn 11 h.p14.le
    h.p56.le))) (add_nonneg (add_nonneg (nn 7 h.p14.le h.a1236) (nn 11 h.p14.le t345.le)) (add_nonneg (nn 11
    h.p14.le t456.le) (add_nonneg (nn 11 h.p14.le t346.le) (nn 1 h.p15.le h.p23.le))))) (add_nonneg
    (add_nonneg (add_nonneg (nn 11 h.p15.le h.p34.le) (nn 16 h.p16.le h.p23.le)) (add_nonneg (nn 4 h.p16.le
    h.p45.le) (add_nonneg (nn 4 h.p16.le h.p56.le) (nn 4 h.p16.le h.a1236)))) (add_nonneg (add_nonneg (nn 4
    h.p16.le t456.le) (nn 4 h.p16.le t346.le)) (add_nonneg (nn 31 h.p23.le h.p46.le) (add_nonneg (nn 12
    h.p24.le h.p56.le) (nn 6 h.p24.le h.a1236))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (nn 6 h.p24.le t123.le) (nn 37 h.p24.le t345.le)) (add_nonneg (nn 6 h.p24.le t346.le) (nn 37
    h.p25.le h.p34.le))) (add_nonneg (add_nonneg (nn 12 h.p26.le h.p45.le) (nn 25 h.p34.le h.p45.le))
    (add_nonneg (nn 31 h.p34.le h.a1236) (add_nonneg (nn 31 h.p34.le t234.le) (nn 31 h.p34.le t346.le)))))
    (add_nonneg (add_nonneg (add_nonneg (nn 66 h.p35.le h.p56.le) (nn 25 h.p45.le h.p45.le)) (add_nonneg (nn
    25 h.p45.le t234.le) (nn 12 h.p45.le t345.le))) (add_nonneg (add_nonneg (nn 33 h.p45.le t456.le) (nn 12
    h.p45.le t235.le)) (add_nonneg (nn 62 h.p45.le t346.le) (add_nonneg (nn 37 h.p46.le h.a1236) (nn 6
    h.p46.le t234.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 66 h.p46.le t345.le) (nn 33
    h.p46.le t456.le)) (add_nonneg (nn 41 h.p46.le t346.le) (nn 41 h.p56.le h.p56.le))) (add_nonneg
    (add_nonneg (nn 4 h.p56.le h.a136) (nn 66 h.p56.le t345.le)) (add_nonneg (nn 49 h.p56.le t456.le)
    (add_nonneg (nn 12 h.p56.le t245.le) (nn 4 h.a136 t456.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 8
    t456.le t456.le) (nn 12 t456.le t245.le)) (add_nonneg (zz (5) h.r1234) (add_nonneg (zz (1) h.r1235) (zz
    (12) h.r1236)))) (add_nonneg (add_nonneg (zz (11) h.r1345) (zz (37) h.r2345)) (add_nonneg (zz (12)
    h.r2456) (add_nonneg (zz (66) h.r3456) (zz (-4) h.r1346))))))))) (by ring1)

theorem casePPNPPPPPNPPPN {x : Data F} (h : Feasible x)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t145 : 0 < -x.d14 + x.d15 - x.d45 - 1)
    : False := by
  exact reject (plus (pp 5 (unitPos x) h.p14)     (add_nonneg (add_nonneg (add_nonneg (nn 1 (unitPos x).le h.p23.le)
    (add_nonneg (nn 1 (unitPos x).le h.p34.le) (nn 8 (unitPos x).le h.p45.le))) (add_nonneg (add_nonneg (nn 5
    (unitPos x).le h.p56.le) (nn 5 (unitPos x).le h.a12356)) (add_nonneg (nn 4 (unitPos x).le t234.le) (nn 5 (unitPos x).le
    t345.le)))) (add_nonneg (add_nonneg (nn 5 (unitPos x).le t245.le) (add_nonneg (nn 6 (unitPos x).le t125.le) (nn
    7 (unitPos x).le t145.le))) (add_nonneg (add_nonneg (nn 1 h.p15.le t245.le) (nn 1 h.p25.le t145.le))
    (add_nonneg (nn 1 h.p45.le t125.le) (zz (1) h.r1245)))))) (by ring1)

theorem casePPNPPPPNPPPPPPPPPPPN {x : Data F} (h : Feasible x)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t245 : 0 < -x.d24 + x.d25 - x.d45 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t156 : 0 < -x.d15 + x.d16 - x.d56 - 1)
    : False := by
  exact reject (plus (pp 87 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 24 (unitPos x).le
    h.p15.le) (add_nonneg (nn 8 (unitPos x).le h.p24.le) (nn 8 (unitPos x).le h.p45.le))) (add_nonneg (add_nonneg
    (nn 40 (unitPos x).le h.p56.le) (nn 8 (unitPos x).le t245.le)) (add_nonneg (nn 32 (unitPos x).le t156.le) (nn 8
    h.p16.le t456.le)))) (add_nonneg (add_nonneg (nn 8 h.p16.le t245.le) (add_nonneg (nn 8 h.p16.le t246.le)
    (nn 1 h.p16.le t126.le))) (add_nonneg (add_nonneg (nn 8 h.p26.le t156.le) (nn 8 h.p56.le t126.le))
    (add_nonneg (nn 1 h.a16 t126.le) (zz (8) h.r1256)))))) (by ring1)

theorem casePPNPPPPNPPPPPPPN {x : Data F} (h : Feasible x)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t245 : 0 < -x.d24 + x.d25 - x.d45 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t256 : 0 < -x.d25 + x.d26 - x.d56 - 1)
    : False := by
  exact reject (plus (pp 31 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 1 h.p16.le t456.le)
    (nn 1 h.p16.le t245.le)) (add_nonneg (nn 1 h.p16.le t246.le) (nn 1 h.p16.le t256.le))) (add_nonneg
    (add_nonneg (nn 1 h.a16 t456.le) (nn 1 h.a16 t245.le)) (add_nonneg (nn 1 h.a16 t246.le) (nn 1 h.a16
    t256.le))))) (by ring1)

theorem casePPNPPPPNPPPPPPN {x : Data F} (h : Feasible x)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t246 : 0 < -x.d24 + x.d26 - x.d46 - 1)
    : False := by
  exact reject (plus (pp 4 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (nn 6 (unitPos x).le h.p24.le)
    (add_nonneg (nn 1 (unitPos x).le h.p34.le) (nn 5 (unitPos x).le h.p45.le))) (add_nonneg (add_nonneg (nn 1
    (unitPos x).le h.p46.le) (nn 5 (unitPos x).le h.p56.le)) (add_nonneg (nn 5 (unitPos x).le h.a12356) (nn 5 (unitPos x).le
    t345.le)))) (add_nonneg (add_nonneg (nn 7 (unitPos x).le t346.le) (add_nonneg (nn 6 (unitPos x).le t236.le) (nn
    7 (unitPos x).le t246.le))) (add_nonneg (add_nonneg (nn 1 h.p24.le t346.le) (nn 1 h.p34.le t246.le))
    (add_nonneg (nn 1 h.p46.le t234.le) (zz (1) h.r2346)))))) (by ring1)

theorem casePPNPPPPNPPPPNPPPN {x : Data F} (h : Feasible x)
    (t245 : 0 < -x.d24 + x.d25 - x.d45 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < -x.d12 + x.d16 - x.d26 - 1)
    : False := by
  exact reject (plus (pp 55 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 8 (unitPos x).le
    h.p12.le) (add_nonneg (nn 16 (unitPos x).le h.p24.le) (nn 16 (unitPos x).le h.p45.le))) (add_nonneg (nn 8
    (unitPos x).le h.p56.le) (add_nonneg (nn 8 (unitPos x).le t125.le) (nn 8 h.p12.le t256.le)))) (add_nonneg
    (add_nonneg (nn 2 h.p16.le t245.le) (add_nonneg (nn 1 h.p16.le t126.le) (nn 8 h.p25.le t126.le)))
    (add_nonneg (add_nonneg (nn 8 h.p26.le t125.le) (nn 2 h.a16 t245.le)) (add_nonneg (nn 1 h.a16 t126.le)
    (zz (8) h.r1256)))))) (by ring1)

theorem casePPNPPPPNPN {x : Data F} (h : Feasible x)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < -x.d35 + x.d36 - x.d56 - 1)
    : False := by
  exact reject (plus (pp 31 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 1 h.p16.le t345.le)
    (nn 1 h.p16.le t456.le)) (add_nonneg (nn 1 h.p16.le t346.le) (nn 1 h.p16.le t356.le))) (add_nonneg
    (add_nonneg (nn 1 h.a16 t345.le) (nn 1 h.a16 t456.le)) (add_nonneg (nn 1 h.a16 t346.le) (nn 1 h.a16
    t356.le))))) (by ring1)

theorem casePPNPPPPNNPPPPPNPPPN {x : Data F} (h : Feasible x)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t146 : 0 < -x.d14 + x.d16 - x.d46 - 1)
    : False := by
  exact reject (plus (pp 7 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (nn 3 (unitPos x).le h.p13.le)
    (add_nonneg (nn 8 (unitPos x).le h.p23.le) (nn 17 (unitPos x).le h.p34.le))) (add_nonneg (add_nonneg (nn 14
    (unitPos x).le h.p45.le) (nn 14 (unitPos x).le h.p56.le)) (add_nonneg (nn 8 (unitPos x).le h.a12356) (nn 14
    (unitPos x).le t345.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 3 (unitPos x).le t145.le) (nn 3 (unitPos x).le
    t146.le)) (add_nonneg (nn 3 h.p14.le t356.le) (nn 3 h.p35.le t146.le))) (add_nonneg (add_nonneg (nn 3
    h.p36.le t145.le) (nn 3 h.p56.le t134.le)) (add_nonneg (zz (3) h.r1356) (zz (3) h.r3456)))))) (by ring1)

theorem casePPNPPPPNNPPPPN {x : Data F} (h : Feasible x)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t236 : 0 < -x.d23 + x.d26 - x.d36 - 1)
    : False := by
  exact reject (plus (pp 55 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (nn 80 (unitPos x).le
    h.p23.le) (add_nonneg (nn 104 (unitPos x).le h.p34.le) (nn 104 (unitPos x).le h.p45.le))) (add_nonneg (nn 80
    (unitPos x).le h.p56.le) (add_nonneg (nn 56 (unitPos x).le h.a12356) (nn 104 (unitPos x).le t345.le)))) (add_nonneg
    (add_nonneg (nn 24 (unitPos x).le t235.le) (add_nonneg (nn 3 h.p16.le t236.le) (nn 24 h.p23.le t356.le)))
    (add_nonneg (add_nonneg (nn 24 h.p35.le t236.le) (nn 24 h.p36.le t235.le)) (add_nonneg (nn 3 h.a16
    t236.le) (zz (24) h.r2356)))))) (by ring1)

theorem casePPNPPPPNNPPPNPNPPN {x : Data F} (h : Feasible x)
    (t346 : 0 < -x.d34 + x.d36 - x.d46 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t136 : 0 < -x.d13 + x.d16 - x.d36 - 1)
    : False := by
  exact reject (plus (pp 583 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 40
    (unitPos x).le h.p23.le) (nn 152 (unitPos x).le h.p34.le)) (add_nonneg (nn 8 h.p12.le h.p13.le) (nn 8 h.p12.le
    h.p36.le))) (add_nonneg (add_nonneg (nn 8 h.p13.le h.a126) (nn 8 h.p16.le h.p23.le)) (add_nonneg (nn 19
    h.p16.le h.p46.le) (add_nonneg (nn 19 h.p16.le t346.le) (nn 50 h.p16.le t236.le))))) (add_nonneg
    (add_nonneg (add_nonneg (nn 7 h.p16.le t126.le) (nn 14 h.p16.le t136.le)) (add_nonneg (nn 48 h.p26.le
    t136.le) (add_nonneg (nn 48 h.p36.le t126.le) (nn 19 h.p46.le h.a16)))) (add_nonneg (add_nonneg (nn 19
    h.a16 t346.le) (nn 2 h.a16 t236.le)) (add_nonneg (nn 7 h.a16 t126.le) (add_nonneg (nn 14 h.a16 t136.le)
    (zz (56) h.r1236))))))) (by ring1)

theorem casePPNPPPPNNPPPNPNN {x : Data F} (h : Feasible x)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < -x.d24 + x.d25 - x.d45 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t256 : 0 < -x.d25 + x.d26 - x.d56 - 1)
    : False := by
  exact reject (plus (pp 8 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (nn 10 (unitPos x).le
    h.p24.le) (add_nonneg (nn 1 (unitPos x).le h.p34.le) (nn 11 (unitPos x).le h.p45.le))) (add_nonneg (add_nonneg
    (nn 10 (unitPos x).le h.p56.le) (nn 9 (unitPos x).le h.a12356)) (add_nonneg (nn 1 (unitPos x).le t345.le) (nn 10
    (unitPos x).le t245.le)))) (add_nonneg (add_nonneg (nn 11 (unitPos x).le t356.le) (add_nonneg (nn 10 (unitPos x).le
    t236.le) (nn 11 (unitPos x).le t256.le))) (add_nonneg (add_nonneg (nn 1 h.p25.le t356.le) (nn 1 h.p35.le
    t256.le)) (add_nonneg (nn 1 h.p56.le t235.le) (zz (1) h.r2356)))))) (by ring1)

theorem casePPNPPPPNNPPN {x : Data F} (h : Feasible x)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t135 : 0 < -x.d13 + x.d15 - x.d35 - 1)
    : False := by
  exact reject (plus (pp 10 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 1 (unitPos x).le
    h.p13.le) (nn 1 (unitPos x).le h.p23.le)) (add_nonneg (nn 3 (unitPos x).le h.p34.le) (add_nonneg (nn 3
    (unitPos x).le h.p45.le) (nn 3 (unitPos x).le t345.le)))) (add_nonneg (add_nonneg (nn 1 (unitPos x).le t125.le)
    (add_nonneg (nn 2 (unitPos x).le t135.le) (nn 1 h.p15.le t235.le))) (add_nonneg (nn 1 h.p25.le t135.le)
    (add_nonneg (nn 1 h.p35.le t125.le) (zz (1) h.r1235)))))) (by ring1)

theorem casePPNPPPPNNN {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < -x.d24 + x.d25 - x.d45 - 1)
    (t356 : 0 < -x.d35 + x.d36 - x.d56 - 1)
    : False := by
  exact reject (plus (pp 22 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (nn 8 (unitPos x).le h.p14.le) (add_nonneg (nn 36 (unitPos x).le h.p34.le) (nn 68 (unitPos x).le h.p45.le)))
    (add_nonneg (nn 11 (unitPos x).le h.a1236) (add_nonneg (nn 20 (unitPos x).le t123.le) (nn 22 (unitPos x).le
    t234.le)))) (add_nonneg (add_nonneg (nn 17 (unitPos x).le t456.le) (add_nonneg (nn 5 (unitPos x).le t245.le) (nn
    4 (unitPos x).le t356.le))) (add_nonneg (add_nonneg (nn 6 h.p12.le h.p13.le) (nn 14 h.p12.le h.p34.le))
    (add_nonneg (nn 6 h.p12.le h.p45.le) (nn 6 h.p12.le h.p56.le))))) (add_nonneg (add_nonneg (add_nonneg
    (nn 9 h.p12.le t345.le) (add_nonneg (nn 6 h.p12.le t356.le) (nn 6 h.p13.le h.p45.le))) (add_nonneg (nn 6
    h.p13.le h.a1236) (add_nonneg (nn 6 h.p13.le t234.le) (nn 6 h.p13.le t345.le)))) (add_nonneg (add_nonneg
    (nn 6 h.p13.le t356.le) (add_nonneg (nn 8 h.p14.le h.p23.le) (nn 8 h.p14.le h.p56.le))) (add_nonneg
    (add_nonneg (nn 8 h.p23.le h.p45.le) (nn 6 h.p23.le t356.le)) (add_nonneg (nn 8 h.p24.le h.p34.le) (nn 8
    h.p24.le h.p56.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 2 h.p24.le h.a1236)
    (add_nonneg (nn 2 h.p24.le t123.le) (nn 2 h.p24.le t356.le))) (add_nonneg (nn 14 h.p34.le h.p45.le)
    (add_nonneg (nn 6 h.p34.le t345.le) (nn 8 h.p34.le t245.le)))) (add_nonneg (add_nonneg (nn 6 h.p35.le
    t234.le) (add_nonneg (nn 17 h.p35.le t456.le) (nn 3 h.p35.le t245.le))) (add_nonneg (add_nonneg (nn 6
    h.p35.le t356.le) (nn 6 h.p36.le h.a1236)) (add_nonneg (nn 6 h.p36.le t356.le) (nn 6 h.p45.le
    h.p45.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 14 h.p45.le h.p56.le) (add_nonneg (nn 12 h.p45.le
    t345.le) (nn 3 h.p45.le t235.le))) (add_nonneg (add_nonneg (nn 17 h.p45.le t356.le) (nn 8 h.p56.le
    h.p56.le)) (add_nonneg (nn 2 h.p56.le h.a136) (nn 6 h.p56.le t234.le)))) (add_nonneg (add_nonneg (nn 8
    h.p56.le t134.le) (add_nonneg (nn 8 h.p56.le t356.le) (nn 3 h.a1256 t345.le))) (add_nonneg (add_nonneg
    (nn 6 t345.le t345.le) (zz (8) h.r1234)) (add_nonneg (zz (11) h.r2345) (zz (17) h.r3456)))))))) (by
    ring1)

theorem casePNPPPPNPPPPPPPPPPN {x : Data F} (h : Feasible x)
    (t235 : 0 < -x.d23 + x.d25 - x.d35 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t136 : 0 < -x.d13 + x.d16 - x.d36 - 1)
    : False := by
  exact reject (plus (pp 11 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 2 (unitPos x).le
    h.p13.le) (add_nonneg (nn 3 (unitPos x).le h.p35.le) (nn 1 (unitPos x).le h.p56.le))) (add_nonneg (nn 2
    (unitPos x).le t235.le) (add_nonneg (nn 3 (unitPos x).le t236.le) (nn 2 (unitPos x).le t126.le)))) (add_nonneg
    (add_nonneg (nn 3 (unitPos x).le t136.le) (add_nonneg (nn 1 h.p12.le t356.le) (nn 1 h.p15.le t236.le)))
    (add_nonneg (add_nonneg (nn 1 h.p25.le t136.le) (nn 1 h.p36.le t125.le)) (add_nonneg (zz (1) h.r1235)
    (zz (1) h.r1256)))))) (by ring1)

theorem casePNPPPPNPPPPPPPN {x : Data F} (h : Feasible x)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t246 : 0 < -x.d24 + x.d26 - x.d46 - 1)
    : False := by
  exact reject (plus (pp 31 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 1 h.p16.le t234.le)
    (nn 1 h.p16.le t346.le)) (add_nonneg (nn 1 h.p16.le t236.le) (nn 1 h.p16.le t246.le))) (add_nonneg
    (add_nonneg (nn 1 h.a16 t234.le) (nn 1 h.a16 t346.le)) (add_nonneg (nn 1 h.a16 t236.le) (nn 1 h.a16
    t246.le))))) (by ring1)

theorem casePNPPPPNPPPPPPNPPPN {x : Data F} (h : Feasible x)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t136 : 0 < -x.d13 + x.d16 - x.d36 - 1)
    : False := by
  exact reject (plus (pp 0 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (nn 1 (unitPos x).le h.p13.le)
    (add_nonneg (nn 1 (unitPos x).le h.p23.le) (nn 1 (unitPos x).le h.p34.le))) (add_nonneg (add_nonneg (nn 2
    (unitPos x).le h.p35.le) (nn 1 (unitPos x).le h.p45.le)) (add_nonneg (nn 2 (unitPos x).le h.p56.le) (nn 1 (unitPos x).le
    h.a12456)))) (add_nonneg (add_nonneg (nn 1 (unitPos x).le t234.le) (add_nonneg (nn 1 (unitPos x).le t135.le) (nn
    1 (unitPos x).le t136.le))) (add_nonneg (add_nonneg (nn 1 h.p13.le t356.le) (nn 1 h.p35.le t136.le))
    (add_nonneg (nn 1 h.p36.le t135.le) (zz (1) h.r1356)))))) (by ring1)

theorem casePNPPPPNPPPPPPNN {x : Data F} (h : Feasible x)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t246 : 0 < -x.d24 + x.d26 - x.d46 - 1)
    : False := by
  exact reject (plus (pp 39 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 64
    (unitPos x).le h.p23.le) (nn 64 (unitPos x).le h.p34.le)) (add_nonneg (nn 40 (unitPos x).le h.p46.le) (nn 24
    (unitPos x).le h.p56.le))) (add_nonneg (add_nonneg (nn 40 (unitPos x).le h.a126) (nn 64 (unitPos x).le t234.le))
    (add_nonneg (nn 64 (unitPos x).le t246.le) (add_nonneg (nn 6 h.p12.le h.p45.le) (nn 3 h.p16.le t245.le)))))
    (add_nonneg (add_nonneg (add_nonneg (nn 18 h.p24.le t456.le) (nn 6 h.p25.le t456.le)) (add_nonneg (nn 6
    h.p26.le h.p45.le) (nn 6 h.p45.le h.a1256))) (add_nonneg (add_nonneg (nn 18 h.p45.le t246.le) (nn 18
    h.p46.le t245.le)) (add_nonneg (nn 6 h.p56.le t245.le) (add_nonneg (nn 3 h.a16 t245.le) (zz (24)
    h.r2456))))))) (by ring1)

theorem casePNPPPPNPN {x : Data F} (h : Feasible x)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t235 : 0 < -x.d23 + x.d25 - x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t346 : 0 < -x.d34 + x.d36 - x.d46 - 1)
    : False := by
  exact reject (plus (pp 0 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (nn 1 (unitPos x).le h.p23.le)
    (add_nonneg (nn 2 (unitPos x).le h.p34.le) (nn 3 (unitPos x).le h.p45.le))) (add_nonneg (nn 2 (unitPos x).le
    h.p56.le) (add_nonneg (nn 1 (unitPos x).le h.a12456) (nn 1 (unitPos x).le t235.le)))) (add_nonneg (add_nonneg
    (nn 1 (unitPos x).le t245.le) (add_nonneg (nn 1 (unitPos x).le t346.le) (nn 1 h.p34.le t456.le))) (add_nonneg
    (nn 1 h.p45.le t346.le) (add_nonneg (nn 1 h.p46.le t345.le) (zz (1) h.r3456)))))) (by ring1)

theorem casePNPPPNPPPPPPPPPPPPN {x : Data F} (h : Feasible x)
    (t134 : 0 < -x.d13 + x.d14 - x.d34 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t136 : 0 < x.d13 - x.d16 + x.d36 - 1)
    (t146 : 0 < -x.d14 + x.d16 - x.d46 - 1)
    : False := by
  exact reject (plus (pp 31 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 1 h.p16.le t134.le)
    (nn 1 h.p16.le t346.le)) (add_nonneg (nn 1 h.p16.le t136.le) (nn 1 h.p16.le t146.le))) (add_nonneg
    (add_nonneg (nn 1 h.a16 t134.le) (nn 1 h.a16 t346.le)) (add_nonneg (nn 1 h.a16 t136.le) (nn 1 h.a16
    t146.le))))) (by ring1)

theorem casePNPPPNPPPPPPPPPN {x : Data F} (h : Feasible x)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t256 : 0 < -x.d25 + x.d26 - x.d56 - 1)
    : False := by
  exact reject (plus (pp 3 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 1 (unitPos x).le
    h.p12.le) (add_nonneg (nn 2 (unitPos x).le h.p25.le) (nn 1 (unitPos x).le h.p34.le))) (add_nonneg (add_nonneg
    (nn 1 (unitPos x).le h.p45.le) (nn 4 (unitPos x).le h.p56.le)) (add_nonneg (nn 1 (unitPos x).le h.a12456) (nn 1
    (unitPos x).le t234.le)))) (add_nonneg (add_nonneg (nn 1 (unitPos x).le t356.le) (add_nonneg (nn 2 (unitPos x).le
    t236.le) (nn 3 (unitPos x).le t256.le))) (add_nonneg (add_nonneg (nn 1 h.p26.le t356.le) (nn 1 h.p36.le
    t256.le)) (add_nonneg (nn 1 h.p56.le t236.le) (zz (1) h.r2356)))))) (by ring1)

theorem casePNPPPNPPPPN {x : Data F} (h : Feasible x)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t125 : 0 < -x.d12 + x.d15 - x.d25 - 1)
    : False := by
  exact reject (plus (pp 55 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 8 (unitPos x).le
    h.p12.le) (add_nonneg (nn 16 (unitPos x).le h.p23.le) (nn 16 (unitPos x).le h.p34.le))) (add_nonneg (nn 8
    (unitPos x).le h.p45.le) (add_nonneg (nn 16 (unitPos x).le t234.le) (nn 8 (unitPos x).le t124.le)))) (add_nonneg
    (add_nonneg (nn 8 h.p12.le t245.le) (add_nonneg (nn 1 h.p16.le t125.le) (nn 8 h.p24.le t125.le)))
    (add_nonneg (nn 8 h.p25.le t124.le) (add_nonneg (nn 1 h.a16 t125.le) (zz (8) h.r1245)))))) (by ring1)

theorem casePNPPPNPN {x : Data F} (_h : Feasible x)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < -x.d24 + x.d25 - x.d45 - 1)
    : False := by
  exact reject (plus (pp 3 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (nn 1 (unitPos x).le t234.le) (nn 1
    (unitPos x).le t345.le)) (add_nonneg (nn 1 (unitPos x).le t235.le) (nn 1 (unitPos x).le t245.le)))) (by ring1)

theorem casePNPPPNNPPPPPN {x : Data F} (h : Feasible x)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t134 : 0 < -x.d13 + x.d14 - x.d34 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t145 : 0 < -x.d14 + x.d15 - x.d45 - 1)
    : False := by
  exact reject (plus (pp 31 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 1 h.p16.le t345.le)
    (nn 1 h.p16.le t134.le)) (add_nonneg (nn 1 h.p16.le t135.le) (nn 1 h.p16.le t145.le))) (add_nonneg
    (add_nonneg (nn 1 h.a16 t345.le) (nn 1 h.a16 t134.le)) (add_nonneg (nn 1 h.a16 t135.le) (nn 1 h.a16
    t145.le))))) (by ring1)

theorem casePNPPPNNPPPPNPPPPPN {x : Data F} (h : Feasible x)
    (t235 : 0 < -x.d23 + x.d25 - x.d35 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t136 : 0 < -x.d13 + x.d16 - x.d36 - 1)
    : False := by
  exact reject (plus (pp 11 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 2 (unitPos x).le
    h.p13.le) (add_nonneg (nn 3 (unitPos x).le h.p35.le) (nn 1 (unitPos x).le h.p56.le))) (add_nonneg (nn 2
    (unitPos x).le t235.le) (add_nonneg (nn 3 (unitPos x).le t236.le) (nn 2 (unitPos x).le t126.le)))) (add_nonneg
    (add_nonneg (nn 3 (unitPos x).le t136.le) (add_nonneg (nn 1 h.p12.le t356.le) (nn 1 h.p15.le t236.le)))
    (add_nonneg (add_nonneg (nn 1 h.p25.le t136.le) (nn 1 h.p36.le t125.le)) (add_nonneg (zz (1) h.r1235)
    (zz (1) h.r1256)))))) (by ring1)

theorem casePNPPPNNPPPPNPNPPPNPN {x : Data F} (h : Feasible x)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t135 : 0 < -x.d13 + x.d15 - x.d35 - 1)
    (t146 : 0 < x.d14 - x.d16 + x.d46 - 1)
    (t156 : 0 < -x.d15 + x.d16 - x.d56 - 1)
    : False := by
  exact reject (plus (pp 6 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 1 (unitPos x).le
    h.p13.le) (nn 1 (unitPos x).le h.p35.le)) (add_nonneg (nn 1 (unitPos x).le h.p45.le) (add_nonneg (nn 3
    (unitPos x).le h.p56.le) (nn 1 (unitPos x).le t135.le)))) (add_nonneg (add_nonneg (nn 1 (unitPos x).le t146.le)
    (add_nonneg (nn 2 (unitPos x).le t156.le) (nn 1 h.p16.le t456.le))) (add_nonneg (nn 1 h.p46.le t156.le)
    (add_nonneg (nn 1 h.p56.le t146.le) (zz (1) h.r1456)))))) (by ring1)

theorem casePNPPPNNPPPPNPNPPN {x : Data F} (h : Feasible x)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t126 : 0 < -x.d12 + x.d16 - x.d26 - 1)
    : False := by
  exact reject (plus (pp 6 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 1 (unitPos x).le
    h.p12.le) (nn 2 (unitPos x).le h.p23.le)) (add_nonneg (nn 2 (unitPos x).le h.p34.le) (add_nonneg (nn 1
    (unitPos x).le h.p46.le) (nn 2 (unitPos x).le t234.le)))) (add_nonneg (add_nonneg (nn 1 (unitPos x).le t124.le)
    (add_nonneg (nn 1 (unitPos x).le t126.le) (nn 1 h.p12.le t246.le))) (add_nonneg (nn 1 h.p24.le t126.le)
    (add_nonneg (nn 1 h.p26.le t124.le) (zz (1) h.r1246)))))) (by ring1)

theorem casePNPPPNNPPPPNPNPN {x : Data F} (h : Feasible x)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t235 : 0 < -x.d23 + x.d25 - x.d35 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t256 : 0 < -x.d25 + x.d26 - x.d56 - 1)
    : False := by
  exact reject (plus (pp 6 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (nn 8 (unitPos x).le h.p23.le)
    (add_nonneg (nn 8 (unitPos x).le h.p35.le) (nn 1 (unitPos x).le h.p45.le))) (add_nonneg (nn 10 (unitPos x).le
    h.p56.le) (add_nonneg (nn 7 (unitPos x).le h.a12456) (nn 7 (unitPos x).le t456.le)))) (add_nonneg (add_nonneg
    (nn 8 (unitPos x).le t235.le) (add_nonneg (nn 8 (unitPos x).le t246.le) (nn 9 (unitPos x).le t256.le))) (add_nonneg
    (add_nonneg (nn 1 h.p26.le t456.le) (nn 1 h.p46.le t256.le)) (add_nonneg (nn 1 h.p56.le t246.le) (zz (1)
    h.r2456)))))) (by ring1)

theorem casePNPPPNNPPPPNN {x : Data F} (h : Feasible x)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t134 : 0 < -x.d13 + x.d14 - x.d34 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t145 : 0 < -x.d14 + x.d15 - x.d45 - 1)
    : False := by
  exact reject (plus (pp 8 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 1 (unitPos x).le
    h.p13.le) (add_nonneg (nn 1 (unitPos x).le h.p23.le) (nn 2 (unitPos x).le h.p34.le))) (add_nonneg (nn 3
    (unitPos x).le h.p45.le) (add_nonneg (nn 1 (unitPos x).le t234.le) (nn 1 (unitPos x).le t134.le)))) (add_nonneg
    (add_nonneg (nn 1 (unitPos x).le t125.le) (add_nonneg (nn 2 (unitPos x).le t145.le) (nn 1 h.p15.le t245.le)))
    (add_nonneg (nn 1 h.p25.le t145.le) (add_nonneg (nn 1 h.p45.le t125.le) (zz (1) h.r1245)))))) (by ring1)

theorem casePNPPPNNPPN {x : Data F} (h : Feasible x)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < -x.d35 + x.d36 - x.d56 - 1)
    : False := by
  exact reject (plus (pp 4 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (nn 5 (unitPos x).le h.p23.le)
    (add_nonneg (nn 6 (unitPos x).le h.p35.le) (nn 1 (unitPos x).le h.p45.le))) (add_nonneg (nn 8 (unitPos x).le
    h.p56.le) (add_nonneg (nn 5 (unitPos x).le h.a12456) (nn 5 (unitPos x).le t234.le)))) (add_nonneg (add_nonneg
    (nn 5 (unitPos x).le t456.le) (add_nonneg (nn 6 (unitPos x).le t346.le) (nn 7 (unitPos x).le t356.le))) (add_nonneg
    (add_nonneg (nn 1 h.p36.le t456.le) (nn 1 h.p46.le t356.le)) (add_nonneg (nn 1 h.p56.le t346.le) (zz (1)
    h.r3456)))))) (by ring1)

theorem casePNPPPNNN {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t134 : 0 < -x.d13 + x.d14 - x.d34 - 1)
    (t245 : 0 < -x.d24 + x.d25 - x.d45 - 1)
    : False := by
  exact reject (plus (pp 5 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (nn 8 (unitPos x).le h.p23.le) (nn 16 (unitPos x).le h.p34.le)) (add_nonneg (nn 9 (unitPos x).le h.p56.le) (nn 3
    (unitPos x).le h.a1256))) (add_nonneg (add_nonneg (nn 5 (unitPos x).le t345.le) (nn 3 (unitPos x).le t134.le))
    (add_nonneg (nn 8 (unitPos x).le t245.le) (nn 3 h.p12.le h.p34.le)))) (add_nonneg (add_nonneg (add_nonneg
    (nn 2 h.p12.le h.p45.le) (nn 3 h.p13.le h.p23.le)) (add_nonneg (nn 6 h.p23.le h.p34.le) (nn 5 h.p23.le
    h.p45.le))) (add_nonneg (add_nonneg (nn 3 h.p23.le h.p56.le) (nn 3 h.p23.le t234.le)) (add_nonneg (nn 3
    h.p23.le t134.le) (nn 3 h.p24.le h.a1256))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 3
    h.p24.le t123.le) (nn 5 h.p24.le t345.le)) (add_nonneg (nn 3 h.p24.le t245.le) (nn 3 h.p34.le
    h.p34.le))) (add_nonneg (add_nonneg (nn 5 h.p34.le h.p45.le) (nn 3 h.p34.le h.p56.le)) (add_nonneg (nn 6
    h.p34.le t234.le) (nn 5 h.p34.le t245.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 2 h.p45.le
    h.p45.le) (nn 2 h.p45.le h.p56.le)) (add_nonneg (nn 2 h.p45.le h.a1256) (nn 2 h.p45.le t245.le)))
    (add_nonneg (add_nonneg (nn 3 h.p56.le t234.le) (nn 3 t234.le t234.le)) (add_nonneg (zz (3) h.r1234) (zz
    (5) h.r2345))))))) (by ring1)

theorem casePNPNPPPPN {x : Data F} (h : Feasible x)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t346 : 0 < -x.d34 + x.d36 - x.d46 - 1)
    : False := by
  exact reject (plus (pp 8 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 11
    (unitPos x).le h.p23.le) (nn 3 (unitPos x).le h.p34.le)) (add_nonneg (nn 2 (unitPos x).le h.p35.le) (add_nonneg (nn
    13 (unitPos x).le h.p45.le) (nn 13 (unitPos x).le h.p56.le)))) (add_nonneg (add_nonneg (nn 2 (unitPos x).le h.a126)
    (nn 7 (unitPos x).le h.a1236)) (add_nonneg (nn 2 (unitPos x).le t234.le) (add_nonneg (nn 11 (unitPos x).le t456.le)
    (nn 15 (unitPos x).le t346.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 2 h.p12.le h.p34.le) (nn 2
    h.p23.le h.p34.le)) (add_nonneg (nn 2 h.p23.le t346.le) (add_nonneg (nn 2 h.p34.le h.p35.le) (nn 2
    h.p34.le h.p56.le)))) (add_nonneg (add_nonneg (nn 2 h.p34.le h.a126) (add_nonneg (nn 2 h.p35.le t346.le)
    (nn 2 h.p36.le t234.le))) (add_nonneg (nn 2 h.p36.le t345.le) (add_nonneg (zz (2) h.r3456) (zz (-2)
    h.r2346))))))) (by ring1)

theorem casePNPNPPNPPNPPPP {x : Data F} (h : Feasible x)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t235 : 0 < -x.d23 + x.d25 - x.d35 - 1)
    (t356 : 0 < -x.d35 + x.d36 - x.d56 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    : False := by
  exact reject (plus (pp 19 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 28
    (unitPos x).le h.p23.le) (nn 20 (unitPos x).le h.p34.le)) (add_nonneg (nn 16 (unitPos x).le h.p35.le) (nn 20
    (unitPos x).le h.p45.le))) (add_nonneg (add_nonneg (nn 28 (unitPos x).le h.p56.le) (nn 20 (unitPos x).le h.a1246))
    (add_nonneg (nn 20 (unitPos x).le t234.le) (nn 20 (unitPos x).le t456.le)))) (add_nonneg (add_nonneg (add_nonneg
    (nn 16 (unitPos x).le t356.le) (nn 1 h.p16.le t235.le)) (add_nonneg (nn 1 h.p16.le t236.le) (nn 8 h.p23.le
    t356.le))) (add_nonneg (add_nonneg (nn 8 h.p35.le t236.le) (nn 8 h.p36.le t235.le)) (add_nonneg (nn 1
    h.a16 t235.le) (add_nonneg (nn 1 h.a16 t236.le) (zz (-8) h.r2356))))))) (by ring1)

theorem casePNPNPPNPPNPPN {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t235 : 0 < -x.d23 + x.d25 - x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t145 : 0 < -x.d14 + x.d15 - x.d45 - 1)
    : False := by
  exact reject (plus (pp 8 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 1 (unitPos x).le
    h.p14.le) (add_nonneg (nn 1 (unitPos x).le h.p23.le) (nn 1 (unitPos x).le h.p34.le))) (add_nonneg (nn 3
    (unitPos x).le h.p45.le) (add_nonneg (nn 1 (unitPos x).le t123.le) (nn 1 (unitPos x).le t234.le)))) (add_nonneg
    (add_nonneg (nn 1 (unitPos x).le t235.le) (add_nonneg (nn 1 (unitPos x).le t135.le) (nn 2 (unitPos x).le t145.le)))
    (add_nonneg (add_nonneg (nn 1 h.p15.le t245.le) (nn 1 h.p25.le t145.le)) (add_nonneg (nn 1 h.p45.le
    t125.le) (zz (1) h.r1245)))))) (by ring1)

theorem casePNPNPPNPPNPN {x : Data F} (h : Feasible x)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < -x.d23 + x.d25 - x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t356 : 0 < -x.d35 + x.d36 - x.d56 - 1)
    (t135 : 0 < -x.d13 + x.d15 - x.d35 - 1)
    : False := by
  exact reject (plus (pp 20042 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (nn 22327 (unitPos x).le h.p23.le) (add_nonneg (nn 1620 (unitPos x).le h.p34.le) (nn 2696 (unitPos x).le
    h.p45.le))) (add_nonneg (nn 22203 (unitPos x).le h.p56.le) (add_nonneg (nn 16385 (unitPos x).le h.a1246) (nn
    19458 (unitPos x).le t234.le)))) (add_nonneg (add_nonneg (nn 19334 (unitPos x).le t456.le) (add_nonneg (nn 3919
    (unitPos x).le t134.le) (nn 7375 (unitPos x).le t356.le))) (add_nonneg (add_nonneg (nn 3041 (unitPos x).le t135.le)
    (nn 136 h.p12.le h.p14.le)) (add_nonneg (nn 2216 h.p12.le h.p34.le) (nn 2284 h.p12.le h.p45.le)))))
    (add_nonneg (add_nonneg (add_nonneg (nn 68 h.p12.le h.p46.le) (add_nonneg (nn 1631 h.p12.le t456.le) (nn
    68 h.p13.le h.p24.le))) (add_nonneg (nn 1076 h.p13.le h.p45.le) (add_nonneg (nn 68 h.p13.le h.p46.le)
    (nn 68 h.p14.le h.a126)))) (add_nonneg (add_nonneg (nn 68 h.p14.le h.a1256) (add_nonneg (nn 68 h.p14.le
    t356.le) (nn 1076 h.p15.le h.p34.le))) (add_nonneg (add_nonneg (nn 68 h.p16.le h.p23.le) (nn 68 h.p16.le
    t234.le)) (add_nonneg (nn 1631 h.p16.le t245.le) (nn 2284 h.p23.le h.p35.le)))))) (add_nonneg
    (add_nonneg (add_nonneg (add_nonneg (nn 2284 h.p23.le t356.le) (add_nonneg (nn 455 h.p24.le t356.le) (nn
    198 h.p24.le t135.le))) (add_nonneg (nn 1631 h.p26.le t134.le) (add_nonneg (nn 1631 h.p26.le t135.le)
    (nn 2086 h.p34.le h.a126)))) (add_nonneg (add_nonneg (nn 2284 h.p35.le h.p36.le) (add_nonneg (nn 1076
    h.p35.le h.p46.le) (nn 653 h.p35.le h.a126))) (add_nonneg (add_nonneg (nn 485 h.p35.le h.a146) (nn 653
    h.p35.le t124.le)) (add_nonneg (nn 2284 h.p36.le t235.le) (nn 1767 h.p45.le h.a16))))) (add_nonneg
    (add_nonneg (add_nonneg (nn 455 h.p45.le h.a126) (add_nonneg (nn 585 h.p46.le t235.le) (nn 136 h.p46.le
    t135.le))) (add_nonneg (add_nonneg (nn 130 h.a146 t235.le) (zz (130) h.r1234)) (add_nonneg (zz (198)
    h.r1245) (zz (1699) h.r1246)))) (add_nonneg (add_nonneg (zz (1076) h.r1345) (add_nonneg (zz (-1631)
    h.r1256) (zz (-68) h.r1346))) (add_nonneg (add_nonneg (zz (-136) h.r1456) (zz (-455) h.r2346))
    (add_nonneg (zz (-2284) h.r2356) (zz (-455) h.r2456)))))))) (by ring1)

theorem casePNPNPNNPPNPP {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < -x.d13 + x.d14 - x.d34 - 1)
    (t235 : 0 < -x.d23 + x.d25 - x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t356 : 0 < -x.d35 + x.d36 - x.d56 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    : False := by
  exact reject (plus (pp 157114 (unitPos x) h.p23)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 76223 (unitPos x).le h.p34.le) (nn 219232 (unitPos x).le h.p56.le)) (add_nonneg (nn
    184793 (unitPos x).le h.a1246) (nn 126765 (unitPos x).le t456.le))) (add_nonneg (add_nonneg (nn 46753 (unitPos x).le
    t134.le) (nn 230344 (unitPos x).le t235.le)) (add_nonneg (nn 89409 (unitPos x).le t356.le) (nn 35823 h.p12.le
    h.p12.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 6571 h.p12.le h.p15.le) (nn 56538 h.p12.le
    h.p23.le)) (add_nonneg (nn 30901 h.p12.le h.p34.le) (nn 42419 h.p12.le h.p35.le))) (add_nonneg
    (add_nonneg (nn 43818 h.p12.le h.p56.le) (nn 24279 h.p12.le h.a1246)) (add_nonneg (nn 12968 h.p12.le
    h.a12456) (add_nonneg (nn 21431 h.p12.le t234.le) (nn 4206 h.p12.le t124.le)))))) (add_nonneg
    (add_nonneg (add_nonneg (add_nonneg (nn 3007 h.p12.le t356.le) (nn 1424 h.p13.le h.p13.le)) (add_nonneg
    (nn 8762 h.p13.le h.p25.le) (nn 10851 h.p13.le h.p35.le))) (add_nonneg (add_nonneg (nn 2848 h.p13.le
    t134.le) (nn 10851 h.p13.le t356.le)) (add_nonneg (nn 10851 h.p13.le t135.le) (add_nonneg (nn 2848
    h.p14.le t123.le) (nn 4206 h.p14.le t235.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 6571 h.p15.le
    h.a126) (nn 6571 h.p16.le h.p23.le)) (add_nonneg (nn 16992 h.p16.le h.p45.le) (nn 10851 h.p16.le
    t235.le))) (add_nonneg (add_nonneg (nn 20715 h.p23.le h.p23.le) (nn 53040 h.p23.le h.p34.le))
    (add_nonneg (nn 13934 h.p23.le h.p35.le) (add_nonneg (nn 22139 h.p23.le h.p45.le) (nn 30901 h.p23.le
    h.a1246))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 19291 h.p23.le t234.le)
    (nn 13934 h.p23.le t356.le)) (add_nonneg (nn 30901 h.p24.le h.p56.le) (nn 12968 h.p24.le t123.le)))
    (add_nonneg (add_nonneg (nn 30901 h.p24.le t356.le) (nn 12968 h.p24.le t135.le)) (add_nonneg (nn 8762
    h.p25.le t134.le) (nn 27127 h.p26.le t134.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 21272 h.p26.le
    t135.le) (nn 30901 h.p34.le h.p35.le)) (add_nonneg (nn 7287 h.p34.le h.a16) (nn 6622 h.p34.le h.a126)))
    (add_nonneg (add_nonneg (nn 30901 h.p34.le t235.le) (nn 24785 h.p35.le h.p35.le)) (add_nonneg (nn 24785
    h.p35.le h.p56.le) (add_nonneg (nn 35206 h.p35.le h.a126) (nn 24785 h.p35.le t356.le)))))) (add_nonneg
    (add_nonneg (add_nonneg (add_nonneg (nn 13934 h.p36.le t235.le) (nn 4206 h.p56.le t124.le)) (add_nonneg
    (nn 10135 h.a16 t234.le) (nn 16992 h.a16 t245.le))) (add_nonneg (add_nonneg (nn 10851 h.a136 t135.le)
    (nn 1424 h.a1346 t123.le)) (add_nonneg (nn 1424 h.a12346 t123.le) (add_nonneg (nn 1358 h.a12356 t124.le)
    (nn 2848 t124.le t356.le))))) (add_nonneg (add_nonneg (add_nonneg (zz (5855) h.r1236) (zz (27843)
    h.r1256)) (add_nonneg (zz (2848) h.r1346) (zz (22139) h.r2345))) (add_nonneg (add_nonneg (zz (-12968)
    h.r1245) (zz (-27127) h.r1246)) (add_nonneg (zz (-10851) h.r1356) (add_nonneg (zz (-33749) h.r2346) (zz
    (-13934) h.r2356))))))))) (by ring1)

theorem casePNNPN {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < -x.d12 + x.d14 - x.d24 - 1)
    : False := by
  exact reject (plus (pp 29 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 30
    (unitPos x).le h.p23.le) (nn 40 (unitPos x).le h.p45.le)) (add_nonneg (nn 24 (unitPos x).le h.p56.le) (add_nonneg
    (nn 6 (unitPos x).le h.a156) (nn 13 (unitPos x).le h.a1456)))) (add_nonneg (add_nonneg (nn 6 (unitPos x).le t123.le)
    (add_nonneg (nn 36 (unitPos x).le t234.le) (nn 6 (unitPos x).le t345.le))) (add_nonneg (nn 36 (unitPos x).le
    t124.le) (add_nonneg (nn 1 h.p13.le h.a1456) (nn 5 h.p14.le h.p34.le))))) (add_nonneg (add_nonneg
    (add_nonneg (nn 6 h.p14.le t345.le) (add_nonneg (nn 5 h.p34.le h.p46.le) (nn 6 h.p34.le h.a156)))
    (add_nonneg (nn 5 h.p34.le t456.le) (add_nonneg (nn 1 h.p45.le h.a1356) (nn 5 h.p45.le t123.le))))
    (add_nonneg (add_nonneg (nn 5 h.p45.le t234.le) (add_nonneg (nn 1 h.p45.le t345.le) (nn 5 h.p45.le
    t124.le))) (add_nonneg (nn 1 h.p56.le h.a1456) (add_nonneg (nn 1 h.a1456 h.a13456) (zz (-6)
    h.r1345))))))) (by ring1)

theorem caseNPPPPPPPPPN {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t125 : 0 < -x.d12 + x.d15 - x.d25 - 1)
    : False := by
  exact reject (plus (pp 1 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (nn 1 (unitPos x).le h.p23.le)
    (add_nonneg (nn 2 (unitPos x).le h.p24.le) (nn 1 (unitPos x).le h.p34.le))) (add_nonneg (nn 2 (unitPos x).le
    h.p45.le) (add_nonneg (nn 1 (unitPos x).le h.p56.le) (nn 1 (unitPos x).le h.a13456)))) (add_nonneg (add_nonneg
    (nn 1 (unitPos x).le t123.le) (add_nonneg (nn 1 (unitPos x).le t124.le) (nn 1 (unitPos x).le t125.le))) (add_nonneg
    (add_nonneg (nn 1 h.p12.le t245.le) (nn 1 h.p24.le t125.le)) (add_nonneg (nn 1 h.p25.le t124.le) (zz (1)
    h.r1245)))))) (by ring1)

theorem caseNPPPPPPN {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < -x.d24 + x.d25 - x.d45 - 1)
    : False := by
  exact reject (plus (pp 4 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (nn 6 (unitPos x).le h.p24.le)
    (add_nonneg (nn 1 (unitPos x).le h.p34.le) (nn 8 (unitPos x).le h.p45.le))) (add_nonneg (nn 5 (unitPos x).le
    h.p56.le) (add_nonneg (nn 5 (unitPos x).le h.a13456) (nn 5 (unitPos x).le t123.le)))) (add_nonneg (add_nonneg
    (nn 5 (unitPos x).le t345.le) (add_nonneg (nn 6 (unitPos x).le t235.le) (nn 7 (unitPos x).le t245.le))) (add_nonneg
    (add_nonneg (nn 1 h.p25.le t345.le) (nn 1 h.p35.le t245.le)) (add_nonneg (nn 1 h.p45.le t235.le) (zz (1)
    h.r2345)))))) (by ring1)

theorem caseNPPPNPPPPPPPPPPPPPPN {x : Data F} (h : Feasible x)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < -x.d12 + x.d14 - x.d24 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t146 : 0 < x.d14 - x.d16 + x.d46 - 1)
    (t156 : 0 < -x.d15 + x.d16 - x.d56 - 1)
    : False := by
  exact reject (plus (pp 6 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 1 (unitPos x).le
    h.p15.le) (nn 1 (unitPos x).le h.p45.le)) (add_nonneg (nn 3 (unitPos x).le h.p56.le) (add_nonneg (nn 1
    (unitPos x).le t124.le) (nn 1 (unitPos x).le t246.le)))) (add_nonneg (add_nonneg (nn 1 (unitPos x).le t126.le)
    (add_nonneg (nn 2 (unitPos x).le t156.le) (nn 1 h.p16.le t456.le))) (add_nonneg (nn 1 h.p46.le t156.le)
    (add_nonneg (nn 1 h.p56.le t146.le) (zz (1) h.r1456)))))) (by ring1)

theorem caseNPPPNPPPPPPPPPPPN {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < -x.d12 + x.d16 - x.d26 - 1)
    : False := by
  exact reject (plus (pp 1 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (nn 1 (unitPos x).le h.p23.le)
    (add_nonneg (nn 2 (unitPos x).le h.p25.le) (nn 1 (unitPos x).le h.p34.le))) (add_nonneg (nn 1 (unitPos x).le
    h.p45.le) (add_nonneg (nn 2 (unitPos x).le h.p56.le) (nn 1 (unitPos x).le h.a13456)))) (add_nonneg (add_nonneg
    (nn 1 (unitPos x).le t123.le) (add_nonneg (nn 1 (unitPos x).le t125.le) (nn 1 (unitPos x).le t126.le))) (add_nonneg
    (add_nonneg (nn 1 h.p12.le t256.le) (nn 1 h.p25.le t126.le)) (add_nonneg (nn 1 h.p26.le t125.le) (zz (1)
    h.r1256)))))) (by ring1)

theorem caseNPPPNPPPPPPPPN {x : Data F} (h : Feasible x)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t124 : 0 < -x.d12 + x.d14 - x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t236 : 0 < -x.d23 + x.d26 - x.d36 - 1)
    : False := by
  exact reject (plus (pp 0 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (nn 2 (unitPos x).le h.p23.le)
    (add_nonneg (nn 3 (unitPos x).le h.p34.le) (nn 1 (unitPos x).le h.p45.le))) (add_nonneg (nn 1 (unitPos x).le
    h.p46.le) (add_nonneg (nn 1 (unitPos x).le h.p56.le) (nn 1 (unitPos x).le h.a13456)))) (add_nonneg (add_nonneg
    (nn 1 (unitPos x).le t124.le) (add_nonneg (nn 1 (unitPos x).le t134.le) (nn 1 (unitPos x).le t236.le))) (add_nonneg
    (add_nonneg (nn 1 h.p23.le t346.le) (nn 1 h.p34.le t236.le)) (add_nonneg (nn 1 h.p36.le t234.le) (zz (1)
    h.r2346)))))) (by ring1)

theorem caseNPPPNPPPPPNPPPPPN {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < -x.d12 + x.d14 - x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t125 : 0 < -x.d12 + x.d15 - x.d25 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < -x.d12 + x.d16 - x.d26 - 1)
    : False := by
  exact reject (plus (pp 77051 (unitPos x) h.p56)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 16928 (unitPos x).le h.a13456) (nn 97000 (unitPos x).le t345.le)) (add_nonneg (nn
    29668 (unitPos x).le t456.le) (add_nonneg (nn 17784 (unitPos x).le t134.le) (nn 45156 (unitPos x).le t126.le))))
    (add_nonneg (add_nonneg (nn 36263 h.p12.le h.p12.le) (add_nonneg (nn 73895 h.p12.le h.p23.le) (nn 33419
    h.p12.le h.p34.le))) (add_nonneg (nn 26396 h.p12.le h.p35.le) (add_nonneg (nn 32683 h.p12.le h.p45.le)
    (nn 36263 h.p12.le h.p56.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 8292 h.p12.le h.a136) (nn 6339
    h.p12.le h.a1456)) (add_nonneg (nn 51552 h.p12.le t123.le) (add_nonneg (nn 149 h.p12.le t234.le) (nn
    6343 h.p12.le t124.le)))) (add_nonneg (add_nonneg (nn 15140 h.p12.le t235.le) (add_nonneg (nn 704
    h.p12.le t145.le) (nn 6492 h.p12.le t246.le))) (add_nonneg (nn 15140 h.p12.le t256.le) (add_nonneg (nn
    20924 h.p13.le h.a13456) (nn 15136 h.p13.le t345.le)))))) (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (nn 2968 h.p13.le t456.le) (nn 708 h.p14.le h.a13456)) (add_nonneg (nn 5724 h.p15.le
    t456.le) (add_nonneg (nn 34080 h.p23.le h.p23.le) (nn 3552 h.p23.le h.p24.le)))) (add_nonneg (add_nonneg
    (nn 13156 h.p23.le h.p34.le) (add_nonneg (nn 20924 h.p23.le h.p35.le) (nn 16680 h.p23.le h.p45.le)))
    (add_nonneg (nn 28 h.p23.le h.p46.le) (add_nonneg (nn 17696 h.p23.le h.p56.le) (nn 15972 h.p23.le
    h.a13456))))) (add_nonneg (add_nonneg (add_nonneg (nn 36896 h.p23.le t123.le) (nn 3552 h.p23.le
    t124.le)) (add_nonneg (nn 9308 h.p23.le t346.le) (add_nonneg (nn 704 h.p23.le t135.le) (nn 2816 h.p23.le
    t236.le)))) (add_nonneg (add_nonneg (nn 18816 h.p23.le t126.le) (add_nonneg (nn 19908 h.p24.le h.p56.le)
    (nn 28 h.p24.le h.a13456))) (add_nonneg (nn 3552 h.p24.le t456.le) (add_nonneg (nn 3552 h.p24.le
    t346.le) (nn 22816 h.p25.le h.p34.le))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (nn 19908 h.p25.le t456.le) (nn 736 h.p26.le h.p34.le)) (add_nonneg (nn 22816 h.p26.le h.p45.le)
    (add_nonneg (nn 2908 h.p34.le h.p56.le) (nn 6492 h.p34.le t356.le)))) (add_nonneg (add_nonneg (nn 2908
    h.p34.le t125.le) (add_nonneg (nn 708 h.p34.le t126.le) (nn 22816 h.p35.le h.a13456))) (add_nonneg (nn
    3676 h.p35.le t456.le) (add_nonneg (nn 23520 h.p35.le t134.le) (nn 19908 h.p35.le t126.le)))))
    (add_nonneg (add_nonneg (add_nonneg (nn 26336 h.p45.le t135.le) (nn 5724 h.p45.le t126.le)) (add_nonneg
    (nn 2816 h.p46.le t345.le) (add_nonneg (nn 768 h.p56.le t134.le) (nn 2816 h.p56.le t346.le))))
    (add_nonneg (add_nonneg (nn 3676 h.p56.le t356.le) (add_nonneg (nn 2816 h.p56.le t125.le) (nn 22660
    h.p56.le t135.le))) (add_nonneg (nn 6492 h.p56.le t145.le) (add_nonneg (nn 2816 h.p56.le t256.le) (nn
    6492 h.a13456 t356.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 704 h.a13456 t135.le)
    (nn 2816 h.a13456 t246.le)) (add_nonneg (nn 21628 t123.le t123.le) (add_nonneg (nn 21628 t123.le
    t235.le) (nn 6492 t123.le t346.le)))) (add_nonneg (add_nonneg (nn 4 t123.le t125.le) (add_nonneg (nn 708
    t123.le t145.le) (nn 21632 t123.le t256.le))) (add_nonneg (nn 19908 t345.le t125.le) (add_nonneg (nn 708
    t456.le t124.le) (nn 708 t124.le t346.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 19908 t356.le
    t125.le) (zz (2844) h.r1234)) (add_nonneg (zz (18816) h.r1236) (add_nonneg (zz (23520) h.r1345) (zz
    (708) h.r1346)))) (add_nonneg (add_nonneg (zz (19908) h.r1356) (add_nonneg (zz (5724) h.r1456) (zz
    (2844) h.r2346))) (add_nonneg (zz (19908) h.r2456) (add_nonneg (zz (6492) h.r3456) (zz (-19908)
    h.r2356))))))))) (by ring1)

theorem caseNPPNNPPPPNPPPPN {x : Data F} (h : Feasible x)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t246 : 0 < -x.d24 + x.d26 - x.d46 - 1)
    : False := by
  exact reject (plus (pp 10 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 1 (unitPos x).le
    h.p24.le) (nn 1 (unitPos x).le h.p34.le)) (add_nonneg (nn 3 (unitPos x).le h.p45.le) (add_nonneg (nn 3
    (unitPos x).le h.p56.le) (nn 3 (unitPos x).le t456.le)))) (add_nonneg (add_nonneg (nn 1 (unitPos x).le t236.le)
    (add_nonneg (nn 2 (unitPos x).le t246.le) (nn 1 h.p26.le t346.le))) (add_nonneg (nn 1 h.p36.le t246.le)
    (add_nonneg (nn 1 h.p46.le t236.le) (zz (1) h.r2346)))))) (by ring1)

theorem caseNPPNNPPPPNPPPN {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t124 : 0 < -x.d12 + x.d14 - x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t236 : 0 < -x.d23 + x.d26 - x.d36 - 1)
    : False := by
  exact reject (plus (pp 63 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 8
    (unitPos x).le h.p23.le) (nn 64 (unitPos x).le h.p45.le)) (add_nonneg (nn 64 (unitPos x).le h.p56.le) (nn 48
    (unitPos x).le h.a1346))) (add_nonneg (add_nonneg (nn 64 (unitPos x).le t456.le) (nn 72 (unitPos x).le t124.le))
    (add_nonneg (nn 56 (unitPos x).le t134.le) (nn 8 h.p14.le h.p23.le)))) (add_nonneg (add_nonneg (add_nonneg
    (nn 8 h.p14.le t236.le) (nn 8 h.p16.le h.p34.le)) (add_nonneg (nn 1 h.p16.le t236.le) (nn 8 h.p23.le
    h.p46.le))) (add_nonneg (add_nonneg (nn 8 h.p24.le h.a16) (nn 8 h.p46.le t123.le)) (add_nonneg (nn 1
    h.a16 t236.le) (add_nonneg (zz (8) h.r1346) (zz (-8) h.r1246))))))) (by ring1)

theorem caseNPPNNPPPPNNPPPPP {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < -x.d35 + x.d36 - x.d56 - 1)
    (t125 : 0 < -x.d12 + x.d15 - x.d25 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    : False := by
  exact reject (plus (pp 367 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (nn 99 (unitPos x).le h.p45.le) (add_nonneg (nn 14 (unitPos x).le h.p56.le) (nn 194 (unitPos x).le h.a1346)))
    (add_nonneg (add_nonneg (nn 145 (unitPos x).le t123.le) (nn 28 (unitPos x).le t345.le)) (add_nonneg (nn 266
    (unitPos x).le t456.le) (nn 65 (unitPos x).le t134.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 150 (unitPos x).le
    t125.le) (nn 72 (unitPos x).le t256.le)) (add_nonneg (nn 85 h.p12.le h.p23.le) (nn 53 h.p12.le h.p34.le)))
    (add_nonneg (add_nonneg (nn 73 h.p12.le h.p35.le) (nn 12 h.p12.le h.p46.le)) (add_nonneg (nn 36 h.p12.le
    h.p56.le) (nn 12 h.p12.le t356.le))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 12 h.p13.le
    t256.le) (nn 65 h.p14.le t345.le)) (add_nonneg (nn 12 h.p14.le t456.le) (nn 12 h.p15.le t345.le)))
    (add_nonneg (add_nonneg (nn 12 h.p15.le t356.le) (nn 12 h.p16.le h.p23.le)) (add_nonneg (nn 12 h.p16.le
    t345.le) (nn 85 h.p23.le h.p25.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 16 h.p23.le h.a156) (nn 32
    h.p23.le h.a123456)) (add_nonneg (nn 32 h.p23.le t234.le) (nn 32 h.p23.le t245.le))) (add_nonneg
    (add_nonneg (nn 53 h.p24.le t125.le) (nn 85 h.p25.le h.p35.le)) (add_nonneg (nn 133 h.p25.le h.p56.le)
    (nn 49 h.p25.le h.a136)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 12 h.p25.le
    t346.le) (nn 121 h.p25.le t356.le)) (add_nonneg (nn 41 h.p26.le h.p34.le) (nn 65 h.p34.le h.a1346)))
    (add_nonneg (add_nonneg (nn 53 h.p34.le t456.le) (nn 65 h.p34.le t134.le)) (add_nonneg (nn 41 h.p34.le
    t256.le) (nn 12 h.p35.le t456.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 24 h.p35.le t125.le) (nn 60
    h.p35.le t256.le)) (add_nonneg (nn 12 h.p36.le h.a1346) (nn 12 h.p36.le t134.le))) (add_nonneg
    (add_nonneg (nn 24 h.p45.le h.a16) (nn 53 h.p45.le t134.le)) (add_nonneg (nn 12 h.p45.le t135.le) (nn 12
    h.p46.le t134.le))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 12 h.p46.le t356.le) (nn 12
    h.p46.le t125.le)) (add_nonneg (nn 48 h.p56.le h.p56.le) (nn 12 h.p56.le h.a1236))) (add_nonneg
    (add_nonneg (nn 24 h.p56.le h.a1346) (nn 36 h.p56.le t346.le)) (add_nonneg (nn 48 h.p56.le t356.le) (nn
    12 h.p56.le t125.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 53 t234.le t125.le) (zz (37) h.r1235))
    (add_nonneg (zz (12) h.r1236) (zz (65) h.r1345))) (add_nonneg (add_nonneg (zz (12) h.r1346) (zz (-12)
    h.r1356)) (add_nonneg (zz (-12) h.r1456) (zz (-60) h.r2356)))))))) (by ring1)

theorem caseNPPNNPN {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t124 : 0 < -x.d12 + x.d14 - x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < -x.d23 + x.d25 - x.d35 - 1)
    : False := by
  exact reject (plus (pp 658 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (nn 337 (unitPos x).le h.p23.le) (add_nonneg (nn 533 (unitPos x).le h.p34.le) (nn 673 (unitPos x).le h.p45.le)))
    (add_nonneg (nn 533 (unitPos x).le h.p56.le) (add_nonneg (nn 10 (unitPos x).le h.a16) (nn 473 (unitPos x).le
    h.a1346)))) (add_nonneg (add_nonneg (nn 491 (unitPos x).le t123.le) (add_nonneg (nn 553 (unitPos x).le t456.le)
    (nn 154 (unitPos x).le t124.le))) (add_nonneg (nn 192 (unitPos x).le t134.le) (add_nonneg (nn 448 (unitPos x).le
    t235.le) (nn 98 h.p12.le h.p23.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 28 h.p12.le h.p25.le)
    (add_nonneg (nn 70 h.p12.le t235.le) (nn 10 h.p13.le h.a156))) (add_nonneg (nn 28 h.p13.le t345.le)
    (add_nonneg (nn 28 h.p13.le t235.le) (nn 46 h.p15.le h.p34.le)))) (add_nonneg (add_nonneg (nn 28
    h.p23.le h.p23.le) (add_nonneg (nn 98 h.p23.le h.p24.le) (nn 56 h.p23.le h.p34.le))) (add_nonneg (nn 126
    h.p23.le h.p45.le) (add_nonneg (nn 98 h.p23.le h.p56.le) (nn 98 h.p23.le h.a156)))))) (add_nonneg
    (add_nonneg (add_nonneg (add_nonneg (nn 28 h.p23.le t123.le) (add_nonneg (nn 28 h.p24.le h.p45.le) (nn
    28 h.p24.le h.p56.le))) (add_nonneg (nn 28 h.p24.le h.a156) (add_nonneg (nn 98 h.p24.le t235.le) (nn 98
    h.p25.le t124.le)))) (add_nonneg (add_nonneg (nn 70 h.p25.le t134.le) (add_nonneg (nn 28 h.p34.le
    h.p34.le) (nn 18 h.p34.le h.p56.le))) (add_nonneg (nn 28 h.p34.le h.a1346) (add_nonneg (nn 28 h.p34.le
    t456.le) (nn 56 h.p34.le t235.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 28 h.p35.le h.p46.le)
    (add_nonneg (nn 28 h.p35.le h.a1246) (nn 56 h.p35.le t134.le))) (add_nonneg (nn 10 h.p45.le h.a16)
    (add_nonneg (nn 28 h.p45.le t124.le) (nn 28 h.p45.le t134.le)))) (add_nonneg (add_nonneg (nn 10 h.p56.le
    h.a146) (add_nonneg (nn 10 h.a156 h.a1346) (zz (56) h.r1345))) (add_nonneg (add_nonneg (zz (126)
    h.r2345) (zz (-98) h.r1235)) (add_nonneg (zz (-28) h.r1245) (zz (-10) h.r1456)))))))) (by ring1)

theorem caseNPNPNPPNPPNP {x : Data F} (h : Feasible x)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < -x.d12 + x.d14 - x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t245 : 0 < -x.d24 + x.d25 - x.d45 - 1)
    (t125 : 0 < -x.d12 + x.d15 - x.d25 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    : False := by
  exact reject (plus (pp 63 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 70
    (unitPos x).le h.p45.le) (add_nonneg (nn 40 (unitPos x).le h.p56.le) (nn 40 (unitPos x).le h.a1356))) (add_nonneg
    (add_nonneg (nn 50 (unitPos x).le t124.le) (nn 56 (unitPos x).le t245.le)) (add_nonneg (nn 1 h.p12.le h.p15.le)
    (nn 21 h.p12.le h.p24.le)))) (add_nonneg (add_nonneg (nn 7 h.p12.le t345.le) (add_nonneg (nn 7 h.p12.le
    t134.le) (nn 1 h.p14.le h.p56.le))) (add_nonneg (add_nonneg (nn 1 h.p14.le h.a1356) (nn 21 h.p14.le
    t245.le)) (add_nonneg (nn 8 h.p15.le t124.le) (nn 21 h.p24.le h.p24.le))))) (add_nonneg (add_nonneg
    (add_nonneg (nn 21 h.p24.le h.p45.le) (add_nonneg (nn 20 h.p24.le h.p56.le) (nn 20 h.p24.le h.a1356)))
    (add_nonneg (add_nonneg (nn 21 h.p24.le t124.le) (nn 21 h.p24.le t135.le)) (add_nonneg (nn 6 h.p26.le
    t135.le) (nn 21 h.p45.le t124.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 7 h.p46.le t125.le) (nn 6
    h.a126 t135.le)) (add_nonneg (nn 7 h.a1356 t125.le) (nn 7 t345.le t125.le))) (add_nonneg (add_nonneg (nn
    7 t456.le t125.le) (nn 1 t124.le t135.le)) (add_nonneg (nn 7 t134.le t125.le) (zz (-28) h.r1245)))))))
    (by ring1)

theorem caseNPNPNPPNNN {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t356 : 0 < -x.d35 + x.d36 - x.d56 - 1)
    : False := by
  exact reject (plus (pp 2 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 3
    (unitPos x).le h.p23.le) (nn 4 (unitPos x).le h.p34.le)) (add_nonneg (nn 5 (unitPos x).le h.p45.le) (nn 3 (unitPos x).le
    h.a136))) (add_nonneg (add_nonneg (nn 3 (unitPos x).le t123.le) (nn 3 (unitPos x).le t345.le)) (add_nonneg (nn 1
    (unitPos x).le t456.le) (add_nonneg (nn 4 (unitPos x).le t356.le) (nn 1 h.p12.le h.p56.le))))) (add_nonneg
    (add_nonneg (add_nonneg (nn 1 h.p24.le h.p56.le) (nn 1 h.p35.le t456.le)) (add_nonneg (nn 1 h.p45.le
    h.p56.le) (nn 1 h.p45.le t356.le))) (add_nonneg (add_nonneg (nn 1 h.p56.le h.p56.le) (nn 1 h.p56.le
    h.a1236)) (add_nonneg (nn 1 h.p56.le t234.le) (add_nonneg (nn 1 h.p56.le t356.le) (zz (1) h.r3456)))))))
    (by ring1)

theorem caseNPNPNN {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t134 : 0 < -x.d13 + x.d14 - x.d34 - 1)
    : False := by
  exact reject (plus (pp 12 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 15
    (unitPos x).le h.p23.le) (nn 5 (unitPos x).le h.p34.le)) (add_nonneg (nn 11 (unitPos x).le h.p45.le) (add_nonneg (nn
    9 (unitPos x).le h.p56.le) (nn 2 (unitPos x).le h.a156)))) (add_nonneg (add_nonneg (nn 7 (unitPos x).le h.a1456)
    (add_nonneg (nn 11 (unitPos x).le t123.le) (nn 2 (unitPos x).le t234.le))) (add_nonneg (nn 6 (unitPos x).le t345.le)
    (add_nonneg (nn 11 (unitPos x).le t134.le) (nn 2 h.p12.le h.p34.le))))) (add_nonneg (add_nonneg (add_nonneg
    (nn 2 h.p13.le t234.le) (add_nonneg (nn 2 h.p13.le t345.le) (nn 2 h.p23.le h.p34.le))) (add_nonneg (nn 2
    h.p23.le t134.le) (add_nonneg (nn 2 h.p34.le h.p34.le) (nn 2 h.p34.le h.p45.le)))) (add_nonneg
    (add_nonneg (nn 2 h.p34.le h.p56.le) (add_nonneg (nn 2 h.p34.le h.a156) (nn 2 h.p34.le t345.le)))
    (add_nonneg (nn 2 h.p35.le t134.le) (add_nonneg (zz (2) h.r1234) (zz (-2) h.r1345))))))) (by ring1)

theorem caseNNN {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    : False := by
  exact reject (plus (pp 42 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 43
    (unitPos x).le h.p34.le) (add_nonneg (nn 29 (unitPos x).le h.p45.le) (nn 17 (unitPos x).le h.p56.le))) (add_nonneg
    (add_nonneg (nn 2 (unitPos x).le h.a156) (nn 15 (unitPos x).le h.a1356)) (add_nonneg (nn 29 (unitPos x).le t123.le)
    (nn 42 (unitPos x).le t234.le)))) (add_nonneg (add_nonneg (nn 31 (unitPos x).le t345.le) (add_nonneg (nn 14
    h.p12.le h.p23.le) (nn 14 h.p12.le t234.le))) (add_nonneg (add_nonneg (nn 2 h.p13.le h.p56.le) (nn 2
    h.p13.le h.a1456)) (add_nonneg (nn 14 h.p23.le h.p23.le) (nn 14 h.p23.le h.p34.le))))) (add_nonneg
    (add_nonneg (add_nonneg (nn 13 h.p23.le h.p45.le) (add_nonneg (nn 1 h.p23.le h.p46.le) (nn 13 h.p23.le
    h.p56.le))) (add_nonneg (add_nonneg (nn 1 h.p23.le h.a146) (nn 13 h.p23.le h.a1456)) (add_nonneg (nn 14
    h.p23.le t234.le) (nn 14 h.p24.le t123.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 2 h.p34.le
    h.p56.le) (nn 2 h.p34.le h.a156)) (add_nonneg (nn 2 h.p46.le h.p56.le) (nn 2 h.p46.le h.a1356)))
    (add_nonneg (add_nonneg (nn 2 h.p56.le h.a146) (nn 2 h.a146 h.a1356)) (add_nonneg (zz (-14) h.r1234) (zz
    (-2) h.r1345))))))) (by ring1)

end Soifer.Fan
