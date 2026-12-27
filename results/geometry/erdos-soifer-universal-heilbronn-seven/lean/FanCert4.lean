import FanData
noncomputable section
namespace Soifer.Fan
variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem casePPPPPPPPPPPPPPPN {x : Data F} (h : Feasible x)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t256 : 0 < -x.d25 + x.d26 - x.d56 - 1)
    : False := by
  exact reject (plus (pp 4 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (nn 7 (unitPos x).le h.p25.le)
    (add_nonneg (nn 2 (unitPos x).le h.p45.le) (nn 11 (unitPos x).le h.p56.le))) (add_nonneg (nn 5 (unitPos x).le
    h.a123456) (add_nonneg (nn 5 (unitPos x).le t234.le) (nn 5 (unitPos x).le t456.le)))) (add_nonneg (add_nonneg
    (nn 7 (unitPos x).le t246.le) (add_nonneg (nn 9 (unitPos x).le t256.le) (nn 2 h.p26.le t456.le))) (add_nonneg
    (nn 2 h.p46.le t256.le) (add_nonneg (nn 2 h.p56.le t246.le) (zz (2) h.r2456)))))) (by ring1)

theorem casePPPPPPPPPPPPN {x : Data F} (h : Feasible x)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t145 : 0 < -x.d14 + x.d15 - x.d45 - 1)
    : False := by
  exact reject (plus (pp 4 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 1 (unitPos x).le
    h.p14.le) (nn 1 (unitPos x).le h.p24.le)) (add_nonneg (nn 3 (unitPos x).le h.p45.le) (nn 1 (unitPos x).le t125.le)))
    (add_nonneg (add_nonneg (nn 2 (unitPos x).le t145.le) (nn 1 h.p15.le t245.le)) (add_nonneg (nn 1 h.p25.le
    t145.le) (add_nonneg (nn 1 h.p45.le t125.le) (zz (1) h.r1245)))))) (by ring1)

theorem casePPPPPPPN {x : Data F} (h : Feasible x)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < -x.d24 + x.d25 - x.d45 - 1)
    : False := by
  exact reject (plus (pp 4 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (nn 7 (unitPos x).le h.p24.le)
    (add_nonneg (nn 2 (unitPos x).le h.p34.le) (nn 11 (unitPos x).le h.p45.le))) (add_nonneg (nn 5 (unitPos x).le
    h.p56.le) (add_nonneg (nn 5 (unitPos x).le h.a123456) (nn 5 (unitPos x).le t345.le)))) (add_nonneg (add_nonneg
    (nn 7 (unitPos x).le t235.le) (add_nonneg (nn 9 (unitPos x).le t245.le) (nn 2 h.p25.le t345.le))) (add_nonneg
    (nn 2 h.p35.le t245.le) (add_nonneg (nn 2 h.p45.le t235.le) (zz (2) h.r2345)))))) (by ring1)

theorem casePPPNPPPPPPPN {x : Data F} (h : Feasible x)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t135 : 0 < -x.d13 + x.d15 - x.d35 - 1)
    : False := by
  exact reject (plus (pp 3 (unitPos x) h.p13)     (add_nonneg (add_nonneg (add_nonneg (nn 5 (unitPos x).le h.p34.le)
    (add_nonneg (nn 4 (unitPos x).le h.p45.le) (nn 3 (unitPos x).le h.p56.le))) (add_nonneg (nn 3 (unitPos x).le
    h.a12346) (add_nonneg (nn 3 (unitPos x).le t456.le) (nn 1 (unitPos x).le t134.le)))) (add_nonneg (add_nonneg (nn
    3 (unitPos x).le t235.le) (add_nonneg (nn 3 (unitPos x).le t125.le) (nn 4 (unitPos x).le t135.le))) (add_nonneg
    (add_nonneg (nn 1 h.p13.le t345.le) (nn 1 h.p34.le t135.le)) (add_nonneg (nn 1 h.p35.le t134.le) (zz (1)
    h.r1345)))))) (by ring1)

theorem casePPPNPPPPPNPPPPPPPN {x : Data F} (h : Feasible x)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t356 : 0 < -x.d35 + x.d36 - x.d56 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t136 : 0 < -x.d13 + x.d16 - x.d36 - 1)
    : False := by
  exact reject (plus (pp 151 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 24 (unitPos x).le
    h.p13.le) (add_nonneg (nn 8 (unitPos x).le h.p23.le) (nn 40 (unitPos x).le h.p35.le))) (add_nonneg (add_nonneg
    (nn 40 (unitPos x).le h.p56.le) (nn 40 (unitPos x).le t356.le)) (add_nonneg (nn 8 h.p16.le t235.le) (nn 8
    h.p16.le t356.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 8 h.p16.le t256.le) (nn 1 h.p16.le
    t126.le)) (add_nonneg (nn 4 h.p16.le t136.le) (nn 8 h.p26.le t136.le))) (add_nonneg (add_nonneg (nn 8
    h.p36.le t126.le) (nn 1 h.a16 t126.le)) (add_nonneg (nn 4 h.a16 t136.le) (zz (8) h.r1236)))))) (by ring1)

theorem casePPPNPPPPPNPPPPPNN {x : Data F} (h : Feasible x)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t126 : 0 < -x.d12 + x.d16 - x.d26 - 1)
    : False := by
  exact reject (plus (pp 7 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (nn 5 (unitPos x).le h.p23.le)
    (add_nonneg (nn 6 (unitPos x).le h.p24.le) (nn 5 (unitPos x).le h.p34.le))) (add_nonneg (nn 8 (unitPos x).le
    h.p45.le) (add_nonneg (nn 8 (unitPos x).le h.p56.le) (nn 5 (unitPos x).le h.a12346)))) (add_nonneg (add_nonneg
    (nn 8 (unitPos x).le t456.le) (add_nonneg (nn 3 (unitPos x).le t124.le) (nn 3 (unitPos x).le t126.le))) (add_nonneg
    (add_nonneg (nn 3 h.p12.le t246.le) (nn 3 h.p24.le t126.le)) (add_nonneg (nn 3 h.p26.le t124.le) (zz (3)
    h.r1246)))))) (by ring1)

theorem casePPPNPPPPPNPPN {x : Data F} (h : Feasible x)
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

theorem casePPPNPPPPPNN {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t125 : 0 < -x.d12 + x.d15 - x.d25 - 1)
    : False := by
  exact reject (plus (pp 1 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (nn 3 (unitPos x).le h.p23.le)
    (add_nonneg (nn 1 (unitPos x).le h.p34.le) (nn 1 (unitPos x).le h.p35.le))) (add_nonneg (nn 1 (unitPos x).le
    h.p45.le) (add_nonneg (nn 1 (unitPos x).le h.p56.le) (nn 1 (unitPos x).le h.a12346)))) (add_nonneg (add_nonneg
    (nn 1 (unitPos x).le t123.le) (add_nonneg (nn 1 (unitPos x).le t456.le) (nn 1 (unitPos x).le t125.le))) (add_nonneg
    (add_nonneg (nn 1 h.p12.le t235.le) (nn 1 h.p23.le t125.le)) (add_nonneg (nn 1 h.p25.le t123.le) (zz (1)
    h.r1235)))))) (by ring1)

theorem casePPPNPPPN {x : Data F} (h : Feasible x)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < -x.d24 + x.d25 - x.d45 - 1)
    : False := by
  exact reject (plus (pp 4 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (nn 6 (unitPos x).le h.p24.le)
    (add_nonneg (nn 1 (unitPos x).le h.p34.le) (nn 8 (unitPos x).le h.p45.le))) (add_nonneg (nn 5 (unitPos x).le
    h.p56.le) (add_nonneg (nn 5 (unitPos x).le h.a12346) (nn 5 (unitPos x).le t345.le)))) (add_nonneg (add_nonneg
    (nn 5 (unitPos x).le t456.le) (add_nonneg (nn 6 (unitPos x).le t235.le) (nn 7 (unitPos x).le t245.le))) (add_nonneg
    (add_nonneg (nn 1 h.p25.le t345.le) (nn 1 h.p35.le t245.le)) (add_nonneg (nn 1 h.p45.le t235.le) (zz (1)
    h.r2345)))))) (by ring1)

theorem casePPPNN {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t124 : 0 < -x.d12 + x.d14 - x.d24 - 1)
    : False := by
  exact reject (plus (pp 1 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (nn 2 (unitPos x).le h.p23.le)
    (add_nonneg (nn 1 (unitPos x).le h.p24.le) (nn 1 (unitPos x).le h.p34.le))) (add_nonneg (nn 1 (unitPos x).le
    h.p45.le) (add_nonneg (nn 1 (unitPos x).le h.p56.le) (nn 1 (unitPos x).le h.a146)))) (add_nonneg (add_nonneg (nn
    1 (unitPos x).le t123.le) (add_nonneg (nn 1 (unitPos x).le t456.le) (nn 2 (unitPos x).le t124.le))) (add_nonneg
    (add_nonneg (nn 1 h.p12.le t234.le) (nn 1 h.p23.le t124.le)) (add_nonneg (nn 1 h.p24.le t123.le) (zz (1)
    h.r1234)))))) (by ring1)

theorem casePPNPPPPPNPPPPPPPPPN {x : Data F} (h : Feasible x)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t146 : 0 < -x.d14 + x.d16 - x.d46 - 1)
    : False := by
  exact reject (plus (pp 34 (unitPos x) h.p14)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 7
    (unitPos x).le h.p23.le) (add_nonneg (nn 7 (unitPos x).le h.p34.le) (nn 77 (unitPos x).le h.p45.le))) (add_nonneg
    (nn 70 (unitPos x).le h.p56.le) (add_nonneg (nn 63 (unitPos x).le h.a12356) (nn 56 (unitPos x).le t234.le))))
    (add_nonneg (add_nonneg (nn 63 (unitPos x).le t345.le) (add_nonneg (nn 70 (unitPos x).le t246.le) (nn 7
    (unitPos x).le t256.le))) (add_nonneg (add_nonneg (nn 77 (unitPos x).le t126.le) (nn 84 (unitPos x).le t146.le))
    (add_nonneg (nn 6 h.p12.le h.p14.le) (nn 7 h.p12.le h.p45.le))))) (add_nonneg (add_nonneg (add_nonneg
    (nn 7 h.p12.le h.p56.le) (add_nonneg (nn 6 h.p14.le h.a126) (nn 6 h.p15.le h.p24.le))) (add_nonneg (nn 1
    h.p15.le t246.le) (add_nonneg (nn 7 h.p24.le h.p56.le) (nn 7 h.p25.le t146.le)))) (add_nonneg
    (add_nonneg (nn 1 h.p26.le h.p45.le) (add_nonneg (nn 6 h.p26.le t145.le) (nn 1 h.p46.le h.p56.le)))
    (add_nonneg (add_nonneg (nn 1 h.p46.le h.a156) (zz (7) h.r1245)) (add_nonneg (zz (7) h.r1256) (zz (7)
    h.r2456))))))) (by ring1)

theorem casePPNPPPPPNPPPPPN {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t246 : 0 < -x.d24 + x.d26 - x.d46 - 1)
    : False := by
  exact reject (plus (pp 28 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (nn 3 (unitPos x).le h.p15.le) (nn 23 (unitPos x).le h.p23.le)) (add_nonneg (nn 32 (unitPos x).le h.p34.le)
    (add_nonneg (nn 11 (unitPos x).le h.p45.le) (nn 3 (unitPos x).le h.p46.le)))) (add_nonneg (add_nonneg (nn 38
    (unitPos x).le h.p56.le) (nn 23 (unitPos x).le h.a12356)) (add_nonneg (nn 3 (unitPos x).le t123.le) (add_nonneg (nn
    3 (unitPos x).le t234.le) (nn 35 (unitPos x).le t345.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 33
    (unitPos x).le t245.le) (nn 15 (unitPos x).le t246.le)) (add_nonneg (nn 3 h.p12.le h.p34.le) (add_nonneg (nn 9
    h.p12.le h.p45.le) (nn 3 h.p12.le t345.le)))) (add_nonneg (add_nonneg (nn 3 h.p15.le h.p23.le) (nn 3
    h.p23.le h.p46.le)) (add_nonneg (nn 6 h.p23.le t456.le) (add_nonneg (nn 3 h.p24.le h.p34.le) (nn 6
    h.p24.le h.p45.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 3 h.p24.le t345.le) (nn 3
    h.p25.le h.a1236)) (add_nonneg (nn 3 h.p25.le t123.le) (add_nonneg (nn 6 h.p25.le t456.le) (nn 3
    h.p26.le t345.le)))) (add_nonneg (add_nonneg (nn 6 h.p34.le h.p45.le) (nn 3 h.p34.le h.p56.le))
    (add_nonneg (nn 3 h.p35.le t246.le) (add_nonneg (nn 3 h.p36.le t245.le) (nn 9 h.p45.le h.p46.le)))))
    (add_nonneg (add_nonneg (add_nonneg (nn 6 h.p45.le h.a12356) (nn 6 h.p45.le t345.le)) (add_nonneg (nn 6
    h.p45.le t245.le) (add_nonneg (nn 9 h.p45.le t246.le) (nn 6 h.p56.le t245.le)))) (add_nonneg (add_nonneg
    (zz (3) h.r1235) (zz (6) h.r2356)) (add_nonneg (zz (6) h.r2456) (add_nonneg (zz (3) h.r3456) (zz (-3)
    h.r2346)))))))) (by ring1)

theorem casePPNPPPPNPPPPPPPPPN {x : Data F} (h : Feasible x)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t136 : 0 < -x.d13 + x.d16 - x.d36 - 1)
    : False := by
  exact reject (plus (pp 13 (unitPos x) h.p13)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 1
    (unitPos x).le h.p23.le) (nn 16 (unitPos x).le h.p34.le)) (add_nonneg (nn 16 (unitPos x).le h.p45.le) (nn 15
    (unitPos x).le h.p56.le))) (add_nonneg (add_nonneg (nn 8 (unitPos x).le h.a12356) (nn 17 (unitPos x).le t345.le))
    (add_nonneg (nn 1 (unitPos x).le t134.le) (add_nonneg (nn 1 (unitPos x).le t145.le) (nn 16 (unitPos x).le
    t236.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 15 (unitPos x).le t126.le) (nn 16 (unitPos x).le t136.le))
    (add_nonneg (nn 1 h.p13.le h.a126) (add_nonneg (nn 1 h.p25.le t136.le) (nn 1 h.p36.le h.a1456))))
    (add_nonneg (add_nonneg (nn 1 h.p36.le t145.le) (nn 1 h.a16 h.a12356)) (add_nonneg (nn 1 h.a1256
    t136.le) (add_nonneg (zz (1) h.r1236) (zz (1) h.r1356))))))) (by ring1)

theorem casePPNPPPPNPPPPNPPPPPN {x : Data F} (h : Feasible x)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t245 : 0 < -x.d24 + x.d25 - x.d45 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t146 : 0 < -x.d14 + x.d16 - x.d46 - 1)
    : False := by
  exact reject (plus (pp 11 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 2 (unitPos x).le
    h.p14.le) (add_nonneg (nn 3 (unitPos x).le h.p45.le) (nn 1 (unitPos x).le h.p56.le))) (add_nonneg (nn 2
    (unitPos x).le t245.le) (add_nonneg (nn 3 (unitPos x).le t246.le) (nn 2 (unitPos x).le t126.le)))) (add_nonneg
    (add_nonneg (nn 3 (unitPos x).le t146.le) (add_nonneg (nn 1 h.p12.le t456.le) (nn 1 h.p15.le t246.le)))
    (add_nonneg (add_nonneg (nn 1 h.p25.le t146.le) (nn 1 h.p46.le t125.le)) (add_nonneg (zz (1) h.r1245)
    (zz (1) h.r1256)))))) (by ring1)

theorem casePPNPPPPNPPPPNN {x : Data F} (h : Feasible x)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t236 : 0 < -x.d23 + x.d26 - x.d36 - 1)
    : False := by
  exact reject (plus (pp 55 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 8 (unitPos x).le
    h.p23.le) (add_nonneg (nn 16 (unitPos x).le h.p34.le) (nn 16 (unitPos x).le h.p45.le))) (add_nonneg (nn 8
    (unitPos x).le h.p56.le) (add_nonneg (nn 16 (unitPos x).le t345.le) (nn 1 h.p16.le t235.le)))) (add_nonneg
    (add_nonneg (nn 1 h.p16.le t236.le) (add_nonneg (nn 8 h.p23.le t356.le) (nn 8 h.p35.le t236.le)))
    (add_nonneg (add_nonneg (nn 8 h.p36.le t235.le) (nn 1 h.a16 t235.le)) (add_nonneg (nn 1 h.a16 t236.le)
    (zz (8) h.r2356)))))) (by ring1)

theorem casePPNPPPPNNPPPPPNPPN {x : Data F} (h : Feasible x)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t346 : 0 < -x.d34 + x.d36 - x.d46 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t136 : 0 < -x.d13 + x.d16 - x.d36 - 1)
    : False := by
  exact reject (plus (pp 95 (unitPos x) h.p13)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 8
    (unitPos x).le h.p23.le) (nn 112 (unitPos x).le h.p34.le)) (add_nonneg (nn 88 (unitPos x).le h.p45.le) (nn 24
    (unitPos x).le h.p46.le))) (add_nonneg (add_nonneg (nn 88 (unitPos x).le h.p56.le) (nn 88 (unitPos x).le h.a12356))
    (add_nonneg (nn 88 (unitPos x).le t345.le) (nn 88 (unitPos x).le t236.le)))) (add_nonneg (add_nonneg (add_nonneg
    (nn 96 (unitPos x).le t126.le) (nn 104 (unitPos x).le t136.le)) (add_nonneg (nn 3 h.p16.le t346.le) (nn 8
    h.p16.le t236.le))) (add_nonneg (add_nonneg (nn 8 h.p26.le t136.le) (nn 8 h.p36.le t126.le)) (add_nonneg
    (nn 3 h.a16 t346.le) (zz (8) h.r1236)))))) (by ring1)

theorem casePPNPPPPNNPPPNPP {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < -x.d24 + x.d25 - x.d45 - 1)
    (t346 : 0 < -x.d34 + x.d36 - x.d46 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t145 : 0 < -x.d14 + x.d15 - x.d45 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    : False := by
  exact reject (plus (pp 4804799 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 5134536 (unitPos x).le h.p34.le) (nn 3994176 (unitPos x).le h.p45.le)) (add_nonneg
    (nn 2978328 (unitPos x).le t123.le) (add_nonneg (nn 5571384 (unitPos x).le t346.le) (nn 1012464 (unitPos x).le
    t145.le)))) (add_nonneg (add_nonneg (nn 3454848 (unitPos x).le t246.le) (add_nonneg (nn 56376 h.p12.le
    h.p12.le) (nn 122208 h.p12.le h.p16.le))) (add_nonneg (nn 56376 h.p12.le h.p26.le) (add_nonneg (nn
    772384 h.p12.le h.p45.le) (nn 945712 h.p12.le h.p56.le))))) (add_nonneg (add_nonneg (add_nonneg (nn
    178584 h.p12.le h.a123456) (add_nonneg (nn 236160 h.p12.le t345.le) (nn 1318544 h.p12.le t235.le)))
    (add_nonneg (nn 56376 h.p12.le t245.le) (add_nonneg (nn 356856 h.p12.le t125.le) (nn 1026552 h.p12.le
    t246.le)))) (add_nonneg (add_nonneg (nn 752768 h.p13.le h.p45.le) (add_nonneg (nn 234648 h.p13.le
    t145.le) (nn 855456 h.p14.le h.p34.le))) (add_nonneg (nn 77640 h.p14.le h.p45.le) (add_nonneg (nn 279216
    h.p15.le t346.le) (nn 855456 h.p16.le h.p23.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn
    122208 h.p16.le h.p56.le) (add_nonneg (nn 270453 h.p16.le h.a12356) (nn 905312 h.p23.le t235.le)))
    (add_nonneg (nn 970176 h.p23.le t246.le) (add_nonneg (nn 230848 h.p24.le h.p45.le) (nn 356856 h.p24.le
    t123.le)))) (add_nonneg (add_nonneg (nn 534872 h.p25.le h.a12356) (add_nonneg (nn 262320 h.p25.le
    t346.le) (nn 974664 h.p25.le t145.le))) (add_nonneg (nn 541536 h.p26.le h.p46.le) (add_nonneg (nn 404176
    h.p26.le h.p56.le) (nn 320584 h.p26.le h.a12356))))) (add_nonneg (add_nonneg (add_nonneg (nn 733248
    h.p26.le t123.le) (add_nonneg (nn 752768 h.p34.le h.p45.le) (nn 855456 h.p34.le h.p46.le))) (add_nonneg
    (nn 414744 h.p34.le t234.le) (add_nonneg (nn 414744 h.p34.le t345.le) (nn 1734096 h.p34.le t456.le))))
    (add_nonneg (add_nonneg (nn 490568 h.p34.le t235.le) (add_nonneg (nn 1090104 h.p34.le t125.le) (nn
    1012464 h.p34.le t145.le))) (add_nonneg (nn 1232496 h.p34.le t246.le) (add_nonneg (nn 1061256 h.p45.le
    h.p45.le) (nn 1061256 h.p45.le h.p56.le))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (nn 2161928 h.p45.le t123.le) (nn 136448 h.p45.le t345.le)) (add_nonneg (nn 485160 h.p45.le
    t456.le) (add_nonneg (nn 616320 h.p45.le t346.le) (nn 974664 h.p45.le t135.le)))) (add_nonneg
    (add_nonneg (nn 1455336 h.p45.le t246.le) (add_nonneg (nn 747336 h.p46.le h.a12356) (nn 541536 h.p46.le
    t456.le))) (add_nonneg (nn 234648 h.p46.le t124.le) (add_nonneg (nn 1644616 h.p46.le t245.le) (nn 541536
    h.p46.le t246.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 122208 h.p56.le t123.le) (add_nonneg (nn
    435304 h.p56.le t456.le) (nn 576240 h.p56.le t356.le))) (add_nonneg (nn 641104 h.p56.le t246.le)
    (add_nonneg (nn 148245 h.a16 h.a12356) (nn 122208 h.a156 h.a12356)))) (add_nonneg (add_nonneg (nn 234648
    h.a12356 t123.le) (add_nonneg (nn 4488 h.a12356 t234.le) (nn 234648 h.a12356 t134.le))) (add_nonneg (nn
    108664 h.a12356 t235.le) (add_nonneg (nn 1133752 h.a12356 t356.le) (nn 557512 h.a12356 t236.le))))))
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 1331520 t123.le t245.le) (add_nonneg (nn 234648
    t123.le t145.le) (nn 1101480 t345.le t456.le))) (add_nonneg (nn 666176 t345.le t235.le) (add_nonneg (nn
    414744 t345.le t245.le) (nn 1253880 t345.le t125.le)))) (add_nonneg (add_nonneg (nn 1455336 t345.le
    t246.le) (add_nonneg (nn 645592 t456.le t245.le) (nn 356856 t456.le t125.le))) (add_nonneg (nn 77640
    t456.le t145.le) (add_nonneg (nn 157008 t124.le t346.le) (nn 576240 t235.le t356.le))))) (add_nonneg
    (add_nonneg (add_nonneg (nn 974664 t235.le t145.le) (add_nonneg (nn 379848 t245.le t346.le) (nn 157008
    t356.le t145.le))) (add_nonneg (zz (1331520) h.r1235) (add_nonneg (zz (733248) h.r1236) (zz (897024)
    h.r1345)))) (add_nonneg (add_nonneg (zz (222840) h.r2346) (add_nonneg (zz (393480) h.r3456) (zz
    (-974664) h.r1234))) (add_nonneg (zz (-122208) h.r1356) (add_nonneg (zz (-1045080) h.r2345) (zz
    (-1218408) h.r2356))))))))) (by ring1)

theorem casePPNN {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    : False := by
  exact reject (plus (pp 437 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (nn 66 (unitPos x).le h.p14.le) (add_nonneg (nn 612 (unitPos x).le h.p34.le) (nn 831 (unitPos x).le h.p56.le)))
    (add_nonneg (add_nonneg (nn 339 (unitPos x).le h.a1236) (nn 102 (unitPos x).le t123.le)) (add_nonneg (nn 294
    (unitPos x).le t234.le) (nn 1109 (unitPos x).le t345.le)))) (add_nonneg (add_nonneg (nn 424 (unitPos x).le t456.le)
    (add_nonneg (nn 3 h.p12.le h.p13.le) (nn 9 h.p12.le h.p15.le))) (add_nonneg (add_nonneg (nn 39 h.p12.le
    h.p34.le) (nn 283 h.p12.le h.p45.le)) (add_nonneg (nn 33 h.p12.le h.a1256) (nn 17 h.p12.le h.a12346)))))
    (add_nonneg (add_nonneg (add_nonneg (nn 3 h.p12.le t234.le) (add_nonneg (nn 3 h.p13.le h.p56.le) (nn 3
    h.p13.le h.a1256))) (add_nonneg (add_nonneg (nn 39 h.p14.le h.p23.le) (nn 9 h.p14.le h.p34.le))
    (add_nonneg (nn 9 h.p14.le h.p45.le) (nn 9 h.p14.le t345.le)))) (add_nonneg (add_nonneg (add_nonneg (nn
    45 h.p15.le h.p23.le) (nn 9 h.p15.le h.p45.le)) (add_nonneg (nn 9 h.p15.le h.p56.le) (nn 9 h.p15.le
    h.a12346))) (add_nonneg (add_nonneg (nn 9 h.p15.le t456.le) (nn 319 h.p23.le h.p45.le)) (add_nonneg (nn
    36 h.p23.le h.p56.le) (nn 33 h.p23.le h.a1256)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn
    17 h.p23.le h.a12346) (add_nonneg (nn 33 h.p23.le h.a12356) (nn 3 h.p23.le t234.le))) (add_nonneg
    (add_nonneg (nn 36 h.p24.le h.p56.le) (nn 39 h.p24.le h.a1356)) (add_nonneg (nn 36 h.p25.le h.p34.le)
    (nn 33 h.p25.le t123.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 289 h.p34.le h.p45.le) (nn 47
    h.p34.le h.a12356)) (add_nonneg (nn 14 h.p34.le t345.le) (nn 322 h.p35.le t456.le))) (add_nonneg
    (add_nonneg (nn 289 h.p45.le h.p45.le) (nn 289 h.p45.le h.p56.le)) (add_nonneg (nn 339 h.p45.le h.a1236)
    (nn 9 h.p45.le t123.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 289 h.p45.le t345.le) (add_nonneg
    (nn 14 h.p46.le t345.le) (nn 17 h.p56.le h.a12346))) (add_nonneg (add_nonneg (nn 33 h.p56.le h.a12356)
    (nn 322 h.p56.le t345.le)) (add_nonneg (nn 3 h.a1246 h.a12356) (nn 14 h.a12346 h.a12346)))) (add_nonneg
    (add_nonneg (add_nonneg (nn 14 h.a12346 t456.le) (nn 33 h.a12356 h.a12356)) (add_nonneg (nn 33 h.a12356
    t345.le) (zz (39) h.r1234))) (add_nonneg (add_nonneg (zz (36) h.r1235) (zz (36) h.r2345)) (add_nonneg
    (zz (-9) h.r1345) (zz (-339) h.r3456)))))))) (by ring1)

theorem casePNPPPPNPPPPPN {x : Data F} (h : Feasible x)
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

theorem casePNPPPPNPPN {x : Data F} (h : Feasible x)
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

theorem casePNPPPNPPPPPPPPPPPPPN {x : Data F} (h : Feasible x)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t156 : 0 < -x.d15 + x.d16 - x.d56 - 1)
    : False := by
  exact reject (plus (pp 3 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 2 (unitPos x).le
    h.p15.le) (add_nonneg (nn 1 (unitPos x).le h.p23.le) (nn 1 (unitPos x).le h.p34.le))) (add_nonneg (add_nonneg
    (nn 1 (unitPos x).le h.p45.le) (nn 2 (unitPos x).le h.p56.le)) (add_nonneg (nn 1 (unitPos x).le h.a12456) (nn 1
    (unitPos x).le t234.le)))) (add_nonneg (add_nonneg (nn 3 (unitPos x).le t256.le) (add_nonneg (nn 2 (unitPos x).le
    t126.le) (nn 3 (unitPos x).le t156.le))) (add_nonneg (add_nonneg (nn 1 h.p15.le t256.le) (nn 1 h.p25.le
    t156.le)) (add_nonneg (nn 1 h.p56.le t125.le) (zz (1) h.r1256)))))) (by ring1)

theorem casePNPPPNPPPPPPPPN {x : Data F} (h : Feasible x)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t246 : 0 < -x.d24 + x.d26 - x.d46 - 1)
    : False := by
  exact reject (plus (pp 31 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 1 h.p16.le t234.le)
    (nn 1 h.p16.le t346.le)) (add_nonneg (nn 1 h.p16.le t236.le) (nn 1 h.p16.le t246.le))) (add_nonneg
    (add_nonneg (nn 1 h.a16 t234.le) (nn 1 h.a16 t346.le)) (add_nonneg (nn 1 h.a16 t236.le) (nn 1 h.a16
    t246.le))))) (by ring1)

theorem casePNPPPNPPPPPN {x : Data F} (h : Feasible x)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t135 : 0 < -x.d13 + x.d15 - x.d35 - 1)
    : False := by
  exact reject (plus (pp 5 (unitPos x) h.p13)     (add_nonneg (add_nonneg (add_nonneg (nn 1 (unitPos x).le h.p23.le)
    (add_nonneg (nn 5 (unitPos x).le h.p34.le) (nn 3 (unitPos x).le h.p35.le))) (add_nonneg (add_nonneg (nn 5
    (unitPos x).le h.p45.le) (nn 5 (unitPos x).le h.p56.le)) (add_nonneg (nn 5 (unitPos x).le h.a12456) (nn 5 (unitPos x).le
    t234.le)))) (add_nonneg (add_nonneg (nn 5 (unitPos x).le t235.le) (add_nonneg (nn 6 (unitPos x).le t125.le) (nn
    7 (unitPos x).le t135.le))) (add_nonneg (add_nonneg (nn 1 h.p15.le t235.le) (nn 1 h.p25.le t135.le))
    (add_nonneg (nn 1 h.p35.le t125.le) (zz (1) h.r1235)))))) (by ring1)

theorem casePNPPPNNPPPPPPP {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < -x.d13 + x.d14 - x.d34 - 1)
    (t235 : 0 < -x.d23 + x.d25 - x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    : False := by
  exact reject (plus (pp 421739 (unitPos x) h.p16)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 753552 (unitPos x).le h.p56.le) (add_nonneg (nn 597888 (unitPos x).le h.a12456) (nn
    690936 (unitPos x).le t134.le))) (add_nonneg (nn 575202 (unitPos x).le t235.le) (add_nonneg (nn 394092
    (unitPos x).le t135.le) (nn 575652 (unitPos x).le t236.le)))) (add_nonneg (add_nonneg (nn 128760 h.p12.le
    h.p12.le) (add_nonneg (nn 128760 h.p12.le h.p23.le) (nn 328468 h.p12.le h.p34.le))) (add_nonneg (nn
    128760 h.p12.le h.p35.le) (add_nonneg (nn 198204 h.p12.le h.p56.le) (nn 128760 h.p12.le h.a12456)))))
    (add_nonneg (add_nonneg (add_nonneg (nn 693 h.p12.le t124.le) (add_nonneg (nn 124980 h.p12.le t236.le)
    (nn 68751 h.p13.le t123.le))) (add_nonneg (nn 128064 h.p13.le t456.le) (add_nonneg (nn 156399 h.p14.le
    t235.le) (nn 11700 h.p14.le t236.le)))) (add_nonneg (add_nonneg (nn 189012 h.p16.le h.p23.le)
    (add_nonneg (nn 52332 h.p16.le h.p34.le) (nn 180396 h.p16.le h.p45.le))) (add_nonneg (nn 328468 h.p23.le
    h.p34.le) (add_nonneg (nn 136680 h.p23.le h.a12456) (nn 181962 h.p23.le t345.le)))))) (add_nonneg
    (add_nonneg (add_nonneg (add_nonneg (nn 8613 h.p23.le t124.le) (add_nonneg (nn 229428 h.p23.le t134.le)
    (nn 21600 h.p23.le t135.le))) (add_nonneg (nn 124980 h.p23.le t236.le) (add_nonneg (nn 3780 h.p24.le
    t123.le) (nn 5727 h.p24.le t345.le)))) (add_nonneg (add_nonneg (nn 175908 h.p24.le t135.le) (add_nonneg
    (nn 627 h.p25.le t345.le) (nn 69444 h.p26.le h.p56.le))) (add_nonneg (nn 52332 h.p26.le h.a12456)
    (add_nonneg (nn 124980 h.p26.le t123.le) (nn 52332 h.p26.le t124.le))))) (add_nonneg (add_nonneg
    (add_nonneg (nn 64032 h.p26.le t134.le) (add_nonneg (nn 328468 h.p34.le h.p34.le) (nn 328468 h.p34.le
    h.p45.le))) (add_nonneg (nn 328468 h.p34.le h.p56.le) (add_nonneg (nn 328468 h.p34.le h.a12456) (nn
    101364 h.p34.le t123.le)))) (add_nonneg (add_nonneg (nn 236101 h.p34.le t234.le) (add_nonneg (nn 35382
    h.p34.le t345.le) (nn 116364 h.p34.le t456.le))) (add_nonneg (add_nonneg (nn 156399 h.p34.le t134.le)
    (nn 18816 h.p35.le t134.le)) (add_nonneg (nn 107868 h.p35.le t236.le) (nn 5412 h.p36.le t234.le)))))))
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 5412 h.p36.le t345.le) (add_nonneg (nn
    64032 h.p36.le t124.le) (nn 119568 h.p36.le t235.le))) (add_nonneg (nn 17112 h.p36.le t236.le)
    (add_nonneg (nn 128064 h.p45.le h.a12456) (nn 5412 h.p45.le t345.le)))) (add_nonneg (add_nonneg (nn
    128064 h.p45.le t456.le) (add_nonneg (nn 156399 h.p45.le t134.le) (nn 35697 h.p45.le t245.le)))
    (add_nonneg (nn 11700 h.p45.le t346.le) (add_nonneg (nn 11700 h.p45.le t236.le) (nn 116364 h.p46.le
    t345.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 64032 h.p46.le t235.le) (add_nonneg (nn 180396
    h.p46.le t135.le) (nn 17112 h.p56.le h.a1456))) (add_nonneg (nn 6039 h.p56.le t345.le) (add_nonneg (nn
    17112 h.p56.le t456.le) (nn 196815 h.p56.le t134.le)))) (add_nonneg (add_nonneg (nn 35697 h.p56.le
    t245.le) (add_nonneg (nn 17112 h.p56.le t346.le) (nn 11451 h.a1256 t123.le))) (add_nonneg (nn 16881
    h.a1256 t124.le) (add_nonneg (nn 6039 h.a1256 t235.le) (nn 57300 h.a1456 t134.le)))))) (add_nonneg
    (add_nonneg (add_nonneg (add_nonneg (nn 41112 h.a12456 t124.le) (add_nonneg (nn 47148 h.a12456 t245.le)
    (nn 40101 t123.le t123.le))) (add_nonneg (nn 200463 t123.le t234.le) (add_nonneg (nn 12777 t123.le
    t245.le) (nn 35382 t234.le t235.le)))) (add_nonneg (add_nonneg (nn 53571 t234.le t245.le) (add_nonneg
    (nn 16188 t234.le t145.le) (nn 140211 t345.le t124.le))) (add_nonneg (nn 28650 t124.le t124.le)
    (add_nonneg (nn 28650 t134.le t134.le) (nn 18816 t134.le t235.le))))) (add_nonneg (add_nonneg
    (add_nonneg (nn 6039 t245.le t245.le) (add_nonneg (nn 5412 t245.le t356.le) (nn 17112 t356.le t236.le)))
    (add_nonneg (zz (41112) h.r1234) (add_nonneg (zz (189012) h.r1236) (zz (16188) h.r1345)))) (add_nonneg
    (add_nonneg (zz (52332) h.r1346) (add_nonneg (zz (180396) h.r1456) (zz (-5412) h.r1235))) (add_nonneg
    (add_nonneg (zz (-192096) h.r1245) (zz (-64032) h.r2346)) (add_nonneg (zz (-124980) h.r2356) (zz
    (-64032) h.r2456))))))))) (by ring1)

theorem casePNPNPPPPPP {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    : False := by
  exact reject (plus (pp 62880 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 9710 (unitPos x).le h.p16.le) (nn 50917 (unitPos x).le h.p45.le)) (add_nonneg (nn
    43691 (unitPos x).le h.a1246) (add_nonneg (nn 63061 (unitPos x).le t234.le) (nn 68878 (unitPos x).le t456.le))))
    (add_nonneg (add_nonneg (nn 20437 (unitPos x).le t134.le) (nn 18869 (unitPos x).le t235.le)) (add_nonneg (nn
    28385 (unitPos x).le t356.le) (add_nonneg (nn 5880 h.p12.le h.p15.le) (nn 3198 h.p12.le h.p16.le)))))
    (add_nonneg (add_nonneg (add_nonneg (nn 3248 h.p12.le h.p35.le) (nn 15017 h.p12.le h.p56.le))
    (add_nonneg (nn 4970 h.p12.le t456.le) (add_nonneg (nn 2131 h.p12.le t235.le) (nn 4684 h.p12.le
    t356.le)))) (add_nonneg (add_nonneg (nn 1475 h.p13.le h.p45.le) (nn 3484 h.p13.le h.p56.le)) (add_nonneg
    (nn 5626 h.p13.le t234.le) (add_nonneg (nn 5626 h.p13.le t345.le) (nn 10063 h.p13.le t235.le))))))
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 2256 h.p14.le t245.le) (nn 17934 h.p15.le h.p23.le))
    (add_nonneg (nn 1189 h.p15.le h.p34.le) (add_nonneg (nn 2396 h.p15.le h.a126) (nn 3484 h.p15.le
    h.a1246)))) (add_nonneg (add_nonneg (nn 7871 h.p15.le t234.le) (nn 6682 h.p15.le t345.le)) (add_nonneg
    (nn 6682 h.p15.le t456.le) (add_nonneg (nn 6682 h.p15.le t356.le) (nn 5880 h.p16.le h.p25.le)))))
    (add_nonneg (add_nonneg (add_nonneg (nn 8168 h.p16.le h.p34.le) (nn 3198 h.p16.le h.p36.le)) (add_nonneg
    (nn 3198 h.p16.le h.a1246) (add_nonneg (nn 8168 h.p16.le t234.le) (nn 3198 h.p16.le t456.le))))
    (add_nonneg (add_nonneg (nn 3484 h.p16.le t235.le) (add_nonneg (nn 3198 h.p16.le t356.le) (nn 3248
    h.p23.le h.p34.le))) (add_nonneg (nn 2962 h.p23.le h.p45.le) (add_nonneg (nn 26785 h.p23.le h.p56.le)
    (nn 14450 h.p23.le h.a1246))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 4437
    h.p23.le t123.le) (nn 4437 h.p23.le t234.le)) (add_nonneg (nn 19134 h.p23.le t456.le) (add_nonneg (nn
    7882 h.p23.le t124.le) (nn 2256 h.p24.le t134.le)))) (add_nonneg (add_nonneg (nn 2131 h.p24.le t235.le)
    (nn 4684 h.p24.le t356.le)) (add_nonneg (nn 2131 h.p25.le t124.le) (add_nonneg (nn 286 h.p26.le
    h.p46.le) (nn 286 h.p26.le h.a146))))) (add_nonneg (add_nonneg (add_nonneg (nn 4684 h.p26.le t134.le)
    (nn 3248 h.p34.le h.p34.le)) (add_nonneg (nn 3248 h.p34.le h.p45.le) (add_nonneg (nn 7882 h.p34.le
    h.a1246) (nn 5626 h.p34.le t234.le)))) (add_nonneg (add_nonneg (nn 2378 h.p34.le t345.le) (add_nonneg
    (nn 7882 h.p34.le t456.le) (nn 6815 h.p34.le t235.le))) (add_nonneg (nn 4437 h.p35.le h.p45.le)
    (add_nonneg (nn 16772 h.p35.le h.p56.le) (nn 4437 h.p35.le h.a12346)))))) (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 4437 h.p35.le t123.le) (nn 16772 h.p35.le t456.le)) (add_nonneg (nn 9357
    h.p45.le t123.le) (add_nonneg (nn 2256 h.p45.le t134.le) (nn 12335 h.p45.le t356.le)))) (add_nonneg
    (add_nonneg (nn 12335 h.p56.le h.p56.le) (nn 12335 h.p56.le h.a1246)) (add_nonneg (nn 7651 h.p56.le
    t234.le) (add_nonneg (nn 12335 h.p56.le t456.le) (nn 3198 h.p56.le t134.le))))) (add_nonneg (add_nonneg
    (add_nonneg (zz (10063) h.r1235) (zz (4387) h.r1245)) (add_nonneg (zz (4970) h.r1246) (add_nonneg (zz
    (2396) h.r1256) (zz (6682) h.r1356)))) (add_nonneg (add_nonneg (zz (4684) h.r2346) (add_nonneg (zz
    (-7882) h.r1234) (zz (-4684) h.r1236))) (add_nonneg (zz (-3198) h.r1456) (add_nonneg (zz (-6815)
    h.r2345) (zz (-12335) h.r3456))))))))) (by ring1)

theorem casePNPNPPNPPNN {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < -x.d23 + x.d25 - x.d35 - 1)
    (t125 : 0 < -x.d12 + x.d15 - x.d25 - 1)
    : False := by
  exact reject (plus (pp 2 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 21
    (unitPos x).le h.p23.le) (nn 17 (unitPos x).le h.p34.le)) (add_nonneg (nn 4 (unitPos x).le h.p35.le) (add_nonneg (nn
    15 (unitPos x).le h.p45.le) (nn 13 (unitPos x).le h.p56.le)))) (add_nonneg (add_nonneg (nn 13 (unitPos x).le
    h.a1246) (add_nonneg (nn 2 (unitPos x).le t123.le) (nn 19 (unitPos x).le t234.le))) (add_nonneg (nn 13
    (unitPos x).le t456.le) (add_nonneg (nn 2 (unitPos x).le t134.le) (nn 4 (unitPos x).le t235.le))))) (add_nonneg
    (add_nonneg (add_nonneg (nn 2 (unitPos x).le t125.le) (nn 2 h.p12.le h.p12.le)) (add_nonneg (nn 2 h.p12.le
    h.p24.le) (add_nonneg (nn 2 h.p12.le h.p45.le) (nn 2 h.p12.le h.p56.le)))) (add_nonneg (add_nonneg (nn 2
    h.p12.le h.a1256) (add_nonneg (nn 2 h.p24.le t125.le) (nn 2 h.p25.le t123.le))) (add_nonneg (nn 2
    h.p25.le t234.le) (add_nonneg (nn 2 h.p25.le t134.le) (zz (2) h.r1245))))))) (by ring1)

theorem casePNPNPNPPPP {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < -x.d13 + x.d14 - x.d34 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    : False := by
  exact reject (plus (pp 471 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (nn 368 (unitPos x).le h.p23.le) (nn 8 (unitPos x).le h.p45.le)) (add_nonneg (nn 152 (unitPos x).le
    h.p56.le) (nn 440 (unitPos x).le h.a1246))) (add_nonneg (add_nonneg (nn 200 (unitPos x).le t123.le) (nn 96
    (unitPos x).le t234.le)) (add_nonneg (nn 704 (unitPos x).le t456.le) (nn 432 (unitPos x).le t235.le)))) (add_nonneg
    (add_nonneg (add_nonneg (nn 264 h.p12.le h.p35.le) (nn 72 h.p12.le h.p36.le)) (add_nonneg (nn 48
    h.p12.le h.p56.le) (nn 168 h.p12.le t345.le))) (add_nonneg (add_nonneg (nn 48 h.p12.le t456.le) (nn 24
    h.p13.le h.p16.le)) (add_nonneg (nn 48 h.p16.le h.p24.le) (nn 24 h.p16.le h.p25.le))))) (add_nonneg
    (add_nonneg (add_nonneg (add_nonneg (nn 24 h.p16.le h.p56.le) (nn 24 h.p16.le h.a146)) (add_nonneg (nn
    24 h.p16.le t345.le) (nn 24 h.p16.le t456.le))) (add_nonneg (add_nonneg (nn 26 h.p16.le t134.le) (nn 24
    h.p16.le t235.le)) (add_nonneg (nn 81 h.p16.le t356.le) (nn 48 h.p23.le h.p56.le)))) (add_nonneg
    (add_nonneg (add_nonneg (nn 48 h.p23.le t456.le) (nn 64 h.p23.le t134.le)) (add_nonneg (nn 264 h.p23.le
    t356.le) (nn 264 h.p26.le h.p35.le))) (add_nonneg (add_nonneg (nn 72 h.p26.le h.p36.le) (nn 72 h.p26.le
    h.a1246)) (add_nonneg (nn 24 h.p26.le t123.le) (add_nonneg (nn 24 h.p26.le t234.le) (nn 72 h.p26.le
    t345.le))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 72 h.p26.le t456.le) (nn
    48 h.p26.le t124.le)) (add_nonneg (nn 72 h.p26.le t356.le) (nn 168 h.p34.le h.a1246))) (add_nonneg
    (add_nonneg (nn 64 h.p34.le t123.le) (nn 168 h.p34.le t234.le)) (add_nonneg (nn 168 h.p34.le t345.le)
    (nn 168 h.p34.le t456.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 168 h.p34.le t235.le) (nn 96
    h.p35.le h.a1246)) (add_nonneg (nn 264 h.p35.le t234.le) (nn 264 h.p35.le t345.le))) (add_nonneg
    (add_nonneg (nn 264 h.p35.le t456.le) (nn 264 h.p35.le t356.le)) (add_nonneg (nn 48 h.p36.le h.p56.le)
    (nn 48 h.p36.le h.a1246))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 64 h.p36.le t234.le)
    (nn 48 h.p36.le t456.le)) (add_nonneg (nn 264 h.p36.le t235.le) (nn 120 h.p45.le h.a12456))) (add_nonneg
    (add_nonneg (nn 120 h.p45.le t234.le) (nn 120 h.p45.le t345.le)) (add_nonneg (nn 120 h.p45.le t356.le)
    (nn 2 h.a16 t134.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 81 h.a16 t356.le) (nn 64 h.a136
    t234.le)) (add_nonneg (zz (64) h.r1234) (zz (24) h.r1236))) (add_nonneg (add_nonneg (zz (48) h.r1246)
    (zz (48) h.r2346)) (add_nonneg (zz (264) h.r2356) (add_nonneg (zz (-168) h.r2345) (zz (-168)
    h.r3456))))))))) (by ring1)

theorem casePNPNPNNPN {x : Data F} (h : Feasible x)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < -x.d13 + x.d14 - x.d34 - 1)
    (t346 : 0 < -x.d34 + x.d36 - x.d46 - 1)
    : False := by
  exact reject (plus (pp 151 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 40
    (unitPos x).le h.p23.le) (add_nonneg (nn 72 (unitPos x).le h.p34.le) (nn 184 (unitPos x).le h.p45.le))) (add_nonneg
    (nn 184 (unitPos x).le h.p56.le) (add_nonneg (nn 184 (unitPos x).le t456.le) (nn 216 (unitPos x).le t346.le))))
    (add_nonneg (add_nonneg (nn 16 h.p13.le h.p34.le) (add_nonneg (nn 16 h.p13.le t346.le) (nn 16 h.p14.le
    h.a126))) (add_nonneg (nn 16 h.p16.le h.p23.le) (add_nonneg (nn 3 h.p16.le h.a1236) (nn 2 h.p16.le
    t234.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 16 h.p23.le h.a146) (add_nonneg (nn 16 h.p26.le
    t134.le) (nn 16 h.p34.le h.p36.le))) (add_nonneg (nn 16 h.p34.le h.a16) (add_nonneg (nn 16 h.p36.le
    t124.le) (nn 16 h.p36.le t134.le)))) (add_nonneg (add_nonneg (nn 16 h.p46.le h.a1236) (add_nonneg (nn 3
    h.a16 h.a1236) (nn 2 h.a16 t234.le))) (add_nonneg (add_nonneg (nn 16 h.a146 h.a1236) (zz (16) h.r1236))
    (add_nonneg (zz (-16) h.r1346) (zz (-16) h.r2346))))))) (by ring1)

theorem casePNNPPP {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    : False := by
  exact reject (plus (pp 35 (unitPos x) h.p45)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (nn 30 (unitPos x).le h.p56.le) (add_nonneg (nn 24 (unitPos x).le h.a1256) (nn 30 (unitPos x).le t234.le)))
    (add_nonneg (add_nonneg (nn 64 (unitPos x).le t345.le) (nn 12 h.p12.le h.p12.le)) (add_nonneg (nn 3 h.p12.le
    h.p14.le) (nn 23 h.p12.le h.p23.le)))) (add_nonneg (add_nonneg (nn 7 h.p12.le h.p34.le) (add_nonneg (nn
    18 h.p12.le h.p45.le) (nn 12 h.p12.le h.p56.le))) (add_nonneg (add_nonneg (nn 8 h.p12.le h.a12356) (nn 6
    h.p12.le t234.le)) (add_nonneg (nn 2 h.p12.le t345.le) (nn 9 h.p12.le t134.le))))) (add_nonneg
    (add_nonneg (add_nonneg (nn 15 h.p13.le h.p34.le) (add_nonneg (nn 6 h.p13.le h.a1256) (nn 3 h.p13.le
    h.a123456))) (add_nonneg (add_nonneg (nn 10 h.p13.le t345.le) (nn 3 h.p14.le h.p56.le)) (add_nonneg (nn
    18 h.p14.le t234.le) (nn 6 h.p15.le h.p23.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 11 h.p23.le
    h.p23.le) (nn 6 h.p23.le h.p34.le)) (add_nonneg (nn 14 h.p23.le h.p46.le) (nn 10 h.p23.le h.a12456)))
    (add_nonneg (add_nonneg (nn 13 h.p23.le t234.le) (nn 14 h.p23.le t456.le)) (add_nonneg (nn 3 h.p23.le
    t124.le) (nn 21 h.p23.le t134.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 10 h.p34.le
    h.p34.le) (add_nonneg (nn 13 h.p34.le h.p45.le) (nn 7 h.p34.le h.p56.le))) (add_nonneg (add_nonneg (nn
    12 h.p34.le h.a1256) (nn 10 h.p34.le t345.le)) (add_nonneg (nn 6 h.p34.le t134.le) (nn 3 h.p45.le
    h.p45.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 3 h.p45.le h.p56.le) (nn 3 h.p45.le h.a1356))
    (add_nonneg (nn 2 h.p45.le h.a12356) (nn 18 h.p45.le t234.le))) (add_nonneg (add_nonneg (nn 3 h.p45.le
    t345.le) (nn 6 h.p45.le t134.le)) (add_nonneg (nn 2 h.p56.le h.a12356) (nn 6 h.p56.le t234.le)))))
    (add_nonneg (add_nonneg (add_nonneg (nn 9 h.p56.le t134.le) (add_nonneg (nn 6 h.a156 t234.le) (nn 6
    h.a1256 t134.le))) (add_nonneg (add_nonneg (nn 2 h.a1356 t345.le) (nn 2 h.a12356 h.a12356)) (add_nonneg
    (nn 6 h.a12456 t123.le) (nn 14 t123.le t345.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 18 t234.le
    t345.le) (nn 18 t234.le t134.le)) (add_nonneg (nn 6 t345.le t134.le) (zz (12) h.r1235))) (add_nonneg
    (add_nonneg (zz (6) h.r1345) (zz (-24) h.r1234)) (add_nonneg (zz (-6) h.r1245) (zz (-18) h.r2345))))))))
    (by ring1)

theorem caseNPPPNPPPPPPPPPPPPPN {x : Data F} (h : Feasible x)
    (t124 : 0 < -x.d12 + x.d14 - x.d24 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t146 : 0 < -x.d14 + x.d16 - x.d46 - 1)
    : False := by
  exact reject (plus (pp 31 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 1 h.p16.le t124.le)
    (nn 1 h.p16.le t246.le)) (add_nonneg (nn 1 h.p16.le t126.le) (nn 1 h.p16.le t146.le))) (add_nonneg
    (add_nonneg (nn 1 h.a16 t124.le) (nn 1 h.a16 t246.le)) (add_nonneg (nn 1 h.a16 t126.le) (nn 1 h.a16
    t146.le))))) (by ring1)

theorem caseNPPPNPPPPPPPPPPN {x : Data F} (h : Feasible x)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < -x.d12 + x.d14 - x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t256 : 0 < -x.d25 + x.d26 - x.d56 - 1)
    : False := by
  exact reject (plus (pp 4 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (nn 6 (unitPos x).le h.p25.le)
    (add_nonneg (nn 1 (unitPos x).le h.p45.le) (nn 8 (unitPos x).le h.p56.le))) (add_nonneg (nn 5 (unitPos x).le
    h.a13456) (add_nonneg (nn 5 (unitPos x).le t456.le) (nn 5 (unitPos x).le t124.le)))) (add_nonneg (add_nonneg (nn
    5 (unitPos x).le t134.le) (add_nonneg (nn 6 (unitPos x).le t246.le) (nn 7 (unitPos x).le t256.le))) (add_nonneg
    (add_nonneg (nn 1 h.p26.le t456.le) (nn 1 h.p46.le t256.le)) (add_nonneg (nn 1 h.p56.le t246.le) (zz (1)
    h.r2456)))))) (by ring1)

theorem caseNPPPNPPPPPPPN {x : Data F} (h : Feasible x)
    (t124 : 0 < -x.d12 + x.d14 - x.d24 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t145 : 0 < -x.d14 + x.d15 - x.d45 - 1)
    : False := by
  exact reject (plus (pp 31 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 1 h.p16.le t124.le)
    (nn 1 h.p16.le t245.le)) (add_nonneg (nn 1 h.p16.le t125.le) (nn 1 h.p16.le t145.le))) (add_nonneg
    (add_nonneg (nn 1 h.a16 t124.le) (nn 1 h.a16 t245.le)) (add_nonneg (nn 1 h.a16 t125.le) (nn 1 h.a16
    t145.le))))) (by ring1)

theorem caseNPPPNPPPPPNPPPPPPPN {x : Data F} (h : Feasible x)
    (t124 : 0 < -x.d12 + x.d14 - x.d24 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t146 : 0 < -x.d14 + x.d16 - x.d46 - 1)
    : False := by
  exact reject (plus (pp 31 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 1 h.p16.le t124.le)
    (nn 1 h.p16.le t246.le)) (add_nonneg (nn 1 h.p16.le t126.le) (nn 1 h.p16.le t146.le))) (add_nonneg
    (add_nonneg (nn 1 h.a16 t124.le) (nn 1 h.a16 t246.le)) (add_nonneg (nn 1 h.a16 t126.le) (nn 1 h.a16
    t146.le))))) (by ring1)

theorem caseNPPPNPPPPPNPPPN {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t246 : 0 < -x.d24 + x.d26 - x.d46 - 1)
    : False := by
  exact reject (plus (pp 2 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (nn 4 (unitPos x).le h.p24.le)
    (add_nonneg (nn 5 (unitPos x).le h.p45.le) (nn 4 (unitPos x).le h.p56.le))) (add_nonneg (nn 3 (unitPos x).le
    h.a13456) (add_nonneg (nn 3 (unitPos x).le t123.le) (nn 1 (unitPos x).le t245.le)))) (add_nonneg (add_nonneg (nn
    3 (unitPos x).le t346.le) (add_nonneg (nn 3 (unitPos x).le t236.le) (nn 4 (unitPos x).le t246.le))) (add_nonneg
    (add_nonneg (nn 1 h.p24.le t456.le) (nn 1 h.p45.le t246.le)) (add_nonneg (nn 1 h.p46.le t245.le) (zz (1)
    h.r2456)))))) (by ring1)

theorem caseNPPPNPPPPN {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < -x.d35 + x.d36 - x.d56 - 1)
    : False := by
  exact reject (plus (pp 19 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (nn 20 (unitPos x).le
    h.p23.le) (add_nonneg (nn 4 (unitPos x).le h.p45.le) (nn 32 (unitPos x).le h.p56.le))) (add_nonneg (add_nonneg
    (nn 20 (unitPos x).le h.a13456) (nn 20 (unitPos x).le t123.le)) (add_nonneg (nn 20 (unitPos x).le t456.le) (nn 24
    (unitPos x).le t346.le)))) (add_nonneg (add_nonneg (nn 28 (unitPos x).le t356.le) (add_nonneg (nn 3 h.p16.le
    h.p35.le) (nn 3 h.p35.le h.a16))) (add_nonneg (add_nonneg (nn 4 h.p36.le t456.le) (nn 4 h.p46.le
    t356.le)) (add_nonneg (nn 4 h.p56.le t346.le) (zz (4) h.r3456)))))) (by ring1)

theorem caseNPPPNPN {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < -x.d12 + x.d14 - x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < -x.d23 + x.d25 - x.d35 - 1)
    : False := by
  exact reject (plus (pp 48 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 34
    (unitPos x).le h.p24.le) (add_nonneg (nn 15 (unitPos x).le h.p34.le) (nn 46 (unitPos x).le h.p45.le))) (add_nonneg
    (add_nonneg (nn 37 (unitPos x).le h.p56.le) (nn 37 (unitPos x).le h.a13456)) (add_nonneg (nn 30 (unitPos x).le
    t345.le) (nn 55 (unitPos x).le t124.le)))) (add_nonneg (add_nonneg (nn 61 (unitPos x).le t134.le) (add_nonneg
    (nn 27 (unitPos x).le t235.le) (nn 6 h.p12.le h.p45.le))) (add_nonneg (add_nonneg (nn 6 h.p13.le h.p23.le)
    (nn 6 h.p13.le t235.le)) (add_nonneg (nn 6 h.p15.le h.p34.le) (nn 6 h.p23.le h.p35.le))))) (add_nonneg
    (add_nonneg (add_nonneg (nn 6 h.p23.le h.p46.le) (add_nonneg (nn 6 h.p23.le h.a156) (nn 21 h.p23.le
    t345.le))) (add_nonneg (add_nonneg (nn 6 h.p23.le t456.le) (nn 21 h.p34.le t235.le)) (add_nonneg (nn 6
    h.p35.le h.p45.le) (nn 6 h.p35.le h.p56.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 6 h.p35.le
    h.a1456) (nn 15 h.p35.le t234.le)) (add_nonneg (nn 6 h.p35.le t124.le) (nn 6 h.p35.le t134.le)))
    (add_nonneg (add_nonneg (nn 6 h.p45.le t123.le) (zz (6) h.r1345)) (add_nonneg (zz (21) h.r2345) (zz (-6)
    h.r1235))))))) (by ring1)

theorem caseNPPNPPPN {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < -x.d24 + x.d25 - x.d45 - 1)
    : False := by
  exact reject (plus (pp 0 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (nn 1 (unitPos x).le h.p24.le)
    (nn 1 (unitPos x).le h.p45.le)) (add_nonneg (nn 1 (unitPos x).le h.p56.le) (nn 1 (unitPos x).le h.a1346)))
    (add_nonneg (add_nonneg (nn 1 (unitPos x).le t123.le) (nn 1 (unitPos x).le t345.le)) (add_nonneg (nn 1
    (unitPos x).le t456.le) (add_nonneg (nn 1 (unitPos x).le t235.le) (nn 1 (unitPos x).le t245.le)))))) (by ring1)

theorem caseNPPNPN {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < -x.d13 + x.d14 - x.d34 - 1)
    : False := by
  exact reject (plus (pp 31 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 1 h.p16.le t123.le)
    (nn 1 h.p16.le t234.le)) (add_nonneg (nn 1 h.p16.le t124.le) (nn 1 h.p16.le t134.le))) (add_nonneg
    (add_nonneg (nn 1 h.a16 t123.le) (nn 1 h.a16 t234.le)) (add_nonneg (nn 1 h.a16 t124.le) (nn 1 h.a16
    t134.le))))) (by ring1)

theorem caseNPPNNPPPPNPPPPPN {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t124 : 0 < -x.d12 + x.d14 - x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < -x.d35 + x.d36 - x.d56 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t256 : 0 < -x.d25 + x.d26 - x.d56 - 1)
    : False := by
  exact reject (plus (pp 1869 (unitPos x) h.p23)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (nn 6652 (unitPos x).le h.p45.le) (nn 23175 (unitPos x).le h.p56.le)) (add_nonneg (nn 14691
    (unitPos x).le h.a1346) (add_nonneg (nn 3799 (unitPos x).le t234.le) (nn 22065 (unitPos x).le t124.le))))
    (add_nonneg (add_nonneg (nn 14696 (unitPos x).le t134.le) (add_nonneg (nn 6101 (unitPos x).le t346.le) (nn 5096
    (unitPos x).le t125.le))) (add_nonneg (nn 10762 (unitPos x).le t256.le) (add_nonneg (nn 3572 h.p12.le h.p15.le)
    (nn 3221 h.p12.le h.p23.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 576 h.p12.le h.p26.le) (nn 749
    h.p12.le h.p34.le)) (add_nonneg (nn 237 h.p12.le h.p35.le) (add_nonneg (nn 749 h.p12.le h.p45.le) (nn
    1671 h.p12.le h.p56.le)))) (add_nonneg (add_nonneg (nn 3572 h.p12.le h.a146) (add_nonneg (nn 576
    h.p12.le t234.le) (nn 2991 h.p12.le t456.le))) (add_nonneg (nn 3572 h.p12.le t124.le) (add_nonneg (nn
    1896 h.p12.le t346.le) (nn 3572 h.p12.le t125.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (nn 2360 h.p13.le h.p25.le) (nn 377 h.p13.le t456.le)) (add_nonneg (nn 576 h.p15.le h.p25.le)
    (add_nonneg (nn 1325 h.p15.le h.p56.le) (nn 948 h.p16.le h.p35.le)))) (add_nonneg (add_nonneg (nn 576
    h.p16.le t234.le) (add_nonneg (nn 576 h.p23.le h.p23.le) (nn 3221 h.p23.le h.p24.le))) (add_nonneg (nn
    576 h.p23.le h.p34.le) (add_nonneg (nn 7459 h.p23.le h.p45.le) (nn 2844 h.p23.le h.p56.le)))))
    (add_nonneg (add_nonneg (add_nonneg (nn 1524 h.p23.le h.a16) (add_nonneg (nn 576 h.p23.le t123.le) (nn
    3183 h.p23.le t456.le))) (add_nonneg (nn 3221 h.p23.le t124.le) (add_nonneg (nn 260 h.p24.le h.p45.le)
    (nn 2849 h.p24.le h.a1346)))) (add_nonneg (add_nonneg (nn 3221 h.p24.le t346.le) (add_nonneg (nn 4148
    h.p24.le t125.le) (nn 576 h.p24.le t256.le))) (add_nonneg (nn 3922 h.p25.le h.p34.le) (add_nonneg (nn
    2564 h.p25.le h.p56.le) (nn 2360 h.p25.le h.a1346))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (nn 4148 h.p25.le t124.le) (nn 576 h.p25.le t245.le)) (add_nonneg (nn 576 h.p25.le t125.le)
    (add_nonneg (nn 576 h.p26.le t124.le) (nn 948 h.p26.le t346.le)))) (add_nonneg (add_nonneg (nn 2849
    h.p34.le h.p45.le) (add_nonneg (nn 1325 h.p34.le t256.le) (nn 813 h.p35.le h.p45.le))) (add_nonneg (nn
    609 h.p35.le h.p56.le) (add_nonneg (nn 237 h.p35.le h.a12346) (nn 237 h.p35.le t234.le))))) (add_nonneg
    (add_nonneg (add_nonneg (nn 576 h.p36.le t134.le) (add_nonneg (nn 948 h.p36.le t125.le) (nn 948 h.p36.le
    t256.le))) (add_nonneg (nn 3109 h.p45.le h.p45.le) (add_nonneg (nn 2849 h.p45.le h.a1346) (nn 3226
    h.p45.le t123.le)))) (add_nonneg (add_nonneg (nn 3221 h.p45.le t456.le) (add_nonneg (nn 112 h.p45.le
    t245.le) (nn 576 h.p45.le t356.le))) (add_nonneg (nn 1073 h.p45.le t256.le) (add_nonneg (nn 199 h.p46.le
    t123.le) (nn 372 h.p46.le t124.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 372 h.p46.le
    t134.le) (nn 1325 h.p56.le t134.le)) (add_nonneg (nn 3173 h.p56.le t245.le) (add_nonneg (nn 372 h.p56.le
    t356.le) (nn 1325 h.p56.le t145.le)))) (add_nonneg (add_nonneg (nn 1152 h.p56.le t236.le) (add_nonneg
    (nn 744 h.p56.le t246.le) (nn 1320 h.a126 t456.le))) (add_nonneg (nn 576 h.a1346 t236.le) (add_nonneg
    (nn 372 h.a1346 t246.le) (nn 372 t456.le t456.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 237
    t456.le t235.le) (add_nonneg (nn 372 t456.le t245.le) (nn 576 t456.le t236.le))) (add_nonneg (zz (3221)
    h.r1234) (add_nonneg (zz (576) h.r1346) (zz (948) h.r1356)))) (add_nonneg (add_nonneg (zz (237) h.r2345)
    (add_nonneg (zz (3221) h.r2346) (zz (2969) h.r2456))) (add_nonneg (zz (-948) h.r1236) (add_nonneg (zz
    (-4148) h.r1245) (zz (-576) h.r1246))))))))) (by ring1)

theorem caseNPPNNPPN {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < -x.d24 + x.d25 - x.d45 - 1)
    : False := by
  exact reject (plus (pp 0 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (nn 1 (unitPos x).le h.p24.le)
    (nn 1 (unitPos x).le h.p45.le)) (add_nonneg (nn 1 (unitPos x).le h.p56.le) (nn 1 (unitPos x).le h.a1346)))
    (add_nonneg (add_nonneg (nn 1 (unitPos x).le t123.le) (nn 1 (unitPos x).le t345.le)) (add_nonneg (nn 1
    (unitPos x).le t456.le) (add_nonneg (nn 1 (unitPos x).le t235.le) (nn 1 (unitPos x).le t245.le)))))) (by ring1)

theorem caseNPPNNN {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t134 : 0 < -x.d13 + x.d14 - x.d34 - 1)
    : False := by
  exact reject (plus (pp 759 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 896
    (unitPos x).le h.p23.le) (add_nonneg (nn 24 (unitPos x).le h.p25.le) (nn 576 (unitPos x).le h.p45.le))) (add_nonneg
    (add_nonneg (nn 576 (unitPos x).le h.p56.le) (nn 576 (unitPos x).le h.a146)) (add_nonneg (nn 304 (unitPos x).le
    t234.le) (nn 576 (unitPos x).le t456.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 760 (unitPos x).le t134.le)
    (nn 24 h.p12.le h.p23.le)) (add_nonneg (nn 88 h.p12.le h.p34.le) (nn 96 h.p13.le t123.le))) (add_nonneg
    (add_nonneg (nn 160 h.p13.le t234.le) (nn 3 h.p16.le t345.le)) (add_nonneg (nn 24 h.p23.le h.p23.le) (nn
    88 h.p23.le h.p34.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 24 h.p23.le h.p45.le) (add_nonneg (nn
    24 h.p23.le t123.le) (nn 184 h.p23.le t134.le))) (add_nonneg (add_nonneg (nn 24 h.p24.le h.p56.le) (nn
    24 h.p24.le h.a1346)) (add_nonneg (nn 24 h.p24.le t345.le) (nn 24 h.p24.le t456.le)))) (add_nonneg
    (add_nonneg (add_nonneg (nn 24 h.p25.le h.p34.le) (nn 64 h.p34.le h.p36.le)) (add_nonneg (nn 64 h.p34.le
    h.a136) (nn 96 h.p46.le t123.le))) (add_nonneg (add_nonneg (nn 3 h.a16 t345.le) (nn 96 h.a1346 t123.le))
    (add_nonneg (zz (184) h.r1234) (zz (24) h.r2345))))))) (by ring1)

theorem caseNPNPPN {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < -x.d13 + x.d14 - x.d34 - 1)
    : False := by
  exact reject (plus (pp 31 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 1 h.p16.le t123.le)
    (nn 1 h.p16.le t234.le)) (add_nonneg (nn 1 h.p16.le t124.le) (nn 1 h.p16.le t134.le))) (add_nonneg
    (add_nonneg (nn 1 h.a16 t123.le) (nn 1 h.a16 t234.le)) (add_nonneg (nn 1 h.a16 t124.le) (nn 1 h.a16
    t134.le))))) (by ring1)

theorem caseNPNPNPPP {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t124 : 0 < -x.d12 + x.d14 - x.d24 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    : False := by
  exact reject (plus (pp 1 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 1
    (unitPos x).le h.p56.le) (add_nonneg (nn 1 (unitPos x).le h.a1356) (nn 2 (unitPos x).le t345.le))) (add_nonneg (nn 1
    (unitPos x).le t124.le) (add_nonneg (nn 1 (unitPos x).le t245.le) (nn 1 h.p12.le h.p23.le)))) (add_nonneg
    (add_nonneg (nn 1 h.p12.le h.p34.le) (add_nonneg (nn 1 h.p12.le t234.le) (nn 1 h.p23.le h.p23.le)))
    (add_nonneg (nn 2 h.p23.le h.p34.le) (add_nonneg (nn 1 h.p23.le h.p56.le) (nn 1 h.p23.le h.a1356)))))
    (add_nonneg (add_nonneg (add_nonneg (nn 1 h.p23.le t345.le) (add_nonneg (nn 1 h.p23.le t124.le) (nn 1
    h.p24.le h.p45.le))) (add_nonneg (nn 1 h.p24.le t345.le) (add_nonneg (nn 1 h.p34.le h.p34.le) (nn 1
    h.p34.le h.p56.le)))) (add_nonneg (add_nonneg (nn 1 h.p34.le h.a1356) (add_nonneg (nn 1 h.p34.le
    t345.le) (nn 1 h.p34.le t245.le))) (add_nonneg (nn 1 t123.le t234.le) (add_nonneg (zz (1) h.r1234) (zz
    (-1) h.r2345))))))) (by ring1)

theorem caseNPNPNPPNNPP {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t124 : 0 < -x.d12 + x.d14 - x.d24 - 1)
    (t245 : 0 < -x.d24 + x.d25 - x.d45 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    : False := by
  exact reject (plus (pp 27 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 20
    (unitPos x).le h.p23.le) (nn 16 (unitPos x).le h.p24.le)) (add_nonneg (nn 20 (unitPos x).le h.p34.le) (nn 28
    (unitPos x).le h.p45.le))) (add_nonneg (add_nonneg (nn 20 (unitPos x).le h.p56.le) (nn 20 (unitPos x).le h.a1356))
    (add_nonneg (nn 20 (unitPos x).le t123.le) (nn 20 (unitPos x).le t345.le)))) (add_nonneg (add_nonneg (add_nonneg
    (nn 16 (unitPos x).le t245.le) (nn 8 h.p12.le t245.le)) (add_nonneg (nn 1 h.p16.le t124.le) (nn 1 h.p16.le
    t125.le))) (add_nonneg (add_nonneg (nn 8 h.p24.le t125.le) (nn 8 h.p25.le t124.le)) (add_nonneg (nn 1
    h.a16 t124.le) (add_nonneg (nn 1 h.a16 t125.le) (zz (-8) h.r1245))))))) (by ring1)

theorem caseNPNPNPN {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t124 : 0 < -x.d12 + x.d14 - x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < -x.d23 + x.d25 - x.d35 - 1)
    : False := by
  exact reject (plus (pp 43 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 6
    (unitPos x).le h.p24.le) (add_nonneg (nn 54 (unitPos x).le h.p34.le) (nn 52 (unitPos x).le h.p45.le))) (add_nonneg
    (nn 36 (unitPos x).le h.p56.le) (add_nonneg (nn 8 (unitPos x).le h.a156) (nn 28 (unitPos x).le h.a1256))))
    (add_nonneg (add_nonneg (nn 10 (unitPos x).le t123.le) (add_nonneg (nn 44 (unitPos x).le t345.le) (nn 14
    (unitPos x).le t124.le))) (add_nonneg (add_nonneg (nn 44 (unitPos x).le t235.le) (nn 1 h.p12.le h.p23.le))
    (add_nonneg (nn 1 h.p13.le t235.le) (nn 7 h.p14.le h.p23.le))))) (add_nonneg (add_nonneg (add_nonneg (nn
    7 h.p14.le t235.le) (add_nonneg (nn 1 h.p23.le h.p23.le) (nn 1 h.p23.le h.p34.le))) (add_nonneg (nn 8
    h.p23.le h.p45.le) (add_nonneg (nn 8 h.p23.le h.p56.le) (nn 8 h.p23.le h.a156)))) (add_nonneg
    (add_nonneg (nn 1 h.p23.le t123.le) (add_nonneg (nn 7 h.p25.le t134.le) (nn 1 h.p34.le t235.le)))
    (add_nonneg (add_nonneg (nn 8 h.p35.le t124.le) (nn 1 h.p35.le t134.le)) (add_nonneg (zz (8) h.r2345)
    (zz (-8) h.r1235))))))) (by ring1)

theorem caseNNPN {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    : False := by
  exact reject (plus (pp 17 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 3
    (unitPos x).le h.p23.le) (nn 18 (unitPos x).le h.p34.le)) (add_nonneg (nn 12 (unitPos x).le h.p45.le) (add_nonneg
    (nn 12 (unitPos x).le h.p56.le) (nn 6 (unitPos x).le h.a146)))) (add_nonneg (add_nonneg (nn 6 (unitPos x).le
    t123.le) (add_nonneg (nn 24 (unitPos x).le t234.le) (nn 12 (unitPos x).le t456.le))) (add_nonneg (nn 5 h.p12.le
    h.p23.le) (add_nonneg (nn 1 h.p12.le h.a1246) (nn 6 h.p12.le t234.le))))) (add_nonneg (add_nonneg
    (add_nonneg (nn 5 h.p23.le h.p23.le) (nn 5 h.p23.le h.p34.le)) (add_nonneg (nn 5 h.p23.le h.p45.le)
    (add_nonneg (nn 5 h.p23.le h.p56.le) (nn 1 h.p23.le h.a146)))) (add_nonneg (add_nonneg (nn 5 h.p23.le
    h.a1456) (add_nonneg (nn 5 h.p23.le t234.le) (nn 6 h.p24.le t123.le))) (add_nonneg (nn 1 h.p36.le
    h.a1246) (add_nonneg (nn 1 h.a1236 h.a1246) (zz (-6) h.r1234))))))) (by ring1)

end Soifer.Fan
