import FanData
noncomputable section
namespace Soifer.Fan
variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem casePPPPPPPPPPPPPPPPPPN {x : Data F} (h : Feasible x)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t146 : 0 < -x.d14 + x.d16 - x.d46 - 1)
    : False := by
  exact reject (plus (pp 2 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 2 (unitPos x).le
    h.p14.le) (add_nonneg (nn 1 (unitPos x).le h.p23.le) (nn 1 (unitPos x).le h.p34.le))) (add_nonneg (add_nonneg
    (nn 1 (unitPos x).le h.p45.le) (nn 1 (unitPos x).le h.p46.le)) (add_nonneg (nn 1 (unitPos x).le h.p56.le) (nn 1
    (unitPos x).le h.a123456)))) (add_nonneg (add_nonneg (nn 3 (unitPos x).le t246.le) (add_nonneg (nn 2 (unitPos x).le
    t126.le) (nn 3 (unitPos x).le t146.le))) (add_nonneg (add_nonneg (nn 1 h.p14.le t246.le) (nn 1 h.p24.le
    t146.le)) (add_nonneg (nn 1 h.p46.le t124.le) (zz (1) h.r1246)))))) (by ring1)

theorem casePPPPPPPPPPN {x : Data F} (h : Feasible x)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t125 : 0 < -x.d12 + x.d15 - x.d25 - 1)
    : False := by
  exact reject (plus (pp 2 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 1 (unitPos x).le
    h.p12.le) (nn 2 (unitPos x).le h.p24.le)) (add_nonneg (nn 1 (unitPos x).le h.p45.le) (nn 1 (unitPos x).le t124.le)))
    (add_nonneg (add_nonneg (nn 1 (unitPos x).le t125.le) (nn 1 h.p12.le t245.le)) (add_nonneg (nn 1 h.p24.le
    t125.le) (add_nonneg (nn 1 h.p25.le t124.le) (zz (1) h.r1245)))))) (by ring1)

theorem casePPPPPN {x : Data F} (h : Feasible x)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < -x.d13 + x.d14 - x.d34 - 1)
    : False := by
  exact reject (plus (pp 6 (unitPos x) h.p13)     (add_nonneg (add_nonneg (add_nonneg (nn 2 (unitPos x).le h.p23.le)
    (add_nonneg (nn 11 (unitPos x).le h.p34.le) (nn 5 (unitPos x).le h.p45.le))) (add_nonneg (nn 5 (unitPos x).le
    h.p56.le) (add_nonneg (nn 5 (unitPos x).le h.a123456) (nn 5 (unitPos x).le t234.le)))) (add_nonneg (add_nonneg
    (nn 7 (unitPos x).le t124.le) (add_nonneg (nn 9 (unitPos x).le t134.le) (nn 2 h.p14.le t234.le))) (add_nonneg
    (nn 2 h.p24.le t134.le) (add_nonneg (nn 2 h.p34.le t124.le) (zz (2) h.r1234)))))) (by ring1)

theorem casePPPNPPPPPPN {x : Data F} (h : Feasible x)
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

theorem casePPPNPPPPPNPPPPPPN {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t356 : 0 < -x.d35 + x.d36 - x.d56 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t126 : 0 < -x.d12 + x.d16 - x.d26 - 1)
    : False := by
  exact reject (plus (pp 4 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 1 (unitPos x).le
    h.p12.le) (nn 2 (unitPos x).le h.p23.le)) (add_nonneg (nn 1 (unitPos x).le h.p35.le) (add_nonneg (nn 1
    (unitPos x).le h.p56.le) (nn 1 (unitPos x).le t123.le)))) (add_nonneg (add_nonneg (nn 1 (unitPos x).le t356.le)
    (add_nonneg (nn 1 (unitPos x).le t126.le) (nn 1 h.p12.le t236.le))) (add_nonneg (nn 1 h.p23.le t126.le)
    (add_nonneg (nn 1 h.p26.le t123.le) (zz (1) h.r1236)))))) (by ring1)

theorem casePPPNPPPPPNPPPPPNPPN {x : Data F} (h : Feasible x)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t146 : 0 < -x.d14 + x.d16 - x.d46 - 1)
    : False := by
  exact reject (plus (pp 87 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 8 (unitPos x).le
    h.p14.le) (add_nonneg (nn 8 (unitPos x).le h.p24.le) (nn 24 (unitPos x).le h.p45.le))) (add_nonneg (nn 24
    (unitPos x).le h.p56.le) (add_nonneg (nn 24 (unitPos x).le t456.le) (nn 8 h.p16.le t246.le)))) (add_nonneg
    (add_nonneg (nn 1 h.p16.le t126.le) (add_nonneg (nn 2 h.p16.le t146.le) (nn 8 h.p26.le t146.le)))
    (add_nonneg (add_nonneg (nn 8 h.p46.le t126.le) (nn 1 h.a16 t126.le)) (add_nonneg (nn 2 h.a16 t146.le)
    (zz (8) h.r1246)))))) (by ring1)

theorem casePPPNPPPPPNPPPPN {x : Data F} (h : Feasible x)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t246 : 0 < -x.d24 + x.d26 - x.d46 - 1)
    : False := by
  exact reject (plus (pp 21 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (nn 2 (unitPos x).le
    h.p34.le) (add_nonneg (nn 28 (unitPos x).le h.p45.le) (nn 28 (unitPos x).le h.p56.le))) (add_nonneg (add_nonneg
    (nn 22 (unitPos x).le h.a12346) (nn 28 (unitPos x).le t456.le)) (add_nonneg (nn 22 (unitPos x).le t346.le) (nn 24
    (unitPos x).le t236.le)))) (add_nonneg (add_nonneg (nn 26 (unitPos x).le t246.le) (add_nonneg (nn 3 h.p16.le
    h.p24.le) (nn 3 h.p24.le h.a16))) (add_nonneg (add_nonneg (nn 2 h.p26.le t346.le) (nn 2 h.p36.le
    t246.le)) (add_nonneg (nn 2 h.p46.le t236.le) (zz (2) h.r2346)))))) (by ring1)

theorem casePPPNPPPPPNPN {x : Data F} (h : Feasible x)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t135 : 0 < -x.d13 + x.d15 - x.d35 - 1)
    : False := by
  exact reject (plus (pp 9 (unitPos x) h.p13)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 9
    (unitPos x).le h.p34.le) (nn 2 (unitPos x).le h.p35.le)) (add_nonneg (nn 7 (unitPos x).le h.p45.le) (nn 8 (unitPos x).le
    h.p56.le))) (add_nonneg (add_nonneg (nn 8 (unitPos x).le h.a12346) (nn 8 (unitPos x).le t456.le)) (add_nonneg
    (nn 9 (unitPos x).le t235.le) (nn 2 (unitPos x).le t245.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 10
    (unitPos x).le t125.le) (nn 11 (unitPos x).le t135.le)) (add_nonneg (nn 1 h.p12.le t345.le) (nn 1 h.p14.le
    t235.le))) (add_nonneg (add_nonneg (nn 1 h.p24.le t135.le) (nn 1 h.p35.le t124.le)) (add_nonneg (zz (1)
    h.r1234) (zz (1) h.r1245)))))) (by ring1)

theorem casePPPNPPN {x : Data F} (h : Feasible x)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t235 : 0 < -x.d23 + x.d25 - x.d35 - 1)
    : False := by
  exact reject (plus (pp 0 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (nn 2 (unitPos x).le h.p23.le)
    (add_nonneg (nn 3 (unitPos x).le h.p34.le) (nn 2 (unitPos x).le h.p45.le))) (add_nonneg (nn 1 (unitPos x).le
    h.p56.le) (add_nonneg (nn 1 (unitPos x).le h.a12346) (nn 1 (unitPos x).le t234.le)))) (add_nonneg (add_nonneg
    (nn 1 (unitPos x).le t456.le) (add_nonneg (nn 1 (unitPos x).le t235.le) (nn 1 h.p23.le t345.le))) (add_nonneg
    (nn 1 h.p34.le t235.le) (add_nonneg (nn 1 h.p35.le t234.le) (zz (1) h.r2345)))))) (by ring1)

theorem casePPPNPN {x : Data F} (h : Feasible x)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < -x.d13 + x.d14 - x.d34 - 1)
    : False := by
  exact reject (plus (pp 5 (unitPos x) h.p13)     (add_nonneg (add_nonneg (add_nonneg (nn 1 (unitPos x).le h.p23.le)
    (add_nonneg (nn 8 (unitPos x).le h.p34.le) (nn 5 (unitPos x).le h.p45.le))) (add_nonneg (nn 5 (unitPos x).le
    h.p56.le) (add_nonneg (nn 5 (unitPos x).le h.a12346) (nn 5 (unitPos x).le t234.le)))) (add_nonneg (add_nonneg
    (nn 5 (unitPos x).le t456.le) (add_nonneg (nn 6 (unitPos x).le t124.le) (nn 7 (unitPos x).le t134.le))) (add_nonneg
    (add_nonneg (nn 1 h.p14.le t234.le) (nn 1 h.p24.le t134.le)) (add_nonneg (nn 1 h.p34.le t124.le) (zz (1)
    h.r1234)))))) (by ring1)

theorem casePPNPPPPPNPPPPPPPPPPN {x : Data F} (h : Feasible x)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t156 : 0 < -x.d15 + x.d16 - x.d56 - 1)
    : False := by
  exact reject (plus (pp 3 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 2 (unitPos x).le
    h.p15.le) (add_nonneg (nn 1 (unitPos x).le h.p23.le) (nn 1 (unitPos x).le h.p34.le))) (add_nonneg (add_nonneg
    (nn 1 (unitPos x).le h.p45.le) (nn 2 (unitPos x).le h.p56.le)) (add_nonneg (nn 1 (unitPos x).le h.a12356) (nn 1
    (unitPos x).le t345.le)))) (add_nonneg (add_nonneg (nn 3 (unitPos x).le t256.le) (add_nonneg (nn 2 (unitPos x).le
    t126.le) (nn 3 (unitPos x).le t156.le))) (add_nonneg (add_nonneg (nn 1 h.p15.le t256.le) (nn 1 h.p25.le
    t156.le)) (add_nonneg (nn 1 h.p56.le t125.le) (zz (1) h.r1256)))))) (by ring1)

theorem casePPNPPPPPNPPPPPPPN {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t346 : 0 < -x.d34 + x.d36 - x.d46 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t126 : 0 < -x.d12 + x.d16 - x.d26 - 1)
    : False := by
  exact reject (plus (pp 63 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (nn 88 (unitPos x).le
    h.p23.le) (add_nonneg (nn 64 (unitPos x).le h.p34.le) (nn 40 (unitPos x).le h.p45.le))) (add_nonneg (add_nonneg
    (nn 24 (unitPos x).le h.p46.le) (nn 40 (unitPos x).le h.p56.le)) (add_nonneg (nn 40 (unitPos x).le h.a12356) (nn 40
    (unitPos x).le t345.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 24 (unitPos x).le t346.le) (nn 24 (unitPos x).le
    t126.le)) (add_nonneg (nn 24 h.p12.le t236.le) (nn 3 h.p16.le t123.le))) (add_nonneg (add_nonneg (nn 24
    h.p23.le t126.le) (nn 24 h.p26.le t123.le)) (add_nonneg (nn 3 h.a16 t123.le) (zz (24) h.r1236)))))) (by
    ring1)

theorem casePPNPPPPPNPPPPN {x : Data F} (h : Feasible x)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t236 : 0 < -x.d23 + x.d26 - x.d36 - 1)
    : False := by
  exact reject (plus (pp 71 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 8 (unitPos x).le
    h.p23.le) (add_nonneg (nn 16 (unitPos x).le h.p34.le) (nn 16 (unitPos x).le h.p45.le))) (add_nonneg (nn 8
    (unitPos x).le h.p56.le) (add_nonneg (nn 8 (unitPos x).le t234.le) (nn 24 (unitPos x).le t345.le)))) (add_nonneg
    (add_nonneg (nn 8 (unitPos x).le t236.le) (add_nonneg (nn 1 h.p16.le t245.le) (nn 8 h.p23.le t356.le)))
    (add_nonneg (add_nonneg (nn 8 h.p35.le t236.le) (nn 8 h.p36.le t235.le)) (add_nonneg (nn 1 h.a16
    t245.le) (zz (8) h.r2356)))))) (by ring1)

theorem casePPNPPPPPNPN {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t125 : 0 < -x.d12 + x.d15 - x.d25 - 1)
    : False := by
  exact reject (plus (pp 319 (unitPos x) h.p23)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 280
    (unitPos x).le h.p34.le) (nn 280 (unitPos x).le h.p45.le)) (add_nonneg (nn 175 (unitPos x).le h.p56.le) (add_nonneg
    (nn 175 (unitPos x).le h.a12356) (nn 280 (unitPos x).le t345.le)))) (add_nonneg (add_nonneg (nn 105 (unitPos x).le
    t125.le) (add_nonneg (nn 98 h.p12.le h.p13.le) (nn 13 h.p12.le h.p23.le))) (add_nonneg (nn 98 h.p12.le
    h.p34.le) (add_nonneg (nn 98 h.p12.le h.p45.le) (nn 85 h.p12.le h.p56.le))))) (add_nonneg (add_nonneg
    (add_nonneg (nn 85 h.p12.le h.a156) (add_nonneg (nn 7 h.p12.le t234.le) (nn 105 h.p12.le t345.le)))
    (add_nonneg (nn 7 h.p12.le t245.le) (add_nonneg (nn 13 h.p13.le h.p56.le) (nn 13 h.p13.le h.a156))))
    (add_nonneg (add_nonneg (nn 98 h.p13.le t125.le) (add_nonneg (nn 85 h.p15.le t123.le) (nn 13 h.p23.le
    h.p25.le))) (add_nonneg (nn 20 h.p23.le t125.le) (add_nonneg (nn 7 h.p25.le t123.le) (zz (105)
    h.r1235))))))) (by ring1)

theorem casePPNPPPPNPPPPPPPPN {x : Data F} (h : Feasible x)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t245 : 0 < -x.d24 + x.d25 - x.d45 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t126 : 0 < -x.d12 + x.d16 - x.d26 - 1)
    : False := by
  exact reject (plus (pp 80 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 23
    (unitPos x).le h.p12.le) (nn 18 (unitPos x).le h.p24.le)) (add_nonneg (nn 18 (unitPos x).le h.p45.le) (add_nonneg
    (nn 9 (unitPos x).le h.p56.le) (nn 9 (unitPos x).le t124.le)))) (add_nonneg (add_nonneg (nn 13 (unitPos x).le
    t245.le) (add_nonneg (nn 9 (unitPos x).le t145.le) (nn 23 (unitPos x).le t126.le))) (add_nonneg (nn 2 h.p12.le
    h.p25.le) (add_nonneg (nn 2 h.p12.le h.p56.le) (nn 7 h.p12.le t456.le))))) (add_nonneg (add_nonneg
    (add_nonneg (nn 7 h.p12.le t246.le) (nn 7 h.p16.le t245.le)) (add_nonneg (nn 7 h.p24.le t126.le)
    (add_nonneg (nn 2 h.p25.le h.p26.le) (nn 2 h.p25.le t126.le)))) (add_nonneg (add_nonneg (nn 2 h.p26.le
    h.p56.le) (add_nonneg (nn 2 h.p26.le h.a156) (nn 7 h.p26.le t124.le))) (add_nonneg (nn 7 h.p26.le
    t145.le) (add_nonneg (nn 7 h.p45.le t126.le) (zz (9) h.r1256))))))) (by ring1)

theorem casePPNPPPPNPPPPNPPPPN {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t136 : 0 < -x.d13 + x.d16 - x.d36 - 1)
    : False := by
  exact reject (plus (pp 5 (unitPos x) h.p13)     (add_nonneg (add_nonneg (add_nonneg (nn 1 (unitPos x).le h.p23.le)
    (add_nonneg (nn 5 (unitPos x).le h.p34.le) (nn 1 (unitPos x).le h.p36.le))) (add_nonneg (add_nonneg (nn 5
    (unitPos x).le h.p45.le) (nn 5 (unitPos x).le h.p56.le)) (add_nonneg (nn 5 (unitPos x).le h.a12356) (nn 5 (unitPos x).le
    t345.le)))) (add_nonneg (add_nonneg (nn 7 (unitPos x).le t236.le) (add_nonneg (nn 6 (unitPos x).le t126.le) (nn
    7 (unitPos x).le t136.le))) (add_nonneg (add_nonneg (nn 1 h.p13.le t236.le) (nn 1 h.p23.le t136.le))
    (add_nonneg (nn 1 h.p36.le t123.le) (zz (1) h.r1236)))))) (by ring1)

theorem casePPNPPPPNPPN {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t125 : 0 < -x.d12 + x.d15 - x.d25 - 1)
    : False := by
  exact reject (plus (pp 7 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (nn 11 (unitPos x).le
    h.p23.le) (add_nonneg (nn 8 (unitPos x).le h.p34.le) (nn 8 (unitPos x).le h.p45.le))) (add_nonneg (nn 5
    (unitPos x).le h.p56.le) (add_nonneg (nn 5 (unitPos x).le h.a12356) (nn 3 (unitPos x).le t123.le)))) (add_nonneg
    (add_nonneg (nn 8 (unitPos x).le t345.le) (add_nonneg (nn 3 (unitPos x).le t125.le) (nn 3 h.p12.le t235.le)))
    (add_nonneg (nn 3 h.p23.le t125.le) (add_nonneg (nn 3 h.p25.le t123.le) (zz (3) h.r1235)))))) (by ring1)

theorem casePPNPPPPNNPPPPPNPN {x : Data F} (h : Feasible x)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t245 : 0 < -x.d24 + x.d25 - x.d45 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t246 : 0 < -x.d24 + x.d26 - x.d46 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < -x.d12 + x.d16 - x.d26 - 1)
    : False := by
  exact reject (plus (pp 13 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 1
    (unitPos x).le h.p12.le) (nn 5 (unitPos x).le h.p24.le)) (add_nonneg (nn 4 (unitPos x).le h.p45.le) (nn 2 (unitPos x).le
    h.p56.le))) (add_nonneg (add_nonneg (nn 1 (unitPos x).le t124.le) (nn 4 (unitPos x).le t245.le)) (add_nonneg (nn
    1 (unitPos x).le t145.le) (nn 1 (unitPos x).le t246.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 1 (unitPos x).le
    t126.le) (nn 1 h.p14.le t256.le)) (add_nonneg (nn 1 h.p25.le t124.le) (nn 1 h.p25.le t246.le)))
    (add_nonneg (add_nonneg (nn 1 h.p25.le t126.le) (nn 1 h.p26.le t145.le)) (add_nonneg (nn 1 h.p56.le
    t124.le) (add_nonneg (zz (1) h.r1256) (zz (1) h.r2456))))))) (by ring1)

theorem casePPNPPPPNNPPPNPNPPPP {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < -x.d24 + x.d25 - x.d45 - 1)
    (t346 : 0 < -x.d34 + x.d36 - x.d46 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t145 : 0 < -x.d14 + x.d15 - x.d45 - 1)
    (t246 : 0 < -x.d24 + x.d26 - x.d46 - 1)
    (t146 : 0 < x.d14 - x.d16 + x.d46 - 1)
    : False := by
  exact reject (plus (pp 8237 (unitPos x) t123)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (nn 8832 (unitPos x).le h.a12356) (nn 19542 (unitPos x).le t235.le)) (add_nonneg (nn 165 (unitPos x).le
    t145.le) (add_nonneg (nn 16848 (unitPos x).le t246.le) (nn 9744 (unitPos x).le t146.le)))) (add_nonneg
    (add_nonneg (nn 3120 h.p12.le h.p12.le) (add_nonneg (nn 930 h.p12.le h.p13.le) (nn 2838 h.p12.le
    h.p14.le))) (add_nonneg (nn 3120 h.p12.le h.p23.le) (add_nonneg (nn 15854 h.p12.le h.p34.le) (nn 13293
    h.p12.le h.p45.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 1887 h.p12.le h.a12356) (add_nonneg (nn
    4050 h.p12.le t345.le) (nn 2838 h.p12.le t145.le))) (add_nonneg (nn 1110 h.p13.le h.p45.le) (add_nonneg
    (nn 2163 h.p13.le h.a12356) (nn 3480 h.p13.le t235.le)))) (add_nonneg (add_nonneg (nn 1752 h.p13.le
    t246.le) (add_nonneg (nn 9534 h.p14.le h.p23.le) (nn 2838 h.p14.le h.p34.le))) (add_nonneg (nn 6240
    h.p14.le h.p46.le) (add_nonneg (nn 4590 h.p14.le h.p56.le) (nn 930 h.p14.le t346.le)))))) (add_nonneg
    (add_nonneg (add_nonneg (add_nonneg (nn 3660 h.p14.le t246.le) (add_nonneg (nn 2838 h.p15.le h.a12356)
    (nn 1650 h.p15.le t246.le))) (add_nonneg (nn 8588 h.p23.le h.p34.le) (add_nonneg (nn 15225 h.p23.le
    h.p45.le) (nn 1728 h.p23.le h.p56.le)))) (add_nonneg (add_nonneg (nn 1317 h.p23.le h.a12356) (add_nonneg
    (nn 2550 h.p23.le t123.le) (nn 6516 h.p23.le t456.le))) (add_nonneg (nn 5670 h.p23.le t145.le)
    (add_nonneg (nn 1752 h.p23.le t146.le) (nn 3216 h.p24.le h.p34.le))))) (add_nonneg (add_nonneg
    (add_nonneg (nn 714 h.p24.le h.p45.le) (add_nonneg (nn 918 h.p24.le h.p56.le) (nn 204 h.p24.le
    h.a12356))) (add_nonneg (nn 204 h.p24.le t123.le) (add_nonneg (nn 1260 h.p24.le t456.le) (nn 3012
    h.p25.le h.a12356)))) (add_nonneg (add_nonneg (nn 3012 h.p25.le t123.le) (add_nonneg (nn 5310 h.p25.le
    t146.le) (nn 3660 h.p26.le t145.le))) (add_nonneg (nn 8588 h.p34.le h.p34.le) (add_nonneg (nn 21443
    h.p34.le h.p45.le) (nn 6836 h.p34.le h.p56.le))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (nn 8588 h.p34.le h.a12356) (nn 2550 h.p34.le t123.le)) (add_nonneg (nn 8588 h.p34.le
    t345.le) (add_nonneg (nn 6927 h.p34.le t456.le) (nn 3216 h.p34.le t245.le)))) (add_nonneg (add_nonneg
    (nn 519 h.p34.le t146.le) (add_nonneg (nn 5850 h.p35.le t145.le) (nn 1752 h.p35.le t246.le)))
    (add_nonneg (nn 2163 h.p35.le t146.le) (add_nonneg (nn 411 h.p36.le t145.le) (nn 13755 h.p45.le
    h.p45.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 17697 h.p45.le h.p56.le) (add_nonneg (nn 7905
    h.p45.le h.a12356) (nn 7320 h.p45.le t345.le))) (add_nonneg (nn 1233 h.p45.le t456.le) (add_nonneg (nn
    411 h.p45.le t346.le) (nn 2493 h.p45.le t135.le)))) (add_nonneg (add_nonneg (nn 1233 h.p45.le t145.le)
    (add_nonneg (nn 4374 h.p45.le t246.le) (nn 4764 h.p46.le t235.le))) (add_nonneg (nn 1650 h.p46.le
    t145.le) (add_nonneg (nn 3942 h.p56.le h.p56.le) (nn 3942 h.p56.le h.a12356)))))) (add_nonneg
    (add_nonneg (add_nonneg (add_nonneg (nn 1233 h.p56.le t456.le) (add_nonneg (nn 4590 h.p56.le t145.le)
    (nn 1233 h.a12346 t123.le))) (add_nonneg (nn 1233 h.a12356 t346.le) (add_nonneg (nn 1233 h.a12356
    t356.le) (nn 2550 t123.le t345.le)))) (add_nonneg (add_nonneg (nn 3660 t234.le t145.le) (add_nonneg (nn
    1233 t345.le t345.le) (nn 6408 t345.le t456.le))) (add_nonneg (nn 1233 t345.le t134.le) (add_nonneg (nn
    1260 t345.le t125.le) (nn 1260 t456.le t245.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 1752 t356.le
    t125.le) (add_nonneg (zz (1956) h.r1234) (zz (6492) h.r1235))) (add_nonneg (zz (4920) h.r1345)
    (add_nonneg (zz (1956) h.r2345) (zz (1752) h.r2356)))) (add_nonneg (add_nonneg (zz (714) h.r2456)
    (add_nonneg (zz (-1752) h.r1236) (zz (-5310) h.r1245))) (add_nonneg (zz (-5310) h.r1256) (add_nonneg (zz
    (-519) h.r1346) (zz (-2163) h.r1356))))))))) (by ring1)

theorem casePNPPPPP {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    : False := by
  exact reject (plus (pp 17615 (unitPos x) h.p16)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 45359 (unitPos x).le h.p56.le) (nn 42147 (unitPos x).le h.a12456)) (add_nonneg (nn
    92421 (unitPos x).le t234.le) (add_nonneg (nn 11466 (unitPos x).le t456.le) (nn 15823 (unitPos x).le t134.le))))
    (add_nonneg (add_nonneg (nn 38373 (unitPos x).le t235.le) (nn 17724 h.p12.le h.p12.le)) (add_nonneg (nn 1172
    h.p12.le h.p13.le) (add_nonneg (nn 17724 h.p12.le h.p23.le) (nn 18896 h.p12.le h.p34.le))))) (add_nonneg
    (add_nonneg (add_nonneg (nn 32426 h.p12.le h.p45.le) (nn 4920 h.p12.le h.p46.le)) (add_nonneg (nn 14865
    h.p12.le h.p56.le) (add_nonneg (nn 17724 h.p12.le h.a12456) (nn 17724 h.p12.le t234.le)))) (add_nonneg
    (add_nonneg (nn 14034 h.p12.le t345.le) (add_nonneg (nn 9621 h.p13.le h.p15.le) (nn 6092 h.p13.le
    t234.le))) (add_nonneg (nn 15713 h.p14.le h.p56.le) (add_nonneg (nn 1172 h.p14.le h.a12456) (nn 6092
    h.p14.le t345.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 12870 h.p14.le t235.le) (nn
    12870 h.p15.le h.p23.le)) (add_nonneg (nn 26397 h.p15.le h.p34.le) (add_nonneg (nn 7938 h.p15.le
    h.a1246) (nn 1683 h.p15.le h.a12456)))) (add_nonneg (add_nonneg (nn 9621 h.p15.le t123.le) (nn 26397
    h.p15.le t234.le)) (add_nonneg (nn 1683 h.p15.le t456.le) (add_nonneg (nn 3075 h.p16.le h.p23.le) (nn
    4920 h.p16.le h.p34.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 9621 h.p16.le h.p45.le) (nn 11698
    h.p23.le h.a12456)) (add_nonneg (nn 11698 h.p23.le t123.le) (add_nonneg (nn 11698 h.p23.le t234.le) (nn
    17790 h.p23.le t134.le)))) (add_nonneg (add_nonneg (nn 10684 h.p24.le h.p56.le) (add_nonneg (nn 13530
    h.p25.le t456.le) (nn 3906 h.p25.le t134.le))) (add_nonneg (nn 18450 h.p26.le h.p45.le) (add_nonneg (nn
    3075 h.p26.le h.p56.le) (nn 3075 h.p26.le h.a12456))))))) (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 3075 h.p26.le t123.le) (nn 3075 h.p26.le t234.le)) (add_nonneg (nn 15604
    h.p34.le h.a12456) (add_nonneg (nn 20126 h.p34.le t234.le) (nn 6092 h.p34.le t134.le)))) (add_nonneg
    (add_nonneg (nn 504 h.p34.le t235.le) (nn 2061 h.p35.le h.p56.le)) (add_nonneg (nn 6778 h.p35.le
    t123.le) (add_nonneg (nn 6778 h.p35.le t234.le) (nn 14034 h.p35.le t345.le))))) (add_nonneg (add_nonneg
    (add_nonneg (nn 6778 h.p35.le t134.le) (nn 13530 h.p35.le t235.le)) (add_nonneg (nn 1845 h.p36.le
    h.p56.le) (add_nonneg (nn 1845 h.p36.le h.a12456) (nn 4920 h.p36.le t123.le)))) (add_nonneg (add_nonneg
    (nn 4920 h.p36.le t234.le) (add_nonneg (nn 4920 h.p36.le t134.le) (nn 13530 h.p45.le h.a12456)))
    (add_nonneg (nn 11960 h.p45.le t234.le) (add_nonneg (nn 2846 h.p45.le t345.le) (nn 4920 h.p46.le
    t234.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 6092 h.p46.le t134.le) (nn 1845
    h.p46.le t235.le)) (add_nonneg (nn 2061 h.p56.le h.p56.le) (add_nonneg (nn 229 h.p56.le h.a12456) (nn
    1832 h.p56.le h.a123456)))) (add_nonneg (add_nonneg (nn 18941 h.p56.le t345.le) (add_nonneg (nn 13530
    h.p56.le t235.le) (nn 1172 h.a1246 t134.le))) (add_nonneg (nn 3350 h.a12456 t345.le) (add_nonneg (nn
    14034 t345.le t345.le) (nn 13530 t345.le t235.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 4920
    t456.le t124.le) (zz (3075) h.r1236)) (add_nonneg (zz (16776) h.r1245) (add_nonneg (zz (4920) h.r1346)
    (zz (9621) h.r1456)))) (add_nonneg (add_nonneg (zz (15375) h.r2456) (add_nonneg (zz (-4920) h.r1234) (zz
    (-3906) h.r1235))) (add_nonneg (zz (-10128) h.r2345) (add_nonneg (zz (-3075) h.r2346) (zz (-1845)
    h.r3456))))))))) (by ring1)

theorem casePNPPPNPPPPPPPPPPPN {x : Data F} (h : Feasible x)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t136 : 0 < -x.d13 + x.d16 - x.d36 - 1)
    : False := by
  exact reject (plus (pp 13 (unitPos x) h.p13)     (add_nonneg (add_nonneg (add_nonneg (nn 15 (unitPos x).le
    h.p34.le) (add_nonneg (nn 12 (unitPos x).le h.p45.le) (nn 1 (unitPos x).le h.p46.le))) (add_nonneg (add_nonneg
    (nn 12 (unitPos x).le h.p56.le) (nn 12 (unitPos x).le h.a12456)) (add_nonneg (nn 14 (unitPos x).le t234.le) (nn 15
    (unitPos x).le t236.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 14 (unitPos x).le t126.le) (nn 15 (unitPos x).le
    t136.le)) (add_nonneg (nn 1 h.p12.le t346.le) (nn 1 h.p14.le t236.le))) (add_nonneg (add_nonneg (nn 1
    h.p24.le t136.le) (nn 1 h.p36.le t124.le)) (add_nonneg (zz (1) h.r1234) (zz (1) h.r1246)))))) (by ring1)

theorem casePNPPPNPPPPPPPN {x : Data F} (h : Feasible x)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t236 : 0 < -x.d23 + x.d26 - x.d36 - 1)
    : False := by
  exact reject (plus (pp 0 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (nn 2 (unitPos x).le h.p23.le)
    (add_nonneg (nn 1 (unitPos x).le h.p34.le) (nn 2 (unitPos x).le h.p35.le))) (add_nonneg (nn 1 (unitPos x).le
    h.p45.le) (add_nonneg (nn 2 (unitPos x).le h.p56.le) (nn 1 (unitPos x).le h.a12456)))) (add_nonneg (add_nonneg
    (nn 1 (unitPos x).le t234.le) (add_nonneg (nn 1 (unitPos x).le t235.le) (nn 1 (unitPos x).le t236.le))) (add_nonneg
    (add_nonneg (nn 1 h.p23.le t356.le) (nn 1 h.p35.le t236.le)) (add_nonneg (nn 1 h.p36.le t235.le) (zz (1)
    h.r2356)))))) (by ring1)

theorem casePNPPPNPPN {x : Data F} (h : Feasible x)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t346 : 0 < -x.d34 + x.d36 - x.d46 - 1)
    : False := by
  exact reject (plus (pp 0 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (nn 1 (unitPos x).le h.p23.le)
    (add_nonneg (nn 2 (unitPos x).le h.p34.le) (nn 3 (unitPos x).le h.p45.le))) (add_nonneg (nn 2 (unitPos x).le
    h.p56.le) (add_nonneg (nn 1 (unitPos x).le h.a12456) (nn 1 (unitPos x).le t234.le)))) (add_nonneg (add_nonneg
    (nn 1 (unitPos x).le t345.le) (add_nonneg (nn 1 (unitPos x).le t346.le) (nn 1 h.p34.le t456.le))) (add_nonneg
    (nn 1 h.p45.le t346.le) (add_nonneg (nn 1 h.p46.le t345.le) (zz (1) h.r3456)))))) (by ring1)

theorem casePNPPPNNPPPPNPPPPPPN {x : Data F} (h : Feasible x)
    (t134 : 0 < -x.d13 + x.d14 - x.d34 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t136 : 0 < x.d13 - x.d16 + x.d36 - 1)
    (t146 : 0 < -x.d14 + x.d16 - x.d46 - 1)
    : False := by
  exact reject (plus (pp 31 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 1 h.p16.le t134.le)
    (nn 1 h.p16.le t346.le)) (add_nonneg (nn 1 h.p16.le t136.le) (nn 1 h.p16.le t146.le))) (add_nonneg
    (add_nonneg (nn 1 h.a16 t134.le) (nn 1 h.a16 t346.le)) (add_nonneg (nn 1 h.a16 t136.le) (nn 1 h.a16
    t146.le))))) (by ring1)

theorem casePNPPPNNPPPPNPPPN {x : Data F} (h : Feasible x)
    (t235 : 0 < -x.d23 + x.d25 - x.d35 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t256 : 0 < -x.d25 + x.d26 - x.d56 - 1)
    : False := by
  exact reject (plus (pp 31 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 1 h.p16.le t235.le)
    (nn 1 h.p16.le t356.le)) (add_nonneg (nn 1 h.p16.le t236.le) (nn 1 h.p16.le t256.le))) (add_nonneg
    (add_nonneg (nn 1 h.a16 t235.le) (nn 1 h.a16 t356.le)) (add_nonneg (nn 1 h.a16 t236.le) (nn 1 h.a16
    t256.le))))) (by ring1)

theorem casePNPPPNNPPPPNPPN {x : Data F} (h : Feasible x)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t246 : 0 < -x.d24 + x.d26 - x.d46 - 1)
    : False := by
  exact reject (plus (pp 31 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 1 h.p16.le t234.le)
    (nn 1 h.p16.le t346.le)) (add_nonneg (nn 1 h.p16.le t236.le) (nn 1 h.p16.le t246.le))) (add_nonneg
    (add_nonneg (nn 1 h.a16 t234.le) (nn 1 h.a16 t346.le)) (add_nonneg (nn 1 h.a16 t236.le) (nn 1 h.a16
    t246.le))))) (by ring1)

theorem casePNPPPNNPPPPNPNPPPNN {x : Data F} (h : Feasible x)
    (t134 : 0 < -x.d13 + x.d14 - x.d34 - 1)
    (t235 : 0 < -x.d23 + x.d25 - x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t146 : 0 < -x.d14 + x.d16 - x.d46 - 1)
    : False := by
  exact reject (plus (pp 13 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 2
    (unitPos x).le h.p13.le) (nn 1 (unitPos x).le h.p23.le)) (add_nonneg (nn 2 (unitPos x).le h.p34.le) (nn 1 (unitPos x).le
    h.p35.le))) (add_nonneg (add_nonneg (nn 2 (unitPos x).le h.p46.le) (nn 2 (unitPos x).le t134.le)) (add_nonneg
    (nn 1 (unitPos x).le t235.le) (add_nonneg (nn 1 (unitPos x).le t145.le) (nn 1 (unitPos x).le t246.le)))))
    (add_nonneg (add_nonneg (add_nonneg (nn 1 (unitPos x).le t256.le) (nn 1 (unitPos x).le t126.le)) (add_nonneg (nn
    3 (unitPos x).le t146.le) (nn 1 h.p14.le t256.le))) (add_nonneg (add_nonneg (nn 1 h.p16.le t245.le) (nn 1
    h.p25.le t146.le)) (add_nonneg (nn 1 h.p46.le t125.le) (add_nonneg (zz (1) h.r1246) (zz (1)
    h.r1456))))))) (by ring1)

theorem casePNPPPNNPPPPNPNN {x : Data F} (h : Feasible x)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t246 : 0 < -x.d24 + x.d26 - x.d46 - 1)
    : False := by
  exact reject (plus (pp 4 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (nn 8 (unitPos x).le h.p23.le)
    (add_nonneg (nn 8 (unitPos x).le h.p34.le) (nn 6 (unitPos x).le h.p45.le))) (add_nonneg (nn 5 (unitPos x).le
    h.p46.le) (add_nonneg (nn 3 (unitPos x).le h.p56.le) (nn 5 (unitPos x).le h.a126)))) (add_nonneg (add_nonneg (nn
    8 (unitPos x).le t234.le) (add_nonneg (nn 3 (unitPos x).le t245.le) (nn 8 (unitPos x).le t246.le))) (add_nonneg
    (add_nonneg (nn 3 h.p24.le t456.le) (nn 3 h.p45.le t246.le)) (add_nonneg (nn 3 h.p46.le t245.le) (zz (3)
    h.r2456)))))) (by ring1)

theorem casePNPPPNNPPPN {x : Data F} (h : Feasible x)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t125 : 0 < -x.d12 + x.d15 - x.d25 - 1)
    : False := by
  exact reject (plus (pp 311 (unitPos x) h.p23)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 312
    (unitPos x).le h.p34.le) (nn 240 (unitPos x).le h.p45.le)) (add_nonneg (nn 168 (unitPos x).le h.p56.le) (nn 168
    (unitPos x).le h.a12456))) (add_nonneg (add_nonneg (nn 312 (unitPos x).le t234.le) (nn 72 (unitPos x).le t124.le))
    (add_nonneg (nn 40 h.p12.le h.p12.le) (nn 40 h.p12.le h.p24.le)))) (add_nonneg (add_nonneg (add_nonneg
    (nn 40 h.p12.le h.p46.le) (nn 40 h.p12.le h.a1256)) (add_nonneg (nn 40 h.p12.le t456.le) (nn 32 h.p12.le
    t245.le))) (add_nonneg (add_nonneg (nn 9 h.p16.le t125.le) (nn 72 h.p24.le t125.le)) (add_nonneg (nn 72
    h.p25.le t124.le) (add_nonneg (nn 9 h.a16 t125.le) (zz (72) h.r1245))))))) (by ring1)

theorem casePNPPPNNPN {x : Data F} (h : Feasible x)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t346 : 0 < -x.d34 + x.d36 - x.d46 - 1)
    : False := by
  exact reject (plus (pp 0 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (nn 1 (unitPos x).le h.p23.le)
    (add_nonneg (nn 2 (unitPos x).le h.p34.le) (nn 3 (unitPos x).le h.p45.le))) (add_nonneg (nn 2 (unitPos x).le
    h.p56.le) (add_nonneg (nn 1 (unitPos x).le h.a12456) (nn 1 (unitPos x).le t234.le)))) (add_nonneg (add_nonneg
    (nn 1 (unitPos x).le t345.le) (add_nonneg (nn 1 (unitPos x).le t346.le) (nn 1 h.p34.le t456.le))) (add_nonneg
    (nn 1 h.p45.le t346.le) (add_nonneg (nn 1 h.p46.le t345.le) (zz (1) h.r3456)))))) (by ring1)

theorem casePNPPN {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < -x.d12 + x.d14 - x.d24 - 1)
    : False := by
  exact reject (plus (pp 2365 (unitPos x) h.p23)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (nn 910 (unitPos x).le h.p34.le) (add_nonneg (nn 714 (unitPos x).le h.p56.le) (nn 987 (unitPos x).le h.a1456)))
    (add_nonneg (nn 203 (unitPos x).le t123.le) (add_nonneg (nn 1855 (unitPos x).le t124.le) (nn 259 h.p12.le
    h.p13.le)))) (add_nonneg (add_nonneg (nn 259 h.p12.le h.p35.le) (add_nonneg (nn 259 h.p12.le h.p56.le)
    (nn 259 h.p12.le h.a1456))) (add_nonneg (nn 274 h.p12.le t345.le) (add_nonneg (nn 15 h.p13.le h.p36.le)
    (nn 105 h.p13.le h.p45.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 259 h.p13.le t124.le) (add_nonneg
    (nn 259 h.p14.le t123.le) (nn 84 h.p14.le t456.le))) (add_nonneg (nn 105 h.p15.le h.p36.le) (add_nonneg
    (nn 21 h.p15.le h.a1456) (nn 105 h.p16.le t345.le)))) (add_nonneg (add_nonneg (nn 273 h.p23.le t234.le)
    (add_nonneg (nn 357 h.p23.le t124.le) (nn 357 h.p24.le t123.le))) (add_nonneg (add_nonneg (nn 84
    h.p24.le t234.le) (nn 15 h.p26.le t345.le)) (add_nonneg (nn 105 h.p34.le h.p46.le) (nn 105 h.p34.le
    h.a16)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 273 h.p34.le t234.le) (add_nonneg (nn 84
    h.p34.le t456.le) (nn 21 h.p35.le t456.le))) (add_nonneg (nn 15 h.p36.le h.p36.le) (add_nonneg (nn 15
    h.p36.le h.a136) (nn 84 h.p45.le h.p45.le)))) (add_nonneg (add_nonneg (nn 168 h.p45.le h.p56.le)
    (add_nonneg (nn 84 h.p45.le h.a146) (nn 21 h.p46.le h.p46.le))) (add_nonneg (add_nonneg (nn 105 h.p46.le
    h.a156) (nn 21 h.p46.le h.a1456)) (add_nonneg (nn 105 h.p46.le t123.le) (nn 462 h.p46.le t234.le)))))
    (add_nonneg (add_nonneg (add_nonneg (nn 21 h.p46.le t456.le) (add_nonneg (nn 105 h.p46.le t124.le) (nn
    84 h.p56.le h.p56.le))) (add_nonneg (nn 15 h.a126 t345.le) (add_nonneg (nn 357 h.a146 t234.le) (nn 21
    h.a156 h.a1456)))) (add_nonneg (add_nonneg (nn 21 h.a1356 t456.le) (add_nonneg (nn 84 h.a13456 t456.le)
    (nn 273 t234.le t234.le))) (add_nonneg (add_nonneg (nn 357 t234.le t124.le) (zz (616) h.r1234))
    (add_nonneg (zz (105) h.r1456) (zz (-105) h.r1356)))))))) (by ring1)

theorem casePNPNPPNPPNPPPNP {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t235 : 0 < -x.d23 + x.d25 - x.d35 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < -x.d35 + x.d36 - x.d56 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t236 : 0 < -x.d23 + x.d26 - x.d36 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    : False := by
  exact reject (plus (pp 3 (unitPos x) h.p23)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (nn 8 (unitPos x).le h.p56.le) (nn 2 (unitPos x).le h.a1246)) (add_nonneg (nn 12 (unitPos x).le t235.le) (add_nonneg
    (nn 4 (unitPos x).le t356.le) (nn 2 (unitPos x).le t246.le)))) (add_nonneg (add_nonneg (nn 1 h.p12.le h.p12.le)
    (nn 2 h.p12.le h.p13.le)) (add_nonneg (nn 2 h.p12.le h.p23.le) (add_nonneg (nn 2 h.p12.le h.p35.le) (nn
    1 h.p12.le h.a1246))))) (add_nonneg (add_nonneg (add_nonneg (nn 1 h.p12.le t234.le) (nn 1 h.p12.le
    t346.le)) (add_nonneg (nn 1 h.p12.le t236.le) (add_nonneg (nn 2 h.p13.le h.p23.le) (nn 1 h.p13.le
    h.p35.le)))) (add_nonneg (add_nonneg (nn 4 h.p13.le t356.le) (nn 2 h.p13.le t236.le)) (add_nonneg (nn 3
    h.p15.le h.p35.le) (add_nonneg (nn 4 h.p15.le h.p56.le) (nn 2 h.p15.le h.a1246)))))) (add_nonneg
    (add_nonneg (add_nonneg (add_nonneg (nn 2 h.p15.le t246.le) (nn 1 h.p23.le h.p23.le)) (add_nonneg (nn 2
    h.p23.le h.p35.le) (add_nonneg (nn 2 h.p23.le t236.le) (nn 4 h.p25.le t356.le)))) (add_nonneg
    (add_nonneg (nn 1 h.p26.le h.a1246) (nn 1 h.p26.le t246.le)) (add_nonneg (nn 4 h.p35.le t235.le)
    (add_nonneg (nn 3 h.p35.le t135.le) (nn 2 h.p36.le t123.le))))) (add_nonneg (add_nonneg (add_nonneg (nn
    1 h.p56.le h.p56.le) (nn 4 h.p56.le t235.le)) (add_nonneg (nn 2 h.p56.le t356.le) (add_nonneg (nn 4
    h.p56.le t135.le) (nn 2 h.p56.le t236.le)))) (add_nonneg (add_nonneg (nn 2 h.a1246 t135.le) (add_nonneg
    (nn 1 t356.le t356.le) (nn 2 t356.le t236.le))) (add_nonneg (nn 2 t135.le t246.le) (add_nonneg (nn 1
    t236.le t236.le) (zz (-4) h.r2356)))))))) (by ring1)

theorem casePNPNPPNPN {x : Data F} (h : Feasible x)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t346 : 0 < -x.d34 + x.d36 - x.d46 - 1)
    : False := by
  exact reject (plus (pp 71 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 96
    (unitPos x).le h.p23.le) (nn 96 (unitPos x).le h.p45.le)) (add_nonneg (nn 96 (unitPos x).le h.p56.le) (add_nonneg
    (nn 56 (unitPos x).le t234.le) (nn 96 (unitPos x).le t456.le)))) (add_nonneg (add_nonneg (nn 88 (unitPos x).le
    t346.le) (nn 16 h.p12.le h.p34.le)) (add_nonneg (nn 8 h.p13.le h.a1236) (add_nonneg (nn 3 h.p16.le
    h.a126) (nn 8 h.p23.le t346.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 16 h.p24.le h.p34.le) (nn 16
    h.p24.le t346.le)) (add_nonneg (nn 16 h.p34.le h.p46.le) (add_nonneg (nn 24 h.p34.le h.a126) (nn 8
    h.p36.le t234.le)))) (add_nonneg (add_nonneg (nn 8 h.p46.le h.a1236) (nn 16 h.p46.le t234.le))
    (add_nonneg (nn 3 h.a16 h.a126) (add_nonneg (nn 8 h.a1236 h.a1346) (zz (-24) h.r2346))))))) (by ring1)

theorem casePNPNPNPPPN {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < -x.d13 + x.d14 - x.d34 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < -x.d35 + x.d36 - x.d56 - 1)
    : False := by
  exact reject (plus (pp 14074 (unitPos x) h.p56)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 4847 (unitPos x).le h.a1246) (nn 3624 (unitPos x).le t123.le)) (add_nonneg (nn 2959
    (unitPos x).le t134.le) (nn 1855 (unitPos x).le t235.le))) (add_nonneg (add_nonneg (nn 5588 (unitPos x).le t356.le)
    (nn 2089 h.p12.le h.p12.le)) (add_nonneg (nn 3068 h.p12.le h.p23.le) (add_nonneg (nn 4768 h.p12.le
    h.p34.le) (nn 3738 h.p12.le h.p45.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 1883 h.p12.le
    h.p56.le) (nn 2089 h.p12.le h.a1246)) (add_nonneg (nn 2913 h.p12.le t456.le) (add_nonneg (nn 183
    h.p12.le t124.le) (nn 927 h.p13.le h.p23.le)))) (add_nonneg (add_nonneg (nn 1087 h.p13.le h.p35.le) (nn
    847 h.p13.le h.p56.le)) (add_nonneg (nn 979 h.p23.le h.p23.le) (add_nonneg (nn 2730 h.p23.le h.p34.le)
    (nn 1855 h.p23.le h.p35.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 1700 h.p23.le
    h.p56.le) (nn 1287 h.p23.le h.a1246)) (add_nonneg (nn 2624 h.p23.le t134.le) (add_nonneg (nn 1030
    h.p23.le t356.le) (nn 619 h.p24.le h.a1246)))) (add_nonneg (add_nonneg (nn 1110 h.p24.le t123.le) (nn
    382 h.p24.le t134.le)) (add_nonneg (nn 1700 h.p26.le h.p45.le) (add_nonneg (nn 515 h.p34.le h.p34.le)
    (nn 2736 h.p34.le h.p35.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 1030 h.p34.le h.p45.le) (nn 4407
    h.p34.le h.p56.le)) (add_nonneg (nn 1030 h.p34.le h.a126) (add_nonneg (nn 2178 h.p34.le t124.le) (nn
    1697 h.p34.le t134.le)))) (add_nonneg (add_nonneg (nn 155 h.p34.le t235.le) (nn 515 h.p35.le h.p35.le))
    (add_nonneg (nn 84 h.p35.le h.a146) (add_nonneg (nn 1757 h.p35.le h.a1246) (nn 1087 h.p35.le
    t123.le))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 1912 h.p35.le t234.le)
    (nn 1030 h.p35.le t356.le)) (add_nonneg (nn 6 h.p36.le h.p45.le) (nn 276 h.p36.le h.a1246))) (add_nonneg
    (add_nonneg (nn 1700 h.p36.le t234.le) (nn 1649 h.p36.le t345.le)) (add_nonneg (nn 670 h.p36.le t235.le)
    (add_nonneg (nn 515 h.p45.le h.p45.le) (nn 1671 h.p45.le h.p56.le))))) (add_nonneg (add_nonneg
    (add_nonneg (nn 99 h.p45.le h.a146) (nn 155 h.p45.le h.a12346)) (add_nonneg (nn 365 h.p46.le h.a1246)
    (add_nonneg (nn 1924 h.p46.le t234.le) (nn 1030 h.p46.le t235.le)))) (add_nonneg (add_nonneg (nn 824
    h.p46.le t356.le) (nn 641 h.p56.le h.p56.le)) (add_nonneg (nn 641 h.p56.le t456.le) (add_nonneg (nn 1030
    h.p56.le t124.le) (nn 847 h.p56.le t134.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 824
    h.p56.le t346.le) (nn 670 h.a126 t345.le)) (add_nonneg (nn 481 h.a146 t234.le) (add_nonneg (nn 99 h.a146
    t456.le) (nn 84 h.a146 t356.le)))) (add_nonneg (add_nonneg (nn 84 h.a1236 t124.le) (nn 99 h.a1246
    t124.le)) (add_nonneg (nn 360 h.a12456 t346.le) (add_nonneg (nn 1697 t123.le t234.le) (nn 718 t234.le
    t234.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 515 t345.le t456.le) (nn 515 t345.le t356.le))
    (add_nonneg (nn 464 t346.le t346.le) (add_nonneg (nn 464 t346.le t356.le) (zz (3189) h.r1234))))
    (add_nonneg (add_nonneg (zz (670) h.r2356) (zz (1030) h.r2456)) (add_nonneg (zz (2530) h.r3456)
    (add_nonneg (zz (-155) h.r2345) (zz (-1700) h.r2346))))))))) (by ring1)

theorem casePNPNN {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t124 : 0 < -x.d12 + x.d14 - x.d24 - 1)
    : False := by
  exact reject (plus (pp 9 (unitPos x) h.p23)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 8
    (unitPos x).le h.p34.le) (nn 6 (unitPos x).le h.p45.le)) (add_nonneg (nn 6 (unitPos x).le h.p56.le) (add_nonneg (nn
    6 (unitPos x).le h.a146) (nn 2 (unitPos x).le t123.le)))) (add_nonneg (add_nonneg (nn 6 (unitPos x).le t234.le) (nn
    6 (unitPos x).le t456.le)) (add_nonneg (nn 8 (unitPos x).le t124.le) (add_nonneg (nn 2 h.p12.le h.p12.le) (nn 2
    h.p12.le h.p23.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 2 h.p12.le h.p34.le) (nn 1 h.p12.le
    h.p45.le)) (add_nonneg (nn 1 h.p12.le h.p46.le) (add_nonneg (nn 1 h.p12.le h.p56.le) (nn 2 h.p12.le
    h.a146)))) (add_nonneg (add_nonneg (nn 1 h.p12.le t456.le) (nn 2 h.p12.le t124.le)) (add_nonneg (nn 2
    h.p23.le t124.le) (add_nonneg (nn 2 h.p24.le t123.le) (zz (2) h.r1234))))))) (by ring1)

theorem caseNPPPPPPPPPP {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    : False := by
  exact reject (plus (pp 3305 (unitPos x) h.p56)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (nn 1485 (unitPos x).le h.a13456) (nn 3801 (unitPos x).le t123.le)) (add_nonneg (nn 682 (unitPos x).le
    t345.le) (nn 411 (unitPos x).le t456.le))) (add_nonneg (add_nonneg (nn 1476 (unitPos x).le t124.le) (nn 594
    h.p12.le h.p12.le)) (add_nonneg (nn 54 h.p12.le h.p15.le) (add_nonneg (nn 137 h.p12.le h.p16.le) (nn
    1155 h.p12.le h.p23.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 342 h.p12.le h.p24.le) (nn 252
    h.p12.le h.p25.le)) (add_nonneg (nn 1113 h.p12.le h.p45.le) (nn 648 h.p12.le h.p56.le))) (add_nonneg
    (add_nonneg (nn 543 h.p12.le h.a13456) (nn 594 h.p12.le t123.le)) (add_nonneg (nn 195 h.p12.le t345.le)
    (add_nonneg (nn 357 h.p12.le t456.le) (nn 57 h.p13.le t345.le)))))) (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (nn 162 h.p15.le h.a13456) (nn 54 h.p15.le t123.le)) (add_nonneg (nn 54 h.p15.le t456.le)
    (nn 771 h.p15.le t346.le))) (add_nonneg (add_nonneg (nn 137 h.p16.le h.p23.le) (nn 360 h.p16.le
    h.p34.le)) (add_nonneg (nn 548 h.p16.le h.p35.le) (add_nonneg (nn 137 h.p16.le h.p56.le) (nn 137
    h.p16.le h.a13456))))) (add_nonneg (add_nonneg (add_nonneg (nn 137 h.p16.le t123.le) (nn 993 h.p23.le
    h.p23.le)) (add_nonneg (nn 162 h.p23.le h.p25.le) (nn 936 h.p23.le h.p34.le))) (add_nonneg (add_nonneg
    (nn 57 h.p23.le h.p35.le) (nn 1707 h.p23.le h.p45.le)) (add_nonneg (nn 1155 h.p23.le h.p56.le)
    (add_nonneg (nn 1050 h.p23.le h.a13456) (nn 1050 h.p23.le t123.le))))))) (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (add_nonneg (nn 57 h.p23.le t234.le) (nn 399 h.p23.le t124.le)) (add_nonneg (nn
    90 h.p23.le t125.le) (nn 342 h.p24.le t123.le))) (add_nonneg (add_nonneg (nn 252 h.p25.le t123.le) (nn
    357 h.p25.le t456.le)) (add_nonneg (nn 57 h.p34.le h.a13456) (add_nonneg (nn 57 h.p34.le t234.le) (nn
    609 h.p35.le h.a13456))))) (add_nonneg (add_nonneg (add_nonneg (nn 666 h.p35.le t123.le) (nn 609
    h.p35.le t234.le)) (add_nonneg (nn 771 h.p35.le t456.le) (nn 717 h.p35.le t124.le))) (add_nonneg
    (add_nonneg (nn 771 h.p36.le h.p45.le) (nn 468 h.p45.le h.a13456)) (add_nonneg (nn 1071 h.p45.le
    t123.le) (add_nonneg (nn 411 h.p45.le t345.le) (nn 249 h.p45.le t235.le)))))) (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 57 h.p46.le t234.le) (nn 357 h.p46.le t125.le)) (add_nonneg (nn 57 h.p56.le
    h.a123456) (nn 354 h.p56.le t123.le))) (add_nonneg (add_nonneg (nn 411 h.p56.le t345.le) (nn 360
    h.p56.le t134.le)) (add_nonneg (nn 249 h.p56.le t235.le) (add_nonneg (nn 223 h.a16 t345.le) (nn 57
    h.a12456 h.a13456))))) (add_nonneg (add_nonneg (add_nonneg (nn 108 h.a13456 t125.le) (nn 57 t234.le
    t456.le)) (add_nonneg (zz (717) h.r1345) (zz (771) h.r1356))) (add_nonneg (add_nonneg (zz (771) h.r3456)
    (zz (-399) h.r1234)) (add_nonneg (zz (-144) h.r1235) (add_nonneg (zz (-360) h.r1456) (zz (-108)
    h.r2345))))))))) (by ring1)

theorem caseNPPPNPPPPPPN {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t135 : 0 < -x.d13 + x.d15 - x.d35 - 1)
    : False := by
  exact reject (plus (pp 31 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 1 h.p16.le t123.le)
    (nn 1 h.p16.le t235.le)) (add_nonneg (nn 1 h.p16.le t125.le) (nn 1 h.p16.le t135.le))) (add_nonneg
    (add_nonneg (nn 1 h.a16 t123.le) (nn 1 h.a16 t235.le)) (add_nonneg (nn 1 h.a16 t125.le) (nn 1 h.a16
    t135.le))))) (by ring1)

theorem caseNPPPNPPPPPNPPPPPPN {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t136 : 0 < -x.d13 + x.d16 - x.d36 - 1)
    : False := by
  exact reject (plus (pp 31 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 1 h.p16.le t123.le)
    (nn 1 h.p16.le t236.le)) (add_nonneg (nn 1 h.p16.le t126.le) (nn 1 h.p16.le t136.le))) (add_nonneg
    (add_nonneg (nn 1 h.a16 t123.le) (nn 1 h.a16 t236.le)) (add_nonneg (nn 1 h.a16 t126.le) (nn 1 h.a16
    t136.le))))) (by ring1)

theorem caseNPPPNPPPPPNPPN {x : Data F} (h : Feasible x)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t125 : 0 < -x.d12 + x.d15 - x.d25 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t236 : 0 < -x.d23 + x.d26 - x.d36 - 1)
    : False := by
  exact reject (plus (pp 0 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (nn 2 (unitPos x).le h.p23.le)
    (add_nonneg (nn 1 (unitPos x).le h.p34.le) (nn 2 (unitPos x).le h.p35.le))) (add_nonneg (nn 1 (unitPos x).le
    h.p45.le) (add_nonneg (nn 2 (unitPos x).le h.p56.le) (nn 1 (unitPos x).le h.a13456)))) (add_nonneg (add_nonneg
    (nn 1 (unitPos x).le t125.le) (add_nonneg (nn 1 (unitPos x).le t135.le) (nn 1 (unitPos x).le t236.le))) (add_nonneg
    (add_nonneg (nn 1 h.p23.le t356.le) (nn 1 h.p35.le t236.le)) (add_nonneg (nn 1 h.p36.le t235.le) (zz (1)
    h.r2356)))))) (by ring1)

theorem caseNPPPNPPPN {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t346 : 0 < -x.d34 + x.d36 - x.d46 - 1)
    : False := by
  exact reject (plus (pp 1 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 2
    (unitPos x).le h.p23.le) (nn 1 (unitPos x).le h.p34.le)) (add_nonneg (nn 4 (unitPos x).le h.p45.le) (add_nonneg (nn
    2 (unitPos x).le h.p46.le) (nn 2 (unitPos x).le h.p56.le)))) (add_nonneg (add_nonneg (nn 2 (unitPos x).le h.a136)
    (nn 2 (unitPos x).le t123.le)) (add_nonneg (nn 4 (unitPos x).le t346.le) (add_nonneg (nn 1 h.p12.le h.p34.le)
    (nn 1 h.p23.le h.p34.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 1 h.p34.le h.p35.le) (nn 1 h.p34.le
    h.p56.le)) (add_nonneg (nn 1 h.p34.le h.a136) (add_nonneg (nn 1 h.p34.le t123.le) (nn 1 h.p34.le
    t456.le)))) (add_nonneg (add_nonneg (nn 1 h.p35.le t346.le) (nn 1 h.p36.le t345.le)) (add_nonneg (nn 1
    h.p45.le t346.le) (add_nonneg (nn 1 h.p46.le t345.le) (zz (2) h.r3456))))))) (by ring1)

theorem caseNPPNPPPPN {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t346 : 0 < -x.d34 + x.d36 - x.d46 - 1)
    : False := by
  exact reject (plus (pp 5 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 1
    (unitPos x).le h.p15.le) (nn 6 (unitPos x).le h.p23.le)) (add_nonneg (nn 4 (unitPos x).le h.p45.le) (add_nonneg (nn
    7 (unitPos x).le h.p56.le) (nn 6 (unitPos x).le h.a136)))) (add_nonneg (add_nonneg (nn 7 (unitPos x).le t123.le)
    (add_nonneg (nn 1 (unitPos x).le t234.le) (nn 8 (unitPos x).le t345.le))) (add_nonneg (nn 6 (unitPos x).le t456.le)
    (add_nonneg (nn 1 (unitPos x).le t124.le) (nn 7 (unitPos x).le t346.le))))) (add_nonneg (add_nonneg (add_nonneg
    (nn 1 h.p13.le h.p45.le) (add_nonneg (nn 1 h.p15.le h.p34.le) (nn 1 h.p34.le h.p45.le))) (add_nonneg (nn
    1 h.p34.le h.p56.le) (add_nonneg (nn 1 h.p35.le h.a1346) (nn 1 h.p35.le t134.le)))) (add_nonneg
    (add_nonneg (nn 1 h.p45.le h.p45.le) (add_nonneg (nn 1 h.p45.le h.p56.le) (nn 1 h.p45.le t456.le)))
    (add_nonneg (nn 1 h.p45.le t346.le) (add_nonneg (zz (1) h.r1345) (zz (1) h.r3456))))))) (by ring1)

theorem caseNPPNPPN {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t235 : 0 < -x.d23 + x.d25 - x.d35 - 1)
    : False := by
  exact reject (plus (pp 11 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (nn 20 (unitPos x).le h.p23.le) (nn 12 (unitPos x).le h.p34.le)) (add_nonneg (nn 36 (unitPos x).le h.p45.le)
    (add_nonneg (nn 24 (unitPos x).le h.p56.le) (nn 24 (unitPos x).le h.a1346)))) (add_nonneg (add_nonneg (nn 28
    (unitPos x).le t123.le) (nn 24 (unitPos x).le t456.le)) (add_nonneg (nn 22 (unitPos x).le t124.le) (add_nonneg (nn
    16 (unitPos x).le t235.le) (nn 3 h.p12.le h.p14.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 3 h.p12.le
    h.p23.le) (nn 4 h.p12.le h.p24.le)) (add_nonneg (nn 4 h.p12.le h.p45.le) (add_nonneg (nn 3 h.p12.le
    t235.le) (nn 3 h.p14.le h.p56.le)))) (add_nonneg (add_nonneg (nn 3 h.p14.le h.a1256) (nn 4 h.p15.le
    h.p34.le)) (add_nonneg (nn 7 h.p23.le h.p24.le) (add_nonneg (nn 4 h.p23.le h.p34.le) (nn 8 h.p23.le
    h.p45.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 4 h.p23.le h.p56.le) (nn 4 h.p24.le
    h.a1346)) (add_nonneg (nn 4 h.p24.le t123.le) (add_nonneg (nn 4 h.p24.le t345.le) (nn 4 h.p24.le
    t456.le)))) (add_nonneg (add_nonneg (nn 3 h.p24.le t235.le) (nn 4 h.p25.le t123.le)) (add_nonneg (nn 4
    h.p25.le t234.le) (add_nonneg (nn 1 h.p25.le t124.le) (nn 4 h.p34.le h.p35.le))))) (add_nonneg
    (add_nonneg (add_nonneg (nn 4 h.p34.le h.p56.le) (nn 4 h.p34.le t235.le)) (add_nonneg (nn 1 h.p35.le
    h.p45.le) (add_nonneg (nn 1 h.p35.le h.p56.le) (nn 1 h.p35.le h.a1246)))) (add_nonneg (add_nonneg (nn 1
    h.p35.le t456.le) (nn 4 h.a156 t234.le)) (add_nonneg (zz (4) h.r1245) (add_nonneg (zz (8) h.r2345) (zz
    (-4) h.r1235)))))))) (by ring1)

theorem caseNPPNNPPPPNPPN {x : Data F} (h : Feasible x)
    (t124 : 0 < -x.d12 + x.d14 - x.d24 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t145 : 0 < -x.d14 + x.d15 - x.d45 - 1)
    : False := by
  exact reject (plus (pp 31 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 1 h.p16.le t124.le)
    (nn 1 h.p16.le t245.le)) (add_nonneg (nn 1 h.p16.le t125.le) (nn 1 h.p16.le t145.le))) (add_nonneg
    (add_nonneg (nn 1 h.a16 t124.le) (nn 1 h.a16 t245.le)) (add_nonneg (nn 1 h.a16 t125.le) (nn 1 h.a16
    t145.le))))) (by ring1)

theorem caseNPPNNPPPPNPN {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t135 : 0 < -x.d13 + x.d15 - x.d35 - 1)
    : False := by
  exact reject (plus (pp 31 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 1 h.p16.le t123.le)
    (nn 1 h.p16.le t235.le)) (add_nonneg (nn 1 h.p16.le t125.le) (nn 1 h.p16.le t135.le))) (add_nonneg
    (add_nonneg (nn 1 h.a16 t123.le) (nn 1 h.a16 t235.le)) (add_nonneg (nn 1 h.a16 t125.le) (nn 1 h.a16
    t135.le))))) (by ring1)

theorem caseNPPNNPPPPNNPPPN {x : Data F} (h : Feasible x)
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

theorem caseNPPNNPPPPNNPPN {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t124 : 0 < -x.d12 + x.d14 - x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t236 : 0 < -x.d23 + x.d26 - x.d36 - 1)
    : False := by
  exact reject (plus (pp 359 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 72
    (unitPos x).le h.p23.le) (add_nonneg (nn 24 (unitPos x).le h.p24.le) (nn 368 (unitPos x).le h.p34.le))) (add_nonneg
    (nn 376 (unitPos x).le h.p45.le) (add_nonneg (nn 376 (unitPos x).le h.p56.le) (nn 280 (unitPos x).le h.a1346))))
    (add_nonneg (add_nonneg (nn 376 (unitPos x).le t456.le) (add_nonneg (nn 40 h.p14.le h.p23.le) (nn 40
    h.p14.le t236.le))) (add_nonneg (nn 50 h.p16.le t124.le) (add_nonneg (nn 40 h.p16.le t134.le) (nn 7
    h.p16.le t236.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 40 h.p23.le h.p46.le) (add_nonneg (nn 40
    h.p23.le h.a16) (nn 16 h.p23.le t346.le))) (add_nonneg (nn 16 h.p34.le t236.le) (add_nonneg (nn 16
    h.p36.le t234.le) (nn 40 h.p46.le t123.le)))) (add_nonneg (add_nonneg (nn 40 h.a16 t123.le) (add_nonneg
    (nn 10 h.a16 t124.le) (nn 7 h.a16 t236.le))) (add_nonneg (zz (40) h.r1346) (add_nonneg (zz (16) h.r2346)
    (zz (-40) h.r1246))))))) (by ring1)

theorem caseNPPNNPPPN {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t346 : 0 < -x.d34 + x.d36 - x.d46 - 1)
    : False := by
  exact reject (plus (pp 62 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 63
    (unitPos x).le h.p23.le) (add_nonneg (nn 84 (unitPos x).le h.p56.le) (nn 63 (unitPos x).le h.a136))) (add_nonneg (nn
    63 (unitPos x).le t123.le) (add_nonneg (nn 105 (unitPos x).le t345.le) (nn 21 (unitPos x).le t456.le)))) (add_nonneg
    (add_nonneg (nn 84 (unitPos x).le t346.le) (add_nonneg (nn 14 h.p13.le h.p35.le) (nn 7 h.p13.le t456.le)))
    (add_nonneg (nn 1 h.p15.le h.p45.le) (add_nonneg (nn 14 h.p34.le h.p35.le) (nn 13 h.p34.le h.p56.le)))))
    (add_nonneg (add_nonneg (add_nonneg (nn 1 h.p35.le h.p56.le) (add_nonneg (nn 14 h.p35.le h.a136) (nn 14
    h.p35.le t346.le))) (add_nonneg (nn 14 h.p36.le h.p45.le) (add_nonneg (nn 1 h.p45.le h.a156) (nn 7
    h.p45.le t345.le)))) (add_nonneg (add_nonneg (nn 7 h.p45.le t456.le) (add_nonneg (nn 7 h.p45.le t346.le)
    (nn 8 h.p56.le t345.le))) (add_nonneg (nn 7 h.p56.le t456.le) (add_nonneg (nn 7 h.a1356 t456.le) (zz
    (21) h.r3456))))))) (by ring1)

theorem caseNPNPPPPP {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    : False := by
  exact reject (plus (pp 14897 (unitPos x) h.p56)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 14898 (unitPos x).le h.a1356) (nn 23958 (unitPos x).le t123.le)) (add_nonneg (nn
    22530 (unitPos x).le t345.le) (nn 2184 (unitPos x).le t456.le))) (add_nonneg (add_nonneg (nn 24456 (unitPos x).le
    t124.le) (nn 14292 (unitPos x).le t245.le)) (add_nonneg (nn 2811 h.p12.le h.p12.le) (nn 728 h.p12.le
    h.p16.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 1914 h.p12.le h.p23.le) (nn 3336 h.p12.le
    h.p25.le)) (add_nonneg (nn 2811 h.p12.le h.p56.le) (nn 2811 h.p12.le h.a1356))) (add_nonneg (add_nonneg
    (nn 2811 h.p12.le t123.le) (nn 411 h.p12.le t345.le)) (add_nonneg (nn 3336 h.p12.le t245.le) (nn 2184
    h.p13.le h.p15.le))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 4308 h.p14.le h.p45.le) (nn
    2184 h.p14.le h.p56.le)) (add_nonneg (nn 4260 h.p14.le t245.le) (nn 4260 h.p15.le h.p23.le)))
    (add_nonneg (add_nonneg (nn 8844 h.p15.le h.p34.le) (nn 2184 h.p15.le h.a1356)) (add_nonneg (nn 2184
    h.p15.le t345.le) (nn 2184 h.p15.le t456.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 728 h.p16.le
    h.p23.le) (nn 728 h.p16.le h.p34.le)) (add_nonneg (nn 2912 h.p16.le h.p45.le) (nn 728 h.p16.le
    h.p56.le))) (add_nonneg (add_nonneg (nn 728 h.p16.le h.a13456) (nn 728 h.p16.le t123.le)) (add_nonneg
    (nn 2439 h.p23.le h.p23.le) (add_nonneg (nn 2964 h.p23.le h.p34.le) (nn 2964 h.p23.le h.p46.le)))))))
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 5763 h.p23.le h.a1356) (nn 5763 h.p23.le
    t123.le)) (add_nonneg (nn 3324 h.p23.le t234.le) (nn 5763 h.p23.le t345.le))) (add_nonneg (add_nonneg
    (nn 2964 h.p23.le t456.le) (nn 936 h.p24.le h.a13456)) (add_nonneg (nn 3336 h.p24.le t123.le) (nn 3372
    h.p24.le t345.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 6660 h.p24.le t124.le) (nn 3735 h.p25.le
    h.p56.le)) (add_nonneg (nn 525 h.p34.le h.p34.le) (nn 1050 h.p34.le h.p45.le))) (add_nonneg (add_nonneg
    (nn 3450 h.p34.le h.p56.le) (nn 6249 h.p34.le h.a1356)) (add_nonneg (nn 6249 h.p34.le t123.le)
    (add_nonneg (nn 5724 h.p34.le t234.le) (nn 6249 h.p34.le t345.le)))))) (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 5772 h.p34.le t245.le) (nn 4833 h.p45.le h.p45.le)) (add_nonneg (nn 1098
    h.p45.le h.p56.le) (nn 4833 h.p45.le h.a1356))) (add_nonneg (add_nonneg (nn 7233 h.p45.le t123.le) (nn
    4833 h.p45.le t345.le)) (add_nonneg (nn 10968 h.p45.le t124.le) (nn 2799 h.p56.le t234.le))))
    (add_nonneg (add_nonneg (add_nonneg (nn 3735 h.p56.le t245.le) (nn 6660 t234.le t124.le)) (add_nonneg
    (nn 6660 t345.le t124.le) (nn 4260 t134.le t245.le))) (add_nonneg (add_nonneg (zz (4260) h.r1235) (zz
    (6660) h.r1345)) (add_nonneg (zz (2184) h.r1456) (add_nonneg (zz (-6660) h.r1234) (zz (-10032)
    h.r2345))))))))) (by ring1)

theorem caseNPNPNPPNNPNN {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < -x.d12 + x.d14 - x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < -x.d24 + x.d25 - x.d45 - 1)
    (t346 : 0 < -x.d34 + x.d36 - x.d46 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t135 : 0 < -x.d13 + x.d15 - x.d35 - 1)
    : False := by
  exact reject (plus (pp 515 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (nn 19 (unitPos x).le h.p56.le) (add_nonneg (nn 387 (unitPos x).le h.a156) (nn 247 (unitPos x).le t123.le)))
    (add_nonneg (nn 539 (unitPos x).le t234.le) (add_nonneg (nn 446 (unitPos x).le t456.le) (nn 84 (unitPos x).le
    t124.le)))) (add_nonneg (add_nonneg (nn 98 (unitPos x).le t245.le) (add_nonneg (nn 101 (unitPos x).le t346.le)
    (nn 422 (unitPos x).le t135.le))) (add_nonneg (add_nonneg (nn 119 h.p12.le h.p34.le) (nn 33 h.p12.le
    h.p45.le)) (add_nonneg (nn 97 h.p12.le h.p46.le) (nn 27 h.p12.le h.p56.le))))) (add_nonneg (add_nonneg
    (add_nonneg (nn 33 h.p12.le t345.le) (add_nonneg (nn 27 h.p13.le t235.le) (nn 86 h.p14.le h.p23.le)))
    (add_nonneg (nn 6 h.p15.le t235.le) (add_nonneg (nn 119 h.p23.le h.p45.le) (nn 97 h.p23.le h.p46.le))))
    (add_nonneg (add_nonneg (nn 27 h.p23.le h.p56.le) (add_nonneg (nn 27 h.p23.le t135.le) (nn 86 h.p24.le
    h.p56.le))) (add_nonneg (add_nonneg (nn 86 h.p24.le h.a1356) (nn 119 h.p25.le h.p34.le)) (add_nonneg (nn
    6 h.p25.le t135.le) (nn 157 h.p34.le h.p56.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn
    27 h.p34.le h.a156) (add_nonneg (nn 29 h.p34.le t356.le) (nn 29 h.p34.le t135.le))) (add_nonneg (nn 6
    h.p35.le h.a156) (add_nonneg (nn 27 h.p35.le t234.le) (nn 33 h.p35.le t456.le)))) (add_nonneg
    (add_nonneg (nn 2 h.p35.le t134.le) (add_nonneg (nn 6 h.p35.le t245.le) (nn 29 h.p35.le t346.le)))
    (add_nonneg (add_nonneg (nn 130 h.p36.le h.p45.le) (nn 27 h.p45.le h.p56.le)) (add_nonneg (nn 27
    h.p45.le h.a156) (nn 27 h.p45.le t135.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 97 h.p46.le
    h.p56.le) (add_nonneg (nn 97 h.p46.le h.a1356) (nn 97 h.p46.le t123.le))) (add_nonneg (nn 27 h.p56.le
    h.p56.le) (add_nonneg (nn 27 h.p56.le h.a156) (nn 27 h.p56.le t123.le)))) (add_nonneg (add_nonneg (nn 27
    h.p56.le t135.le) (add_nonneg (nn 29 h.a136 t345.le) (zz (86) h.r1234))) (add_nonneg (add_nonneg (zz
    (33) h.r1235) (zz (2) h.r1345)) (add_nonneg (zz (119) h.r2345) (zz (159) h.r3456)))))))) (by ring1)

end Soifer.Fan
