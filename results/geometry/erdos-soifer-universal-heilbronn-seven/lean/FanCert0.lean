import FanData
noncomputable section
namespace Soifer.Fan
variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem casePPPPPPPPPPPPPPPPPPPN {x : Data F} (h : Feasible x)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t156 : 0 < -x.d15 + x.d16 - x.d56 - 1)
    : False := by
  exact reject (plus (pp 4 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 1 (unitPos x).le
    h.p15.le) (nn 1 (unitPos x).le h.p25.le)) (add_nonneg (nn 3 (unitPos x).le h.p56.le) (nn 1 (unitPos x).le t126.le)))
    (add_nonneg (add_nonneg (nn 2 (unitPos x).le t156.le) (nn 1 h.p16.le t256.le)) (add_nonneg (nn 1 h.p26.le
    t156.le) (add_nonneg (nn 1 h.p56.le t126.le) (zz (1) h.r1256)))))) (by ring1)

theorem casePPPPPPPPPPPPPPN {x : Data F} (h : Feasible x)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t246 : 0 < -x.d24 + x.d26 - x.d46 - 1)
    : False := by
  exact reject (plus (pp 2 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (nn 5 (unitPos x).le h.p24.le)
    (add_nonneg (nn 7 (unitPos x).le h.p45.le) (nn 5 (unitPos x).le h.p56.le))) (add_nonneg (nn 3 (unitPos x).le
    h.a123456) (add_nonneg (nn 2 (unitPos x).le t245.le) (nn 3 (unitPos x).le t346.le)))) (add_nonneg (add_nonneg
    (nn 3 (unitPos x).le t236.le) (add_nonneg (nn 5 (unitPos x).le t246.le) (nn 2 h.p24.le t456.le))) (add_nonneg
    (nn 2 h.p45.le t246.le) (add_nonneg (nn 2 h.p46.le t245.le) (zz (2) h.r2456)))))) (by ring1)

theorem casePPPPPPPPN {x : Data F} (h : Feasible x)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t346 : 0 < -x.d34 + x.d36 - x.d46 - 1)
    : False := by
  exact reject (plus (pp 2 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 1 (unitPos x).le
    h.p34.le) (nn 2 (unitPos x).le h.p45.le)) (add_nonneg (nn 1 (unitPos x).le h.p56.le) (nn 1 (unitPos x).le t345.le)))
    (add_nonneg (add_nonneg (nn 1 (unitPos x).le t346.le) (nn 1 h.p34.le t456.le)) (add_nonneg (nn 1 h.p45.le
    t346.le) (add_nonneg (nn 1 h.p46.le t345.le) (zz (1) h.r3456)))))) (by ring1)

theorem casePPPPN {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t124 : 0 < -x.d12 + x.d14 - x.d24 - 1)
    : False := by
  exact reject (plus (pp 2 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 1 (unitPos x).le
    h.p12.le) (nn 2 (unitPos x).le h.p23.le)) (add_nonneg (nn 1 (unitPos x).le h.p34.le) (nn 1 (unitPos x).le t123.le)))
    (add_nonneg (add_nonneg (nn 1 (unitPos x).le t124.le) (nn 1 h.p12.le t234.le)) (add_nonneg (nn 1 h.p23.le
    t124.le) (add_nonneg (nn 1 h.p24.le t123.le) (zz (1) h.r1234)))))) (by ring1)

theorem casePPPNPPPPPNPPPPPPPPPN {x : Data F} (h : Feasible x)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t156 : 0 < -x.d15 + x.d16 - x.d56 - 1)
    : False := by
  exact reject (plus (pp 5 (unitPos x) h.p15)     (add_nonneg (add_nonneg (add_nonneg (nn 1 (unitPos x).le h.p23.le)
    (add_nonneg (nn 1 (unitPos x).le h.p34.le) (nn 1 (unitPos x).le h.p45.le))) (add_nonneg (add_nonneg (nn 8
    (unitPos x).le h.p56.le) (nn 5 (unitPos x).le h.a12346)) (add_nonneg (nn 4 (unitPos x).le t234.le) (nn 5 (unitPos x).le
    t456.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 4 (unitPos x).le t245.le) (nn 5 (unitPos x).le t256.le))
    (add_nonneg (nn 6 (unitPos x).le t126.le) (nn 7 (unitPos x).le t156.le))) (add_nonneg (add_nonneg (nn 1 h.p16.le
    t256.le) (nn 1 h.p26.le t156.le)) (add_nonneg (nn 1 h.p56.le t126.le) (zz (1) h.r1256)))))) (by ring1)

theorem casePPPNPPPPPNPPPPPNPPPN {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < -x.d35 + x.d36 - x.d56 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t256 : 0 < -x.d25 + x.d26 - x.d56 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t136 : 0 < x.d13 - x.d16 + x.d36 - 1)
    (t156 : 0 < -x.d15 + x.d16 - x.d56 - 1)
    : False := by
  exact reject (plus (pp 7388 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (nn 4275 (unitPos x).le h.p45.le) (nn 6420 (unitPos x).le h.p56.le)) (add_nonneg (nn 1980 (unitPos x).le
    h.a12346) (add_nonneg (nn 1803 (unitPos x).le t123.le) (nn 11366 (unitPos x).le t234.le)))) (add_nonneg
    (add_nonneg (nn 1443 (unitPos x).le t346.le) (nn 4635 (unitPos x).le t156.le)) (add_nonneg (nn 1260 h.p12.le
    h.p35.le) (add_nonneg (nn 1605 h.p12.le h.p56.le) (nn 13 h.p12.le t123.le))))) (add_nonneg (add_nonneg
    (add_nonneg (nn 735 h.p12.le t124.le) (nn 90 h.p12.le t134.le)) (add_nonneg (nn 881 h.p12.le t236.le)
    (add_nonneg (nn 1461 h.p12.le t246.le) (nn 77 h.p12.le t126.le)))) (add_nonneg (add_nonneg (nn 525
    h.p13.le h.p45.le) (add_nonneg (nn 77 h.p13.le t234.le) (nn 735 h.p14.le t346.le))) (add_nonneg (nn 1987
    h.p15.le h.p23.le) (add_nonneg (nn 838 h.p15.le h.p34.le) (nn 814 h.p23.le h.p45.le)))))) (add_nonneg
    (add_nonneg (add_nonneg (add_nonneg (nn 3592 h.p23.le h.p56.le) (nn 69 h.p23.le h.a12346)) (add_nonneg
    (nn 69 h.p23.le t346.le) (add_nonneg (nn 69 h.p23.le t236.le) (nn 2196 h.p23.le t246.le)))) (add_nonneg
    (add_nonneg (nn 727 h.p23.le t156.le) (add_nonneg (nn 446 h.p24.le h.p45.le) (nn 1918 h.p24.le
    h.a12346))) (add_nonneg (nn 748 h.p24.le t123.le) (add_nonneg (nn 1384 h.p24.le t346.le) (nn 1260
    h.p24.le t156.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 1260 h.p25.le h.p34.le) (nn 1794 h.p25.le
    t123.le)) (add_nonneg (nn 270 h.p26.le t123.le) (add_nonneg (nn 1339 h.p34.le h.p45.le) (nn 3703
    h.p34.le h.p56.le)))) (add_nonneg (add_nonneg (nn 1560 h.p34.le t124.le) (add_nonneg (nn 658 h.p34.le
    t156.le) (nn 180 h.p35.le h.a12346))) (add_nonneg (nn 180 h.p35.le t123.le) (add_nonneg (nn 180 h.p35.le
    t134.le) (nn 77 h.p36.le t234.le))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn
    1785 h.p45.le h.p45.le) (nn 3390 h.p45.le h.p56.le)) (add_nonneg (nn 21 h.p45.le t345.le) (add_nonneg
    (nn 1806 h.p45.le t456.le) (nn 1114 h.p45.le t124.le)))) (add_nonneg (add_nonneg (nn 446 h.p45.le
    t134.le) (nn 21 h.p45.le t135.le)) (add_nonneg (nn 257 h.p45.le t236.le) (add_nonneg (nn 56 h.p45.le
    t126.le) (nn 1584 h.p45.le t156.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 1605 h.p46.le h.a12346)
    (nn 1605 h.p56.le h.p56.le)) (add_nonneg (nn 1605 h.p56.le t456.le) (add_nonneg (nn 1014 h.p56.le
    t124.le) (nn 201 h.p56.le t134.le)))) (add_nonneg (add_nonneg (nn 1806 h.p56.le t246.le) (add_nonneg (nn
    1605 h.p56.le t126.le) (nn 77 h.p56.le t136.le))) (add_nonneg (nn 1605 h.p56.le t156.le) (add_nonneg (nn
    825 h.a12346 t124.le) (nn 201 h.a12346 t246.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn
    77 h.a12346 t136.le) (nn 1071 t123.le t456.le)) (add_nonneg (nn 1794 t123.le t256.le) (add_nonneg (nn
    1528 t456.le t456.le) (nn 1282 t456.le t124.le)))) (add_nonneg (add_nonneg (nn 1806 t456.le t134.le)
    (add_nonneg (nn 77 t456.le t356.le) (nn 77 t456.le t135.le))) (add_nonneg (nn 1528 t456.le t145.le)
    (add_nonneg (nn 278 t456.le t246.le) (nn 77 t456.le t126.le))))) (add_nonneg (add_nonneg (add_nonneg (nn
    1260 t134.le t256.le) (zz (825) h.r1234)) (add_nonneg (zz (1260) h.r1235) (add_nonneg (zz (804) h.r1236)
    (zz (1260) h.r1246)))) (add_nonneg (add_nonneg (zz (180) h.r1345) (add_nonneg (zz (735) h.r1346) (zz
    (1605) h.r1456))) (add_nonneg (zz (1461) h.r2346) (add_nonneg (zz (180) h.r3456) (zz (-1260)
    h.r1245))))))))) (by ring1)

theorem casePPNPPPPPNPPPPPPPPN {x : Data F} (h : Feasible x)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t346 : 0 < -x.d34 + x.d36 - x.d46 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t136 : 0 < -x.d13 + x.d16 - x.d36 - 1)
    : False := by
  exact reject (plus (pp 151 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 24 (unitPos x).le
    h.p13.le) (add_nonneg (nn 8 (unitPos x).le h.p23.le) (nn 40 (unitPos x).le h.p34.le))) (add_nonneg (add_nonneg
    (nn 40 (unitPos x).le h.p46.le) (nn 40 (unitPos x).le t346.le)) (add_nonneg (nn 8 h.p16.le t234.le) (nn 8
    h.p16.le t346.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 8 h.p16.le t246.le) (nn 1 h.p16.le
    t126.le)) (add_nonneg (nn 4 h.p16.le t136.le) (nn 8 h.p26.le t136.le))) (add_nonneg (add_nonneg (nn 8
    h.p36.le t126.le) (nn 1 h.a16 t126.le)) (add_nonneg (nn 4 h.a16 t136.le) (zz (8) h.r1236)))))) (by ring1)

theorem casePPNPPPPPNPPPPPPN {x : Data F} (h : Feasible x)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t346 : 0 < -x.d34 + x.d36 - x.d46 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t256 : 0 < -x.d25 + x.d26 - x.d56 - 1)
    : False := by
  exact reject (plus (pp 71 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 8 (unitPos x).le
    h.p25.le) (add_nonneg (nn 8 (unitPos x).le h.p34.le) (nn 8 (unitPos x).le h.p45.le))) (add_nonneg (add_nonneg
    (nn 24 (unitPos x).le h.p56.le) (nn 8 (unitPos x).le t234.le)) (add_nonneg (nn 8 (unitPos x).le t345.le) (nn 8
    (unitPos x).le t246.le)))) (add_nonneg (add_nonneg (nn 16 (unitPos x).le t256.le) (add_nonneg (nn 1 h.p16.le
    t346.le) (nn 8 h.p26.le t356.le))) (add_nonneg (add_nonneg (nn 8 h.p36.le t256.le) (nn 8 h.p56.le
    t236.le)) (add_nonneg (nn 1 h.a16 t346.le) (zz (8) h.r2356)))))) (by ring1)

theorem casePPNPPPPPNPPN {x : Data F} (h : Feasible x)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t135 : 0 < -x.d13 + x.d15 - x.d35 - 1)
    : False := by
  exact reject (plus (pp 18 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 3 (unitPos x).le
    h.p13.le) (add_nonneg (nn 1 (unitPos x).le h.p23.le) (nn 5 (unitPos x).le h.p34.le))) (add_nonneg (nn 5
    (unitPos x).le h.p45.le) (add_nonneg (nn 5 (unitPos x).le t345.le) (nn 1 (unitPos x).le t125.le)))) (add_nonneg
    (add_nonneg (nn 4 (unitPos x).le t135.le) (add_nonneg (nn 1 h.p15.le t234.le) (nn 1 h.p15.le t345.le)))
    (add_nonneg (add_nonneg (nn 1 h.p15.le t245.le) (nn 1 h.p25.le t135.le)) (add_nonneg (nn 1 h.p35.le
    t125.le) (zz (1) h.r1235)))))) (by ring1)

theorem casePPNPPPPPNN {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t356 : 0 < -x.d35 + x.d36 - x.d56 - 1)
    : False := by
  exact reject (plus (pp 8 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 3
    (unitPos x).le h.p15.le) (add_nonneg (nn 12 (unitPos x).le h.p34.le) (nn 15 (unitPos x).le h.p45.le))) (add_nonneg
    (add_nonneg (nn 9 (unitPos x).le h.a1236) (nn 3 (unitPos x).le t123.le)) (add_nonneg (nn 3 (unitPos x).le t234.le)
    (nn 5 (unitPos x).le t345.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 3 (unitPos x).le t456.le) (nn 3
    (unitPos x).le t245.le)) (add_nonneg (nn 12 (unitPos x).le t356.le) (nn 3 h.p12.le t235.le))) (add_nonneg
    (add_nonneg (nn 2 h.p13.le h.p56.le) (nn 3 h.p15.le h.p23.le)) (add_nonneg (nn 1 h.p15.le t345.le) (nn 3
    h.p23.le h.p56.le))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 3 h.p23.le h.a1236) (nn 3
    h.p23.le t234.le)) (add_nonneg (nn 3 h.p23.le t345.le) (nn 3 h.p23.le t245.le))) (add_nonneg (add_nonneg
    (nn 3 h.p23.le t356.le) (nn 3 h.p25.le t123.le)) (add_nonneg (nn 2 h.p34.le h.p56.le) (nn 3 h.p35.le
    t456.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 2 h.p45.le h.p56.le) (nn 3 h.p45.le t356.le))
    (add_nonneg (nn 2 h.p56.le h.p56.le) (nn 2 h.p56.le h.a136))) (add_nonneg (add_nonneg (nn 2 h.p56.le
    t356.le) (nn 1 h.a156 t345.le)) (add_nonneg (zz (3) h.r1235) (zz (3) h.r3456))))))) (by ring1)

theorem casePPNPPPPNPPPPNPPPPPPN {x : Data F} (h : Feasible x)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t145 : 0 < -x.d14 + x.d15 - x.d45 - 1)
    (t146 : 0 < x.d14 - x.d16 + x.d46 - 1)
    (t156 : 0 < -x.d15 + x.d16 - x.d56 - 1)
    : False := by
  exact reject (plus (pp 31 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 1 h.p16.le t456.le)
    (nn 1 h.p16.le t145.le)) (add_nonneg (nn 1 h.p16.le t146.le) (nn 1 h.p16.le t156.le))) (add_nonneg
    (add_nonneg (nn 1 h.a16 t456.le) (nn 1 h.a16 t145.le)) (add_nonneg (nn 1 h.a16 t146.le) (nn 1 h.a16
    t156.le))))) (by ring1)

theorem casePPNPPPPNPPPPNPN {x : Data F} (h : Feasible x)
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

theorem casePPNPPPPNNPPPPPP {x : Data F} (h : Feasible x)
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
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    : False := by
  exact reject (plus (pp 15605 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 10308 (unitPos x).le h.p16.le) (nn 14034 (unitPos x).le h.a12356)) (add_nonneg (nn
    15308 (unitPos x).le t245.le) (add_nonneg (nn 12172 (unitPos x).le t346.le) (nn 10956 (unitPos x).le t145.le))))
    (add_nonneg (add_nonneg (nn 9504 (unitPos x).le t246.le) (add_nonneg (nn 864 h.p12.le h.p12.le) (nn 50
    h.p12.le h.p13.le))) (add_nonneg (nn 996 h.p12.le h.p14.le) (add_nonneg (nn 864 h.p12.le h.p23.le) (nn
    8446 h.p12.le h.p34.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 1910 h.p12.le h.p45.le) (add_nonneg
    (nn 1910 h.p12.le h.p56.le) (nn 864 h.p12.le h.a1236))) (add_nonneg (nn 1702 h.p12.le t234.le)
    (add_nonneg (nn 914 h.p12.le t235.le) (nn 914 h.p12.le t245.le)))) (add_nonneg (add_nonneg (nn 3702
    h.p12.le t346.le) (add_nonneg (nn 2788 h.p12.le t246.le) (nn 50 h.p13.le h.a12356))) (add_nonneg (nn
    1046 h.p13.le t456.le) (add_nonneg (nn 1046 h.p13.le t245.le) (nn 1046 h.p13.le t246.le))))))
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 996 h.p14.le h.a12356) (nn 1878 h.p14.le t345.le))
    (add_nonneg (nn 2604 h.p14.le t245.le) (add_nonneg (nn 3066 h.p15.le h.p56.le) (nn 882 h.p15.le
    t234.le)))) (add_nonneg (add_nonneg (nn 4482 h.p15.le t456.le) (add_nonneg (nn 3834 h.p16.le h.p23.le)
    (nn 996 h.p16.le h.p34.le))) (add_nonneg (nn 4482 h.p16.le h.p45.le) (add_nonneg (nn 996 h.p16.le
    t345.le) (nn 5909 h.p23.le h.p34.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 2616 h.p23.le h.a12356)
    (add_nonneg (nn 2616 h.p23.le t234.le) (nn 914 h.p23.le t346.le))) (add_nonneg (nn 1878 h.p23.le
    t145.le) (add_nonneg (nn 2788 h.p23.le t246.le) (nn 1623 h.p24.le h.p34.le)))) (add_nonneg (add_nonneg
    (nn 172 h.p24.le h.a12356) (add_nonneg (nn 1816 h.p24.le t346.le) (nn 2604 h.p24.le t145.le)))
    (add_nonneg (nn 2788 h.p26.le t123.le) (add_nonneg (nn 5909 h.p34.le h.p34.le) (nn 7532 h.p34.le
    h.p45.le))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 7532 h.p34.le h.p56.le)
    (nn 7360 h.p34.le h.a12356)) (add_nonneg (nn 1674 h.p34.le t345.le) (add_nonneg (nn 1866 h.p34.le
    t245.le) (nn 3934 h.p34.le t346.le)))) (add_nonneg (add_nonneg (nn 3020 h.p34.le t356.le) (add_nonneg
    (nn 1878 h.p34.le t145.le) (nn 1401 h.p35.le t234.le))) (add_nonneg (nn 1910 h.p35.le t245.le)
    (add_nonneg (nn 3726 h.p35.le t246.le) (nn 972 h.p36.le t245.le))))) (add_nonneg (add_nonneg (add_nonneg
    (nn 4482 h.p45.le h.a12356) (add_nonneg (nn 1419 h.p45.le t234.le) (nn 1416 h.p45.le t235.le)))
    (add_nonneg (nn 2400 h.p45.le t245.le) (add_nonneg (nn 4812 h.p45.le t346.le) (nn 4482 h.p45.le
    t145.le)))) (add_nonneg (add_nonneg (nn 972 h.p45.le t246.le) (add_nonneg (nn 1910 h.p46.le t456.le) (nn
    3066 h.p56.le h.p56.le))) (add_nonneg (nn 3066 h.p56.le h.a12356) (add_nonneg (nn 3066 h.p56.le t124.le)
    (nn 2894 h.p56.le t245.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 7548 h.p56.le
    t145.le) (add_nonneg (nn 996 h.a156 t346.le) (nn 832 h.a12356 t235.le))) (add_nonneg (nn 1910 h.a12356
    t356.le) (add_nonneg (nn 914 h.a123456 t346.le) (nn 1215 t234.le t345.le)))) (add_nonneg (add_nonneg (nn
    3992 t345.le t456.le) (add_nonneg (nn 972 t345.le t246.le) (nn 1910 t456.le t456.le))) (add_nonneg (nn
    1816 t456.le t235.le) (add_nonneg (nn 832 t124.le t235.le) (nn 50 t134.le t235.le))))) (add_nonneg
    (add_nonneg (add_nonneg (nn 832 t235.le t235.le) (add_nonneg (nn 832 t235.le t245.le) (nn 1910 t235.le
    t356.le))) (add_nonneg (nn 1816 t245.le t346.le) (add_nonneg (zz (3834) h.r1236) (zz (996) h.r1356))))
    (add_nonneg (add_nonneg (zz (3486) h.r1456) (add_nonneg (zz (972) h.r2346) (zz (1110) h.r3456)))
    (add_nonneg (zz (-996) h.r1235) (add_nonneg (zz (-3486) h.r1245) (zz (-4698) h.r2356))))))))) (by ring1)

theorem casePPNPPN {x : Data F} (h : Feasible x)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < -x.d13 + x.d14 - x.d34 - 1)
    : False := by
  exact reject (plus (pp 5 (unitPos x) h.p13)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 14
    (unitPos x).le h.p34.le) (nn 10 (unitPos x).le h.p45.le)) (add_nonneg (nn 10 (unitPos x).le h.p56.le) (add_nonneg
    (nn 10 (unitPos x).le h.a12356) (nn 12 (unitPos x).le t234.le)))) (add_nonneg (add_nonneg (nn 10 (unitPos x).le
    t345.le) (nn 6 (unitPos x).le t124.le)) (add_nonneg (nn 14 (unitPos x).le t134.le) (add_nonneg (nn 1 h.p12.le
    h.p13.le) (nn 1 h.p12.le h.p34.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 1 h.p12.le t234.le) (nn 1
    h.p13.le h.p46.le)) (add_nonneg (nn 1 h.p13.le h.a1246) (add_nonneg (nn 1 h.p14.le h.p23.le) (nn 1
    h.p14.le t124.le)))) (add_nonneg (add_nonneg (nn 1 h.p24.le t234.le) (add_nonneg (nn 1 h.p24.le t134.le)
    (nn 1 h.p36.le t124.le))) (add_nonneg (nn 1 h.a1236 t124.le) (add_nonneg (nn 1 t124.le t124.le) (zz (2)
    h.r1234))))))) (by ring1)

theorem casePPNPN {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t124 : 0 < -x.d12 + x.d14 - x.d24 - 1)
    : False := by
  exact reject (plus (pp 1 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (nn 3 (unitPos x).le h.p23.le)
    (add_nonneg (nn 2 (unitPos x).le h.p34.le) (nn 1 (unitPos x).le h.p45.le))) (add_nonneg (nn 1 (unitPos x).le
    h.p56.le) (add_nonneg (nn 1 (unitPos x).le h.a12356) (nn 1 (unitPos x).le t123.le)))) (add_nonneg (add_nonneg
    (nn 1 (unitPos x).le t345.le) (add_nonneg (nn 1 (unitPos x).le t124.le) (nn 1 h.p12.le t234.le))) (add_nonneg
    (nn 1 h.p23.le t124.le) (add_nonneg (nn 1 h.p24.le t123.le) (zz (1) h.r1234)))))) (by ring1)

theorem casePNPPPPNPPPPPPPPPPPPN {x : Data F} (h : Feasible x)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t136 : 0 < x.d13 - x.d16 + x.d36 - 1)
    (t156 : 0 < -x.d15 + x.d16 - x.d56 - 1)
    : False := by
  exact reject (plus (pp 4 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 1 (unitPos x).le
    h.p15.le) (nn 1 (unitPos x).le h.p35.le)) (add_nonneg (nn 3 (unitPos x).le h.p56.le) (nn 1 (unitPos x).le t136.le)))
    (add_nonneg (add_nonneg (nn 2 (unitPos x).le t156.le) (nn 1 h.p16.le t356.le)) (add_nonneg (nn 1 h.p36.le
    t156.le) (add_nonneg (nn 1 h.p56.le t136.le) (zz (1) h.r1356)))))) (by ring1)

theorem casePNPPPPNPPPPPPPPPN {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t235 : 0 < -x.d23 + x.d25 - x.d35 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < -x.d12 + x.d16 - x.d26 - 1)
    : False := by
  exact reject (plus (pp 71 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 8 (unitPos x).le
    h.p12.le) (add_nonneg (nn 16 (unitPos x).le h.p23.le) (nn 16 (unitPos x).le h.p35.le))) (add_nonneg (add_nonneg
    (nn 8 (unitPos x).le h.p56.le) (nn 8 (unitPos x).le t126.le)) (add_nonneg (nn 8 h.p12.le t256.le) (nn 1 h.p16.le
    t123.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 3 h.p16.le t235.le) (nn 1 h.p16.le t135.le))
    (add_nonneg (nn 8 h.p25.le t126.le) (nn 8 h.p26.le t125.le))) (add_nonneg (add_nonneg (nn 1 h.a16
    t123.le) (nn 3 h.a16 t235.le)) (add_nonneg (nn 1 h.a16 t135.le) (zz (8) h.r1256)))))) (by ring1)

theorem casePNPPPPNPPPPPPNPPPPPN {x : Data F} (h : Feasible x)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t146 : 0 < x.d14 - x.d16 + x.d46 - 1)
    (t156 : 0 < -x.d15 + x.d16 - x.d56 - 1)
    : False := by
  exact reject (plus (pp 4 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 1 (unitPos x).le
    h.p15.le) (nn 1 (unitPos x).le h.p45.le)) (add_nonneg (nn 3 (unitPos x).le h.p56.le) (nn 1 (unitPos x).le t146.le)))
    (add_nonneg (add_nonneg (nn 2 (unitPos x).le t156.le) (nn 1 h.p16.le t456.le)) (add_nonneg (nn 1 h.p46.le
    t156.le) (add_nonneg (nn 1 h.p56.le t146.le) (zz (1) h.r1456)))))) (by ring1)

theorem casePNPPPPNPPPPPPNPPN {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t236 : 0 < -x.d23 + x.d26 - x.d36 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t126 : 0 < -x.d12 + x.d16 - x.d26 - 1)
    : False := by
  exact reject (plus (pp 12 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 1
    (unitPos x).le h.p12.le) (nn 4 (unitPos x).le h.p23.le)) (add_nonneg (nn 2 (unitPos x).le h.p34.le) (nn 2 (unitPos x).le
    h.p36.le))) (add_nonneg (add_nonneg (nn 1 (unitPos x).le h.p46.le) (nn 1 (unitPos x).le t123.le)) (add_nonneg
    (nn 3 (unitPos x).le t234.le) (nn 1 (unitPos x).le t134.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 2
    (unitPos x).le t236.le) (nn 1 (unitPos x).le t126.le)) (add_nonneg (nn 1 h.p12.le t246.le) (nn 1 h.p24.le
    t126.le))) (add_nonneg (add_nonneg (nn 1 h.p26.le t123.le) (nn 1 h.p26.le t234.le)) (add_nonneg (nn 1
    h.p26.le t134.le) (zz (1) h.r1246)))))) (by ring1)

theorem casePNPPPPNPPPPN {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t135 : 0 < -x.d13 + x.d15 - x.d35 - 1)
    : False := by
  exact reject (plus (pp 10 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (nn 17 (unitPos x).le
    h.p23.le) (add_nonneg (nn 14 (unitPos x).le h.p34.le) (nn 14 (unitPos x).le h.p45.le))) (add_nonneg (add_nonneg
    (nn 8 (unitPos x).le h.p56.le) (nn 8 (unitPos x).le h.a12456)) (add_nonneg (nn 14 (unitPos x).le t234.le) (nn 3
    (unitPos x).le t134.le)))) (add_nonneg (add_nonneg (nn 3 (unitPos x).le t135.le) (add_nonneg (nn 3 h.p13.le
    t245.le) (nn 3 h.p24.le t135.le))) (add_nonneg (add_nonneg (nn 3 h.p25.le t134.le) (nn 3 h.p45.le
    t123.le)) (add_nonneg (zz (3) h.r1245) (zz (3) h.r2345)))))) (by ring1)

theorem casePNPPPPNN {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < -x.d23 + x.d25 - x.d35 - 1)
    (t245 : 0 < -x.d24 + x.d25 - x.d45 - 1)
    : False := by
  exact reject (plus (pp 1343 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (nn 832 (unitPos x).le h.p13.le) (add_nonneg (nn 2048 (unitPos x).le h.p23.le) (nn 1536 (unitPos x).le h.p56.le)))
    (add_nonneg (nn 1536 (unitPos x).le h.a1256) (add_nonneg (nn 2016 (unitPos x).le t234.le) (nn 3040 (unitPos x).le
    t345.le)))) (add_nonneg (add_nonneg (nn 2240 (unitPos x).le t245.le) (add_nonneg (nn 192 h.p12.le h.p15.le)
    (nn 80 h.p13.le h.p23.le))) (add_nonneg (nn 512 h.p13.le h.p45.le) (add_nonneg (nn 80 h.p13.le t235.le)
    (nn 24 h.p14.le h.p16.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 112 h.p14.le h.p23.le) (add_nonneg
    (nn 192 h.p14.le h.p56.le) (nn 32 h.p14.le t234.le))) (add_nonneg (nn 32 h.p14.le t345.le) (add_nonneg
    (nn 80 h.p14.le t235.le) (nn 32 h.p14.le t245.le)))) (add_nonneg (add_nonneg (nn 672 h.p15.le h.p34.le)
    (add_nonneg (nn 192 h.p15.le h.a1256) (nn 480 h.p15.le t234.le))) (add_nonneg (add_nonneg (nn 192
    h.p15.le t456.le) (nn 192 h.p15.le t245.le)) (add_nonneg (nn 3 h.p16.le h.p16.le) (nn 216 h.p16.le
    h.p45.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 24 h.p16.le h.p56.le) (add_nonneg (nn
    3 h.p16.le h.a16) (nn 24 h.p16.le h.a146))) (add_nonneg (nn 80 h.p23.le h.p35.le) (add_nonneg (nn 112
    h.p23.le h.p45.le) (nn 80 h.p23.le t345.le)))) (add_nonneg (add_nonneg (nn 32 h.p25.le t345.le)
    (add_nonneg (nn 400 h.p25.le t134.le) (nn 80 h.p34.le t234.le))) (add_nonneg (add_nonneg (nn 80 h.p34.le
    t345.le) (nn 80 h.p34.le t245.le)) (add_nonneg (nn 32 h.p35.le h.p45.le) (nn 480 h.p35.le h.p46.le)))))
    (add_nonneg (add_nonneg (add_nonneg (nn 480 h.p35.le h.a1256) (add_nonneg (nn 480 h.p35.le t456.le) (nn
    80 h.p35.le t134.le))) (add_nonneg (nn 512 h.p35.le t245.le) (add_nonneg (nn 32 h.p45.le h.p56.le) (nn
    32 h.p45.le h.a1256)))) (add_nonneg (add_nonneg (nn 320 h.p45.le t123.le) (add_nonneg (nn 24 h.a16
    t456.le) (zz (288) h.r1245))) (add_nonneg (add_nonneg (zz (192) h.r1345) (zz (192) h.r1456)) (add_nonneg
    (zz (512) h.r2345) (zz (-480) h.r1235)))))))) (by ring1)

theorem casePNPPPNNPPPPPPN {x : Data F} (h : Feasible x)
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
    (t236 : 0 < -x.d23 + x.d26 - x.d36 - 1)
    : False := by
  exact reject (plus (pp 2421041 (unitPos x) h.p23)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 2121921 (unitPos x).le h.p56.le) (nn 946371 (unitPos x).le h.a12456)) (add_nonneg
    (nn 991674 (unitPos x).le t134.le) (add_nonneg (nn 990051 (unitPos x).le t135.le) (nn 899835 (unitPos x).le
    t236.le)))) (add_nonneg (add_nonneg (nn 226224 h.p12.le h.p12.le) (add_nonneg (nn 174252 h.p12.le
    h.p13.le) (nn 39936 h.p12.le h.p16.le))) (add_nonneg (nn 572709 h.p12.le h.p23.le) (add_nonneg (nn
    754636 h.p12.le h.p34.le) (nn 386421 h.p12.le h.a12456))))) (add_nonneg (add_nonneg (add_nonneg (nn
    160197 h.p12.le t124.le) (add_nonneg (nn 362844 h.p12.le t235.le) (nn 87771 h.p12.le t356.le)))
    (add_nonneg (nn 360540 h.p13.le h.p35.le) (add_nonneg (nn 39936 h.p13.le h.p36.le) (nn 363447 h.p13.le
    h.p56.le)))) (add_nonneg (add_nonneg (nn 316581 h.p13.le t456.le) (add_nonneg (nn 160197 h.p13.le
    t134.le) (nn 459057 h.p13.le t235.le))) (add_nonneg (nn 39936 h.p13.le t236.le) (add_nonneg (nn 53991
    h.p14.le h.p23.le) (nn 14055 h.p15.le h.a12456)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn
    279552 h.p16.le h.p45.le) (add_nonneg (nn 39936 h.p16.le h.p46.le) (nn 39936 h.p16.le h.a1246)))
    (add_nonneg (nn 346485 h.p23.le h.p23.le) (add_nonneg (nn 335554 h.p23.le h.p34.le) (nn 38805 h.p23.le
    t234.le)))) (add_nonneg (add_nonneg (nn 444300 h.p23.le t235.le) (add_nonneg (nn 81456 h.p23.le t245.le)
    (nn 323217 h.p23.le t346.le))) (add_nonneg (nn 196332 h.p23.le t135.le) (add_nonneg (nn 341934 h.p24.le
    h.a12456) (nn 584163 h.p24.le t456.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 122328 h.p24.le
    t134.le) (add_nonneg (nn 429705 h.p24.le t135.le) (nn 365091 h.p25.le h.p34.le))) (add_nonneg (nn 4551
    h.p25.le h.a12456) (add_nonneg (nn 8253 h.p25.le t456.le) (nn 377601 h.p25.le t134.le)))) (add_nonneg
    (add_nonneg (nn 39936 h.p26.le t134.le) (add_nonneg (nn 389545 h.p34.le h.p34.le) (nn 195325 h.p34.le
    h.p45.le))) (add_nonneg (nn 194220 h.p34.le h.p46.le) (add_nonneg (nn 563323 h.p34.le h.p56.le) (nn
    354160 h.p34.le h.a12456))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 349300
    h.p34.le t234.le) (add_nonneg (nn 346485 h.p34.le t345.le) (nn 434565 h.p34.le t124.le))) (add_nonneg
    (nn 364341 h.p34.le t134.le) (add_nonneg (nn 47835 h.p34.le t346.le) (nn 275382 h.p34.le t236.le))))
    (add_nonneg (add_nonneg (nn 14055 h.p35.le t456.le) (add_nonneg (nn 260946 h.p45.le h.a12456) (nn 342108
    h.p45.le t456.le))) (add_nonneg (nn 52104 h.p45.le t134.le) (add_nonneg (nn 544581 h.p45.le t236.le) (nn
    2907 h.p46.le h.p56.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 348717 h.p46.le t245.le) (add_nonneg
    (nn 279552 h.p46.le t135.le) (nn 2907 h.p56.le h.a12456))) (add_nonneg (nn 349392 h.p56.le t124.le)
    (add_nonneg (nn 628944 h.p56.le t134.le) (nn 87771 h.p56.le t235.le)))) (add_nonneg (add_nonneg (nn
    87771 h.p56.le t245.le) (add_nonneg (nn 87771 h.p56.le t356.le) (nn 191313 h.a1246 t235.le)))
    (add_nonneg (nn 3702 h.a1256 t456.le) (add_nonneg (nn 131904 h.a1456 t234.le) (nn 37029 h.a1456
    t456.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 87771 h.a12456 t346.le) (add_nonneg
    (nn 44133 h.a123456 t456.le) (nn 14055 h.a123456 t135.le))) (add_nonneg (nn 401178 t123.le t234.le)
    (add_nonneg (nn 16359 t123.le t245.le) (nn 191313 t234.le t234.le)))) (add_nonneg (add_nonneg (nn 346485
    t234.le t235.le) (add_nonneg (nn 323217 t234.le t346.le) (nn 84462 t234.le t135.le))) (add_nonneg (nn
    98517 t345.le t134.le) (add_nonneg (nn 37029 t456.le t134.le) (nn 160197 t124.le t134.le)))))
    (add_nonneg (add_nonneg (add_nonneg (nn 150621 t124.le t245.le) (add_nonneg (nn 160197 t134.le t134.le)
    (zz (185895) h.r1234))) (add_nonneg (zz (98517) h.r1345) (add_nonneg (zz (279552) h.r1456) (zz (235446)
    h.r2346)))) (add_nonneg (add_nonneg (zz (544581) h.r2456) (add_nonneg (zz (-97815) h.r1235) (zz
    (-528222) h.r1245))) (add_nonneg (zz (-39936) h.r1246) (add_nonneg (zz (-358995) h.r2345) (zz (-456810)
    h.r3456))))))))) (by ring1)

theorem casePNPNPPPPPN {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < -x.d35 + x.d36 - x.d56 - 1)
    : False := by
  exact reject (plus (pp 559 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (nn 336 (unitPos x).le h.p15.le) (add_nonneg (nn 280 (unitPos x).le h.p45.le) (nn 896 (unitPos x).le h.p56.le)))
    (add_nonneg (nn 784 (unitPos x).le h.a1246) (add_nonneg (nn 1568 (unitPos x).le t234.le) (nn 168 (unitPos x).le
    t356.le)))) (add_nonneg (add_nonneg (nn 56 h.p12.le h.p12.le) (add_nonneg (nn 56 h.p12.le h.p23.le) (nn
    56 h.p12.le h.p34.le))) (add_nonneg (add_nonneg (nn 168 h.p12.le h.p45.le) (nn 56 h.p12.le h.p46.le))
    (add_nonneg (nn 64 h.p12.le t456.le) (nn 56 h.p12.le t245.le))))) (add_nonneg (add_nonneg (add_nonneg
    (nn 56 h.p13.le h.a1246) (add_nonneg (nn 112 h.p13.le t234.le) (nn 112 h.p13.le t345.le))) (add_nonneg
    (nn 112 h.p13.le t235.le) (add_nonneg (nn 112 h.p15.le h.p23.le) (nn 112 h.p15.le h.p24.le))))
    (add_nonneg (add_nonneg (nn 112 h.p15.le h.p34.le) (add_nonneg (nn 42 h.p16.le t134.le) (nn 49 h.p16.le
    t235.le))) (add_nonneg (add_nonneg (nn 224 h.p24.le h.p56.le) (nn 56 h.p24.le t235.le)) (add_nonneg (nn
    56 h.p24.le t356.le) (nn 168 h.p25.le h.a1246)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn
    224 h.p25.le t123.le) (add_nonneg (nn 224 h.p25.le t234.le) (nn 224 h.p25.le t134.le))) (add_nonneg (nn
    168 h.p26.le h.p45.le) (add_nonneg (nn 64 h.p26.le t456.le) (nn 56 h.p34.le h.a126)))) (add_nonneg
    (add_nonneg (nn 112 h.p35.le t234.le) (add_nonneg (nn 112 h.p35.le t345.le) (nn 112 h.p35.le t235.le)))
    (add_nonneg (add_nonneg (nn 112 h.p56.le t345.le) (nn 112 h.p56.le t235.le)) (add_nonneg (nn 42 h.a16
    t134.le) (nn 49 h.a16 t235.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 48 h.a126 t345.le)
    (add_nonneg (nn 64 h.a126 t346.le) (nn 64 h.a126 t356.le))) (add_nonneg (add_nonneg (nn 112 h.a146
    t235.le) (nn 56 h.a1246 t123.le)) (add_nonneg (nn 112 t245.le t356.le) (zz (112) h.r1235)))) (add_nonneg
    (add_nonneg (zz (112) h.r1245) (add_nonneg (zz (112) h.r1345) (zz (112) h.r2356))) (add_nonneg
    (add_nonneg (zz (56) h.r2456) (zz (112) h.r3456)) (add_nonneg (zz (-112) h.r1234) (zz (-168)
    h.r2346)))))))) (by ring1)

theorem casePNPNPPNPPNPPPNN {x : Data F} (h : Feasible x)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < -x.d23 + x.d25 - x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < -x.d35 + x.d36 - x.d56 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t246 : 0 < -x.d24 + x.d26 - x.d46 - 1)
    : False := by
  exact reject (plus (pp 28 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (nn 28 (unitPos x).le h.p13.le) (add_nonneg (nn 2 (unitPos x).le h.p15.le) (nn 51 (unitPos x).le h.p23.le)))
    (add_nonneg (add_nonneg (nn 15 (unitPos x).le h.p45.le) (nn 49 (unitPos x).le h.p56.le)) (add_nonneg (nn 40
    (unitPos x).le h.a126) (nn 4 (unitPos x).le t456.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 49 (unitPos x).le
    t235.le) (nn 29 (unitPos x).le t245.le)) (add_nonneg (nn 29 (unitPos x).le t346.le) (nn 37 (unitPos x).le t356.le)))
    (add_nonneg (add_nonneg (nn 41 (unitPos x).le t246.le) (nn 2 h.p12.le h.p12.le)) (add_nonneg (nn 3 h.p12.le
    h.p14.le) (nn 3 h.p12.le h.p23.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 2 h.p12.le h.p45.le)
    (add_nonneg (nn 2 h.p12.le h.p56.le) (nn 2 h.p12.le h.a126))) (add_nonneg (add_nonneg (nn 2 h.p12.le
    t234.le) (nn 2 h.p12.le t456.le)) (add_nonneg (nn 1 h.p12.le t235.le) (nn 2 h.p12.le t246.le))))
    (add_nonneg (add_nonneg (add_nonneg (nn 3 h.p13.le h.p23.le) (nn 3 h.p13.le h.p34.le)) (add_nonneg (nn
    12 h.p13.le h.p45.le) (nn 3 h.p13.le t234.le))) (add_nonneg (add_nonneg (nn 3 h.p14.le h.p56.le) (nn 3
    h.p14.le h.a126)) (add_nonneg (nn 3 h.p14.le t456.le) (nn 11 h.p14.le t235.le)))))) (add_nonneg
    (add_nonneg (add_nonneg (add_nonneg (nn 3 h.p14.le t245.le) (add_nonneg (nn 3 h.p14.le t246.le) (nn 11
    h.p15.le h.p34.le))) (add_nonneg (add_nonneg (nn 1 h.p23.le h.p23.le) (nn 2 h.p23.le h.p34.le))
    (add_nonneg (nn 1 h.p23.le h.p45.le) (nn 1 h.p23.le t234.le)))) (add_nonneg (add_nonneg (add_nonneg (nn
    1 h.p23.le t456.le) (nn 9 h.p23.le t145.le)) (add_nonneg (nn 1 h.p24.le h.p56.le) (nn 1 h.p24.le
    t235.le))) (add_nonneg (add_nonneg (nn 1 h.p25.le h.a126) (nn 8 h.p25.le t134.le)) (add_nonneg (nn 1
    h.p25.le t246.le) (nn 1 h.p26.le t345.le))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 1
    h.p34.le h.p35.le) (nn 8 h.p34.le h.p56.le)) (add_nonneg (nn 1 h.p34.le t235.le) (nn 9 h.p35.le
    h.p45.le))) (add_nonneg (add_nonneg (nn 8 h.p35.le h.a1246) (nn 9 h.p45.le h.p56.le)) (add_nonneg (nn 9
    h.p45.le t356.le) (nn 1 h.a136 t245.le)))) (add_nonneg (add_nonneg (add_nonneg (zz (11) h.r1345) (zz (9)
    h.r2345)) (add_nonneg (zz (1) h.r2346) (zz (1) h.r2456))) (add_nonneg (add_nonneg (zz (8) h.r3456) (zz
    (-2) h.r1234)) (add_nonneg (zz (-9) h.r1235) (zz (-1) h.r2356)))))))) (by ring1)

theorem casePNPNPNPPN {x : Data F} (h : Feasible x)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t134 : 0 < -x.d13 + x.d14 - x.d34 - 1)
    (t346 : 0 < -x.d34 + x.d36 - x.d46 - 1)
    : False := by
  exact reject (plus (pp 5 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 8
    (unitPos x).le h.p13.le) (nn 6 (unitPos x).le h.p23.le)) (add_nonneg (nn 14 (unitPos x).le h.p45.le) (add_nonneg (nn
    14 (unitPos x).le h.p56.le) (nn 4 (unitPos x).le h.a16)))) (add_nonneg (add_nonneg (nn 6 (unitPos x).le h.a1236) (nn
    14 (unitPos x).le t456.le)) (add_nonneg (nn 12 (unitPos x).le t134.le) (add_nonneg (nn 10 (unitPos x).le t346.le)
    (nn 4 h.p13.le h.p34.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 4 h.p14.le t346.le) (nn 4 h.p34.le
    h.p34.le)) (add_nonneg (nn 3 h.p34.le h.p45.le) (add_nonneg (nn 1 h.p34.le h.p46.le) (nn 3 h.p34.le
    h.p56.le)))) (add_nonneg (add_nonneg (nn 4 h.p34.le h.a16) (nn 3 h.p34.le t456.le)) (add_nonneg (nn 4
    h.p34.le t134.le) (add_nonneg (nn 4 h.p46.le t134.le) (zz (-4) h.r1346))))))) (by ring1)

theorem casePNPNPNNPPNPN {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < -x.d13 + x.d14 - x.d34 - 1)
    (t235 : 0 < -x.d23 + x.d25 - x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t356 : 0 < -x.d35 + x.d36 - x.d56 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t135 : 0 < -x.d13 + x.d15 - x.d35 - 1)
    : False := by
  exact reject (plus (pp 7379 (unitPos x) h.p56)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (nn 1870 (unitPos x).le h.a126) (nn 1600 (unitPos x).le h.a1246)) (add_nonneg (nn 8500 (unitPos x).le
    t123.le) (nn 8184 (unitPos x).le t345.le))) (add_nonneg (add_nonneg (nn 3090 (unitPos x).le t356.le) (nn 2298
    (unitPos x).le t135.le)) (add_nonneg (nn 232 h.p12.le h.p12.le) (nn 2080 h.p12.le h.p13.le)))) (add_nonneg
    (add_nonneg (add_nonneg (nn 923 h.p12.le h.p23.le) (nn 4408 h.p12.le h.p34.le)) (add_nonneg (nn 780
    h.p12.le h.p45.le) (nn 232 h.p12.le h.a1246))) (add_nonneg (add_nonneg (nn 232 h.p12.le t456.le) (nn 868
    h.p12.le t245.le)) (add_nonneg (nn 3037 h.p13.le h.p23.le) (add_nonneg (nn 1066 h.p13.le h.p34.le) (nn
    3610 h.p13.le h.p45.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 2312 h.p13.le h.p56.le)
    (nn 2080 h.p13.le h.a1246)) (add_nonneg (nn 2312 h.p13.le t456.le) (nn 691 h.p23.le h.p23.le)))
    (add_nonneg (add_nonneg (nn 4918 h.p23.le h.p34.le) (nn 906 h.p23.le h.p35.le)) (add_nonneg (nn 1290
    h.p23.le h.p45.le) (add_nonneg (nn 742 h.p23.le h.p56.le) (nn 564 h.p23.le h.a1256))))) (add_nonneg
    (add_nonneg (add_nonneg (nn 459 h.p23.le t234.le) (nn 3269 h.p23.le t134.le)) (add_nonneg (nn 304
    h.p24.le h.a1246) (nn 304 h.p24.le t456.le))) (add_nonneg (add_nonneg (nn 304 h.p24.le t245.le) (nn 964
    h.p24.le t356.le)) (add_nonneg (nn 1464 h.p24.le t135.le) (add_nonneg (nn 674 h.p25.le h.p56.le) (nn 780
    h.p25.le h.a1246))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 957 h.p25.le
    t124.le) (nn 906 h.p25.le t356.le)) (add_nonneg (nn 2256 h.p34.le h.p35.le) (nn 2488 h.p34.le
    h.p56.le))) (add_nonneg (add_nonneg (nn 780 h.p34.le h.a126) (nn 958 h.p34.le t235.le)) (add_nonneg (nn
    1298 h.p34.le t135.le) (nn 906 h.p35.le h.p35.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 1172
    h.p35.le h.p45.le) (nn 1090 h.p35.le h.a126)) (add_nonneg (nn 208 h.p35.le h.a1246) (nn 1805 h.p35.le
    t124.le))) (add_nonneg (add_nonneg (nn 906 h.p35.le t235.le) (nn 1404 h.p45.le h.p56.le)) (add_nonneg
    (nn 548 h.p45.le t235.le) (add_nonneg (nn 1404 h.p45.le t356.le) (nn 232 h.p45.le t125.le))))))
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 232 h.p46.le t135.le) (nn 1648 h.p56.le t234.le))
    (add_nonneg (nn 232 h.p56.le t456.le) (nn 780 h.p56.le t235.le))) (add_nonneg (add_nonneg (nn 232
    h.p56.le t125.le) (nn 232 h.a156 t456.le)) (add_nonneg (nn 184 h.a1236 t245.le) (add_nonneg (nn 380
    h.a1256 t234.le) (nn 232 t123.le t234.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 780 t456.le
    t235.le) (nn 507 t124.le t235.le)) (add_nonneg (zz (3776) h.r1234) (zz (1464) h.r1245))) (add_nonneg
    (add_nonneg (zz (1298) h.r1345) (zz (1338) h.r2345)) (add_nonneg (zz (1220) h.r3456) (add_nonneg (zz
    (-780) h.r2346) (zz (-1090) h.r2356))))))))) (by ring1)

theorem casePNNN {x : Data F} (h : Feasible x)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    : False := by
  exact reject (plus (pp 12 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 24
    (unitPos x).le h.p23.le) (add_nonneg (nn 24 (unitPos x).le h.p45.le) (nn 16 (unitPos x).le h.p56.le))) (add_nonneg
    (add_nonneg (nn 1 (unitPos x).le h.a126) (nn 9 (unitPos x).le h.a1246)) (add_nonneg (nn 32 (unitPos x).le t234.le)
    (nn 8 (unitPos x).le t345.le)))) (add_nonneg (add_nonneg (nn 16 (unitPos x).le t456.le) (add_nonneg (nn 1
    h.p12.le h.p12.le) (nn 1 h.p12.le h.p23.le))) (add_nonneg (add_nonneg (nn 9 h.p12.le h.p34.le) (nn 1
    h.p12.le h.p45.le)) (add_nonneg (nn 1 h.p12.le h.p56.le) (nn 1 h.p12.le h.a1246))))) (add_nonneg
    (add_nonneg (add_nonneg (nn 1 h.p12.le t234.le) (add_nonneg (nn 1 h.p14.le h.a1256) (nn 8 h.p23.le
    h.p34.le))) (add_nonneg (add_nonneg (nn 8 h.p24.le t345.le) (nn 8 h.p34.le h.p34.le)) (add_nonneg (nn 8
    h.p34.le h.p45.le) (nn 8 h.p34.le h.p56.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 8 h.p34.le
    h.a1256) (nn 8 h.p34.le t234.le)) (add_nonneg (nn 1 h.p45.le h.a126) (nn 8 h.p45.le t234.le)))
    (add_nonneg (add_nonneg (nn 1 h.p56.le h.a1246) (nn 1 h.a146 h.a1256)) (add_nonneg (zz (-8) h.r2345) (zz
    (-1) h.r2456))))))) (by ring1)

theorem caseNPPPPPPPPN {x : Data F} (h : Feasible x)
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

theorem caseNPPPPN {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < -x.d13 + x.d14 - x.d34 - 1)
    : False := by
  exact reject (plus (pp 31 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 1 h.p16.le t123.le)
    (nn 1 h.p16.le t234.le)) (add_nonneg (nn 1 h.p16.le t124.le) (nn 1 h.p16.le t134.le))) (add_nonneg
    (add_nonneg (nn 1 h.a16 t123.le) (nn 1 h.a16 t234.le)) (add_nonneg (nn 1 h.a16 t124.le) (nn 1 h.a16
    t134.le))))) (by ring1)

theorem caseNPPPNPPPPPPPPPPPPN {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t136 : 0 < -x.d13 + x.d16 - x.d36 - 1)
    : False := by
  exact reject (plus (pp 31 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 1 h.p16.le t123.le)
    (nn 1 h.p16.le t236.le)) (add_nonneg (nn 1 h.p16.le t126.le) (nn 1 h.p16.le t136.le))) (add_nonneg
    (add_nonneg (nn 1 h.a16 t123.le) (nn 1 h.a16 t236.le)) (add_nonneg (nn 1 h.a16 t126.le) (nn 1 h.a16
    t136.le))))) (by ring1)

theorem caseNPPPNPPPPPPPPPN {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t246 : 0 < -x.d24 + x.d26 - x.d46 - 1)
    : False := by
  exact reject (plus (pp 7 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 10
    (unitPos x).le h.p24.le) (nn 1 (unitPos x).le h.p35.le)) (add_nonneg (nn 8 (unitPos x).le h.p45.le) (nn 2 (unitPos x).le
    h.p46.le))) (add_nonneg (add_nonneg (nn 8 (unitPos x).le h.p56.le) (nn 8 (unitPos x).le h.a13456)) (add_nonneg
    (nn 8 (unitPos x).le t123.le) (add_nonneg (nn 1 (unitPos x).le t245.le) (nn 9 (unitPos x).le t346.le)))))
    (add_nonneg (add_nonneg (add_nonneg (nn 1 (unitPos x).le t356.le) (nn 9 (unitPos x).le t236.le)) (add_nonneg (nn
    11 (unitPos x).le t246.le) (nn 1 h.p24.le t356.le))) (add_nonneg (add_nonneg (nn 1 h.p26.le t345.le) (nn 1
    h.p35.le t246.le)) (add_nonneg (nn 1 h.p46.le t235.le) (add_nonneg (zz (1) h.r2346) (zz (1)
    h.r2456))))))) (by ring1)

theorem caseNPPPNPPPPPNPPPPPPPPN {x : Data F} (h : Feasible x)
    (t125 : 0 < -x.d12 + x.d15 - x.d25 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t156 : 0 < -x.d15 + x.d16 - x.d56 - 1)
    : False := by
  exact reject (plus (pp 31 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 1 h.p16.le t125.le)
    (nn 1 h.p16.le t256.le)) (add_nonneg (nn 1 h.p16.le t126.le) (nn 1 h.p16.le t156.le))) (add_nonneg
    (add_nonneg (nn 1 h.a16 t125.le) (nn 1 h.a16 t256.le)) (add_nonneg (nn 1 h.a16 t126.le) (nn 1 h.a16
    t156.le))))) (by ring1)

theorem caseNPPPNPPPPPNPPPPN {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t256 : 0 < -x.d25 + x.d26 - x.d56 - 1)
    : False := by
  exact reject (plus (pp 3 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 1 (unitPos x).le
    h.p12.le) (add_nonneg (nn 2 (unitPos x).le h.p25.le) (nn 1 (unitPos x).le h.p34.le))) (add_nonneg (add_nonneg
    (nn 1 (unitPos x).le h.p45.le) (nn 4 (unitPos x).le h.p56.le)) (add_nonneg (nn 1 (unitPos x).le h.a13456) (nn 1
    (unitPos x).le t123.le)))) (add_nonneg (add_nonneg (nn 1 (unitPos x).le t356.le) (add_nonneg (nn 2 (unitPos x).le
    t236.le) (nn 3 (unitPos x).le t256.le))) (add_nonneg (add_nonneg (nn 1 h.p26.le t356.le) (nn 1 h.p36.le
    t256.le)) (add_nonneg (nn 1 h.p56.le t236.le) (zz (1) h.r2356)))))) (by ring1)

theorem caseNPPPNPPPPPNN {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t125 : 0 < -x.d12 + x.d15 - x.d25 - 1)
    (t135 : 0 < -x.d13 + x.d15 - x.d35 - 1)
    : False := by
  exact reject (plus (pp 47 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 48
    (unitPos x).le h.p23.le) (nn 36 (unitPos x).le h.p34.le)) (add_nonneg (nn 28 (unitPos x).le h.p45.le) (add_nonneg
    (nn 30 (unitPos x).le h.p56.le) (nn 30 (unitPos x).le h.a156)))) (add_nonneg (add_nonneg (nn 48 (unitPos x).le
    t123.le) (nn 18 (unitPos x).le t134.le)) (add_nonneg (nn 48 (unitPos x).le t135.le) (add_nonneg (nn 5 h.p12.le
    h.p34.le) (nn 5 h.p12.le h.p45.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 13 h.p13.le t345.le) (nn
    5 h.p23.le h.p45.le)) (add_nonneg (nn 5 h.p25.le h.p34.le) (add_nonneg (nn 5 h.p34.le t125.le) (nn 13
    h.p34.le t135.le)))) (add_nonneg (add_nonneg (nn 5 h.p35.le h.p45.le) (add_nonneg (nn 5 h.p35.le
    h.p56.le) (nn 5 h.p35.le h.a1456))) (add_nonneg (nn 13 h.p35.le t134.le) (add_nonneg (nn 5 h.p45.le
    t123.le) (zz (18) h.r1345))))))) (by ring1)

theorem caseNPPNPPPPP {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    : False := by
  exact reject (plus (pp 1 (unitPos x) h.p16)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (nn 8 (unitPos x).le h.p23.le) (nn 12 (unitPos x).le h.p45.le)) (add_nonneg (nn 12 (unitPos x).le h.p56.le) (nn 8
    (unitPos x).le h.a1346))) (add_nonneg (add_nonneg (nn 12 (unitPos x).le t123.le) (nn 1 (unitPos x).le t234.le))
    (add_nonneg (nn 12 (unitPos x).le t456.le) (add_nonneg (nn 4 (unitPos x).le t124.le) (nn 2 (unitPos x).le
    t346.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 3 h.p12.le h.p12.le) (nn 2 h.p12.le h.p23.le))
    (add_nonneg (nn 3 h.p12.le h.p24.le) (nn 3 h.p12.le h.p45.le))) (add_nonneg (add_nonneg (nn 3 h.p12.le
    h.p56.le) (nn 3 h.p12.le h.a1346)) (add_nonneg (nn 3 h.p12.le t123.le) (add_nonneg (nn 3 h.p12.le
    t456.le) (nn 2 h.p12.le t346.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 2 h.p16.le
    h.p34.le) (nn 1 h.p23.le h.p23.le)) (add_nonneg (nn 1 h.p23.le h.p24.le) (nn 1 h.p23.le h.p34.le)))
    (add_nonneg (add_nonneg (nn 2 h.p23.le h.p45.le) (nn 2 h.p23.le h.p56.le)) (add_nonneg (nn 1 h.p23.le
    t123.le) (add_nonneg (nn 2 h.p23.le t456.le) (nn 2 h.p23.le t124.le))))) (add_nonneg (add_nonneg
    (add_nonneg (nn 2 h.p24.le h.a1346) (nn 3 h.p24.le t123.le)) (add_nonneg (nn 2 h.p24.le t346.le)
    (add_nonneg (nn 1 h.p34.le t123.le) (nn 1 h.p36.le t234.le)))) (add_nonneg (add_nonneg (nn 2 h.p36.le
    t124.le) (nn 2 h.p46.le t123.le)) (add_nonneg (nn 1 h.a136 t234.le) (add_nonneg (zz (2) h.r1346) (zz
    (-2) h.r1234)))))))) (by ring1)

theorem caseNPPNNPPPPNPPPPPP {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t124 : 0 < -x.d12 + x.d14 - x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < -x.d35 + x.d36 - x.d56 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    : False := by
  exact reject (plus (pp 333 (unitPos x) h.p56)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (nn 1572 (unitPos x).le h.a1346) (nn 2044 (unitPos x).le t234.le)) (add_nonneg (nn 334 (unitPos x).le
    t345.le) (nn 618 (unitPos x).le t456.le))) (add_nonneg (add_nonneg (nn 1506 (unitPos x).le t124.le) (nn 284
    (unitPos x).le t134.le)) (add_nonneg (nn 654 (unitPos x).le t356.le) (nn 572 (unitPos x).le t125.le)))) (add_nonneg
    (add_nonneg (add_nonneg (nn 1482 (unitPos x).le t256.le) (nn 572 h.p12.le h.p12.le)) (add_nonneg (nn 242
    h.p12.le h.p16.le) (nn 980 h.p12.le h.p23.le))) (add_nonneg (add_nonneg (nn 418 h.p12.le h.p26.le) (nn
    980 h.p12.le h.p34.le)) (add_nonneg (nn 412 h.p12.le h.p35.le) (add_nonneg (nn 605 h.p12.le h.p45.le)
    (nn 572 h.p12.le h.a1346)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 572 h.p12.le t123.le)
    (nn 396 h.p12.le t356.le)) (add_nonneg (nn 418 h.p12.le t256.le) (nn 154 h.p13.le t256.le))) (add_nonneg
    (add_nonneg (nn 656 h.p15.le h.p56.le) (nn 396 h.p16.le h.p23.le)) (add_nonneg (nn 814 h.p16.le
    h.p45.le) (add_nonneg (nn 242 h.p16.le h.p56.le) (nn 242 h.p16.le h.a1346))))) (add_nonneg (add_nonneg
    (add_nonneg (nn 242 h.p16.le t123.le) (nn 242 h.p16.le t456.le)) (add_nonneg (nn 408 h.p23.le h.p24.le)
    (nn 418 h.p23.le h.p25.le))) (add_nonneg (add_nonneg (nn 1271 h.p23.le h.p45.le) (nn 408 h.p23.le
    t124.le)) (add_nonneg (nn 408 h.p24.le h.a1346) (add_nonneg (nn 408 h.p24.le t346.le) (nn 650 h.p24.le
    t356.le))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 1238 h.p25.le h.p34.le)
    (nn 672 h.p25.le h.p56.le)) (add_nonneg (nn 572 h.p25.le h.a1346) (nn 418 h.p25.le t123.le)))
    (add_nonneg (add_nonneg (nn 1328 h.p25.le t456.le) (nn 847 h.p34.le h.p45.le)) (add_nonneg (nn 412
    h.p34.le h.p56.le) (add_nonneg (nn 16 h.p35.le h.p45.le) (nn 16 h.p35.le h.a1346))))) (add_nonneg
    (add_nonneg (add_nonneg (nn 16 h.p35.le t124.le) (nn 16 h.p35.le t134.le)) (add_nonneg (nn 242 h.p36.le
    t124.le) (nn 847 h.p45.le h.p45.le))) (add_nonneg (add_nonneg (nn 37 h.p45.le h.p56.le) (nn 847 h.p45.le
    h.a1346)) (add_nonneg (nn 605 h.p45.le t123.le) (add_nonneg (nn 847 h.p45.le t456.le) (nn 16 h.p45.le
    t356.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 1328 h.p45.le t256.le) (nn 242
    h.p46.le t356.le)) (add_nonneg (nn 572 h.p46.le t125.le) (nn 502 h.p56.le h.p56.le))) (add_nonneg
    (add_nonneg (nn 502 h.p56.le h.a1346) (nn 502 h.p56.le t456.le)) (add_nonneg (nn 678 h.p56.le t124.le)
    (add_nonneg (nn 106 h.p56.le t134.le) (nn 242 h.p56.le t346.le))))) (add_nonneg (add_nonneg (add_nonneg
    (nn 656 h.p56.le t125.le) (nn 242 h.a136 t456.le)) (add_nonneg (zz (408) h.r1234) (zz (154) h.r1236)))
    (add_nonneg (add_nonneg (zz (572) h.r1456) (zz (666) h.r2345)) (add_nonneg (zz (258) h.r3456)
    (add_nonneg (zz (-242) h.r1346) (zz (-1328) h.r2456))))))))) (by ring1)

theorem caseNPPNNPPPPNNPN {x : Data F} (h : Feasible x)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t124 : 0 < -x.d12 + x.d14 - x.d24 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t145 : 0 < -x.d14 + x.d15 - x.d45 - 1)
    : False := by
  exact reject (plus (pp 0 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (nn 1 (unitPos x).le h.p24.le)
    (nn 1 (unitPos x).le h.p45.le)) (add_nonneg (nn 1 (unitPos x).le h.p56.le) (nn 1 (unitPos x).le h.a1346)))
    (add_nonneg (add_nonneg (nn 1 (unitPos x).le t345.le) (nn 1 (unitPos x).le t456.le)) (add_nonneg (nn 1
    (unitPos x).le t124.le) (add_nonneg (nn 1 (unitPos x).le t135.le) (nn 1 (unitPos x).le t145.le)))))) (by ring1)

theorem caseNPPNNPPPPNNN {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < -x.d35 + x.d36 - x.d56 - 1)
    (t135 : 0 < -x.d13 + x.d15 - x.d35 - 1)
    : False := by
  exact reject (plus (pp 631 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (nn 632 (unitPos x).le h.p23.le) (nn 272 (unitPos x).le h.p45.le)) (add_nonneg (nn 616 (unitPos x).le h.p56.le) (nn
    472 (unitPos x).le h.a1346))) (add_nonneg (add_nonneg (nn 632 (unitPos x).le t123.le) (nn 544 (unitPos x).le
    t456.le)) (add_nonneg (nn 16 h.p13.le h.p34.le) (nn 56 h.p13.le h.p35.le)))) (add_nonneg (add_nonneg
    (add_nonneg (nn 16 h.p13.le h.p45.le) (nn 72 h.p13.le t356.le)) (add_nonneg (nn 72 h.p14.le t346.le) (nn
    36 h.p16.le h.p34.le))) (add_nonneg (add_nonneg (nn 36 h.p16.le t345.le) (nn 11 h.p16.le t134.le))
    (add_nonneg (nn 18 h.p16.le t356.le) (nn 11 h.p16.le t135.le))))) (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (nn 72 h.p34.le h.a146) (nn 16 h.p34.le t135.le)) (add_nonneg (nn 72 h.p35.le h.p35.le) (nn
    72 h.p35.le h.p56.le))) (add_nonneg (add_nonneg (nn 36 h.p35.le h.a16) (nn 16 h.p35.le t134.le))
    (add_nonneg (nn 72 h.p35.le t356.le) (nn 72 h.p36.le t135.le)))) (add_nonneg (add_nonneg (add_nonneg (nn
    36 h.p45.le h.a16) (nn 72 h.p46.le t134.le)) (add_nonneg (nn 11 h.a16 t134.le) (nn 18 h.a16 t356.le)))
    (add_nonneg (add_nonneg (nn 11 h.a16 t135.le) (zz (16) h.r1345)) (add_nonneg (zz (72) h.r1346) (zz (-72)
    h.r1356))))))) (by ring1)

theorem caseNPNPPPPN {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t245 : 0 < -x.d24 + x.d25 - x.d45 - 1)
    : False := by
  exact reject (plus (pp 1 (unitPos x) h.p45)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (nn 2 (unitPos x).le h.a1356) (nn 4 (unitPos x).le t123.le)) (add_nonneg (nn 2 (unitPos x).le t456.le) (nn 2
    (unitPos x).le t124.le))) (add_nonneg (add_nonneg (nn 2 (unitPos x).le t245.le) (nn 2 h.p12.le h.p24.le))
    (add_nonneg (nn 1 h.p12.le h.p46.le) (nn 2 h.p23.le h.p23.le)))) (add_nonneg (add_nonneg (add_nonneg (nn
    4 h.p23.le h.p34.le) (nn 2 h.p23.le h.p45.le)) (add_nonneg (nn 1 h.p23.le h.p46.le) (nn 2 h.p23.le
    h.p56.le))) (add_nonneg (add_nonneg (nn 2 h.p23.le t123.le) (nn 2 h.p23.le t124.le)) (add_nonneg (nn 2
    h.p24.le h.a1356) (nn 2 h.p24.le t123.le))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 2
    h.p34.le h.p34.le) (nn 2 h.p34.le h.p45.le)) (add_nonneg (nn 1 h.p34.le h.p46.le) (nn 2 h.p34.le
    h.p56.le))) (add_nonneg (add_nonneg (nn 2 h.p34.le t123.le) (nn 2 h.p34.le t245.le)) (add_nonneg (nn 1
    h.p45.le h.p46.le) (nn 2 h.p45.le t234.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 1 h.p46.le
    h.p56.le) (nn 1 h.p46.le h.a1356)) (add_nonneg (nn 1 h.p46.le t123.le) (nn 1 h.p46.le t345.le)))
    (add_nonneg (add_nonneg (nn 2 h.a1356 t234.le) (nn 2 t234.le t345.le)) (add_nonneg (zz (2) h.r2345) (zz
    (-2) h.r1234))))))) (by ring1)

theorem caseNPNPNPPNPPP {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t124 : 0 < -x.d12 + x.d14 - x.d24 - 1)
    (t245 : 0 < -x.d24 + x.d25 - x.d45 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    : False := by
  exact reject (plus (pp 34 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 25
    (unitPos x).le h.p23.le) (nn 25 (unitPos x).le h.p34.le)) (add_nonneg (nn 35 (unitPos x).le h.p45.le) (add_nonneg
    (nn 25 (unitPos x).le h.p56.le) (nn 25 (unitPos x).le h.a1356)))) (add_nonneg (add_nonneg (nn 25 (unitPos x).le
    t123.le) (nn 25 (unitPos x).le t345.le)) (add_nonneg (nn 10 (unitPos x).le t124.le) (add_nonneg (nn 20
    (unitPos x).le t245.le) (nn 10 (unitPos x).le t125.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 4 h.p12.le
    h.p24.le) (nn 10 h.p12.le t245.le)) (add_nonneg (nn 4 h.p24.le h.p24.le) (add_nonneg (nn 4 h.p24.le
    h.p45.le) (nn 4 h.p24.le h.p56.le)))) (add_nonneg (add_nonneg (nn 4 h.p24.le h.a156) (nn 4 h.p24.le
    t245.le)) (add_nonneg (nn 6 h.p24.le t125.le) (add_nonneg (nn 10 h.p25.le t124.le) (zz (-10)
    h.r1245))))))) (by ring1)

theorem caseNPNPNPPNPN {x : Data F} (h : Feasible x)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < -x.d35 + x.d36 - x.d56 - 1)
    : False := by
  exact reject (plus (pp 31 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 1 h.p16.le t345.le)
    (nn 1 h.p16.le t456.le)) (add_nonneg (nn 1 h.p16.le t346.le) (nn 1 h.p16.le t356.le))) (add_nonneg
    (add_nonneg (nn 1 h.a16 t345.le) (nn 1 h.a16 t456.le)) (add_nonneg (nn 1 h.a16 t346.le) (nn 1 h.a16
    t356.le))))) (by ring1)

theorem caseNPNPNPPNNPNP {x : Data F} (h : Feasible x)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < -x.d12 + x.d14 - x.d24 - 1)
    (t245 : 0 < -x.d24 + x.d25 - x.d45 - 1)
    (t125 : 0 < -x.d12 + x.d15 - x.d25 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    : False := by
  exact reject (plus (pp 7 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (nn 2 (unitPos x).le h.p45.le) (nn 4 (unitPos x).le h.p46.le)) (add_nonneg (nn 2 (unitPos x).le h.a1356) (nn 4
    (unitPos x).le t456.le))) (add_nonneg (add_nonneg (nn 10 (unitPos x).le t124.le) (nn 2 (unitPos x).le t245.le))
    (add_nonneg (nn 2 (unitPos x).le t135.le) (nn 1 h.p12.le h.p12.le)))) (add_nonneg (add_nonneg (add_nonneg
    (nn 4 h.p12.le h.p24.le) (nn 1 h.p12.le h.p46.le)) (add_nonneg (nn 1 h.p12.le t456.le) (nn 2 h.p12.le
    t245.le))) (add_nonneg (add_nonneg (nn 2 h.p12.le t125.le) (nn 1 h.p14.le h.p45.le)) (add_nonneg (nn 3
    h.p14.le t245.le) (add_nonneg (nn 1 h.p15.le h.a1356) (nn 1 h.p15.le t245.le)))))) (add_nonneg
    (add_nonneg (add_nonneg (add_nonneg (nn 1 h.p15.le t135.le) (nn 3 h.p24.le h.p24.le)) (add_nonneg (nn 1
    h.p24.le h.p45.le) (nn 2 h.p24.le h.p46.le))) (add_nonneg (add_nonneg (nn 2 h.p24.le h.a1356) (nn 2
    h.p24.le t456.le)) (add_nonneg (nn 3 h.p24.le t124.le) (add_nonneg (nn 2 h.p24.le t135.le) (nn 1
    h.p25.le h.p56.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 1 h.p25.le t124.le) (nn 1 h.p45.le
    h.p45.le)) (add_nonneg (nn 2 h.p45.le t124.le) (nn 1 h.p45.le t245.le))) (add_nonneg (add_nonneg (nn 2
    h.p45.le t125.le) (nn 1 h.p56.le t125.le)) (add_nonneg (nn 1 t245.le t125.le) (add_nonneg (nn 1 t125.le
    t125.le) (zz (-4) h.r1245)))))))) (by ring1)

theorem caseNPNN {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    : False := by
  exact reject (plus (pp 11 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 12
    (unitPos x).le h.p23.le) (nn 18 (unitPos x).le h.p34.le)) (add_nonneg (nn 3 (unitPos x).le h.p45.le) (add_nonneg (nn
    18 (unitPos x).le h.p56.le) (nn 6 (unitPos x).le h.a136)))) (add_nonneg (add_nonneg (nn 12 (unitPos x).le t123.le)
    (add_nonneg (nn 24 (unitPos x).le t345.le) (nn 6 (unitPos x).le t456.le))) (add_nonneg (nn 5 h.p12.le h.p45.le)
    (add_nonneg (nn 1 h.p14.le h.a1356) (nn 5 h.p23.le h.p45.le))))) (add_nonneg (add_nonneg (add_nonneg (nn
    5 h.p34.le h.p45.le) (nn 6 h.p35.le t456.le)) (add_nonneg (nn 5 h.p45.le h.p45.le) (add_nonneg (nn 5
    h.p45.le h.p56.le) (nn 1 h.p45.le h.a136)))) (add_nonneg (add_nonneg (nn 5 h.p45.le h.a1236) (add_nonneg
    (nn 5 h.p45.le t345.le) (nn 1 h.p56.le h.a1356))) (add_nonneg (nn 6 h.p56.le t345.le) (add_nonneg (nn 1
    h.a1356 h.a1456) (zz (-6) h.r3456))))))) (by ring1)

end Soifer.Fan
