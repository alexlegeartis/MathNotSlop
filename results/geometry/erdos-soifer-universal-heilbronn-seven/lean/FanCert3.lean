import FanData
noncomputable section
namespace Soifer.Fan
variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem casePPPPPPPPPPPPPPPPN {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t126 : 0 < -x.d12 + x.d16 - x.d26 - 1)
    : False := by
  exact reject (plus (pp 2 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 1 (unitPos x).le
    h.p12.le) (nn 2 (unitPos x).le h.p23.le)) (add_nonneg (nn 1 (unitPos x).le h.p36.le) (nn 1 (unitPos x).le t123.le)))
    (add_nonneg (add_nonneg (nn 1 (unitPos x).le t126.le) (nn 1 h.p12.le t236.le)) (add_nonneg (nn 1 h.p23.le
    t126.le) (add_nonneg (nn 1 h.p26.le t123.le) (zz (1) h.r1236)))))) (by ring1)

theorem casePPPPPPPPPPPPPN {x : Data F} (h : Feasible x)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t236 : 0 < -x.d23 + x.d26 - x.d36 - 1)
    : False := by
  exact reject (plus (pp 2 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 1 (unitPos x).le
    h.p23.le) (nn 2 (unitPos x).le h.p35.le)) (add_nonneg (nn 1 (unitPos x).le h.p56.le) (nn 1 (unitPos x).le t235.le)))
    (add_nonneg (add_nonneg (nn 1 (unitPos x).le t236.le) (nn 1 h.p23.le t356.le)) (add_nonneg (nn 1 h.p35.le
    t236.le) (add_nonneg (nn 1 h.p36.le t235.le) (zz (1) h.r2356)))))) (by ring1)

theorem casePPPPPPPPPN {x : Data F} (h : Feasible x)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < -x.d35 + x.d36 - x.d56 - 1)
    : False := by
  exact reject (plus (pp 4 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (nn 5 (unitPos x).le h.p23.le)
    (add_nonneg (nn 7 (unitPos x).le h.p35.le) (nn 2 (unitPos x).le h.p45.le))) (add_nonneg (nn 11 (unitPos x).le
    h.p56.le) (add_nonneg (nn 5 (unitPos x).le h.a123456) (nn 5 (unitPos x).le t456.le)))) (add_nonneg (add_nonneg
    (nn 7 (unitPos x).le t346.le) (add_nonneg (nn 9 (unitPos x).le t356.le) (nn 2 h.p36.le t456.le))) (add_nonneg
    (nn 2 h.p46.le t356.le) (add_nonneg (nn 2 h.p56.le t346.le) (zz (2) h.r3456)))))) (by ring1)

theorem casePPPNPPPPPPPPP {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    : False := by
  exact reject (plus (pp 165929 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 31776 (unitPos x).le h.p45.le) (nn 94140 (unitPos x).le h.a12346)) (add_nonneg (nn
    202545 (unitPos x).le t456.le) (add_nonneg (nn 85347 (unitPos x).le t356.le) (nn 47899 h.p12.le h.p56.le))))
    (add_nonneg (add_nonneg (nn 6115 h.p12.le h.a12346) (add_nonneg (nn 6115 h.p12.le t123.le) (nn 20662
    h.p12.le t234.le))) (add_nonneg (nn 32799 h.p12.le t345.le) (add_nonneg (nn 11073 h.p12.le t134.le) (nn
    15930 h.p12.le t235.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 15930 h.p12.le t125.le) (add_nonneg
    (nn 21006 h.p13.le h.p15.le) (nn 16638 h.p13.le h.p45.le))) (add_nonneg (nn 4346 h.p13.le h.p56.le)
    (add_nonneg (nn 4958 h.p13.le h.a12346) (nn 4958 h.p13.le t234.le)))) (add_nonneg (add_nonneg (nn 66579
    h.p13.le t456.le) (add_nonneg (nn 21006 h.p13.le t145.le) (nn 9252 h.p14.le h.p16.le))) (add_nonneg (nn
    8403 h.p14.le h.p23.le) (add_nonneg (nn 9933 h.p14.le h.a12346) (nn 21006 h.p14.le t123.le))))))
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 27900 h.p14.le t356.le) (add_nonneg (nn 24111
    h.p15.le h.p23.le) (nn 24111 h.p15.le h.p45.le))) (add_nonneg (nn 7128 h.p16.le h.p24.le) (add_nonneg
    (nn 27900 h.p16.le h.p34.le) (nn 9252 h.p16.le h.p56.le)))) (add_nonneg (add_nonneg (nn 9252 h.p16.le
    h.a12346) (add_nonneg (nn 31785 h.p16.le t345.le) (nn 9252 h.p16.le t456.le))) (add_nonneg (nn 9252
    h.p16.le t124.le) (add_nonneg (nn 73285 h.p23.le h.p56.le) (nn 20662 h.p23.le h.a12346))))) (add_nonneg
    (add_nonneg (add_nonneg (nn 20662 h.p23.le t234.le) (add_nonneg (nn 40041 h.p23.le t145.le) (nn 6660
    h.p24.le h.p45.le))) (add_nonneg (nn 17967 h.p24.le h.a12346) (add_nonneg (nn 54559 h.p24.le t123.le)
    (nn 11484 h.p24.le t345.le)))) (add_nonneg (add_nonneg (nn 30771 h.p25.le t456.le) (add_nonneg (nn 1743
    h.p26.le h.p45.le) (nn 7128 h.p26.le h.p56.le))) (add_nonneg (nn 7128 h.p26.le h.a12346) (add_nonneg (nn
    7128 h.p26.le t123.le) (nn 5385 h.p26.le t345.le))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (nn 7128 h.p26.le t456.le) (nn 35640 h.p26.le t134.le)) (add_nonneg (nn 4824 h.p34.le
    t456.le) (add_nonneg (nn 5385 h.p34.le t124.le) (nn 24111 h.p35.le h.p56.le)))) (add_nonneg (add_nonneg
    (nn 8235 h.p36.le h.p45.le) (add_nonneg (nn 6660 h.p45.le h.p45.le) (nn 30771 h.p45.le h.p56.le)))
    (add_nonneg (nn 1293 h.p45.le h.a16) (add_nonneg (nn 23076 h.p45.le h.a12346) (nn 22753 h.p45.le
    t123.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 1275 h.p45.le t234.le) (add_nonneg (nn 5385
    h.p45.le t134.le) (nn 24111 h.p45.le t235.le))) (add_nonneg (nn 29496 h.p45.le t125.le) (add_nonneg (nn
    24111 h.p56.le h.p56.le) (nn 24111 h.p56.le h.a12346)))) (add_nonneg (add_nonneg (nn 24111 h.p56.le
    t456.le) (add_nonneg (nn 5385 h.p56.le t125.le) (nn 19260 h.a16 t234.le))) (add_nonneg (nn 4824 h.a12346
    t345.le) (add_nonneg (nn 15930 h.a12346 t245.le) (nn 15930 h.a12346 t125.le)))))) (add_nonneg
    (add_nonneg (add_nonneg (add_nonneg (nn 4824 t123.le t345.le) (add_nonneg (nn 54559 t123.le t456.le) (nn
    11643 t345.le t124.le))) (add_nonneg (nn 4824 t345.le t134.le) (add_nonneg (nn 5385 t345.le t245.le) (nn
    31785 t345.le t145.le)))) (add_nonneg (add_nonneg (nn 3126 t456.le t124.le) (add_nonneg (nn 30771
    t456.le t245.le) (nn 24111 t456.le t135.le))) (add_nonneg (nn 13059 t456.le t145.le) (add_nonneg (nn
    33897 t245.le t356.le) (nn 28512 t356.le t125.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 3273
    t356.le t145.le) (add_nonneg (zz (59517) h.r1234) (zz (35640) h.r1246))) (add_nonneg (zz (31173)
    h.r1346) (add_nonneg (zz (21240) h.r1456) (zz (33897) h.r2346)))) (add_nonneg (add_nonneg (zz (-28512)
    h.r1236) (add_nonneg (zz (-15855) h.r1345) (zz (-31785) h.r1356))) (add_nonneg (zz (-5385) h.r2345)
    (add_nonneg (zz (-5385) h.r2356) (zz (-28935) h.r3456))))))))) (by ring1)

theorem casePPNPPPPPP {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    : False := by
  exact reject (plus (pp 118778 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 59880 (unitPos x).le h.p56.le) (nn 69837 (unitPos x).le h.a12356)) (add_nonneg (nn
    14583 (unitPos x).le t123.le) (nn 173607 (unitPos x).le t345.le))) (add_nonneg (add_nonneg (nn 70947 (unitPos x).le
    t245.le) (nn 26271 (unitPos x).le t346.le)) (add_nonneg (nn 6144 h.p12.le h.p13.le) (add_nonneg (nn 6552
    h.p12.le h.p15.le) (nn 12520 h.p12.le h.p16.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 42306
    h.p12.le h.p34.le) (nn 17904 h.p12.le h.p36.le)) (add_nonneg (nn 24801 h.p12.le h.p45.le) (nn 12696
    h.p12.le h.p56.le))) (add_nonneg (add_nonneg (nn 1461 h.p12.le h.a12346) (nn 4683 h.p12.le t234.le))
    (add_nonneg (nn 6144 h.p13.le h.a12356) (add_nonneg (nn 27489 h.p13.le t234.le) (nn 32172 h.p13.le
    t345.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 27489 h.p13.le t245.le) (nn 12696
    h.p14.le h.p56.le)) (add_nonneg (nn 34041 h.p15.le h.p23.le) (nn 5271 h.p15.le h.a12356))) (add_nonneg
    (add_nonneg (nn 1281 h.p15.le h.a123456) (nn 5271 h.p15.le t345.le)) (add_nonneg (nn 6552 h.p15.le
    t456.le) (add_nonneg (nn 6552 h.p15.le t346.le) (nn 30424 h.p16.le h.p23.le))))) (add_nonneg (add_nonneg
    (add_nonneg (nn 19072 h.p16.le h.p34.le) (nn 19072 h.p16.le h.p45.le)) (add_nonneg (nn 12520 h.p16.le
    h.p56.le) (add_nonneg (nn 12520 h.p16.le h.a12356) (nn 19072 h.p16.le t345.le)))) (add_nonneg
    (add_nonneg (nn 34041 h.p23.le h.p56.le) (nn 22806 h.p23.le h.a12356)) (add_nonneg (nn 21345 h.p23.le
    t123.le) (add_nonneg (nn 4683 h.p23.le t234.le) (nn 20118 h.p24.le t345.le))))))) (add_nonneg
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 20118 h.p24.le t456.le) (nn 1461 h.p24.le t346.le))
    (add_nonneg (nn 34701 h.p25.le t346.le) (nn 54066 h.p26.le h.p34.le))) (add_nonneg (add_nonneg (nn 18657
    h.p26.le h.p45.le) (nn 17904 h.p26.le h.p46.le)) (add_nonneg (nn 17904 h.p26.le h.a1356) (add_nonneg (nn
    52605 h.p26.le t345.le) (nn 17904 h.p26.le t456.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 37623
    h.p34.le h.a12356) (nn 40845 h.p34.le t234.le)) (add_nonneg (nn 40845 h.p34.le t345.le) (nn 59502
    h.p34.le t245.le))) (add_nonneg (add_nonneg (nn 21345 h.p35.le t123.le) (nn 12696 h.p45.le h.p56.le))
    (add_nonneg (nn 20118 h.p45.le h.a12356) (add_nonneg (nn 20118 h.p45.le t345.le) (nn 20118 h.p45.le
    t456.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 1461 h.p45.le t346.le) (nn 18657
    h.p46.le t245.le)) (add_nonneg (nn 12696 h.p56.le h.p56.le) (nn 14157 h.p56.le h.a12356))) (add_nonneg
    (add_nonneg (nn 40845 h.p56.le t234.le) (nn 14157 h.p56.le t345.le)) (add_nonneg (nn 1461 h.p56.le
    t456.le) (add_nonneg (nn 12696 h.p56.le t134.le) (nn 1461 h.a1246 h.a12356))))) (add_nonneg (add_nonneg
    (add_nonneg (nn 3222 h.a12356 t234.le) (nn 4683 t123.le t345.le)) (add_nonneg (zz (27489) h.r1235)
    (add_nonneg (zz (17904) h.r1236) (zz (6552) h.r1356)))) (add_nonneg (add_nonneg (zz (1461) h.r2346) (zz
    (34701) h.r2356)) (add_nonneg (zz (-24801) h.r2345) (add_nonneg (zz (-16044) h.r2456) (zz (-1461)
    h.r3456))))))))) (by ring1)

theorem casePPNPPPPNPPPPPPPPPPN {x : Data F} (h : Feasible x)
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

theorem casePPNPPPPNPPPPPN {x : Data F} (h : Feasible x)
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

theorem casePPNPPPPNPPPPNPPN {x : Data F} (h : Feasible x)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t245 : 0 < -x.d24 + x.d25 - x.d45 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t256 : 0 < -x.d25 + x.d26 - x.d56 - 1)
    : False := by
  exact reject (plus (pp 31 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 1 h.p16.le t456.le)
    (nn 1 h.p16.le t245.le)) (add_nonneg (nn 1 h.p16.le t246.le) (nn 1 h.p16.le t256.le))) (add_nonneg
    (add_nonneg (nn 1 h.a16 t456.le) (nn 1 h.a16 t245.le)) (add_nonneg (nn 1 h.a16 t246.le) (nn 1 h.a16
    t256.le))))) (by ring1)

theorem casePPNPPPPNPPPN {x : Data F} (h : Feasible x)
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

theorem casePPNPPPPNNPPPPPNPPPPN {x : Data F} (h : Feasible x)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t245 : 0 < -x.d24 + x.d25 - x.d45 - 1)
    (t246 : 0 < -x.d24 + x.d26 - x.d46 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t146 : 0 < x.d14 - x.d16 + x.d46 - 1)
    (t156 : 0 < -x.d15 + x.d16 - x.d56 - 1)
    : False := by
  exact reject (plus (pp 71 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 8 (unitPos x).le
    h.p15.le) (add_nonneg (nn 8 (unitPos x).le h.p24.le) (nn 8 (unitPos x).le h.p45.le))) (add_nonneg (add_nonneg
    (nn 24 (unitPos x).le h.p56.le) (nn 8 (unitPos x).le t124.le)) (add_nonneg (nn 8 (unitPos x).le t245.le) (nn 8
    (unitPos x).le t246.le)))) (add_nonneg (add_nonneg (nn 16 (unitPos x).le t156.le) (add_nonneg (nn 8 h.p16.le
    t256.le) (nn 1 h.p16.le t146.le))) (add_nonneg (add_nonneg (nn 8 h.p26.le t156.le) (nn 8 h.p56.le
    t126.le)) (add_nonneg (nn 1 h.a16 t146.le) (zz (8) h.r1256)))))) (by ring1)

theorem casePPNPPPPNNPPPPPNN {x : Data F} (h : Feasible x)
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

theorem casePPNPPPPNNPPPNPNPPPNN {x : Data F} (h : Feasible x)
    (t245 : 0 < -x.d24 + x.d25 - x.d45 - 1)
    (t145 : 0 < -x.d14 + x.d15 - x.d45 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t156 : 0 < -x.d15 + x.d16 - x.d56 - 1)
    : False := by
  exact reject (plus (pp 71 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 8 (unitPos x).le
    h.p14.le) (add_nonneg (nn 8 (unitPos x).le h.p24.le) (nn 16 (unitPos x).le h.p45.le))) (add_nonneg (nn 24
    (unitPos x).le h.p56.le) (add_nonneg (nn 8 (unitPos x).le t245.le) (nn 8 (unitPos x).le t145.le)))) (add_nonneg
    (add_nonneg (nn 16 (unitPos x).le t156.le) (add_nonneg (nn 8 h.p16.le t256.le) (nn 1 h.p16.le t126.le)))
    (add_nonneg (add_nonneg (nn 8 h.p26.le t156.le) (nn 8 h.p56.le t126.le)) (add_nonneg (nn 1 h.a16
    t126.le) (zz (8) h.r1256)))))) (by ring1)

theorem casePPNPPPPNNPPPNPNPN {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t346 : 0 < -x.d34 + x.d36 - x.d46 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t126 : 0 < -x.d12 + x.d16 - x.d26 - 1)
    : False := by
  exact reject (plus (pp 4 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 1 (unitPos x).le
    h.p12.le) (nn 2 (unitPos x).le h.p23.le)) (add_nonneg (nn 1 (unitPos x).le h.p34.le) (add_nonneg (nn 1
    (unitPos x).le h.p46.le) (nn 1 (unitPos x).le t123.le)))) (add_nonneg (add_nonneg (nn 1 (unitPos x).le t346.le)
    (add_nonneg (nn 1 (unitPos x).le t126.le) (nn 1 h.p12.le t236.le))) (add_nonneg (nn 1 h.p23.le t126.le)
    (add_nonneg (nn 1 h.p26.le t123.le) (zz (1) h.r1236)))))) (by ring1)

theorem casePPNPPPPNNPPPNN {x : Data F} (h : Feasible x)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t236 : 0 < -x.d23 + x.d26 - x.d36 - 1)
    : False := by
  exact reject (plus (pp 55 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 8 (unitPos x).le
    h.p23.le) (add_nonneg (nn 16 (unitPos x).le h.p34.le) (nn 16 (unitPos x).le h.p45.le))) (add_nonneg (nn 8
    (unitPos x).le h.p56.le) (add_nonneg (nn 16 (unitPos x).le t345.le) (nn 8 (unitPos x).le t235.le)))) (add_nonneg
    (add_nonneg (nn 1 h.p16.le t236.le) (add_nonneg (nn 8 h.p23.le t356.le) (nn 8 h.p35.le t236.le)))
    (add_nonneg (nn 8 h.p36.le t235.le) (add_nonneg (nn 1 h.a16 t236.le) (zz (8) h.r2356)))))) (by ring1)

theorem casePPNPPPPNNPN {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t125 : 0 < -x.d12 + x.d15 - x.d25 - 1)
    : False := by
  exact reject (plus (pp 0 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 22
    (unitPos x).le h.p23.le) (nn 16 (unitPos x).le h.p34.le)) (add_nonneg (nn 16 (unitPos x).le h.p45.le) (nn 10
    (unitPos x).le h.p56.le))) (add_nonneg (add_nonneg (nn 10 (unitPos x).le h.a12356) (nn 16 (unitPos x).le t345.le))
    (add_nonneg (nn 6 (unitPos x).le t125.le) (nn 3 h.p12.le h.p13.le)))) (add_nonneg (add_nonneg (add_nonneg
    (nn 3 h.p12.le h.p35.le) (nn 3 h.p12.le h.p56.le)) (add_nonneg (nn 3 h.p12.le h.a156) (nn 3 h.p12.le
    t235.le))) (add_nonneg (add_nonneg (nn 3 h.p13.le t125.le) (nn 3 h.p15.le t123.le)) (add_nonneg (nn 3
    h.p23.le t125.le) (add_nonneg (nn 3 h.p25.le t123.le) (zz (6) h.r1235))))))) (by ring1)

theorem casePPNPPPN {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t235 : 0 < -x.d23 + x.d25 - x.d35 - 1)
    : False := by
  exact reject (plus (pp 55 (unitPos x) h.p34)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (nn 32 (unitPos x).le h.p45.le) (nn 24 (unitPos x).le h.p56.le)) (add_nonneg (nn 48 (unitPos x).le t234.le) (nn 32
    (unitPos x).le t235.le))) (add_nonneg (add_nonneg (nn 4 h.p12.le h.p12.le) (nn 4 h.p12.le h.p25.le))
    (add_nonneg (nn 4 h.p12.le h.p46.le) (add_nonneg (nn 4 h.p12.le h.a1256) (nn 12 h.p12.le t345.le)))))
    (add_nonneg (add_nonneg (add_nonneg (nn 4 h.p12.le t456.le) (nn 4 h.p13.le h.p23.le)) (add_nonneg (nn 3
    h.p16.le h.a1256) (nn 4 h.p23.le h.p34.le))) (add_nonneg (add_nonneg (nn 4 h.p23.le h.p45.le) (nn 4
    h.p23.le h.p46.le)) (add_nonneg (nn 4 h.p23.le h.a1256) (add_nonneg (nn 4 h.p23.le t123.le) (nn 4
    h.p23.le t456.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 4 h.p23.le t235.le) (nn 4
    h.p34.le h.p45.le)) (add_nonneg (nn 16 h.p34.le t234.le) (nn 12 h.p34.le t345.le))) (add_nonneg
    (add_nonneg (nn 12 h.p34.le t235.le) (nn 4 h.p35.le t235.le)) (add_nonneg (nn 4 h.p45.le h.p46.le)
    (add_nonneg (nn 4 h.p45.le h.a1256) (nn 16 h.p45.le t234.le))))) (add_nonneg (add_nonneg (add_nonneg (nn
    16 h.p45.le t345.le) (nn 4 h.p45.le t456.le)) (add_nonneg (nn 12 h.p56.le t345.le) (nn 3 h.a16
    h.a1256))) (add_nonneg (add_nonneg (nn 12 h.a1256 t345.le) (nn 16 t234.le t345.le)) (add_nonneg (nn 12
    t345.le t345.le) (add_nonneg (nn 8 t345.le t235.le) (zz (16) h.r2345)))))))) (by ring1)

theorem casePNPPPPNPPPPPPPPPPPN {x : Data F} (h : Feasible x)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t146 : 0 < -x.d14 + x.d16 - x.d46 - 1)
    : False := by
  exact reject (plus (pp 159 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 8
    (unitPos x).le h.p14.le) (nn 16 (unitPos x).le h.p23.le)) (add_nonneg (nn 8 (unitPos x).le h.p46.le) (nn 16 h.p14.le
    t246.le))) (add_nonneg (add_nonneg (nn 2 h.p16.le h.p34.le) (nn 2 h.p16.le t234.le)) (add_nonneg (nn 4
    h.p16.le t246.le) (add_nonneg (nn 2 h.p16.le t126.le) (nn 3 h.p16.le t146.le))))) (add_nonneg
    (add_nonneg (add_nonneg (nn 16 h.p24.le t146.le) (nn 2 h.p34.le h.a16)) (add_nonneg (nn 16 h.p46.le
    t124.le) (nn 6 h.a16 t234.le))) (add_nonneg (add_nonneg (nn 4 h.a16 t346.le) (nn 4 h.a16 t236.le))
    (add_nonneg (nn 2 h.a16 t126.le) (add_nonneg (nn 3 h.a16 t146.le) (zz (16) h.r1246))))))) (by ring1)

theorem casePNPPPPNPPPPPPPPN {x : Data F} (h : Feasible x)
    (t235 : 0 < -x.d23 + x.d25 - x.d35 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t256 : 0 < -x.d25 + x.d26 - x.d56 - 1)
    : False := by
  exact reject (plus (pp 31 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 1 h.p16.le t235.le)
    (nn 1 h.p16.le t356.le)) (add_nonneg (nn 1 h.p16.le t236.le) (nn 1 h.p16.le t256.le))) (add_nonneg
    (add_nonneg (nn 1 h.a16 t235.le) (nn 1 h.a16 t356.le)) (add_nonneg (nn 1 h.a16 t236.le) (nn 1 h.a16
    t256.le))))) (by ring1)

theorem casePNPPPPNPPPPPPNPPPPN {x : Data F} (h : Feasible x)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t235 : 0 < -x.d23 + x.d25 - x.d35 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t146 : 0 < -x.d14 + x.d16 - x.d46 - 1)
    : False := by
  exact reject (plus (pp 9 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 1 (unitPos x).le
    h.p12.le) (add_nonneg (nn 3 (unitPos x).le h.p23.le) (nn 1 (unitPos x).le h.p34.le))) (add_nonneg (add_nonneg
    (nn 2 (unitPos x).le h.p35.le) (nn 2 (unitPos x).le h.p56.le)) (add_nonneg (nn 1 (unitPos x).le t234.le) (nn 2
    (unitPos x).le t235.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 1 (unitPos x).le t145.le) (nn 1 (unitPos x).le
    t146.le)) (add_nonneg (nn 1 h.p14.le t256.le) (nn 1 h.p25.le t146.le))) (add_nonneg (add_nonneg (nn 1
    h.p26.le t145.le) (nn 1 h.p56.le t124.le)) (add_nonneg (zz (1) h.r1256) (zz (1) h.r2456)))))) (by ring1)

theorem casePNPPPPNPPPPPPNPN {x : Data F} (h : Feasible x)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t235 : 0 < -x.d23 + x.d25 - x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t256 : 0 < -x.d25 + x.d26 - x.d56 - 1)
    : False := by
  exact reject (plus (pp 6 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (nn 8 (unitPos x).le h.p23.le)
    (add_nonneg (nn 8 (unitPos x).le h.p35.le) (nn 1 (unitPos x).le h.p45.le))) (add_nonneg (nn 8 (unitPos x).le
    h.p56.le) (add_nonneg (nn 7 (unitPos x).le h.a12456) (nn 9 (unitPos x).le t456.le)))) (add_nonneg (add_nonneg
    (nn 8 (unitPos x).le t235.le) (add_nonneg (nn 8 (unitPos x).le t246.le) (nn 9 (unitPos x).le t256.le))) (add_nonneg
    (add_nonneg (nn 1 h.p25.le t456.le) (nn 1 h.p45.le t256.le)) (add_nonneg (nn 1 h.p56.le t245.le) (zz (1)
    h.r2456)))))) (by ring1)

theorem casePNPPPPNPPPN {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < -x.d23 + x.d25 - x.d35 - 1)
    (t125 : 0 < -x.d12 + x.d15 - x.d25 - 1)
    : False := by
  exact reject (plus (pp 55 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 14
    (unitPos x).le h.p23.le) (add_nonneg (nn 10 (unitPos x).le h.p34.le) (nn 7 (unitPos x).le h.p35.le))) (add_nonneg
    (nn 5 (unitPos x).le h.p45.le) (add_nonneg (nn 7 (unitPos x).le t234.le) (nn 5 (unitPos x).le t134.le))))
    (add_nonneg (add_nonneg (nn 10 (unitPos x).le t235.le) (add_nonneg (nn 10 (unitPos x).le t125.le) (nn 1 h.p12.le
    h.p12.le))) (add_nonneg (add_nonneg (nn 1 h.p12.le h.p13.le) (nn 1 h.p12.le h.p24.le)) (add_nonneg (nn 1
    h.p12.le h.p34.le) (nn 2 h.p12.le h.p45.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 2 h.p12.le
    h.p56.le) (add_nonneg (nn 2 h.p12.le h.a156) (nn 3 h.p12.le t345.le))) (add_nonneg (add_nonneg (nn 1
    h.p12.le t125.le) (nn 1 h.p13.le t125.le)) (add_nonneg (nn 1 h.p15.le t123.le) (nn 4 h.p15.le
    t234.le)))) (add_nonneg (add_nonneg (nn 1 h.p24.le t125.le) (add_nonneg (nn 1 h.p25.le t123.le) (nn 1
    h.p25.le t234.le))) (add_nonneg (add_nonneg (nn 5 h.p25.le t134.le) (nn 4 h.p34.le t125.le)) (add_nonneg
    (zz (5) h.r1245) (zz (-3) h.r1235))))))) (by ring1)

theorem casePNPPPNPPPPPPPPPPN {x : Data F} (h : Feasible x)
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

theorem casePNPPPNPPPPPPN {x : Data F} (h : Feasible x)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t134 : 0 < -x.d13 + x.d14 - x.d34 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t145 : 0 < -x.d14 + x.d15 - x.d45 - 1)
    : False := by
  exact reject (plus (pp 31 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 1 h.p16.le t345.le)
    (nn 1 h.p16.le t134.le)) (add_nonneg (nn 1 h.p16.le t135.le) (nn 1 h.p16.le t145.le))) (add_nonneg
    (add_nonneg (nn 1 h.a16 t345.le) (nn 1 h.a16 t134.le)) (add_nonneg (nn 1 h.a16 t135.le) (nn 1 h.a16
    t145.le))))) (by ring1)

theorem casePNPPPNPPPN {x : Data F} (h : Feasible x)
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

theorem casePNPPPNNPPPPNPPPPPPPN {x : Data F} (h : Feasible x)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t135 : 0 < -x.d13 + x.d15 - x.d35 - 1)
    (t136 : 0 < x.d13 - x.d16 + x.d36 - 1)
    (t156 : 0 < -x.d15 + x.d16 - x.d56 - 1)
    : False := by
  exact reject (plus (pp 31 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (add_nonneg (nn 1 h.p16.le t356.le)
    (nn 1 h.p16.le t135.le)) (add_nonneg (nn 1 h.p16.le t136.le) (nn 1 h.p16.le t156.le))) (add_nonneg
    (add_nonneg (nn 1 h.a16 t356.le) (nn 1 h.a16 t135.le)) (add_nonneg (nn 1 h.a16 t136.le) (nn 1 h.a16
    t156.le))))) (by ring1)

theorem casePNPPPNNPPPPNPPPPN {x : Data F} (h : Feasible x)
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

theorem casePNPPPNNPPPPNPNPPPP {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < -x.d13 + x.d14 - x.d34 - 1)
    (t235 : 0 < -x.d23 + x.d25 - x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t135 : 0 < -x.d13 + x.d15 - x.d35 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t236 : 0 < -x.d23 + x.d26 - x.d36 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t136 : 0 < x.d13 - x.d16 + x.d36 - 1)
    : False := by
  exact reject (plus (pp 1931 (unitPos x) t456)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (nn 1572 (unitPos x).le h.a12456) (add_nonneg (nn 3294 (unitPos x).le t245.le) (nn 1704 (unitPos x).le
    t135.le))) (add_nonneg (nn 1035 (unitPos x).le t236.le) (add_nonneg (nn 1740 (unitPos x).le t136.le) (nn 702
    h.p12.le h.p12.le)))) (add_nonneg (add_nonneg (nn 3153 h.p12.le h.p23.le) (add_nonneg (nn 1216 h.p12.le
    h.p34.le) (nn 162 h.p12.le h.p35.le))) (add_nonneg (nn 828 h.p12.le h.p36.le) (add_nonneg (nn 306
    h.p12.le h.p45.le) (nn 702 h.p12.le h.a12456))))) (add_nonneg (add_nonneg (add_nonneg (nn 225 h.p12.le
    t123.le) (add_nonneg (nn 852 h.p12.le t245.le) (nn 828 h.p12.le t236.le))) (add_nonneg (nn 1104 h.p13.le
    h.p36.le) (add_nonneg (nn 936 h.p13.le t236.le) (nn 75 h.p14.le t236.le)))) (add_nonneg (add_nonneg (nn
    2451 h.p23.le h.p23.le) (add_nonneg (nn 3841 h.p23.le h.p34.le) (nn 114 h.p23.le h.p35.le))) (add_nonneg
    (add_nonneg (nn 2727 h.p23.le h.p45.le) (nn 204 h.p23.le h.p46.le)) (add_nonneg (nn 2373 h.p23.le
    h.p56.le) (nn 1407 h.p23.le h.a12456)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 225
    h.p23.le t123.le) (add_nonneg (nn 1326 h.p23.le t234.le) (nn 75 h.p23.le t134.le))) (add_nonneg (nn 852
    h.p23.le t245.le) (add_nonneg (nn 132 h.p23.le t135.le) (nn 75 h.p23.le t236.le)))) (add_nonneg
    (add_nonneg (nn 423 h.p23.le t246.le) (add_nonneg (nn 318 h.p24.le t135.le) (nn 1158 h.p24.le t236.le)))
    (add_nonneg (add_nonneg (nn 300 h.p24.le t136.le) (nn 534 h.p25.le h.a12456)) (add_nonneg (nn 534
    h.p25.le t456.le) (nn 18 h.p25.le t236.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 1029 h.p25.le
    t136.le) (add_nonneg (nn 510 h.p26.le h.a12456) (nn 936 h.p26.le t135.le))) (add_nonneg (nn 1534
    h.p34.le h.p34.le) (add_nonneg (nn 564 h.p34.le h.p35.le) (nn 342 h.p34.le h.p36.le)))) (add_nonneg
    (add_nonneg (nn 1534 h.p34.le h.p45.le) (add_nonneg (nn 2818 h.p34.le h.p56.le) (nn 1534 h.p34.le
    h.a12456))) (add_nonneg (add_nonneg (nn 75 h.p34.le t123.le) (nn 1534 h.p34.le t234.le)) (add_nonneg (nn
    456 h.p34.le t456.le) (nn 582 h.p34.le t235.le))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (nn 93 h.p34.le t136.le) (add_nonneg (nn 168 h.p35.le h.p36.le) (nn 30 h.p35.le h.a12456)))
    (add_nonneg (nn 1386 h.p35.le t123.le) (add_nonneg (nn 30 h.p35.le t456.le) (nn 1530 h.p36.le
    h.p45.le)))) (add_nonneg (add_nonneg (nn 510 h.p36.le h.p56.le) (add_nonneg (nn 168 h.p36.le t135.le)
    (nn 168 h.p36.le t145.le))) (add_nonneg (nn 510 h.p36.le t236.le) (add_nonneg (nn 552 h.p45.le h.p56.le)
    (nn 456 h.p45.le h.a12456))))) (add_nonneg (add_nonneg (add_nonneg (nn 456 h.p45.le t456.le) (add_nonneg
    (nn 1140 h.p45.le t236.le) (nn 225 h.p45.le t136.le))) (add_nonneg (nn 168 h.p46.le h.p56.le)
    (add_nonneg (nn 168 h.p46.le h.a12456) (nn 624 h.p46.le t245.le)))) (add_nonneg (add_nonneg (nn 318
    h.p46.le t135.le) (add_nonneg (nn 552 h.p56.le h.p56.le) (nn 552 h.p56.le h.a12456))) (add_nonneg
    (add_nonneg (nn 738 h.p56.le t234.le) (nn 225 h.a12456 t124.le)) (add_nonneg (nn 225 h.a12456 t134.le)
    (nn 1368 t123.le t235.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 18 t234.le t234.le)
    (add_nonneg (nn 231 t234.le t456.le) (nn 423 t234.le t256.le))) (add_nonneg (nn 18 t345.le t124.le)
    (add_nonneg (nn 18 t345.le t134.le) (nn 435 t345.le t236.le)))) (add_nonneg (add_nonneg (nn 225 t456.le
    t124.le) (add_nonneg (nn 225 t456.le t134.le) (nn 207 t124.le t245.le))) (add_nonneg (add_nonneg (nn 318
    t124.le t256.le) (nn 207 t134.le t245.le)) (add_nonneg (nn 93 t245.le t126.le) (nn 435 t356.le
    t236.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 75 t236.le t236.le) (add_nonneg (nn 75 t236.le
    t256.le) (zz (132) h.r1235))) (add_nonneg (zz (318) h.r1245) (add_nonneg (zz (366) h.r2345) (zz (858)
    h.r2346)))) (add_nonneg (add_nonneg (zz (1158) h.r2456) (add_nonneg (zz (348) h.r3456) (zz (-393)
    h.r1246))) (add_nonneg (add_nonneg (zz (-936) h.r1256) (zz (-93) h.r1346)) (add_nonneg (zz (-318)
    h.r1456) (zz (-936) h.r2356))))))))) (by ring1)

theorem casePNPNPPPN {x : Data F} (_h : Feasible x)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < -x.d24 + x.d25 - x.d45 - 1)
    : False := by
  exact reject (plus (pp 3 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (nn 1 (unitPos x).le t234.le) (nn 1
    (unitPos x).le t345.le)) (add_nonneg (nn 1 (unitPos x).le t235.le) (nn 1 (unitPos x).le t245.le)))) (by ring1)

theorem casePNPNPPNPPP {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < -x.d23 + x.d25 - x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    : False := by
  exact reject (plus (pp 378 (unitPos x) h.p13)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (nn 129 (unitPos x).le h.p16.le) (nn 153 (unitPos x).le h.p23.le)) (add_nonneg (nn 100 (unitPos x).le
    h.p45.le) (nn 285 (unitPos x).le h.a1246))) (add_nonneg (add_nonneg (nn 303 (unitPos x).le t123.le) (nn 195
    (unitPos x).le t234.le)) (add_nonneg (nn 534 (unitPos x).le t456.le) (nn 128 (unitPos x).le t235.le)))) (add_nonneg
    (add_nonneg (add_nonneg (nn 283 (unitPos x).le t356.le) (nn 45 h.p12.le h.p45.le)) (add_nonneg (nn 26
    h.p12.le h.p46.le) (nn 1 h.p12.le t345.le))) (add_nonneg (add_nonneg (nn 10 h.p12.le t346.le) (nn 47
    h.p13.le h.p56.le)) (add_nonneg (nn 1 h.p14.le h.p45.le) (nn 46 h.p14.le t345.le))))) (add_nonneg
    (add_nonneg (add_nonneg (add_nonneg (nn 47 h.p14.le t456.le) (nn 9 h.p14.le t245.le)) (add_nonneg (nn 37
    h.p14.le t356.le) (nn 1 h.p15.le t134.le))) (add_nonneg (add_nonneg (nn 83 h.p16.le h.p34.le) (nn 46
    h.p16.le t234.le)) (add_nonneg (nn 71 h.p23.le h.p45.le) (nn 26 h.p23.le h.p56.le)))) (add_nonneg
    (add_nonneg (add_nonneg (nn 72 h.p23.le t456.le) (nn 10 h.p25.le t345.le)) (add_nonneg (nn 10 h.p25.le
    t356.le) (nn 46 h.p26.le t134.le))) (add_nonneg (add_nonneg (nn 47 h.p34.le h.a1246) (nn 37 h.p34.le
    t123.le)) (add_nonneg (nn 37 h.p34.le t234.le) (nn 37 h.p34.le t134.le)))))) (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (add_nonneg (nn 1 h.p34.le t245.le) (nn 56 h.p35.le t456.le)) (add_nonneg (nn 71
    h.p36.le h.p45.le) (nn 73 h.p36.le h.p56.le))) (add_nonneg (add_nonneg (nn 36 h.p36.le h.a1246) (nn 36
    h.p36.le t456.le)) (add_nonneg (nn 1 h.p45.le h.p45.le) (nn 1 h.p45.le h.p56.le)))) (add_nonneg
    (add_nonneg (add_nonneg (nn 36 h.p45.le h.a126) (nn 8 h.p45.le t345.le)) (add_nonneg (nn 45 h.p45.le
    t356.le) (nn 1 h.p46.le t123.le))) (add_nonneg (add_nonneg (nn 38 h.p46.le t134.le) (nn 27 h.p46.le
    t235.le)) (add_nonneg (nn 37 h.p56.le h.a12456) (nn 46 h.p56.le t123.le))))) (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 37 h.p56.le t356.le) (nn 10 h.a126 t345.le)) (add_nonneg (nn 9 h.a146
    t245.le) (nn 1 h.a156 t134.le))) (add_nonneg (add_nonneg (nn 9 t345.le t456.le) (nn 9 t345.le t124.le))
    (add_nonneg (nn 9 t456.le t124.le) (nn 10 t456.le t235.le)))) (add_nonneg (add_nonneg (add_nonneg (zz
    (46) h.r1246) (zz (37) h.r1346)) (add_nonneg (zz (9) h.r2345) (zz (36) h.r2346))) (add_nonneg
    (add_nonneg (zz (10) h.r2356) (zz (-46) h.r1236)) (add_nonneg (zz (-46) h.r2456) (zz (-10)
    h.r3456)))))))) (by ring1)

theorem casePNPNPPNN {x : Data F} (h : Feasible x)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t245 : 0 < -x.d24 + x.d25 - x.d45 - 1)
    : False := by
  exact reject (plus (pp 8 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 13
    (unitPos x).le h.p23.le) (nn 15 (unitPos x).le h.p34.le)) (add_nonneg (nn 5 (unitPos x).le h.p45.le) (add_nonneg (nn
    11 (unitPos x).le h.p56.le) (nn 2 (unitPos x).le h.a126)))) (add_nonneg (add_nonneg (nn 7 (unitPos x).le h.a1246)
    (add_nonneg (nn 11 (unitPos x).le t234.le) (nn 2 (unitPos x).le t345.le))) (add_nonneg (nn 13 (unitPos x).le
    t456.le) (add_nonneg (nn 4 (unitPos x).le t245.le) (nn 2 h.p12.le h.p45.le))))) (add_nonneg (add_nonneg
    (add_nonneg (nn 2 h.p23.le h.p45.le) (add_nonneg (nn 2 h.p24.le t345.le) (nn 2 h.p24.le t456.le)))
    (add_nonneg (nn 2 h.p34.le h.p45.le) (add_nonneg (nn 2 h.p34.le t245.le) (nn 2 h.p45.le h.p45.le))))
    (add_nonneg (add_nonneg (nn 2 h.p45.le h.p56.le) (add_nonneg (nn 2 h.p45.le h.a126) (nn 2 h.p45.le
    t456.le))) (add_nonneg (nn 2 h.p46.le t245.le) (add_nonneg (zz (2) h.r2345) (zz (-2) h.r2456))))))) (by
    ring1)

theorem casePNPNPNPN {x : Data F} (_h : Feasible x)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < -x.d24 + x.d25 - x.d45 - 1)
    : False := by
  exact reject (plus (pp 3 (unitPos x) (unitPos x))     (add_nonneg (add_nonneg (nn 1 (unitPos x).le t234.le) (nn 1
    (unitPos x).le t345.le)) (add_nonneg (nn 1 (unitPos x).le t235.le) (nn 1 (unitPos x).le t245.le)))) (by ring1)

theorem casePNPNPNNPPP {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t235 : 0 < -x.d23 + x.d25 - x.d35 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    : False := by
  exact reject (plus (pp 1 (unitPos x) h.p23)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (nn 2 (unitPos x).le h.a1246) (nn 2 (unitPos x).le t123.le)) (add_nonneg (nn 4 (unitPos x).le t456.le) (nn 2
    (unitPos x).le t235.le))) (add_nonneg (add_nonneg (nn 2 (unitPos x).le t356.le) (nn 1 h.p12.le h.p13.le))
    (add_nonneg (nn 2 h.p12.le h.p34.le) (nn 2 h.p12.le h.p45.le)))) (add_nonneg (add_nonneg (add_nonneg (nn
    1 h.p13.le h.p23.le) (nn 1 h.p13.le h.p34.le)) (add_nonneg (nn 1 h.p13.le h.p45.le) (nn 1 h.p13.le
    h.p56.le))) (add_nonneg (add_nonneg (nn 1 h.p13.le h.a1246) (nn 1 h.p13.le t234.le)) (add_nonneg (nn 1
    h.p13.le t456.le) (nn 2 h.p23.le h.p34.le))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 2
    h.p23.le h.p45.le) (nn 2 h.p23.le t345.le)) (add_nonneg (nn 2 h.p34.le h.p34.le) (nn 4 h.p34.le
    h.p45.le))) (add_nonneg (add_nonneg (nn 2 h.p34.le t456.le) (nn 2 h.p34.le t235.le)) (add_nonneg (nn 2
    h.p35.le h.p56.le) (nn 2 h.p35.le h.a1246)))) (add_nonneg (add_nonneg (add_nonneg (nn 2 h.p35.le
    t456.le) (nn 2 h.p45.le h.p45.le)) (add_nonneg (nn 2 h.p45.le t456.le) (nn 2 h.p45.le t356.le)))
    (add_nonneg (add_nonneg (nn 2 h.a1246 t345.le) (nn 2 t234.le t345.le)) (add_nonneg (zz (2) h.r2345) (zz
    (-2) h.r3456))))))) (by ring1)

theorem casePNPNPNNPPNN {x : Data F} (h : Feasible x)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t125 : 0 < -x.d12 + x.d15 - x.d25 - 1)
    : False := by
  exact reject (plus (pp 35 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (nn 44 (unitPos x).le
    h.p23.le) (add_nonneg (nn 44 (unitPos x).le h.p34.le) (nn 36 (unitPos x).le h.p45.le))) (add_nonneg (add_nonneg
    (nn 28 (unitPos x).le h.p56.le) (nn 28 (unitPos x).le h.a1246)) (add_nonneg (nn 44 (unitPos x).le t234.le) (nn 28
    (unitPos x).le t456.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 8 h.p12.le t245.le) (nn 1 h.p16.le
    t124.le)) (add_nonneg (nn 1 h.p16.le t125.le) (nn 8 h.p24.le t125.le))) (add_nonneg (add_nonneg (nn 8
    h.p25.le t124.le) (nn 1 h.a16 t124.le)) (add_nonneg (nn 1 h.a16 t125.le) (zz (8) h.r1245)))))) (by ring1)

theorem casePNPNPNNN {x : Data F} (h : Feasible x)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t245 : 0 < -x.d24 + x.d25 - x.d45 - 1)
    : False := by
  exact reject (plus (pp 8 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 13
    (unitPos x).le h.p23.le) (nn 15 (unitPos x).le h.p34.le)) (add_nonneg (nn 5 (unitPos x).le h.p45.le) (add_nonneg (nn
    11 (unitPos x).le h.p56.le) (nn 2 (unitPos x).le h.a126)))) (add_nonneg (add_nonneg (nn 7 (unitPos x).le h.a1246)
    (add_nonneg (nn 11 (unitPos x).le t234.le) (nn 2 (unitPos x).le t345.le))) (add_nonneg (nn 13 (unitPos x).le
    t456.le) (add_nonneg (nn 4 (unitPos x).le t245.le) (nn 2 h.p12.le h.p45.le))))) (add_nonneg (add_nonneg
    (add_nonneg (nn 2 h.p23.le h.p45.le) (add_nonneg (nn 2 h.p24.le t345.le) (nn 2 h.p24.le t456.le)))
    (add_nonneg (nn 2 h.p34.le h.p45.le) (add_nonneg (nn 2 h.p34.le t245.le) (nn 2 h.p45.le h.p45.le))))
    (add_nonneg (add_nonneg (nn 2 h.p45.le h.p56.le) (add_nonneg (nn 2 h.p45.le h.a126) (nn 2 h.p45.le
    t456.le))) (add_nonneg (nn 2 h.p46.le t245.le) (add_nonneg (zz (2) h.r2345) (zz (-2) h.r2456))))))) (by
    ring1)

theorem casePNNPPN {x : Data F} (h : Feasible x)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < -x.d13 + x.d14 - x.d34 - 1)
    : False := by
  exact reject (plus (pp 0 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (nn 21 (unitPos x).le h.p23.le) (nn 46 (unitPos x).le h.p45.le)) (add_nonneg (nn 21 (unitPos x).le h.p56.le) (nn 19
    (unitPos x).le h.a1256))) (add_nonneg (add_nonneg (nn 1 (unitPos x).le t234.le) (nn 63 (unitPos x).le t345.le))
    (add_nonneg (nn 25 (unitPos x).le t124.le) (add_nonneg (nn 30 (unitPos x).le t134.le) (nn 2 h.p12.le
    h.p12.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 5 h.p12.le h.p13.le) (nn 2 h.p12.le h.p23.le))
    (add_nonneg (nn 24 h.p12.le h.p34.le) (nn 2 h.p12.le h.p46.le))) (add_nonneg (add_nonneg (nn 2 h.p12.le
    h.p56.le) (nn 2 h.p12.le h.a12356)) (add_nonneg (nn 2 h.p12.le t456.le) (add_nonneg (nn 5 h.p13.le
    h.p45.le) (nn 5 h.p13.le h.p56.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 7 h.p13.le
    h.a12456) (nn 5 h.p14.le h.p23.le)) (add_nonneg (nn 17 h.p23.le h.p34.le) (nn 2 h.p23.le h.p56.le)))
    (add_nonneg (add_nonneg (nn 17 h.p23.le t345.le) (nn 17 h.p34.le h.p34.le)) (add_nonneg (nn 17 h.p34.le
    h.p45.le) (add_nonneg (nn 19 h.p34.le h.p56.le) (nn 19 h.p34.le h.a1256))))) (add_nonneg (add_nonneg
    (add_nonneg (nn 17 h.p34.le t345.le) (nn 17 h.p35.le t234.le)) (add_nonneg (nn 2 h.p45.le h.p56.le)
    (add_nonneg (nn 2 h.p45.le h.a12356) (nn 2 h.p56.le h.p56.le)))) (add_nonneg (add_nonneg (nn 2 h.p56.le
    h.a12356) (nn 2 h.p56.le h.a12456)) (add_nonneg (nn 2 h.a1356 h.a12456) (add_nonneg (zz (5) h.r1234) (zz
    (-19) h.r2345)))))))) (by ring1)

theorem caseNPPPPPPPN {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t346 : 0 < -x.d34 + x.d36 - x.d46 - 1)
    : False := by
  exact reject (plus (pp 0 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (nn 1 (unitPos x).le h.p23.le)
    (add_nonneg (nn 2 (unitPos x).le h.p34.le) (nn 3 (unitPos x).le h.p45.le))) (add_nonneg (nn 2 (unitPos x).le
    h.p56.le) (add_nonneg (nn 1 (unitPos x).le h.a13456) (nn 1 (unitPos x).le t123.le)))) (add_nonneg (add_nonneg
    (nn 1 (unitPos x).le t345.le) (add_nonneg (nn 1 (unitPos x).le t346.le) (nn 1 h.p34.le t456.le))) (add_nonneg
    (nn 1 h.p45.le t346.le) (add_nonneg (nn 1 h.p46.le t345.le) (zz (1) h.r3456)))))) (by ring1)

theorem caseNPPPPPN {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t235 : 0 < -x.d23 + x.d25 - x.d35 - 1)
    : False := by
  exact reject (plus (pp 7587 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (nn 1099 (unitPos x).le h.p23.le) (add_nonneg (nn 7777 (unitPos x).le h.p34.le) (nn 7331 (unitPos x).le h.p45.le)))
    (add_nonneg (nn 5473 (unitPos x).le h.p56.le) (add_nonneg (nn 1155 (unitPos x).le h.a156) (nn 3853 (unitPos x).le
    h.a13456)))) (add_nonneg (add_nonneg (nn 6223 (unitPos x).le t123.le) (add_nonneg (nn 525 (unitPos x).le
    t124.le) (nn 7833 (unitPos x).le t235.le))) (add_nonneg (nn 5 h.p12.le h.p16.le) (add_nonneg (nn 1890
    h.p12.le h.p23.le) (nn 273 h.p12.le h.p24.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 420 h.p12.le
    h.p45.le) (add_nonneg (nn 1890 h.p12.le t235.le) (nn 60 h.p13.le h.p46.le))) (add_nonneg (nn 45 h.p13.le
    h.a156) (add_nonneg (nn 375 h.p15.le h.p34.le) (nn 5 h.p16.le h.p23.le)))) (add_nonneg (add_nonneg (nn
    65 h.p16.le h.p34.le) (add_nonneg (nn 5 h.p16.le h.p56.le) (nn 5 h.p16.le h.a13456))) (add_nonneg
    (add_nonneg (nn 5 h.p16.le t123.le) (nn 2163 h.p23.le h.p24.le)) (add_nonneg (nn 273 h.p23.le h.p34.le)
    (nn 2583 h.p23.le h.p45.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 1935 h.p23.le
    h.p56.le) (add_nonneg (nn 1890 h.p23.le h.a156) (nn 228 h.p24.le h.p56.le))) (add_nonneg (nn 273
    h.p24.le h.a1256) (add_nonneg (nn 2163 h.p24.le t235.le) (nn 1890 h.p25.le t123.le)))) (add_nonneg
    (add_nonneg (nn 1890 h.p25.le t234.le) (add_nonneg (nn 273 h.p34.le h.p35.le) (nn 420 h.p34.le
    h.p56.le))) (add_nonneg (add_nonneg (nn 273 h.p34.le t235.le) (nn 420 h.p35.le h.a146)) (add_nonneg (nn
    480 h.p36.le h.p45.le) (nn 60 h.p36.le h.p56.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 60 h.p36.le
    h.a1456) (add_nonneg (nn 40 h.p45.le h.a16) (nn 420 h.p45.le t123.le))) (add_nonneg (nn 45 h.p56.le
    h.a1346) (add_nonneg (nn 45 h.p56.le t123.le) (nn 45 h.p56.le t124.le)))) (add_nonneg (add_nonneg (nn 45
    h.a156 h.a1346) (add_nonneg (zz (420) h.r1345) (zz (60) h.r1346))) (add_nonneg (add_nonneg (zz (2163)
    h.r2345) (zz (420) h.r3456)) (add_nonneg (zz (-1890) h.r1235) (zz (-45) h.r1456)))))))) (by ring1)

theorem caseNPPPNPPPPPNPN {x : Data F} (h : Feasible x)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t124 : 0 < -x.d12 + x.d14 - x.d24 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t145 : 0 < -x.d14 + x.d15 - x.d45 - 1)
    : False := by
  exact reject (plus (pp 7 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (nn 8 (unitPos x).le h.p24.le)
    (add_nonneg (nn 1 (unitPos x).le h.p34.le) (nn 10 (unitPos x).le h.p45.le))) (add_nonneg (nn 7 (unitPos x).le
    h.p56.le) (add_nonneg (nn 7 (unitPos x).le h.a13456) (nn 7 (unitPos x).le t345.le)))) (add_nonneg (add_nonneg
    (nn 8 (unitPos x).le t124.le) (add_nonneg (nn 8 (unitPos x).le t135.le) (nn 9 (unitPos x).le t145.le))) (add_nonneg
    (add_nonneg (nn 1 h.p15.le t345.le) (nn 1 h.p35.le t145.le)) (add_nonneg (nn 1 h.p45.le t135.le) (zz (1)
    h.r1345)))))) (by ring1)

theorem caseNPPPNPPN {x : Data F} (h : Feasible x)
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

theorem caseNPPPNN {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < -x.d12 + x.d14 - x.d24 - 1)
    (t134 : 0 < -x.d13 + x.d14 - x.d34 - 1)
    : False := by
  exact reject (plus (pp 0 h.p12 h.p34)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn
    1 h.p12.le h.a1246) (nn 2 h.p12.le h.a12346)) (add_nonneg (nn 9 h.p12.le t234.le) (nn 2 h.p12.le
    t134.le))) (add_nonneg (add_nonneg (nn 1 h.p14.le h.p23.le) (nn 1 h.p23.le h.a1246)) (add_nonneg (nn 2
    h.p23.le t124.le) (add_nonneg (nn 1 h.p24.le h.p34.le) (nn 1 h.p24.le h.p46.le))))) (add_nonneg
    (add_nonneg (add_nonneg (nn 3 h.p24.le h.a1456) (nn 7 h.p24.le t234.le)) (add_nonneg (nn 3 h.p24.le
    t456.le) (nn 6 h.p24.le t134.le))) (add_nonneg (add_nonneg (nn 1 h.p34.le h.a1456) (nn 1 h.p35.le
    t456.le)) (add_nonneg (nn 3 h.p46.le h.a123456) (add_nonneg (nn 7 h.p46.le t234.le) (nn 2 h.p46.le
    t456.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 2 h.p46.le t134.le) (nn 1 h.p56.le
    t456.le)) (add_nonneg (nn 3 h.a1456 h.a1456) (nn 6 h.a1456 t123.le))) (add_nonneg (add_nonneg (nn 9
    h.a1456 t234.le) (nn 6 h.a1456 t456.le)) (add_nonneg (nn 8 h.a1456 t134.le) (add_nonneg (nn 3 t123.le
    t123.le) (nn 10 t123.le t234.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 6 t123.le t456.le) (nn 8
    t123.le t134.le)) (add_nonneg (nn 7 t234.le t234.le) (add_nonneg (nn 9 t234.le t456.le) (nn 12 t234.le
    t134.le)))) (add_nonneg (add_nonneg (nn 1 t345.le t456.le) (nn 2 t456.le t456.le)) (add_nonneg (nn 8
    t456.le t134.le) (add_nonneg (nn 5 t134.le t134.le) (zz (4) h.r1234)))))))) (by ring1)

theorem caseNPPNNPPPPP {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t124 : 0 < -x.d12 + x.d14 - x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    : False := by
  exact reject (plus (pp 37 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (nn 48 (unitPos x).le h.p23.le) (add_nonneg (nn 48 (unitPos x).le h.p45.le) (nn 48 (unitPos x).le h.a1346)))
    (add_nonneg (nn 48 (unitPos x).le t123.le) (add_nonneg (nn 96 (unitPos x).le t456.le) (nn 12 (unitPos x).le
    t134.le)))) (add_nonneg (add_nonneg (nn 24 (unitPos x).le t356.le) (add_nonneg (nn 2 h.p12.le h.p12.le) (nn
    3 h.p12.le h.p16.le))) (add_nonneg (nn 2 h.p12.le h.p23.le) (add_nonneg (nn 2 h.p12.le h.p34.le) (nn 2
    h.p12.le h.p45.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 12 h.p12.le h.p46.le) (add_nonneg (nn 6
    h.p12.le h.p56.le) (nn 2 h.p12.le h.a12356))) (add_nonneg (nn 6 h.p14.le t345.le) (add_nonneg (nn 12
    h.p14.le t356.le) (nn 3 h.p16.le h.p24.le)))) (add_nonneg (add_nonneg (nn 9 h.p16.le h.p34.le)
    (add_nonneg (nn 3 h.p16.le h.p35.le) (nn 3 h.p16.le h.p56.le))) (add_nonneg (nn 3 h.p16.le h.a1356)
    (add_nonneg (nn 3 h.p16.le t124.le) (nn 3 h.p16.le t134.le)))))) (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (nn 12 h.p23.le h.p46.le) (add_nonneg (nn 4 h.p23.le h.p56.le) (nn 2 h.p23.le t345.le)))
    (add_nonneg (nn 8 h.p34.le h.p45.le) (add_nonneg (nn 2 h.p34.le t345.le) (nn 8 h.p34.le t456.le))))
    (add_nonneg (add_nonneg (nn 4 h.p35.le h.p45.le) (add_nonneg (nn 16 h.p35.le h.p56.le) (nn 12 h.p35.le
    h.a1346))) (add_nonneg (nn 16 h.p35.le t456.le) (add_nonneg (nn 12 h.p35.le t134.le) (nn 8 h.p45.le
    h.p45.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 12 h.p45.le h.p56.le) (add_nonneg (nn 8 h.p45.le
    t456.le) (nn 12 h.p45.le t356.le))) (add_nonneg (nn 12 h.p46.le t123.le) (add_nonneg (nn 16 h.p56.le
    h.p56.le) (nn 12 h.p56.le h.a1346)))) (add_nonneg (add_nonneg (nn 4 h.p56.le h.a12346) (add_nonneg (nn
    16 h.p56.le t456.le) (nn 12 h.p56.le t134.le))) (add_nonneg (add_nonneg (nn 6 h.a146 t345.le) (nn 2
    h.a12346 t345.le)) (add_nonneg (zz (12) h.r1346) (zz (-12) h.r3456)))))))) (by ring1)

theorem caseNPPNNPPPPNNPPPPN {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t124 : 0 < -x.d12 + x.d14 - x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < -x.d35 + x.d36 - x.d56 - 1)
    (t125 : 0 < -x.d12 + x.d15 - x.d25 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t256 : 0 < -x.d25 + x.d26 - x.d56 - 1)
    : False := by
  exact reject (plus (pp 10749 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 10271 (unitPos x).le h.p23.le) (nn 8533 (unitPos x).le h.p45.le)) (add_nonneg (nn
    11152 (unitPos x).le h.p56.le) (add_nonneg (nn 5046 (unitPos x).le h.a1346) (nn 3987 (unitPos x).le t123.le))))
    (add_nonneg (add_nonneg (nn 4577 (unitPos x).le t124.le) (nn 3110 (unitPos x).le t134.le)) (add_nonneg (nn 10975
    (unitPos x).le t346.le) (add_nonneg (nn 2127 (unitPos x).le t125.le) (nn 2479 (unitPos x).le t256.le)))))
    (add_nonneg (add_nonneg (add_nonneg (nn 50 h.p12.le h.p12.le) (nn 166 h.p12.le h.p23.le)) (add_nonneg
    (nn 3561 h.p12.le h.p34.le) (add_nonneg (nn 1929 h.p12.le h.p45.le) (nn 1863 h.p12.le h.p56.le))))
    (add_nonneg (add_nonneg (nn 22 h.p12.le h.a16) (nn 50 h.p12.le t123.le)) (add_nonneg (nn 2446 h.p12.le
    t356.le) (add_nonneg (nn 58 h.p12.le t145.le) (nn 25 h.p13.le t124.le)))))) (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 25 h.p13.le t125.le) (nn 50 h.p14.le h.a1346)) (add_nonneg (nn 105 h.p14.le
    t346.le) (add_nonneg (nn 58 h.p23.le h.p23.le) (nn 58 h.p23.le h.p24.le)))) (add_nonneg (add_nonneg (nn
    58 h.p23.le h.p34.le) (nn 1995 h.p23.le h.p45.le)) (add_nonneg (nn 691 h.p23.le h.p56.le) (add_nonneg
    (nn 55 h.p23.le h.a16) (nn 58 h.p23.le t123.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 666 h.p23.le
    t456.le) (nn 58 h.p23.le t124.le)) (add_nonneg (nn 1615 h.p23.le t346.le) (add_nonneg (nn 1238 h.p24.le
    h.p56.le) (nn 3511 h.p25.le h.p34.le)))) (add_nonneg (add_nonneg (nn 33 h.p25.le h.a1346) (add_nonneg
    (nn 33 h.p34.le h.p45.le) (nn 4086 h.p34.le h.p56.le))) (add_nonneg (nn 1637 h.p34.le h.a1346)
    (add_nonneg (nn 1615 h.p34.le t123.le) (nn 47 h.p34.le t134.le))))))) (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (add_nonneg (nn 1615 h.p34.le t346.le) (nn 1921 h.p34.le t125.le)) (add_nonneg
    (nn 4061 h.p34.le t256.le) (add_nonneg (nn 1846 h.p35.le h.p45.le) (nn 1813 h.p36.le h.a1346))))
    (add_nonneg (add_nonneg (nn 1615 h.p36.le t234.le) (nn 1846 h.p36.le t134.le)) (add_nonneg (nn 33
    h.p45.le h.p45.le) (add_nonneg (nn 3692 h.p45.le h.p56.le) (nn 55 h.p45.le h.a16))))) (add_nonneg
    (add_nonneg (add_nonneg (nn 1904 h.p45.le t123.le) (nn 33 h.p45.le t456.le)) (add_nonneg (nn 25 h.p45.le
    t134.le) (add_nonneg (nn 1846 h.p45.le t356.le) (nn 22 h.p46.le t134.le)))) (add_nonneg (add_nonneg (nn
    550 h.p46.le t356.le) (nn 1813 h.p46.le t256.le)) (add_nonneg (nn 1813 h.p56.le h.p56.le) (add_nonneg
    (nn 22 h.p56.le h.a16) (nn 1813 h.p56.le t456.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (nn 1896 h.p56.le t124.le) (nn 1846 h.p56.le t236.le)) (add_nonneg (nn 22 h.a16 h.a1346) (add_nonneg (nn
    22 h.a16 t123.le) (nn 22 h.a16 t456.le)))) (add_nonneg (add_nonneg (nn 550 h.a1246 t356.le) (nn 33
    h.a1346 t145.le)) (add_nonneg (nn 33 h.a1346 t236.le) (add_nonneg (nn 25 h.a13456 t234.le) (nn 58
    t123.le t145.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 25 t345.le t124.le) (nn 1846 t456.le
    t236.le)) (add_nonneg (nn 1929 t124.le t356.le) (add_nonneg (zz (58) h.r1235) (zz (1954) h.r1345))))
    (add_nonneg (add_nonneg (zz (22) h.r1346) (add_nonneg (zz (4094) h.r2346) (zz (1846) h.r2456)))
    (add_nonneg (zz (-33) h.r1236) (add_nonneg (zz (-33) h.r1456) (zz (-2504) h.r2345))))))))) (by ring1)

theorem caseNPNPPPN {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t235 : 0 < -x.d23 + x.d25 - x.d35 - 1)
    : False := by
  exact reject (plus (pp 10 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 5
    (unitPos x).le h.p23.le) (add_nonneg (nn 15 (unitPos x).le h.p34.le) (nn 13 (unitPos x).le h.p45.le))) (add_nonneg
    (nn 9 (unitPos x).le h.p56.le) (add_nonneg (nn 2 (unitPos x).le h.a156) (nn 7 (unitPos x).le h.a1256)))) (add_nonneg
    (add_nonneg (nn 4 (unitPos x).le t123.le) (add_nonneg (nn 11 (unitPos x).le t345.le) (nn 13 (unitPos x).le
    t235.le))) (add_nonneg (add_nonneg (nn 2 h.p12.le h.p23.le) (nn 1 h.p12.le t235.le)) (add_nonneg (nn 1
    h.p13.le t235.le) (nn 1 h.p23.le h.p23.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 1 h.p23.le
    h.p24.le) (add_nonneg (nn 1 h.p23.le h.p34.le) (nn 2 h.p23.le h.p45.le))) (add_nonneg (add_nonneg (nn 2
    h.p23.le h.p56.le) (nn 2 h.p23.le h.a156)) (add_nonneg (nn 1 h.p23.le t123.le) (nn 1 h.p24.le
    t235.le)))) (add_nonneg (add_nonneg (nn 1 h.p25.le t123.le) (add_nonneg (nn 1 h.p25.le t234.le) (nn 1
    h.p34.le t235.le))) (add_nonneg (add_nonneg (nn 1 h.p35.le t123.le) (nn 1 h.p35.le t234.le)) (add_nonneg
    (zz (2) h.r2345) (zz (-2) h.r1235))))))) (by ring1)

theorem caseNPNPNPPNPPNN {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t124 : 0 < -x.d12 + x.d14 - x.d24 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < -x.d24 + x.d25 - x.d45 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t135 : 0 < -x.d13 + x.d15 - x.d35 - 1)
    : False := by
  exact reject (plus (pp 9 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (nn 1 (unitPos x).le h.p23.le) (add_nonneg (nn 1 (unitPos x).le h.p26.le) (nn 8 (unitPos x).le h.p45.le)))
    (add_nonneg (add_nonneg (nn 3 (unitPos x).le h.p46.le) (nn 7 (unitPos x).le h.p56.le)) (add_nonneg (nn 6
    (unitPos x).le h.a156) (nn 6 (unitPos x).le t123.le)))) (add_nonneg (add_nonneg (nn 6 (unitPos x).le t234.le)
    (add_nonneg (nn 1 (unitPos x).le t345.le) (nn 1 (unitPos x).le t124.le))) (add_nonneg (add_nonneg (nn 5
    (unitPos x).le t245.le) (nn 2 (unitPos x).le t346.le)) (add_nonneg (nn 7 (unitPos x).le t135.le) (nn 1 h.p12.le
    h.p26.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 2 h.p12.le h.p34.le) (add_nonneg (nn 1 h.p12.le
    h.p45.le) (nn 1 h.p12.le t345.le))) (add_nonneg (add_nonneg (nn 1 h.p13.le t234.le) (nn 2 h.p14.le
    h.p23.le)) (add_nonneg (nn 1 h.p23.le h.p26.le) (nn 2 h.p23.le h.p45.le)))) (add_nonneg (add_nonneg
    (add_nonneg (nn 1 h.p23.le h.p46.le) (nn 1 h.p23.le h.p56.le)) (add_nonneg (nn 1 h.p23.le t345.le) (nn 1
    h.p23.le t346.le))) (add_nonneg (add_nonneg (nn 1 h.p23.le t135.le) (nn 1 h.p24.le h.p45.le))
    (add_nonneg (nn 1 h.p24.le h.a156) (nn 1 h.p25.le h.a156)))))) (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (nn 1 h.p25.le t345.le) (add_nonneg (nn 1 h.p25.le t346.le) (nn 1 h.p25.le t135.le)))
    (add_nonneg (add_nonneg (nn 3 h.p26.le h.p34.le) (nn 1 h.p26.le h.p56.le)) (add_nonneg (nn 1 h.p26.le
    h.a156) (nn 1 h.p26.le t123.le)))) (add_nonneg (add_nonneg (nn 2 h.p26.le t345.le) (add_nonneg (nn 1
    h.p26.le t135.le) (nn 1 h.p34.le h.p45.le))) (add_nonneg (add_nonneg (nn 1 h.p34.le t345.le) (nn 1
    h.p34.le t346.le)) (add_nonneg (nn 1 h.p34.le t135.le) (nn 1 h.p36.le t234.le))))) (add_nonneg
    (add_nonneg (add_nonneg (nn 1 h.p45.le h.p45.le) (add_nonneg (nn 1 h.p45.le h.p46.le) (nn 1 h.p45.le
    h.p56.le))) (add_nonneg (add_nonneg (nn 1 h.p45.le t123.le) (nn 1 h.p45.le t245.le)) (add_nonneg (nn 1
    h.p46.le t345.le) (nn 1 h.p56.le t245.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 1 h.a146 t235.le)
    (zz (1) h.r1234)) (add_nonneg (zz (1) h.r1235) (zz (1) h.r1345))) (add_nonneg (add_nonneg (zz (1)
    h.r2346) (zz (1) h.r2356)) (add_nonneg (zz (-1) h.r1245) (zz (-2) h.r2456)))))))) (by ring1)

theorem caseNNPP {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    : False := by
  exact reject (plus (pp 12977 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 144 (unitPos x).le h.p16.le) (nn 9138 (unitPos x).le h.p34.le)) (add_nonneg (nn 5793
    (unitPos x).le h.p56.le) (nn 5328 (unitPos x).le h.a1456))) (add_nonneg (add_nonneg (nn 7802 (unitPos x).le t123.le)
    (nn 16201 (unitPos x).le t234.le)) (add_nonneg (nn 4953 (unitPos x).le t345.le) (add_nonneg (nn 3798 (unitPos x).le
    t456.le) (nn 4466 h.p12.le h.p23.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 105 h.p12.le h.p26.le)
    (nn 420 h.p12.le h.p35.le)) (add_nonneg (nn 396 h.p12.le h.p45.le) (nn 441 h.p12.le h.p46.le)))
    (add_nonneg (add_nonneg (nn 144 h.p12.le h.p56.le) (nn 252 h.p12.le h.a12456)) (add_nonneg (nn 466
    h.p12.le h.a13456) (add_nonneg (nn 4574 h.p12.le t234.le) (nn 442 h.p13.le t234.le)))))) (add_nonneg
    (add_nonneg (add_nonneg (add_nonneg (nn 144 h.p15.le h.p34.le) (nn 144 h.p16.le h.p35.le)) (add_nonneg
    (nn 4466 h.p23.le h.p23.le) (nn 105 h.p23.le h.p26.le))) (add_nonneg (add_nonneg (nn 4466 h.p23.le
    h.p35.le) (nn 105 h.p23.le h.p36.le)) (add_nonneg (nn 732 h.p23.le h.p45.le) (add_nonneg (nn 4946
    h.p23.le h.p56.le) (nn 5184 h.p23.le h.a1456))))) (add_nonneg (add_nonneg (add_nonneg (nn 144 h.p23.le
    t123.le) (nn 4322 h.p23.le t234.le)) (add_nonneg (nn 4466 h.p23.le t345.le) (nn 4574 h.p24.le t123.le)))
    (add_nonneg (add_nonneg (nn 420 h.p25.le h.p34.le) (nn 84 h.p25.le t456.le)) (add_nonneg (nn 525
    h.p26.le h.p45.le) (add_nonneg (nn 105 h.p26.le h.p56.le) (nn 105 h.p26.le h.a12456))))))) (add_nonneg
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 105 h.p26.le t234.le) (nn 105 h.p34.le h.p36.le))
    (add_nonneg (nn 1005 h.p34.le h.p56.le) (nn 550 h.p34.le h.a12456))) (add_nonneg (add_nonneg (nn 298
    h.p34.le t234.le) (nn 144 h.p35.le h.a146)) (add_nonneg (nn 588 h.p35.le h.a1246) (add_nonneg (nn 837
    h.p36.le h.p45.le) (nn 144 h.p36.le h.p56.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 144 h.p36.le
    h.a156) (nn 144 h.p36.le t123.le)) (add_nonneg (nn 105 h.p36.le t234.le) (nn 84 h.p45.le h.a1256)))
    (add_nonneg (add_nonneg (nn 252 h.p45.le h.a12456) (nn 466 h.p45.le h.a13456)) (add_nonneg (nn 168
    h.p45.le t345.le) (add_nonneg (nn 441 h.p46.le h.p56.le) (nn 336 h.p46.le h.a1256)))))) (add_nonneg
    (add_nonneg (add_nonneg (add_nonneg (nn 105 h.p46.le h.a1356) (nn 105 h.p46.le t123.le)) (add_nonneg (nn
    84 h.p56.le h.a1256) (nn 168 h.p56.le h.a12356))) (add_nonneg (add_nonneg (nn 466 h.p56.le h.a13456) (nn
    144 h.a136 t123.le)) (add_nonneg (nn 168 h.a1356 h.a12456) (add_nonneg (nn 252 h.a12456 h.a12456) (nn
    252 h.a12456 t234.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 298 h.a13456 h.a13456) (nn 154
    h.a13456 t123.le)) (add_nonneg (zz (144) h.r1345) (zz (144) h.r1356))) (add_nonneg (add_nonneg (zz (420)
    h.r2345) (zz (420) h.r2456)) (add_nonneg (zz (837) h.r3456) (add_nonneg (zz (-5184) h.r1234) (zz (-105)
    h.r2346))))))))) (by ring1)

end Soifer.Fan
