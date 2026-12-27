import FanData
noncomputable section
namespace Soifer.Fan
variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

/- These twelve leaves use the same two cuts under a relabeling.
In leaf1 compare [025] with 2 and then [015] with 3/2. The P, NP and NN
certificates include the weak inequalities, so equality is covered. -/

theorem ear1P {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t356 : 0 < -x.d35 + x.d36 - x.d56 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    (w0 : 0 ≤ x.d25 - 2)
    : False := by
  exact reject (plus (pp 2711 (unitPos x) t123)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (nn 30130 (unitPos x).le h.a12346) (add_nonneg (nn 63732 (unitPos x).le h.p12.le) (nn 34390
    (unitPos x).le t256.le))) (add_nonneg (add_nonneg (nn 49842 (unitPos x).le t356.le) (nn 7004 t234.le t234.le))
    (add_nonneg (nn 948 t234.le t134.le) (nn 4348 t234.le h.p34.le)))) (add_nonneg (add_nonneg (nn 16163
    t234.le t345.le) (add_nonneg (nn 5282 t234.le t124.le) (nn 1722 t234.le t245.le))) (add_nonneg
    (add_nonneg (nn 1926 t234.le h.p14.le) (nn 4304 t234.le t145.le)) (add_nonneg (nn 23968 t234.le
    h.p45.le) (nn 7004 t234.le h.a12346))))) (add_nonneg (add_nonneg (add_nonneg (nn 1868 t234.le h.p12.le)
    (add_nonneg (nn 2772 t234.le h.p16.le) (nn 146 t234.le t256.le))) (add_nonneg (add_nonneg (nn 1722
    t234.le w0) (nn 948 t134.le h.p45.le)) (add_nonneg (nn 948 t134.le h.a12346) (nn 1532 t134.le
    h.p12.le)))) (add_nonneg (add_nonneg (nn 11906 t134.le w0) (add_nonneg (nn 4348 h.p34.le h.a12346) (nn
    5296 h.p34.le h.p12.le))) (add_nonneg (add_nonneg (nn 5296 h.p34.le h.p56.le) (nn 9630 h.p34.le
    t256.le)) (add_nonneg (nn 5296 h.p34.le w0) (nn 7004 t345.le t124.le)))))) (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 21459 t345.le h.p24.le) (add_nonneg (nn 7004 t345.le h.p14.le) (nn 16163
    t345.le h.p45.le))) (add_nonneg (add_nonneg (nn 38837 t345.le t456.le) (nn 16163 t345.le (unitPos x).le))
    (add_nonneg (nn 16163 t345.le h.p12.le) (nn 16163 t345.le h.a12346)))) (add_nonneg (add_nonneg (nn 43959
    t345.le h.p56.le) (add_nonneg (nn 11468 t345.le t156.le) (nn 10958 t124.le h.p45.le))) (add_nonneg
    (add_nonneg (nn 730 t124.le h.a12346) (nn 584 t124.le t123.le)) (add_nonneg (nn 438 t124.le h.p56.le)
    (nn 3720 t124.le t356.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 6420 h.p24.le t123.le) (add_nonneg
    (nn 5910 h.p24.le t356.le) (nn 6736 t245.le h.p45.le))) (add_nonneg (add_nonneg (nn 6274 t245.le
    h.a12346) (nn 146 t245.le h.p12.le)) (add_nonneg (nn 10374 t245.le h.p16.le) (nn 146 t245.le t256.le))))
    (add_nonneg (add_nonneg (add_nonneg (nn 584 h.p14.le t123.le) (nn 948 h.p14.le t356.le)) (add_nonneg (nn
    11906 t145.le h.p45.le) (nn 1678 t145.le h.a12346))) (add_nonneg (add_nonneg (nn 1532 t145.le h.p12.le)
    (nn 7952 t145.le h.p23.le)) (add_nonneg (nn 7602 t145.le t256.le) (nn 11468 t145.le t356.le)))))))
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 6342 h.p45.le t456.le) (add_nonneg (nn
    316 h.p45.le (unitPos x).le) (nn 316 h.p45.le h.p12.le))) (add_nonneg (add_nonneg (nn 316 h.p45.le h.a12346)
    (nn 11322 h.p45.le h.p12.le)) (add_nonneg (nn 11638 h.p45.le h.p56.le) (nn 438 h.p45.le t156.le))))
    (add_nonneg (add_nonneg (nn 1444 h.p45.le t256.le) (add_nonneg (nn 11206 h.p45.le t356.le) (nn 10374
    h.p46.le h.a12346))) (add_nonneg (add_nonneg (nn 146 h.p46.le t256.le) (nn 11638 h.p46.le w0))
    (add_nonneg (nn 10374 t456.le t456.le) (nn 7748 t456.le t123.le))))) (add_nonneg (add_nonneg (add_nonneg
    (nn 10958 t456.le h.p12.le) (add_nonneg (nn 29590 t456.le h.p56.le) (nn 2456 t456.le w0))) (add_nonneg
    (add_nonneg (nn 146 (unitPos x).le t256.le) (nn 146 h.p12.le t256.le)) (add_nonneg (nn 146 h.a12346 t256.le)
    (nn 9804 (unitPos x).le w0)))) (add_nonneg (add_nonneg (nn 4902 h.p16.le w0) (add_nonneg (nn 4902 h.a1346
    w0) (nn 4902 t156.le w0))) (add_nonneg (add_nonneg (nn 8696 h.a12346 h.p56.le) (nn 146 h.a12346
    h.p16.le)) (add_nonneg (nn 146 h.a12346 t156.le) (nn 6274 (unitPos x).le w0)))))) (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 6274 h.p56.le w0) (add_nonneg (nn 6274 h.a12346 w0) (nn 146 h.p12.le
    h.p12.le))) (add_nonneg (add_nonneg (nn 19216 h.p12.le h.p56.le) (nn 146 h.p12.le h.p26.le)) (add_nonneg
    (nn 5472 h.p15.le w0) (nn 19216 h.p56.le h.p56.le)))) (add_nonneg (add_nonneg (nn 6776 h.p56.le w0)
    (add_nonneg (nn 948 h.p23.le h.p16.le) (nn 146 t125.le t256.le))) (add_nonneg (add_nonneg (nn 16590
    h.p25.le t356.le) (nn 1094 t156.le w0)) (add_nonneg (nn 3720 t135.le t256.le) (nn 12870 h.p35.le
    t256.le))))) (add_nonneg (add_nonneg (add_nonneg (zz (7952) h.r1234) (add_nonneg (zz (-10724) h.r1235)
    (zz (3720) h.r1236))) (add_nonneg (add_nonneg (zz (4304) h.r1245) (zz (7602) h.r1246)) (add_nonneg (zz
    (-11468) h.r1256) (zz (8696) h.r1345)))) (add_nonneg (add_nonneg (add_nonneg (zz (-8696) h.r1346) (zz
    (11468) h.r1356)) (add_nonneg (zz (-1532) h.r1456) (zz (21930) h.r2345))) (add_nonneg (add_nonneg (zz
    (-9630) h.r2346) (zz (-16590) h.r2356)) (add_nonneg (zz (-9192) h.r2456) (zz (22674) h.r3456)))))))))
    (by ring1)

theorem ear1NP {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < -x.d35 + x.d36 - x.d56 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t146 : 0 < x.d14 - x.d16 + x.d46 - 1)
    (t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    (w0 : 0 ≤ -x.d25 + 2)
    (w1 : 0 ≤ 2 * x.d15 - 3)
    : False := by
  exact reject (plus (pp 3498771 (unitPos x) t123)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 647576 (unitPos x).le h.a12346) (add_nonneg (nn 2934028 (unitPos x).le t256.le) (nn
    1164068 (unitPos x).le t356.le))) (add_nonneg (nn 371776 t234.le t234.le) (add_nonneg (nn 189544 t234.le
    t134.le) (nn 371776 t234.le t124.le)))) (add_nonneg (add_nonneg (nn 750864 t234.le t145.le) (add_nonneg
    (nn 1915032 t234.le h.p45.le) (nn 371776 t234.le t456.le))) (add_nonneg (nn 371776 t234.le h.a12346)
    (add_nonneg (nn 8544 t234.le h.p56.le) (nn 391780 t234.le h.p16.le))))) (add_nonneg (add_nonneg
    (add_nonneg (nn 1385551 t134.le t345.le) (add_nonneg (nn 378312 t134.le h.p12.le) (nn 1178340 t134.le
    h.p56.le))) (add_nonneg (nn 1428884 t134.le t126.le) (add_nonneg (nn 725448 t134.le t256.le) (nn 189544
    h.p34.le h.a12346)))) (add_nonneg (add_nonneg (nn 333668 h.p34.le h.p16.le) (add_nonneg (nn 1103760
    t345.le t124.le) (nn 703436 t345.le t245.le))) (add_nonneg (add_nonneg (nn 682115 t345.le h.p14.le) (nn
    682115 t345.le h.p45.le)) (add_nonneg (nn 3253055 t345.le t456.le) (nn 1385551 t345.le h.a1346))))))
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 703436 t345.le h.p15.le) (add_nonneg (nn 1385551
    t345.le h.p56.le) (nn 1867504 t345.le t256.le))) (add_nonneg (nn 703436 t346.le t125.le) (add_nonneg (nn
    1915032 t124.le h.p45.le) (nn 1617652 t124.le t456.le)))) (add_nonneg (add_nonneg (nn 1617652 t124.le
    h.a12346) (add_nonneg (nn 1617652 t124.le t123.le) (nn 1971324 t124.le h.p16.le))) (add_nonneg (nn
    172672 t124.le t156.le) (add_nonneg (nn 1385436 h.p24.le w1) (nn 189544 t245.le t145.le))))) (add_nonneg
    (add_nonneg (add_nonneg (nn 1164068 t245.le t356.le) (add_nonneg (nn 94772 t245.le w1) (nn 229404
    t246.le w1))) (add_nonneg (nn 1915032 h.p14.le h.p45.le) (add_nonneg (nn 369768 h.p14.le h.p16.le) (nn
    703436 h.p14.le t256.le)))) (add_nonneg (add_nonneg (nn 3941660 h.p14.le w0) (add_nonneg (nn 1617652
    t145.le t123.le) (nn 189544 t145.le h.p12.le))) (add_nonneg (add_nonneg (nn 703436 t145.le t356.le) (nn
    86336 t146.le w1)) (add_nonneg (nn 1915032 h.p45.le h.p45.le) (nn 1915032 h.p45.le t456.le)))))))
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 753564 h.p45.le (unitPos x).le) (add_nonneg
    (nn 753564 h.p45.le h.p12.le) (nn 753564 h.p45.le h.a12346))) (add_nonneg (nn 1369732 h.p45.le h.p12.le)
    (add_nonneg (nn 180224 h.p45.le h.p15.le) (nn 2618468 h.p45.le h.p56.le)))) (add_nonneg (add_nonneg (nn
    458808 h.p45.le t126.le) (add_nonneg (nn 837120 h.p45.le t256.le) (nn 647576 h.p45.le w0))) (add_nonneg
    (nn 1351012 h.p46.le h.a12346) (add_nonneg (nn 1170788 h.p46.le h.p12.le) (nn 1677960 t456.le
    t456.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 326948 t456.le h.a12346) (add_nonneg (nn 513892
    t456.le t123.le) (nn 2561620 t456.le h.p56.le))) (add_nonneg (nn 696716 t456.le t125.le) (add_nonneg (nn
    467352 t456.le h.p26.le) (nn 467352 t456.le t256.le)))) (add_nonneg (add_nonneg (nn 790188 t456.le w1)
    (add_nonneg (nn 4272 (unitPos x).le w1) (nn 4272 h.p16.le w1))) (add_nonneg (add_nonneg (nn 4272 h.a1346 w1)
    (nn 82064 (unitPos x).le w1)) (add_nonneg (nn 82064 h.p16.le w1) (nn 82064 h.a12346 w1)))))) (add_nonneg
    (add_nonneg (add_nonneg (add_nonneg (nn 378312 h.a1346 w0) (add_nonneg (nn 189544 h.a12346 h.p13.le) (nn
    90112 (unitPos x).le w1))) (add_nonneg (nn 90112 h.p56.le w1) (add_nonneg (nn 90112 h.a1346 w1) (nn 988796
    t123.le h.p56.le)))) (add_nonneg (add_nonneg (nn 1428884 t123.le t156.le) (add_nonneg (nn 369768
    h.p12.le t156.le) (nn 1351012 h.p56.le h.p56.le))) (add_nonneg (nn 333668 h.p23.le h.p16.le) (add_nonneg
    (nn 458808 h.p25.le h.p16.le) (zz (1807196) h.r1234))))) (add_nonneg (add_nonneg (add_nonneg (zz
    (-1103760) h.r1235) (add_nonneg (zz (-703436) h.r1236) (zz (4153216) h.r1245))) (add_nonneg (zz
    (1406872) h.r1246) (add_nonneg (zz (458808) h.r1256) (zz (-1103760) h.r1345)))) (add_nonneg (add_nonneg
    (zz (-703436) h.r1346) (add_nonneg (zz (-458808) h.r1456) (zz (2971264) h.r2345))) (add_nonneg
    (add_nonneg (zz (-1164068) h.r2346) (zz (1867504) h.r2356)) (add_nonneg (zz (-2245816) h.r2456) (zz
    (1867504) h.r3456))))))))) (by ring1)

theorem ear1NN {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < -x.d35 + x.d36 - x.d56 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    (w0 : 0 ≤ -x.d25 + 2)
    (w1 : 0 ≤ -2 * x.d15 + 3)
    : False := by
  exact reject (plus (pp 12983459 (unitPos x) t123)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 25555530 (unitPos x).le h.p12.le) (add_nonneg (nn 15700440 (unitPos x).le h.p16.le)
    (nn 613150 t234.le t234.le))) (add_nonneg (nn 315315 t234.le h.p34.le) (add_nonneg (nn 2904195 t234.le
    t345.le) (nn 613150 t234.le t245.le)))) (add_nonneg (add_nonneg (nn 10395966 t234.le h.p45.le)
    (add_nonneg (nn 238510 t234.le t456.le) (nn 3346870 t234.le (unitPos x).le))) (add_nonneg (add_nonneg (nn
    3346870 t234.le h.p56.le) (nn 3346870 t234.le h.a12346)) (add_nonneg (nn 639190 t234.le h.p12.le) (nn
    443055 t234.le h.p56.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 4104240 t234.le t126.le)
    (add_nonneg (nn 4104240 t234.le t256.le) (nn 756315 t234.le t356.le))) (add_nonneg (add_nonneg (nn
    3491090 t234.le w0) (nn 3470145 t234.le w1)) (add_nonneg (nn 920220 t134.le t126.le) (nn 1073940
    h.p34.le t124.le)))) (add_nonneg (add_nonneg (nn 315315 h.p34.le h.a12346) (add_nonneg (nn 689955
    h.p34.le h.p12.le) (nn 315315 h.p34.le h.p56.le))) (add_nonneg (add_nonneg (nn 187320 h.p34.le w1) (nn
    2520210 t345.le h.p24.le)) (add_nonneg (nn 1073940 t345.le h.p14.le) (nn 2904195 t345.le h.p45.le))))))
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 7481775 t345.le t456.le) (add_nonneg (nn 2904195
    t345.le (unitPos x).le) (nn 2904195 t345.le h.p56.le))) (add_nonneg (nn 2904195 t345.le h.a12346)
    (add_nonneg (nn 3252795 t345.le h.p15.le) (nn 1737855 t345.le h.p56.le)))) (add_nonneg (add_nonneg (nn
    2839725 t345.le t156.le) (add_nonneg (nn 1830255 t345.le t126.le) (nn 4675860 t346.le t124.le)))
    (add_nonneg (add_nonneg (nn 1830255 t346.le w0) (nn 9205476 t124.le h.p45.le)) (add_nonneg (nn 7784220
    t124.le h.a12346) (nn 920220 t124.le t123.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 4130280
    t124.le h.p12.le) (add_nonneg (nn 5357940 t124.le h.p56.le) (nn 13707540 t124.le h.p16.le))) (add_nonneg
    (add_nonneg (nn 1448580 h.p24.le t123.le) (nn 1949115 t245.le h.p45.le)) (add_nonneg (nn 2681700 t246.le
    t123.le) (nn 12787320 h.p14.le h.p16.le)))) (add_nonneg (add_nonneg (nn 12787320 h.p14.le t256.le)
    (add_nonneg (nn 22409310 h.p14.le w0) (nn 8131536 t145.le h.p45.le))) (add_nonneg (add_nonneg (nn
    3108360 t145.le h.a12346) (nn 1294860 t145.le t123.le)) (add_nonneg (nn 374640 t145.le h.p13.le) (nn
    4104240 t145.le t256.le))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 5018580
    t145.le t356.le) (add_nonneg (nn 1422540 t145.le w0) (nn 9390696 h.p45.le t456.le))) (add_nonneg (nn
    9706011 h.p45.le h.a12346) (add_nonneg (nn 23099265 h.p45.le h.p12.le) (nn 11308311 h.p45.le
    h.p56.le)))) (add_nonneg (add_nonneg (nn 11185020 h.p45.le h.p16.le) (add_nonneg (nn 1949115 h.p45.le
    t256.le) (nn 315315 h.p45.le t356.le))) (add_nonneg (add_nonneg (nn 5895477 h.p45.le w1) (nn 3887625
    t456.le t456.le)) (add_nonneg (nn 6621345 t456.le h.a12346) (nn 7012740 t456.le t123.le))))) (add_nonneg
    (add_nonneg (add_nonneg (nn 12379605 t456.le h.p12.le) (add_nonneg (nn 8486940 t456.le h.p56.le) (nn
    2681700 t456.le t256.le))) (add_nonneg (add_nonneg (nn 756315 t456.le t356.le) (nn 6914985 t456.le w1))
    (add_nonneg (nn 2681700 (unitPos x).le t256.le) (nn 2681700 h.p16.le t256.le)))) (add_nonneg (add_nonneg (nn
    2681700 h.a12346 t256.le) (add_nonneg (nn 2733720 h.a12346 (unitPos x).le) (nn 2733720 h.a12346 h.p56.le)))
    (add_nonneg (add_nonneg (nn 2733720 h.a12346 h.a12346) (nn 4599315 h.a12346 h.p56.le)) (add_nonneg (nn
    756315 h.a12346 t356.le) (nn 3371655 h.a12346 w0)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (nn 2103285 h.a12346 w1) (add_nonneg (nn 920220 t123.le t156.le) (nn 3371655 h.p12.le h.p56.le)))
    (add_nonneg (add_nonneg (nn 12787320 h.p12.le t156.le) (nn 1830255 h.p12.le t356.le)) (add_nonneg (nn
    689955 h.p12.le w0) (nn 9863805 h.p12.le w1)))) (add_nonneg (add_nonneg (nn 4599315 h.p56.le h.p56.le)
    (add_nonneg (nn 756315 h.p56.le t356.le) (nn 9249975 h.p56.le w1))) (add_nonneg (add_nonneg (nn 689955
    h.p23.le w0) (nn 1422540 h.p16.le t235.le)) (add_nonneg (nn 2681700 t156.le t256.le) (nn 536970 t356.le
    w1))))) (add_nonneg (add_nonneg (add_nonneg (zz (5050500) h.r1234) (add_nonneg (zz (-3601920) h.r1236)
    (zz (6940290) h.r1245))) (add_nonneg (add_nonneg (zz (17811780) h.r1246) (zz (-1422540) h.r1256))
    (add_nonneg (zz (6092520) h.r1345) (zz (-9694440) h.r1346)))) (add_nonneg (add_nonneg (zz (6092520)
    h.r1356) (add_nonneg (zz (6515040) h.r1456) (zz (-1140300) h.r2345))) (add_nonneg (add_nonneg (zz
    (5432175) h.r2346) (zz (-1830255) h.r2356)) (add_nonneg (zz (-1541400) h.r2456) (zz (4577580)
    h.r3456))))))))) (by ring1)

theorem leaf1 {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < -x.d35 + x.d36 - x.d56 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (_t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (_t136 : 0 < x.d13 - x.d16 + x.d36 - 1)
    (t146 : 0 < x.d14 - x.d16 + x.d46 - 1)
    (t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    : False := by
  rcases le_total 0 (x.d25 - 2) with w0|hz
  · exact ear1P h t123 t234 t345 t456 t124 t134 t245 t356 t125 t135 t145 t256 t156 w0
  · have w0 : 0 ≤ -x.d25 + 2 := by linarith only [hz]
    rcases le_total 0 (2 * x.d15 - 3) with w1|hz
    · exact ear1NP h t123 t234 t345 t456 t124 t134 t245 t346 t356 t125 t145 t246 t256 t126 t146 t156 w0 w1
    · have w1 : 0 ≤ -2 * x.d15 + 3 := by linarith only [hz]
      exact ear1NN h t123 t234 t345 t456 t124 t134 t235 t245 t346 t356 t145 t246 t256 t126 t156 w0 w1

theorem ear2P {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < -x.d35 + x.d36 - x.d56 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t256 : 0 < -x.d25 + x.d26 - x.d56 - 1)
    (t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    (w0 : 0 ≤ x.d24 - x.d25 + x.d45 - 2)
    : False := by
  exact reject (plus (pp 2711 (unitPos x) t123)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (nn 30130 (unitPos x).le h.a12346) (add_nonneg (nn 63732 (unitPos x).le t234.le) (nn 34390
    (unitPos x).le t256.le))) (add_nonneg (nn 49842 (unitPos x).le t156.le) (add_nonneg (nn 7004 h.p12.le h.p12.le)
    (nn 948 h.p12.le h.p13.le)))) (add_nonneg (add_nonneg (nn 4348 h.p12.le h.p14.le) (add_nonneg (nn 16163
    h.p12.le h.p15.le) (nn 5282 h.p12.le h.p23.le))) (add_nonneg (nn 1722 h.p12.le h.p25.le) (add_nonneg (nn
    1926 h.p12.le h.p34.le) (nn 4304 h.p12.le h.p35.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 23968
    h.p12.le h.p45.le) (add_nonneg (nn 7004 h.p12.le h.a12346) (nn 1868 h.p12.le t234.le))) (add_nonneg (nn
    2772 h.p12.le t346.le) (add_nonneg (nn 146 h.p12.le t256.le) (nn 1722 h.p12.le w0)))) (add_nonneg
    (add_nonneg (nn 948 h.p13.le h.p45.le) (add_nonneg (nn 948 h.p13.le h.a12346) (nn 1532 h.p13.le
    t234.le))) (add_nonneg (add_nonneg (nn 11906 h.p13.le w0) (nn 4348 h.p14.le h.a12346)) (add_nonneg (nn
    5296 h.p14.le t234.le) (nn 5296 h.p14.le t456.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (nn 9630 h.p14.le t256.le) (add_nonneg (nn 5296 h.p14.le w0) (nn 7004 h.p15.le h.p23.le))) (add_nonneg
    (nn 21459 h.p15.le h.p24.le) (add_nonneg (nn 7004 h.p15.le h.p34.le) (nn 16163 h.p15.le h.p45.le))))
    (add_nonneg (add_nonneg (nn 38837 h.p15.le h.p56.le) (add_nonneg (nn 16163 h.p15.le h.a1246) (nn 43959
    h.p15.le t456.le))) (add_nonneg (add_nonneg (nn 11468 h.p15.le t356.le) (nn 10958 h.p23.le h.p45.le))
    (add_nonneg (nn 730 h.p23.le h.a12346) (nn 584 h.p23.le t123.le))))) (add_nonneg (add_nonneg (add_nonneg
    (nn 438 h.p23.le t456.le) (add_nonneg (nn 3720 h.p23.le t156.le) (nn 6420 h.p24.le t123.le)))
    (add_nonneg (nn 5910 h.p24.le t156.le) (add_nonneg (nn 6736 h.p25.le h.p45.le) (nn 6274 h.p25.le
    h.a12346)))) (add_nonneg (add_nonneg (nn 146 h.p25.le t234.le) (add_nonneg (nn 10374 h.p25.le t346.le)
    (nn 146 h.p25.le t256.le))) (add_nonneg (add_nonneg (nn 584 h.p34.le t123.le) (nn 948 h.p34.le t156.le))
    (add_nonneg (nn 11906 h.p35.le h.p45.le) (nn 1678 h.p35.le h.a12346))))))) (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (add_nonneg (nn 1532 h.p35.le t234.le) (add_nonneg (nn 7952 h.p35.le t124.le)
    (nn 7602 h.p35.le t256.le))) (add_nonneg (nn 11468 h.p35.le t156.le) (add_nonneg (nn 6342 h.p45.le
    h.p56.le) (nn 316 h.p45.le h.a1246)))) (add_nonneg (add_nonneg (nn 11322 h.p45.le t234.le) (add_nonneg
    (nn 11638 h.p45.le t456.le) (nn 438 h.p45.le t356.le))) (add_nonneg (add_nonneg (nn 1444 h.p45.le
    t256.le) (nn 11206 h.p45.le t156.le)) (add_nonneg (nn 10374 h.p46.le h.a12346) (nn 146 h.p46.le
    t256.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 11638 h.p46.le w0) (add_nonneg (nn 10374 h.p56.le
    h.p56.le) (nn 7748 h.p56.le t123.le))) (add_nonneg (nn 10958 h.p56.le t234.le) (add_nonneg (nn 29590
    h.p56.le t456.le) (nn 2456 h.p56.le w0)))) (add_nonneg (add_nonneg (nn 146 h.a1246 t256.le) (add_nonneg
    (nn 4902 h.a1356 w0) (nn 8696 h.a12346 t456.le))) (add_nonneg (add_nonneg (nn 146 h.a12346 t346.le) (nn
    146 h.a12346 t356.le)) (add_nonneg (nn 6274 h.a123456 w0) (nn 146 t234.le t234.le)))))) (add_nonneg
    (add_nonneg (add_nonneg (add_nonneg (nn 19216 t234.le t456.le) (add_nonneg (nn 146 t234.le t246.le) (nn
    5472 t345.le w0))) (add_nonneg (nn 19216 t456.le t456.le) (add_nonneg (nn 6776 t456.le w0) (nn 948
    t124.le t346.le)))) (add_nonneg (add_nonneg (nn 146 t235.le t256.le) (add_nonneg (nn 16590 t245.le
    t156.le) (nn 1094 t356.le w0))) (add_nonneg (add_nonneg (nn 3720 t135.le t256.le) (nn 12870 t145.le
    t256.le)) (add_nonneg (zz (948) h.r1234) (zz (10724) h.r1235))))) (add_nonneg (add_nonneg (add_nonneg
    (zz (-3720) h.r1236) (add_nonneg (zz (27796) h.r1245) (zz (-22500) h.r1246))) (add_nonneg (zz (16590)
    h.r1256) (add_nonneg (zz (7952) h.r1345) (zz (-948) h.r1346)))) (add_nonneg (add_nonneg (zz (-11468)
    h.r1356) (add_nonneg (zz (-27796) h.r1456) (zz (5048) h.r2345))) (add_nonneg (add_nonneg (zz (-146)
    h.r2346) (zz (11468) h.r2356)) (add_nonneg (zz (14314) h.r2456) (zz (1532) h.r3456))))))))) (by ring1)

theorem ear2NP {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < -x.d35 + x.d36 - x.d56 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t256 : 0 < -x.d25 + x.d26 - x.d56 - 1)
    (t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    (w0 : 0 ≤ -x.d24 + x.d25 - x.d45 + 2)
    (w1 : 0 ≤ 2 * x.d34 - 2 * x.d35 + 2 * x.d45 - 3)
    : False := by
  exact reject (plus (pp 3498771 (unitPos x) t123)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 647576 (unitPos x).le h.a12346) (nn 2934028 (unitPos x).le t256.le)) (add_nonneg (nn
    1164068 (unitPos x).le t156.le) (add_nonneg (nn 371776 h.p12.le h.p12.le) (nn 189544 h.p12.le h.p13.le))))
    (add_nonneg (add_nonneg (nn 371776 h.p12.le h.p23.le) (nn 750864 h.p12.le h.p35.le)) (add_nonneg (nn
    1915032 h.p12.le h.p45.le) (add_nonneg (nn 371776 h.p12.le h.p56.le) (nn 371776 h.p12.le h.a12346)))))
    (add_nonneg (add_nonneg (add_nonneg (nn 8544 h.p12.le t456.le) (nn 391780 h.p12.le t346.le)) (add_nonneg
    (nn 1385551 h.p13.le h.p15.le) (add_nonneg (nn 378312 h.p13.le t234.le) (nn 1178340 h.p13.le t456.le))))
    (add_nonneg (add_nonneg (nn 1428884 h.p13.le t236.le) (add_nonneg (nn 725448 h.p13.le t256.le) (nn
    189544 h.p14.le h.a12346))) (add_nonneg (nn 333668 h.p14.le t346.le) (add_nonneg (nn 1103760 h.p15.le
    h.p23.le) (nn 703436 h.p15.le h.p25.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 682115
    h.p15.le h.p34.le) (nn 682115 h.p15.le h.p45.le)) (add_nonneg (nn 3253055 h.p15.le h.p56.le) (add_nonneg
    (nn 1385551 h.p15.le h.a1346) (nn 703436 h.p15.le t345.le)))) (add_nonneg (add_nonneg (nn 1385551
    h.p15.le t456.le) (nn 1867504 h.p15.le t256.le)) (add_nonneg (nn 703436 h.p16.le t235.le) (add_nonneg
    (nn 1915032 h.p23.le h.p45.le) (nn 1617652 h.p23.le h.p56.le))))) (add_nonneg (add_nonneg (add_nonneg
    (nn 1617652 h.p23.le h.a12346) (nn 1617652 h.p23.le t123.le)) (add_nonneg (nn 1971324 h.p23.le t346.le)
    (add_nonneg (nn 172672 h.p23.le t356.le) (nn 1385436 h.p24.le w1)))) (add_nonneg (add_nonneg (nn 189544
    h.p25.le h.p35.le) (add_nonneg (nn 1164068 h.p25.le t156.le) (nn 94772 h.p25.le w1))) (add_nonneg (nn
    229404 h.p26.le w1) (add_nonneg (nn 1915032 h.p34.le h.p45.le) (nn 369768 h.p34.le t346.le)))))))
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 703436 h.p34.le t256.le) (nn 3941660
    h.p34.le w0)) (add_nonneg (nn 1617652 h.p35.le t123.le) (add_nonneg (nn 189544 h.p35.le t234.le) (nn
    703436 h.p35.le t156.le)))) (add_nonneg (add_nonneg (nn 86336 h.p36.le w1) (nn 1915032 h.p45.le
    h.p45.le)) (add_nonneg (nn 1915032 h.p45.le h.p56.le) (add_nonneg (nn 753564 h.p45.le h.a1246) (nn
    1369732 h.p45.le t234.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 180224 h.p45.le t345.le) (nn
    2618468 h.p45.le t456.le)) (add_nonneg (nn 458808 h.p45.le t236.le) (add_nonneg (nn 837120 h.p45.le
    t256.le) (nn 647576 h.p45.le w0)))) (add_nonneg (add_nonneg (nn 1351012 h.p46.le h.a12346) (add_nonneg
    (nn 1170788 h.p46.le t234.le) (nn 1677960 h.p56.le h.p56.le))) (add_nonneg (nn 326948 h.p56.le h.a12346)
    (add_nonneg (nn 513892 h.p56.le t123.le) (nn 2561620 h.p56.le t456.le)))))) (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 696716 h.p56.le t235.le) (nn 467352 h.p56.le t246.le)) (add_nonneg (nn
    467352 h.p56.le t256.le) (add_nonneg (nn 790188 h.p56.le w1) (nn 4272 h.a136 w1)))) (add_nonneg
    (add_nonneg (nn 82064 h.a1236 w1) (add_nonneg (nn 378312 h.a1346 w0) (nn 189544 h.a12346 t134.le)))
    (add_nonneg (nn 90112 h.a13456 w1) (add_nonneg (nn 988796 t123.le t456.le) (nn 1428884 t123.le
    t356.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 369768 t234.le t356.le) (nn 1351012 t456.le
    t456.le)) (add_nonneg (nn 333668 t124.le t346.le) (add_nonneg (nn 458808 t245.le t346.le) (zz (1103760)
    h.r1235)))) (add_nonneg (add_nonneg (zz (703436) h.r1236) (add_nonneg (zz (-1867504) h.r1256) (zz
    (2590648) h.r2345))) (add_nonneg (zz (1162244) h.r2346) (add_nonneg (zz (-458808) h.r2356) (zz (837120)
    h.r2456))))))))) (by ring1)

theorem ear2NN {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < -x.d35 + x.d36 - x.d56 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t256 : 0 < -x.d25 + x.d26 - x.d56 - 1)
    (t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    (w0 : 0 ≤ -x.d24 + x.d25 - x.d45 + 2)
    (w1 : 0 ≤ -2 * x.d34 + 2 * x.d35 - 2 * x.d45 + 3)
    : False := by
  exact reject (plus (pp 12983459 (unitPos x) t123)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 25555530 (unitPos x).le t234.le) (add_nonneg (nn 15700440 (unitPos x).le t346.le)
    (nn 613150 h.p12.le h.p12.le))) (add_nonneg (nn 315315 h.p12.le h.p14.le) (add_nonneg (nn 2904195
    h.p12.le h.p15.le) (nn 613150 h.p12.le h.p25.le)))) (add_nonneg (add_nonneg (nn 10395966 h.p12.le
    h.p45.le) (add_nonneg (nn 238510 h.p12.le h.p56.le) (nn 3346870 h.p12.le h.a123456))) (add_nonneg (nn
    639190 h.p12.le t234.le) (add_nonneg (nn 443055 h.p12.le t456.le) (nn 4104240 h.p12.le t236.le)))))
    (add_nonneg (add_nonneg (add_nonneg (nn 4104240 h.p12.le t256.le) (add_nonneg (nn 756315 h.p12.le
    t156.le) (nn 3491090 h.p12.le w0))) (add_nonneg (nn 3470145 h.p12.le w1) (add_nonneg (nn 920220 h.p13.le
    t236.le) (nn 1073940 h.p14.le h.p23.le)))) (add_nonneg (add_nonneg (nn 315315 h.p14.le h.a12346)
    (add_nonneg (nn 689955 h.p14.le t234.le) (nn 315315 h.p14.le t456.le))) (add_nonneg (nn 187320 h.p14.le
    w1) (add_nonneg (nn 2520210 h.p15.le h.p24.le) (nn 1073940 h.p15.le h.p34.le)))))) (add_nonneg
    (add_nonneg (add_nonneg (add_nonneg (nn 2904195 h.p15.le h.p45.le) (add_nonneg (nn 7481775 h.p15.le
    h.p56.le) (nn 2904195 h.p15.le h.a123456))) (add_nonneg (nn 3252795 h.p15.le t345.le) (add_nonneg (nn
    1737855 h.p15.le t456.le) (nn 2839725 h.p15.le t356.le)))) (add_nonneg (add_nonneg (nn 1830255 h.p15.le
    t236.le) (add_nonneg (nn 4675860 h.p16.le h.p23.le) (nn 1830255 h.p16.le w0))) (add_nonneg (nn 9205476
    h.p23.le h.p45.le) (add_nonneg (nn 7784220 h.p23.le h.a12346) (nn 920220 h.p23.le t123.le)))))
    (add_nonneg (add_nonneg (add_nonneg (nn 4130280 h.p23.le t234.le) (add_nonneg (nn 5357940 h.p23.le
    t456.le) (nn 13707540 h.p23.le t346.le))) (add_nonneg (nn 1448580 h.p24.le t123.le) (add_nonneg (nn
    1949115 h.p25.le h.p45.le) (nn 2681700 h.p26.le t123.le)))) (add_nonneg (add_nonneg (nn 12787320
    h.p34.le t346.le) (add_nonneg (nn 12787320 h.p34.le t256.le) (nn 22409310 h.p34.le w0))) (add_nonneg
    (add_nonneg (nn 8131536 h.p35.le h.p45.le) (nn 3108360 h.p35.le h.a12346)) (add_nonneg (nn 1294860
    h.p35.le t123.le) (nn 374640 h.p35.le t134.le))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (nn 4104240 h.p35.le t256.le) (add_nonneg (nn 5018580 h.p35.le t156.le) (nn 1422540 h.p35.le
    w0))) (add_nonneg (nn 9390696 h.p45.le h.p56.le) (add_nonneg (nn 9706011 h.p45.le h.a12346) (nn 23099265
    h.p45.le t234.le)))) (add_nonneg (add_nonneg (nn 11308311 h.p45.le t456.le) (add_nonneg (nn 11185020
    h.p45.le t346.le) (nn 1949115 h.p45.le t256.le))) (add_nonneg (nn 315315 h.p45.le t156.le) (add_nonneg
    (nn 5895477 h.p45.le w1) (nn 3887625 h.p56.le h.p56.le))))) (add_nonneg (add_nonneg (add_nonneg (nn
    6621345 h.p56.le h.a12346) (add_nonneg (nn 7012740 h.p56.le t123.le) (nn 12379605 h.p56.le t234.le)))
    (add_nonneg (nn 8486940 h.p56.le t456.le) (add_nonneg (nn 2681700 h.p56.le t256.le) (nn 756315 h.p56.le
    t156.le)))) (add_nonneg (add_nonneg (nn 6914985 h.p56.le w1) (add_nonneg (nn 2681700 h.a1236 t256.le)
    (nn 2733720 h.a12346 h.a123456))) (add_nonneg (nn 4599315 h.a12346 t456.le) (add_nonneg (nn 756315
    h.a12346 t156.le) (nn 3371655 h.a12346 w0)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn
    2103285 h.a12346 w1) (add_nonneg (nn 920220 t123.le t356.le) (nn 3371655 t234.le t456.le))) (add_nonneg
    (nn 12787320 t234.le t356.le) (add_nonneg (nn 1830255 t234.le t156.le) (nn 689955 t234.le w0))))
    (add_nonneg (add_nonneg (nn 9863805 t234.le w1) (add_nonneg (nn 4599315 t456.le t456.le) (nn 756315
    t456.le t156.le))) (add_nonneg (nn 9249975 t456.le w1) (add_nonneg (nn 689955 t124.le w0) (nn 1422540
    t346.le t125.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 2681700 t356.le t256.le) (add_nonneg (nn
    536970 t156.le w1) (zz (1448580) h.r1234))) (add_nonneg (zz (3601920) h.r1236) (add_nonneg (zz (689955)
    h.r1245) (zz (1830255) h.r1256)))) (add_nonneg (add_nonneg (zz (-6092520) h.r1356) (add_nonneg (zz
    (-315315) h.r1456) (zz (8362830) h.r2345))) (add_nonneg (add_nonneg (zz (12787320) h.r2346) (zz
    (1422540) h.r2356)) (add_nonneg (zz (1949115) h.r2456) (zz (-11185020) h.r3456))))))))) (by ring1)

theorem leaf2 {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < -x.d45 + x.d46 - x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < -x.d35 + x.d36 - x.d56 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t256 : 0 < -x.d25 + x.d26 - x.d56 - 1)
    (_t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (_t136 : 0 < x.d13 - x.d16 + x.d36 - 1)
    (_t146 : 0 < x.d14 - x.d16 + x.d46 - 1)
    (t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    : False := by
  rcases le_total 0 (x.d24 - x.d25 + x.d45 - 2) with w0|hz
  · exact ear2P h t123 t234 t345 t456 t124 t235 t245 t346 t356 t135 t145 t246 t256 t156 w0
  · have w0 : 0 ≤ -x.d24 + x.d25 - x.d45 + 2 := by linarith only [hz]
    rcases le_total 0 (2 * x.d34 - 2 * x.d35 + 2 * x.d45 - 3) with w1|hz
    · exact ear2NP h t123 t234 t345 t456 t124 t134 t235 t245 t346 t356 t236 t246 t256 t156 w0 w1
    · have w1 : 0 ≤ -2 * x.d34 + 2 * x.d35 - 2 * x.d45 + 3 := by linarith only [hz]
      exact ear2NN h t123 t234 t345 t456 t124 t134 t346 t356 t125 t236 t256 t156 w0 w1

theorem ear3P {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t346 : 0 < -x.d34 + x.d36 - x.d46 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t146 : 0 < x.d14 - x.d16 + x.d46 - 1)
    (t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    (w0 : 0 ≤ x.d24 - 2)
    : False := by
  exact reject (plus (pp 2711 (unitPos x) h.p16)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (nn 30130 (unitPos x).le h.a12356) (add_nonneg (nn 63732 (unitPos x).le h.p12.le) (nn 34390
    (unitPos x).le h.p34.le))) (add_nonneg (add_nonneg (nn 49842 (unitPos x).le t346.le) (nn 7004 h.p56.le
    h.p56.le)) (add_nonneg (nn 948 h.p56.le t156.le) (nn 4348 h.p56.le t256.le)))) (add_nonneg (add_nonneg
    (nn 16163 h.p56.le t456.le) (add_nonneg (nn 5282 h.p56.le h.p15.le) (nn 1722 h.p56.le h.p45.le)))
    (add_nonneg (add_nonneg (nn 1926 h.p56.le t125.le) (nn 4304 h.p56.le t145.le)) (add_nonneg (nn 23968
    h.p56.le t245.le) (nn 7004 h.p56.le h.a12356))))) (add_nonneg (add_nonneg (add_nonneg (nn 1868 h.p56.le
    h.p12.le) (add_nonneg (nn 2772 h.p56.le t123.le) (nn 146 h.p56.le h.p34.le))) (add_nonneg (add_nonneg
    (nn 1722 h.p56.le w0) (nn 948 t156.le t245.le)) (add_nonneg (nn 948 t156.le h.a12356) (nn 1532 t156.le
    h.p12.le)))) (add_nonneg (add_nonneg (nn 11906 t156.le w0) (add_nonneg (nn 4348 t256.le h.a12356) (nn
    5296 t256.le h.p12.le))) (add_nonneg (add_nonneg (nn 5296 t256.le t234.le) (nn 9630 t256.le h.p34.le))
    (add_nonneg (nn 5296 t256.le w0) (nn 7004 t456.le h.p15.le)))))) (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (nn 21459 t456.le h.p25.le) (add_nonneg (nn 7004 t456.le t125.le) (nn 16163 t456.le
    t245.le))) (add_nonneg (add_nonneg (nn 38837 t456.le t345.le) (nn 16163 t456.le (unitPos x).le)) (add_nonneg
    (nn 16163 t456.le h.p12.le) (nn 16163 t456.le h.a12356)))) (add_nonneg (add_nonneg (nn 43959 t456.le
    t234.le) (add_nonneg (nn 11468 t456.le t134.le) (nn 10958 h.p15.le t245.le))) (add_nonneg (add_nonneg
    (nn 730 h.p15.le h.a12356) (nn 584 h.p15.le h.p16.le)) (add_nonneg (nn 438 h.p15.le t234.le) (nn 3720
    h.p15.le t346.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 6420 h.p25.le h.p16.le) (add_nonneg (nn
    5910 h.p25.le t346.le) (nn 6736 h.p45.le t245.le))) (add_nonneg (add_nonneg (nn 6274 h.p45.le h.a12356)
    (nn 146 h.p45.le h.p12.le)) (add_nonneg (nn 10374 h.p45.le t123.le) (nn 146 h.p45.le h.p34.le))))
    (add_nonneg (add_nonneg (add_nonneg (nn 584 t125.le h.p16.le) (nn 948 t125.le t346.le)) (add_nonneg (nn
    11906 t145.le t245.le) (nn 1678 t145.le h.a12356))) (add_nonneg (add_nonneg (nn 1532 t145.le h.p12.le)
    (nn 7952 t145.le h.p26.le)) (add_nonneg (nn 7602 t145.le h.p34.le) (nn 11468 t145.le t346.le)))))))
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 6342 t245.le t345.le) (add_nonneg (nn
    316 t245.le (unitPos x).le) (nn 316 t245.le h.p12.le))) (add_nonneg (add_nonneg (nn 316 t245.le h.a12356)
    (nn 11322 t245.le h.p12.le)) (add_nonneg (nn 11638 t245.le t234.le) (nn 438 t245.le t134.le))))
    (add_nonneg (add_nonneg (nn 1444 t245.le h.p34.le) (add_nonneg (nn 11206 t245.le t346.le) (nn 10374
    t235.le h.a12356))) (add_nonneg (add_nonneg (nn 146 t235.le h.p34.le) (nn 11638 t235.le w0)) (add_nonneg
    (nn 10374 t345.le t345.le) (nn 7748 t345.le h.p16.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 10958
    t345.le h.p12.le) (add_nonneg (nn 29590 t345.le t234.le) (nn 2456 t345.le w0))) (add_nonneg (add_nonneg
    (nn 146 (unitPos x).le h.p34.le) (nn 146 h.p12.le h.p34.le)) (add_nonneg (nn 146 h.a12356 h.p34.le) (nn 9804
    (unitPos x).le w0)))) (add_nonneg (add_nonneg (nn 4902 h.p16.le w0) (add_nonneg (nn 4902 h.a1356 w0) (nn
    4902 t134.le w0))) (add_nonneg (add_nonneg (nn 8696 h.a12356 t234.le) (nn 146 h.a12356 t123.le))
    (add_nonneg (nn 146 h.a12356 t134.le) (nn 6274 (unitPos x).le w0)))))) (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (nn 6274 h.a12356 w0) (add_nonneg (nn 6274 t234.le w0) (nn 146 h.p12.le h.p12.le)))
    (add_nonneg (add_nonneg (nn 19216 h.p12.le t234.le) (nn 146 h.p12.le h.p23.le)) (add_nonneg (nn 5472
    t124.le w0) (nn 19216 t234.le t234.le)))) (add_nonneg (add_nonneg (nn 6776 t234.le w0) (add_nonneg (nn
    948 h.p26.le t123.le) (nn 146 h.p14.le h.p34.le))) (add_nonneg (add_nonneg (nn 16590 h.p24.le t346.le)
    (nn 1094 t134.le w0)) (add_nonneg (nn 3720 t146.le h.p34.le) (nn 12870 t246.le h.p34.le))))) (add_nonneg
    (add_nonneg (add_nonneg (zz (-1532) h.r1234) (add_nonneg (zz (438) h.r1235) (zz (948) h.r1236)))
    (add_nonneg (add_nonneg (zz (11468) h.r1245) (zz (-7952) h.r1246)) (add_nonneg (zz (7952) h.r1256) (zz
    (1532) h.r1345)))) (add_nonneg (add_nonneg (add_nonneg (zz (-11468) h.r1346) (zz (8696) h.r1356))
    (add_nonneg (zz (-8696) h.r1456) (zz (11950) h.r2345))) (add_nonneg (add_nonneg (zz (-27796) h.r2346)
    (zz (4348) h.r2356)) (add_nonneg (zz (7952) h.r2456) (zz (22674) h.r3456))))))))) (by ring1)

theorem ear3NP {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t346 : 0 < -x.d34 + x.d36 - x.d46 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    (w0 : 0 ≤ -x.d24 + 2)
    (w1 : 0 ≤ 2 * x.d12 - 2 * x.d14 + 2 * x.d24 - 3)
    : False := by
  exact reject (plus (pp 3498771 (unitPos x) h.p16)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 647576 (unitPos x).le h.a12356) (add_nonneg (nn 2934028 (unitPos x).le h.p34.le) (nn
    1164068 (unitPos x).le t346.le))) (add_nonneg (nn 371776 h.p56.le h.p56.le) (add_nonneg (nn 189544 h.p56.le
    t156.le) (nn 371776 h.p56.le h.p15.le)))) (add_nonneg (add_nonneg (nn 750864 h.p56.le t145.le)
    (add_nonneg (nn 1915032 h.p56.le t245.le) (nn 371776 h.p56.le t345.le))) (add_nonneg (nn 371776 h.p56.le
    h.a12356) (add_nonneg (nn 8544 h.p56.le t234.le) (nn 391780 h.p56.le t123.le))))) (add_nonneg
    (add_nonneg (add_nonneg (nn 1385551 t156.le t456.le) (add_nonneg (nn 378312 t156.le h.p12.le) (nn
    1178340 t156.le t234.le))) (add_nonneg (nn 1428884 t156.le h.p13.le) (add_nonneg (nn 725448 t156.le
    h.p34.le) (nn 189544 t256.le h.a12356)))) (add_nonneg (add_nonneg (nn 333668 t256.le t123.le)
    (add_nonneg (nn 1103760 t456.le h.p15.le) (nn 703436 t456.le h.p45.le))) (add_nonneg (nn 682115 t456.le
    t125.le) (add_nonneg (nn 682115 t456.le t245.le) (nn 3253055 t456.le t345.le)))))) (add_nonneg
    (add_nonneg (add_nonneg (add_nonneg (nn 1385551 t456.le (unitPos x).le) (add_nonneg (nn 1385551 t456.le
    h.p16.le) (nn 1385551 t456.le h.a12356))) (add_nonneg (nn 703436 t456.le t124.le) (add_nonneg (nn
    1385551 t456.le t234.le) (nn 1867504 t456.le h.p34.le)))) (add_nonneg (add_nonneg (nn 703436 t356.le
    h.p14.le) (add_nonneg (nn 1915032 h.p15.le t245.le) (nn 1617652 h.p15.le t345.le))) (add_nonneg (nn
    1617652 h.p15.le h.a12356) (add_nonneg (nn 1617652 h.p15.le h.p16.le) (nn 1971324 h.p15.le t123.le)))))
    (add_nonneg (add_nonneg (add_nonneg (nn 172672 h.p15.le t134.le) (add_nonneg (nn 1385436 h.p25.le w1)
    (nn 189544 h.p45.le t145.le))) (add_nonneg (nn 1164068 h.p45.le t346.le) (add_nonneg (nn 94772 h.p45.le
    w1) (nn 229404 h.p35.le w1)))) (add_nonneg (add_nonneg (nn 1915032 t125.le t245.le) (add_nonneg (nn
    369768 t125.le t123.le) (nn 703436 t125.le h.p34.le))) (add_nonneg (nn 3941660 t125.le w0) (add_nonneg
    (nn 1617652 t145.le h.p16.le) (nn 189544 t145.le h.p12.le))))))) (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 703436 t145.le t346.le) (add_nonneg (nn 86336 t135.le w1) (nn 1915032
    t245.le t245.le))) (add_nonneg (nn 1915032 t245.le t345.le) (add_nonneg (nn 753564 t245.le (unitPos x).le)
    (nn 753564 t245.le h.p12.le)))) (add_nonneg (add_nonneg (nn 753564 t245.le h.a12356) (add_nonneg (nn
    1369732 t245.le h.p12.le) (nn 180224 t245.le t124.le))) (add_nonneg (nn 2618468 t245.le t234.le)
    (add_nonneg (nn 458808 t245.le h.p13.le) (nn 837120 t245.le h.p34.le))))) (add_nonneg (add_nonneg
    (add_nonneg (nn 647576 t245.le w0) (add_nonneg (nn 1351012 t235.le h.a12356) (nn 1170788 t235.le
    h.p12.le))) (add_nonneg (nn 1677960 t345.le t345.le) (add_nonneg (nn 326948 t345.le h.a12356) (nn 513892
    t345.le h.p16.le)))) (add_nonneg (add_nonneg (nn 2561620 t345.le t234.le) (add_nonneg (nn 696716 t345.le
    h.p14.le) (nn 467352 t345.le h.p23.le))) (add_nonneg (nn 467352 t345.le h.p34.le) (add_nonneg (nn 790188
    t345.le w1) (nn 4272 (unitPos x).le w1)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 4272
    h.p16.le w1) (add_nonneg (nn 4272 h.a1356 w1) (nn 82064 h.a1356 w1))) (add_nonneg (nn 378312 (unitPos x).le
    w0) (add_nonneg (nn 378312 h.p16.le w0) (nn 378312 h.a12356 w0)))) (add_nonneg (add_nonneg (nn 189544
    h.a12356 t126.le) (add_nonneg (nn 180224 (unitPos x).le w1) (nn 90112 h.p16.le w1))) (add_nonneg (nn 90112
    h.a12356 w1) (add_nonneg (nn 90112 t234.le w1) (nn 988796 h.p16.le t234.le))))) (add_nonneg (add_nonneg
    (add_nonneg (nn 1428884 h.p16.le t134.le) (add_nonneg (nn 369768 h.p12.le t134.le) (nn 1351012 t234.le
    t234.le))) (add_nonneg (nn 333668 h.p26.le t123.le) (add_nonneg (nn 458808 h.p24.le t123.le) (zz
    (1162244) h.r1235)))) (add_nonneg (add_nonneg (zz (2590648) h.r1245) (add_nonneg (zz (458808) h.r1345)
    (zz (703436) h.r1356))) (add_nonneg (zz (1103760) h.r1456) (add_nonneg (zz (-837120) h.r2345) (zz
    (1867504) h.r3456))))))))) (by ring1)

theorem ear3NN {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t346 : 0 < -x.d34 + x.d36 - x.d46 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    (w0 : 0 ≤ -x.d24 + 2)
    (w1 : 0 ≤ -2 * x.d12 + 2 * x.d14 - 2 * x.d24 + 3)
    : False := by
  exact reject (plus (pp 12983459 (unitPos x) h.p16)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 25555530 (unitPos x).le h.p12.le) (add_nonneg (nn 15700440 (unitPos x).le t123.le)
    (nn 613150 h.p56.le h.p56.le))) (add_nonneg (nn 315315 h.p56.le t256.le) (add_nonneg (nn 2904195
    h.p56.le t456.le) (nn 613150 h.p56.le h.p45.le)))) (add_nonneg (add_nonneg (nn 10395966 h.p56.le
    t245.le) (add_nonneg (nn 238510 h.p56.le t345.le) (nn 3346870 h.p56.le (unitPos x).le))) (add_nonneg
    (add_nonneg (nn 3346870 h.p56.le h.a12356) (nn 3346870 h.p56.le t234.le)) (add_nonneg (nn 639190
    h.p56.le h.p12.le) (nn 443055 h.p56.le t234.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 4104240
    h.p56.le h.p13.le) (add_nonneg (nn 4104240 h.p56.le h.p34.le) (nn 756315 h.p56.le t346.le))) (add_nonneg
    (nn 3491090 h.p56.le w0) (add_nonneg (nn 3470145 h.p56.le w1) (nn 920220 t156.le h.p13.le))))
    (add_nonneg (add_nonneg (nn 1073940 t256.le h.p15.le) (add_nonneg (nn 315315 t256.le h.a12356) (nn
    689955 t256.le h.p12.le))) (add_nonneg (add_nonneg (nn 315315 t256.le t234.le) (nn 187320 t256.le w1))
    (add_nonneg (nn 2520210 t456.le h.p25.le) (nn 1073940 t456.le t125.le)))))) (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 2904195 t456.le t245.le) (add_nonneg (nn 7481775 t456.le t345.le) (nn
    2904195 t456.le (unitPos x).le))) (add_nonneg (nn 2904195 t456.le h.a12356) (add_nonneg (nn 2904195 t456.le
    t234.le) (nn 3252795 t456.le t124.le)))) (add_nonneg (add_nonneg (nn 1737855 t456.le t234.le)
    (add_nonneg (nn 2839725 t456.le t134.le) (nn 1830255 t456.le h.p13.le))) (add_nonneg (add_nonneg (nn
    4675860 t356.le h.p15.le) (nn 1830255 t356.le w0)) (add_nonneg (nn 9205476 h.p15.le t245.le) (nn 7784220
    h.p15.le h.a12356))))) (add_nonneg (add_nonneg (add_nonneg (nn 920220 h.p15.le h.p16.le) (add_nonneg (nn
    4130280 h.p15.le h.p12.le) (nn 5357940 h.p15.le t234.le))) (add_nonneg (add_nonneg (nn 13707540 h.p15.le
    t123.le) (nn 1448580 h.p25.le h.p16.le)) (add_nonneg (nn 1949115 h.p45.le t245.le) (nn 2681700 h.p35.le
    h.p16.le)))) (add_nonneg (add_nonneg (nn 12787320 t125.le t123.le) (add_nonneg (nn 12787320 t125.le
    h.p34.le) (nn 22409310 t125.le w0))) (add_nonneg (add_nonneg (nn 8131536 t145.le t245.le) (nn 3108360
    t145.le h.a12356)) (add_nonneg (nn 1294860 t145.le h.p16.le) (nn 374640 t145.le t126.le)))))))
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 4104240 t145.le h.p34.le) (add_nonneg
    (nn 5018580 t145.le t346.le) (nn 1422540 t145.le w0))) (add_nonneg (nn 9390696 t245.le t345.le)
    (add_nonneg (nn 9706011 t245.le h.a12356) (nn 23099265 t245.le h.p12.le)))) (add_nonneg (add_nonneg (nn
    11308311 t245.le t234.le) (add_nonneg (nn 11185020 t245.le t123.le) (nn 1949115 t245.le h.p34.le)))
    (add_nonneg (add_nonneg (nn 315315 t245.le t346.le) (nn 5895477 t245.le w1)) (add_nonneg (nn 3887625
    t345.le t345.le) (nn 6621345 t345.le h.a12356))))) (add_nonneg (add_nonneg (add_nonneg (nn 7012740
    t345.le h.p16.le) (add_nonneg (nn 12379605 t345.le h.p12.le) (nn 8486940 t345.le t234.le))) (add_nonneg
    (nn 2681700 t345.le h.p34.le) (add_nonneg (nn 756315 t345.le t346.le) (nn 6914985 t345.le w1))))
    (add_nonneg (add_nonneg (nn 2681700 h.a1356 h.p34.le) (add_nonneg (nn 2733720 h.a12356 (unitPos x).le) (nn
    2733720 h.a12356 h.a12356))) (add_nonneg (add_nonneg (nn 2733720 h.a12356 t234.le) (nn 4599315 h.a12356
    t234.le)) (add_nonneg (nn 756315 h.a12356 t346.le) (nn 3371655 h.a12356 w0)))))) (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 2103285 h.a12356 w1) (add_nonneg (nn 920220 h.p16.le t134.le) (nn 3371655
    h.p12.le t234.le))) (add_nonneg (nn 12787320 h.p12.le t134.le) (add_nonneg (nn 1830255 h.p12.le t346.le)
    (nn 689955 h.p12.le w0)))) (add_nonneg (add_nonneg (nn 9863805 h.p12.le w1) (add_nonneg (nn 4599315
    t234.le t234.le) (nn 756315 t234.le t346.le))) (add_nonneg (add_nonneg (nn 9249975 t234.le w1) (nn
    689955 h.p26.le w0)) (add_nonneg (nn 1422540 t123.le h.p46.le) (nn 2681700 t134.le h.p34.le)))))
    (add_nonneg (add_nonneg (add_nonneg (nn 536970 t346.le w1) (add_nonneg (zz (11185020) h.r1234) (zz
    (1602300) h.r1235))) (add_nonneg (add_nonneg (zz (19547850) h.r1245) (zz (1448580) h.r1256)) (add_nonneg
    (zz (-6515040) h.r1345) (zz (-6092520) h.r1346)))) (add_nonneg (add_nonneg (zz (9694440) h.r1356)
    (add_nonneg (zz (-6092520) h.r1456) (zz (9551220) h.r2345))) (add_nonneg (add_nonneg (zz (-315315)
    h.r2346) (zz (315315) h.r2356)) (add_nonneg (zz (374640) h.r2456) (zz (4577580) h.r3456))))))))) (by
    ring1)

theorem leaf3 {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t346 : 0 < -x.d34 + x.d36 - x.d46 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (_t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (_t136 : 0 < x.d13 - x.d16 + x.d36 - 1)
    (t146 : 0 < x.d14 - x.d16 + x.d46 - 1)
    (t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    : False := by
  rcases le_total 0 (x.d24 - 2) with w0|hz
  · exact ear3P h t123 t234 t345 t456 t124 t134 t235 t245 t346 t125 t145 t246 t256 t146 t156 w0
  · have w0 : 0 ≤ -x.d24 + 2 := by linarith only [hz]
    rcases le_total 0 (2 * x.d12 - 2 * x.d14 + 2 * x.d24 - 3) with w1|hz
    · exact ear3NP h t123 t234 t345 t456 t124 t134 t235 t245 t346 t356 t125 t135 t145 t256 t126 t156 w0 w1
    · have w1 : 0 ≤ -2 * x.d12 + 2 * x.d14 - 2 * x.d24 + 3 := by linarith only [hz]
      exact ear3NN h t123 t234 t345 t456 t124 t134 t245 t346 t356 t125 t145 t256 t126 t156 w0 w1

theorem ear4P {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t245 : 0 < -x.d24 + x.d25 - x.d45 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t136 : 0 < x.d13 - x.d16 + x.d36 - 1)
    (t146 : 0 < x.d14 - x.d16 + x.d46 - 1)
    (t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    (w0 : 0 ≤ x.d14 - x.d16 + x.d46 - 2)
    : False := by
  exact reject (plus (pp 2711 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (nn 30130 (unitPos x).le h.a12356) (add_nonneg (nn 63732 (unitPos x).le h.p16.le) (nn 34390
    (unitPos x).le t145.le))) (add_nonneg (add_nonneg (nn 49842 (unitPos x).le t245.le) (nn 7004 t123.le t123.le))
    (add_nonneg (nn 948 t123.le h.p23.le) (nn 4348 t123.le t236.le)))) (add_nonneg (add_nonneg (nn 16163
    t123.le t234.le) (add_nonneg (nn 5282 t123.le h.p13.le) (nn 1722 t123.le t134.le))) (add_nonneg
    (add_nonneg (nn 1926 t123.le h.p36.le) (nn 4304 t123.le h.p34.le)) (add_nonneg (nn 23968 t123.le
    t346.le) (nn 7004 t123.le h.a12356))))) (add_nonneg (add_nonneg (add_nonneg (nn 1868 t123.le h.p16.le)
    (add_nonneg (nn 2772 t123.le h.p56.le) (nn 146 t123.le t145.le))) (add_nonneg (add_nonneg (nn 1722
    t123.le w0) (nn 948 h.p23.le t346.le)) (add_nonneg (nn 948 h.p23.le h.a12356) (nn 1532 h.p23.le
    h.p16.le)))) (add_nonneg (add_nonneg (nn 11906 h.p23.le w0) (add_nonneg (nn 4348 t236.le h.a12356) (nn
    5296 t236.le h.p16.le))) (add_nonneg (add_nonneg (nn 5296 t236.le t456.le) (nn 9630 t236.le t145.le))
    (add_nonneg (nn 5296 t236.le w0) (nn 7004 t234.le h.p13.le)))))) (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (nn 21459 t234.le t136.le) (add_nonneg (nn 7004 t234.le h.p36.le) (nn 16163 t234.le
    t346.le))) (add_nonneg (add_nonneg (nn 38837 t234.le t345.le) (nn 16163 t234.le (unitPos x).le)) (add_nonneg
    (nn 16163 t234.le h.p16.le) (nn 16163 t234.le h.a12356)))) (add_nonneg (add_nonneg (nn 43959 t234.le
    t456.le) (add_nonneg (nn 11468 t234.le h.p45.le) (nn 10958 h.p13.le t346.le))) (add_nonneg (add_nonneg
    (nn 730 h.p13.le h.a12356) (nn 584 h.p13.le h.p12.le)) (add_nonneg (nn 438 h.p13.le t456.le) (nn 3720
    h.p13.le t245.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 6420 t136.le h.p12.le) (add_nonneg (nn
    5910 t136.le t245.le) (nn 6736 t134.le t346.le))) (add_nonneg (add_nonneg (nn 6274 t134.le h.a12356) (nn
    146 t134.le h.p16.le)) (add_nonneg (nn 10374 t134.le h.p56.le) (nn 146 t134.le t145.le)))) (add_nonneg
    (add_nonneg (add_nonneg (nn 584 h.p36.le h.p12.le) (nn 948 h.p36.le t245.le)) (add_nonneg (nn 11906
    h.p34.le t346.le) (nn 1678 h.p34.le h.a12356))) (add_nonneg (add_nonneg (nn 1532 h.p34.le h.p16.le) (nn
    7952 h.p34.le t126.le)) (add_nonneg (nn 7602 h.p34.le t145.le) (nn 11468 h.p34.le t245.le)))))))
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 6342 t346.le t345.le) (add_nonneg (nn
    316 t346.le (unitPos x).le) (nn 316 t346.le h.p16.le))) (add_nonneg (add_nonneg (nn 316 t346.le h.a12356)
    (nn 11322 t346.le h.p16.le)) (add_nonneg (nn 11638 t346.le t456.le) (nn 438 t346.le h.p45.le))))
    (add_nonneg (add_nonneg (nn 1444 t346.le t145.le) (add_nonneg (nn 11206 t346.le t245.le) (nn 10374
    t356.le h.a12356))) (add_nonneg (add_nonneg (nn 146 t356.le t145.le) (nn 11638 t356.le w0)) (add_nonneg
    (nn 10374 t345.le t345.le) (nn 7748 t345.le h.p12.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 10958
    t345.le h.p16.le) (add_nonneg (nn 29590 t345.le t456.le) (nn 2456 t345.le w0))) (add_nonneg (add_nonneg
    (nn 146 (unitPos x).le t145.le) (nn 146 h.p16.le t145.le)) (add_nonneg (nn 146 h.a12356 t145.le) (nn 14706
    (unitPos x).le w0)))) (add_nonneg (add_nonneg (add_nonneg (nn 4902 h.p12.le w0) (nn 4902 h.p46.le w0))
    (add_nonneg (nn 4902 h.a12356 w0) (nn 4902 t456.le w0))) (add_nonneg (add_nonneg (nn 8696 h.a12356
    t456.le) (nn 146 h.a12356 h.p56.le)) (add_nonneg (nn 146 h.a12356 h.p45.le) (nn 6274 (unitPos x).le w0))))))
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 6274 h.a12356 w0) (add_nonneg (nn 6274 t456.le w0)
    (nn 146 h.p16.le h.p16.le))) (add_nonneg (add_nonneg (nn 19216 h.p16.le t456.le) (nn 146 h.p16.le
    t156.le)) (add_nonneg (nn 5472 h.p46.le w0) (nn 19216 t456.le t456.le)))) (add_nonneg (add_nonneg (nn
    6776 t456.le w0) (add_nonneg (nn 948 t126.le h.p56.le) (nn 146 h.p14.le t145.le))) (add_nonneg
    (add_nonneg (nn 16590 t146.le t245.le) (nn 1094 h.p45.le w0)) (add_nonneg (nn 3720 h.p24.le t145.le) (nn
    12870 t246.le t145.le))))) (add_nonneg (add_nonneg (add_nonneg (zz (21930) h.r1234) (add_nonneg (zz
    (-9630) h.r1235) (zz (-4348) h.r1236))) (add_nonneg (add_nonneg (zz (-16590) h.r1245) (zz (27796)
    h.r1246)) (add_nonneg (zz (-22500) h.r1256) (zz (-9192) h.r1345)))) (add_nonneg (add_nonneg (add_nonneg
    (zz (-8434) h.r1346) (zz (8040) h.r1356)) (add_nonneg (zz (14314) h.r1456) (zz (22674) h.r2345)))
    (add_nonneg (add_nonneg (zz (7952) h.r2346) (zz (4348) h.r2356)) (add_nonneg (zz (-27796) h.r2456) (zz
    (11950) h.r3456))))))))) (by ring1)

theorem ear4NP {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < -x.d24 + x.d25 - x.d45 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t136 : 0 < x.d13 - x.d16 + x.d36 - 1)
    (t146 : 0 < x.d14 - x.d16 + x.d46 - 1)
    (t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    (w0 : 0 ≤ -x.d14 + x.d16 - x.d46 + 2)
    (w1 : 0 ≤ 2 * x.d46 - 3)
    : False := by
  exact reject (plus (pp 3498771 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 647576 (unitPos x).le h.a12356) (add_nonneg (nn 2934028 (unitPos x).le t145.le) (nn
    1164068 (unitPos x).le t245.le))) (add_nonneg (nn 371776 t123.le t123.le) (add_nonneg (nn 189544 t123.le
    h.p23.le) (nn 371776 t123.le h.p13.le)))) (add_nonneg (add_nonneg (nn 750864 t123.le h.p34.le)
    (add_nonneg (nn 1915032 t123.le t346.le) (nn 371776 t123.le t345.le))) (add_nonneg (nn 371776 t123.le
    h.a12356) (add_nonneg (nn 8544 t123.le t456.le) (nn 391780 t123.le h.p56.le))))) (add_nonneg (add_nonneg
    (add_nonneg (nn 1385551 h.p23.le t234.le) (add_nonneg (nn 378312 h.p23.le h.p16.le) (nn 1178340 h.p23.le
    t456.le))) (add_nonneg (nn 1428884 h.p23.le h.p15.le) (add_nonneg (nn 725448 h.p23.le t145.le) (nn
    189544 t236.le h.a12356)))) (add_nonneg (add_nonneg (nn 333668 t236.le h.p56.le) (add_nonneg (nn 1103760
    t234.le h.p13.le) (nn 703436 t234.le t134.le))) (add_nonneg (add_nonneg (nn 682115 t234.le h.p36.le) (nn
    682115 t234.le t346.le)) (add_nonneg (nn 3253055 t234.le t345.le) (nn 1385551 t234.le (unitPos x).le))))))
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 1385551 t234.le h.p12.le) (add_nonneg (nn 1385551
    t234.le h.a12356) (nn 703436 t234.le h.p46.le))) (add_nonneg (nn 1385551 t234.le t456.le) (add_nonneg
    (nn 1867504 t234.le t145.le) (nn 703436 t235.le h.p14.le)))) (add_nonneg (add_nonneg (nn 1915032
    h.p13.le t346.le) (add_nonneg (nn 1617652 h.p13.le t345.le) (nn 1617652 h.p13.le h.a12356))) (add_nonneg
    (nn 1617652 h.p13.le h.p12.le) (add_nonneg (nn 1971324 h.p13.le h.p56.le) (nn 172672 h.p13.le
    h.p45.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 1385436 t136.le w1) (add_nonneg (nn 189544 t134.le
    h.p34.le) (nn 1164068 t134.le t245.le))) (add_nonneg (nn 94772 t134.le w1) (add_nonneg (nn 229404
    t135.le w1) (nn 1915032 h.p36.le t346.le)))) (add_nonneg (add_nonneg (nn 369768 h.p36.le h.p56.le)
    (add_nonneg (nn 703436 h.p36.le t145.le) (nn 3941660 h.p36.le w0))) (add_nonneg (add_nonneg (nn 1617652
    h.p34.le h.p12.le) (nn 189544 h.p34.le h.p16.le)) (add_nonneg (nn 703436 h.p34.le t245.le) (nn 86336
    h.p35.le w1))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 1915032 t346.le
    t346.le) (add_nonneg (nn 1915032 t346.le t345.le) (nn 753564 t346.le (unitPos x).le))) (add_nonneg (nn
    753564 t346.le h.p16.le) (add_nonneg (nn 753564 t346.le h.a12356) (nn 1369732 t346.le h.p16.le))))
    (add_nonneg (add_nonneg (nn 180224 t346.le h.p46.le) (add_nonneg (nn 2618468 t346.le t456.le) (nn 458808
    t346.le h.p15.le))) (add_nonneg (nn 837120 t346.le t145.le) (add_nonneg (nn 647576 t346.le w0) (nn
    1351012 t356.le h.a12356))))) (add_nonneg (add_nonneg (add_nonneg (nn 1170788 t356.le h.p16.le)
    (add_nonneg (nn 1677960 t345.le t345.le) (nn 326948 t345.le h.a12356))) (add_nonneg (nn 513892 t345.le
    h.p12.le) (add_nonneg (nn 2561620 t345.le t456.le) (nn 696716 t345.le h.p14.le)))) (add_nonneg
    (add_nonneg (nn 467352 t345.le t156.le) (add_nonneg (nn 467352 t345.le t145.le) (nn 790188 t345.le w1)))
    (add_nonneg (add_nonneg (nn 8544 (unitPos x).le w1) (nn 4272 h.p12.le w1)) (add_nonneg (nn 4272 h.p56.le w1)
    (nn 4272 h.a12356 w1)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 82064 (unitPos x).le w1)
    (add_nonneg (nn 82064 h.p56.le w1) (nn 82064 h.a12356 w1))) (add_nonneg (nn 378312 (unitPos x).le w0)
    (add_nonneg (nn 378312 h.p12.le w0) (nn 378312 h.a12356 w0)))) (add_nonneg (add_nonneg (nn 189544
    h.a12356 h.p26.le) (add_nonneg (nn 180224 (unitPos x).le w1) (nn 90112 h.p12.le w1))) (add_nonneg
    (add_nonneg (nn 90112 h.a12356 w1) (nn 90112 t456.le w1)) (add_nonneg (nn 988796 h.p12.le t456.le) (nn
    1428884 h.p12.le h.p45.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 369768 h.p16.le h.p45.le)
    (add_nonneg (nn 1351012 t456.le t456.le) (nn 333668 t126.le h.p56.le))) (add_nonneg (nn 458808 t146.le
    h.p56.le) (add_nonneg (zz (2971264) h.r1234) (zz (-1164068) h.r1235)))) (add_nonneg (add_nonneg (zz
    (1867504) h.r1245) (add_nonneg (zz (-2245816) h.r1345) (zz (3427768) h.r1346))) (add_nonneg (add_nonneg
    (zz (325124) h.r1356) (zz (837120) h.r1456)) (add_nonneg (zz (1867504) h.r2345) (zz (-837120)
    h.r3456))))))))) (by ring1)

theorem ear4NN {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < -x.d24 + x.d25 - x.d45 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t136 : 0 < x.d13 - x.d16 + x.d36 - 1)
    (w0 : 0 ≤ -x.d14 + x.d16 - x.d46 + 2)
    (w1 : 0 ≤ -2 * x.d46 + 3)
    : False := by
  exact reject (plus (pp 12983459 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 25555530 (unitPos x).le h.p16.le) (add_nonneg (nn 15700440 (unitPos x).le h.p56.le)
    (nn 613150 t123.le t123.le))) (add_nonneg (nn 315315 t123.le t236.le) (add_nonneg (nn 2904195 t123.le
    t234.le) (nn 613150 t123.le t134.le)))) (add_nonneg (add_nonneg (nn 10395966 t123.le t346.le)
    (add_nonneg (nn 238510 t123.le t345.le) (nn 3346870 t123.le (unitPos x).le))) (add_nonneg (add_nonneg (nn
    3346870 t123.le h.a12356) (nn 3346870 t123.le t456.le)) (add_nonneg (nn 639190 t123.le h.p16.le) (nn
    443055 t123.le t456.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 4104240 t123.le h.p15.le)
    (add_nonneg (nn 4104240 t123.le t145.le) (nn 756315 t123.le t245.le))) (add_nonneg (add_nonneg (nn
    3491090 t123.le w0) (nn 3470145 t123.le w1)) (add_nonneg (nn 920220 h.p23.le h.p15.le) (nn 1073940
    t236.le h.p13.le)))) (add_nonneg (add_nonneg (nn 315315 t236.le h.a12356) (add_nonneg (nn 689955 t236.le
    h.p16.le) (nn 315315 t236.le t456.le))) (add_nonneg (add_nonneg (nn 187320 t236.le w1) (nn 2520210
    t234.le t136.le)) (add_nonneg (nn 1073940 t234.le h.p36.le) (nn 2904195 t234.le t346.le))))))
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 7481775 t234.le t345.le) (add_nonneg (nn 2904195
    t234.le (unitPos x).le) (nn 2904195 t234.le h.a12356))) (add_nonneg (nn 2904195 t234.le t456.le) (add_nonneg
    (nn 3252795 t234.le h.p46.le) (nn 1737855 t234.le t456.le)))) (add_nonneg (add_nonneg (nn 2839725
    t234.le h.p45.le) (add_nonneg (nn 1830255 t234.le h.p15.le) (nn 4675860 t235.le h.p13.le))) (add_nonneg
    (add_nonneg (nn 1830255 t235.le w0) (nn 9205476 h.p13.le t346.le)) (add_nonneg (nn 7784220 h.p13.le
    h.a12356) (nn 920220 h.p13.le h.p12.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 4130280 h.p13.le
    h.p16.le) (add_nonneg (nn 5357940 h.p13.le t456.le) (nn 13707540 h.p13.le h.p56.le))) (add_nonneg
    (add_nonneg (nn 1448580 t136.le h.p12.le) (nn 1949115 t134.le t346.le)) (add_nonneg (nn 2681700 t135.le
    h.p12.le) (nn 12787320 h.p36.le h.p56.le)))) (add_nonneg (add_nonneg (nn 12787320 h.p36.le t145.le)
    (add_nonneg (nn 22409310 h.p36.le w0) (nn 8131536 h.p34.le t346.le))) (add_nonneg (add_nonneg (nn
    3108360 h.p34.le h.a12356) (nn 1294860 h.p34.le h.p12.le)) (add_nonneg (nn 374640 h.p34.le h.p26.le) (nn
    4104240 h.p34.le t145.le))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 5018580
    h.p34.le t245.le) (add_nonneg (nn 1422540 h.p34.le w0) (nn 9390696 t346.le t345.le))) (add_nonneg (nn
    9706011 t346.le h.a12356) (add_nonneg (nn 23099265 t346.le h.p16.le) (nn 11308311 t346.le t456.le))))
    (add_nonneg (add_nonneg (nn 11185020 t346.le h.p56.le) (add_nonneg (nn 1949115 t346.le t145.le) (nn
    315315 t346.le t245.le))) (add_nonneg (add_nonneg (nn 5895477 t346.le w1) (nn 3887625 t345.le t345.le))
    (add_nonneg (nn 6621345 t345.le h.a12356) (nn 7012740 t345.le h.p12.le))))) (add_nonneg (add_nonneg
    (add_nonneg (nn 12379605 t345.le h.p16.le) (add_nonneg (nn 8486940 t345.le t456.le) (nn 2681700 t345.le
    t145.le))) (add_nonneg (add_nonneg (nn 756315 t345.le t245.le) (nn 6914985 t345.le w1)) (add_nonneg (nn
    2681700 (unitPos x).le t145.le) (nn 2681700 h.p56.le t145.le)))) (add_nonneg (add_nonneg (nn 2681700
    h.a12356 t145.le) (add_nonneg (nn 2733720 h.a12356 (unitPos x).le) (nn 2733720 h.a12356 h.a12356)))
    (add_nonneg (add_nonneg (nn 2733720 h.a12356 t456.le) (nn 4599315 h.a12356 t456.le)) (add_nonneg (nn
    756315 h.a12356 t245.le) (nn 3371655 h.a12356 w0)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (nn 2103285 h.a12356 w1) (add_nonneg (nn 920220 h.p12.le h.p45.le) (nn 3371655 h.p16.le t456.le)))
    (add_nonneg (add_nonneg (nn 12787320 h.p16.le h.p45.le) (nn 1830255 h.p16.le t245.le)) (add_nonneg (nn
    689955 h.p16.le w0) (nn 9863805 h.p16.le w1)))) (add_nonneg (add_nonneg (nn 4599315 t456.le t456.le)
    (add_nonneg (nn 756315 t456.le t245.le) (nn 9249975 t456.le w1))) (add_nonneg (add_nonneg (nn 689955
    t126.le w0) (nn 1422540 h.p56.le t124.le)) (add_nonneg (nn 2681700 h.p45.le t145.le) (nn 536970 t245.le
    w1))))) (add_nonneg (add_nonneg (add_nonneg (zz (-1140300) h.r1234) (add_nonneg (zz (5432175) h.r1235)
    (zz (758625) h.r1236))) (add_nonneg (add_nonneg (zz (-1830255) h.r1245) (zz (689955) h.r1246))
    (add_nonneg (zz (-1541400) h.r1345) (zz (9621990) h.r1346)))) (add_nonneg (add_nonneg (zz (10838205)
    h.r1356) (add_nonneg (zz (1949115) h.r1456) (zz (4577580) h.r2345))) (add_nonneg (add_nonneg (zz
    (374640) h.r2346) (zz (315315) h.r2356)) (add_nonneg (zz (-315315) h.r2456) (zz (9551220)
    h.r3456))))))))) (by ring1)

theorem leaf4 {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < -x.d24 + x.d25 - x.d45 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (_t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (_t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t136 : 0 < x.d13 - x.d16 + x.d36 - 1)
    (t146 : 0 < x.d14 - x.d16 + x.d46 - 1)
    (t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    : False := by
  rcases le_total 0 (x.d14 - x.d16 + x.d46 - 2) with w0|hz
  · exact ear4P h t123 t234 t345 t456 t134 t245 t346 t356 t145 t236 t246 t126 t136 t146 t156 w0
  · have w0 : 0 ≤ -x.d14 + x.d16 - x.d46 + 2 := by linarith only [hz]
    rcases le_total 0 (2 * x.d46 - 3) with w1|hz
    · exact ear4NP h t123 t234 t345 t456 t134 t235 t245 t346 t356 t135 t145 t236 t126 t136 t146 t156 w0 w1
    · have w1 : 0 ≤ -2 * x.d46 + 3 := by linarith only [hz]
      exact ear4NN h t123 t234 t345 t456 t124 t134 t235 t245 t346 t135 t145 t236 t126 t136 w0 w1

theorem ear5P {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < -x.d24 + x.d25 - x.d45 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t145 : 0 < -x.d14 + x.d15 - x.d45 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t136 : 0 < x.d13 - x.d16 + x.d36 - 1)
    (t146 : 0 < x.d14 - x.d16 + x.d46 - 1)
    (w0 : 0 ≤ x.d13 - x.d14 + x.d34 - 2)
    : False := by
  exact reject (plus (pp 2711 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (nn 30130 (unitPos x).le h.a12356) (add_nonneg (nn 63732 (unitPos x).le t123.le) (nn 34390
    (unitPos x).le t145.le))) (add_nonneg (nn 49842 (unitPos x).le h.p45.le) (add_nonneg (nn 7004 h.p16.le h.p16.le)
    (nn 948 h.p16.le h.p26.le)))) (add_nonneg (add_nonneg (nn 4348 h.p16.le h.p36.le) (add_nonneg (nn 16163
    h.p16.le h.p46.le) (nn 5282 h.p16.le t126.le))) (add_nonneg (add_nonneg (nn 1722 h.p16.le t146.le) (nn
    1926 h.p16.le t236.le)) (add_nonneg (nn 4304 h.p16.le t246.le) (nn 23968 h.p16.le t346.le)))))
    (add_nonneg (add_nonneg (add_nonneg (nn 7004 h.p16.le h.a12356) (add_nonneg (nn 1868 h.p16.le t123.le)
    (nn 2772 h.p16.le t235.le))) (add_nonneg (nn 146 h.p16.le t145.le) (add_nonneg (nn 1722 h.p16.le w0) (nn
    948 h.p26.le t346.le)))) (add_nonneg (add_nonneg (nn 948 h.p26.le h.a12356) (add_nonneg (nn 1532
    h.p26.le t123.le) (nn 11906 h.p26.le w0))) (add_nonneg (add_nonneg (nn 4348 h.p36.le h.a12356) (nn 5296
    h.p36.le t123.le)) (add_nonneg (nn 5296 h.p36.le t345.le) (nn 9630 h.p36.le t145.le)))))) (add_nonneg
    (add_nonneg (add_nonneg (add_nonneg (nn 5296 h.p36.le w0) (add_nonneg (nn 7004 h.p46.le t126.le) (nn
    21459 h.p46.le t136.le))) (add_nonneg (nn 7004 h.p46.le t236.le) (add_nonneg (nn 16163 h.p46.le t346.le)
    (nn 38837 h.p46.le t456.le)))) (add_nonneg (add_nonneg (nn 16163 h.p46.le h.a1356) (add_nonneg (nn 43959
    h.p46.le t345.le) (nn 11468 h.p46.le t245.le))) (add_nonneg (add_nonneg (nn 10958 t126.le t346.le) (nn
    730 t126.le h.a12356)) (add_nonneg (nn 584 t126.le h.p12.le) (nn 438 t126.le t345.le))))) (add_nonneg
    (add_nonneg (add_nonneg (nn 3720 t126.le h.p45.le) (add_nonneg (nn 6420 t136.le h.p12.le) (nn 5910
    t136.le h.p45.le))) (add_nonneg (nn 6736 t146.le t346.le) (add_nonneg (nn 6274 t146.le h.a12356) (nn 146
    t146.le t123.le)))) (add_nonneg (add_nonneg (nn 10374 t146.le t235.le) (add_nonneg (nn 146 t146.le
    t145.le) (nn 584 t236.le h.p12.le))) (add_nonneg (add_nonneg (nn 948 t236.le h.p45.le) (nn 11906 t246.le
    t346.le)) (add_nonneg (nn 1678 t246.le h.a12356) (nn 1532 t246.le t123.le))))))) (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (add_nonneg (nn 7952 t246.le h.p13.le) (add_nonneg (nn 7602 t246.le t145.le) (nn
    11468 t246.le h.p45.le))) (add_nonneg (nn 6342 t346.le t456.le) (add_nonneg (nn 316 t346.le h.a1356) (nn
    11322 t346.le t123.le)))) (add_nonneg (add_nonneg (nn 11638 t346.le t345.le) (add_nonneg (nn 438 t346.le
    t245.le) (nn 1444 t346.le t145.le))) (add_nonneg (add_nonneg (nn 11206 t346.le h.p45.le) (nn 10374
    t356.le h.a12356)) (add_nonneg (nn 146 t356.le t145.le) (nn 11638 t356.le w0))))) (add_nonneg
    (add_nonneg (add_nonneg (nn 10374 t456.le t456.le) (add_nonneg (nn 7748 t456.le h.p12.le) (nn 10958
    t456.le t123.le))) (add_nonneg (nn 29590 t456.le t345.le) (add_nonneg (nn 2456 t456.le w0) (nn 146
    h.a1356 t145.le)))) (add_nonneg (add_nonneg (nn 4902 (unitPos x).le w0) (add_nonneg (nn 4902 h.p12.le w0)
    (nn 4902 h.a12456 w0))) (add_nonneg (add_nonneg (nn 8696 h.a12356 t345.le) (nn 146 h.a12356 t235.le))
    (add_nonneg (nn 146 h.a12356 t245.le) (nn 6274 h.a123456 w0)))))) (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (nn 146 t123.le t123.le) (add_nonneg (nn 19216 t123.le t345.le) (nn 146 t123.le t135.le)))
    (add_nonneg (nn 5472 t234.le w0) (add_nonneg (nn 19216 t345.le t345.le) (nn 6776 t345.le w0))))
    (add_nonneg (add_nonneg (nn 948 h.p13.le t235.le) (add_nonneg (nn 146 t124.le t145.le) (nn 16590 t134.le
    h.p45.le))) (add_nonneg (add_nonneg (nn 1094 t245.le w0) (nn 3720 h.p24.le t145.le)) (add_nonneg (nn
    12870 h.p34.le t145.le) (zz (5048) h.r1234))))) (add_nonneg (add_nonneg (add_nonneg (zz (-146) h.r1235)
    (add_nonneg (zz (-3954) h.r1236) (zz (11468) h.r1245))) (add_nonneg (add_nonneg (zz (4304) h.r1246) (zz
    (7602) h.r1256)) (add_nonneg (zz (14314) h.r1345) (zz (8434) h.r1346)))) (add_nonneg (add_nonneg (zz
    (-8040) h.r1356) (add_nonneg (zz (-9192) h.r1456) (zz (1532) h.r2345))) (add_nonneg (add_nonneg (zz
    (11468) h.r2346) (zz (438) h.r2356)) (add_nonneg (zz (-1532) h.r2456) (zz (-11950) h.r3456))))))))) (by
    ring1)

theorem ear5NP {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < -x.d24 + x.d25 - x.d45 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t145 : 0 < -x.d14 + x.d15 - x.d45 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t136 : 0 < x.d13 - x.d16 + x.d36 - 1)
    (t146 : 0 < x.d14 - x.d16 + x.d46 - 1)
    (t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    (w0 : 0 ≤ -x.d13 + x.d14 - x.d34 + 2)
    (w1 : 0 ≤ 2 * x.d23 - 2 * x.d24 + 2 * x.d34 - 3)
    : False := by
  exact reject (plus (pp 3498771 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 647576 (unitPos x).le h.a12356) (add_nonneg (nn 2934028 (unitPos x).le t145.le) (nn
    1164068 (unitPos x).le h.p45.le))) (add_nonneg (nn 371776 h.p16.le h.p16.le) (add_nonneg (nn 189544 h.p16.le
    h.p26.le) (nn 371776 h.p16.le t126.le)))) (add_nonneg (add_nonneg (nn 750864 h.p16.le t246.le)
    (add_nonneg (nn 1915032 h.p16.le t346.le) (nn 371776 h.p16.le t456.le))) (add_nonneg (nn 371776 h.p16.le
    h.a12356) (add_nonneg (nn 8544 h.p16.le t345.le) (nn 391780 h.p16.le t235.le))))) (add_nonneg
    (add_nonneg (add_nonneg (nn 1385551 h.p26.le h.p46.le) (add_nonneg (nn 378312 h.p26.le t123.le) (nn
    1178340 h.p26.le t345.le))) (add_nonneg (nn 1428884 h.p26.le t125.le) (add_nonneg (nn 725448 h.p26.le
    t145.le) (nn 189544 h.p36.le h.a12356)))) (add_nonneg (add_nonneg (nn 333668 h.p36.le t235.le)
    (add_nonneg (nn 1103760 h.p46.le t126.le) (nn 703436 h.p46.le t146.le))) (add_nonneg (add_nonneg (nn
    682115 h.p46.le t236.le) (nn 682115 h.p46.le t346.le)) (add_nonneg (nn 3253055 h.p46.le t456.le) (nn
    1385551 h.p46.le (unitPos x).le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 1385551 h.p46.le
    h.p12.le) (add_nonneg (nn 1385551 h.p46.le h.a12356) (nn 703436 h.p46.le t234.le))) (add_nonneg (nn
    1385551 h.p46.le t345.le) (add_nonneg (nn 1867504 h.p46.le t145.le) (nn 703436 h.p56.le t124.le))))
    (add_nonneg (add_nonneg (nn 1915032 t126.le t346.le) (add_nonneg (nn 1617652 t126.le t456.le) (nn
    1617652 t126.le h.a12356))) (add_nonneg (nn 1617652 t126.le h.p12.le) (add_nonneg (nn 1971324 t126.le
    t235.le) (nn 172672 t126.le t245.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 1385436 t136.le w1)
    (add_nonneg (nn 189544 t146.le t246.le) (nn 1164068 t146.le h.p45.le))) (add_nonneg (nn 94772 t146.le
    w1) (add_nonneg (nn 229404 t156.le w1) (nn 1915032 t236.le t346.le)))) (add_nonneg (add_nonneg (nn
    369768 t236.le t235.le) (add_nonneg (nn 703436 t236.le t145.le) (nn 3941660 t236.le w0))) (add_nonneg
    (add_nonneg (nn 1617652 t246.le h.p12.le) (nn 189544 t246.le t123.le)) (add_nonneg (nn 703436 t246.le
    h.p45.le) (nn 86336 t256.le w1))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn
    1915032 t346.le t346.le) (add_nonneg (nn 1915032 t346.le t456.le) (nn 753564 t346.le h.a1356)))
    (add_nonneg (nn 1369732 t346.le t123.le) (add_nonneg (nn 180224 t346.le t234.le) (nn 2618468 t346.le
    t345.le)))) (add_nonneg (add_nonneg (nn 458808 t346.le t125.le) (add_nonneg (nn 837120 t346.le t145.le)
    (nn 647576 t346.le w0))) (add_nonneg (nn 1351012 t356.le h.a12356) (add_nonneg (nn 1170788 t356.le
    t123.le) (nn 1677960 t456.le t456.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 326948 t456.le
    h.a12356) (add_nonneg (nn 513892 t456.le h.p12.le) (nn 2561620 t456.le t345.le))) (add_nonneg (nn 696716
    t456.le t124.le) (add_nonneg (nn 467352 t456.le t135.le) (nn 467352 t456.le t145.le)))) (add_nonneg
    (add_nonneg (nn 790188 t456.le w1) (add_nonneg (nn 4272 (unitPos x).le w1) (nn 4272 h.p12.le w1)))
    (add_nonneg (add_nonneg (nn 4272 h.a1256 w1) (nn 82064 h.a1256 w1)) (add_nonneg (nn 378312 (unitPos x).le
    w0) (nn 378312 h.p12.le w0)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 378312 h.a12356 w0)
    (add_nonneg (nn 189544 h.a12356 h.p23.le) (nn 90112 (unitPos x).le w1))) (add_nonneg (nn 90112 h.p12.le w1)
    (add_nonneg (nn 90112 h.a123456 w1) (nn 988796 h.p12.le t345.le)))) (add_nonneg (add_nonneg (nn 1428884
    h.p12.le t245.le) (add_nonneg (nn 369768 t123.le t245.le) (nn 1351012 t345.le t345.le))) (add_nonneg (nn
    333668 h.p13.le t235.le) (add_nonneg (nn 458808 t134.le t235.le) (zz (2590648) h.r1234))))) (add_nonneg
    (add_nonneg (add_nonneg (zz (1162244) h.r1235) (add_nonneg (zz (-3752892) h.r1236) (zz (-458808)
    h.r1245))) (add_nonneg (zz (4153216) h.r1246) (add_nonneg (zz (1406872) h.r1256) (zz (837120)
    h.r1345)))) (add_nonneg (add_nonneg (zz (-3427768) h.r1346) (add_nonneg (zz (-325124) h.r1356) (zz
    (-2245816) h.r1456))) (add_nonneg (add_nonneg (zz (2590648) h.r2346) (zz (1162244) h.r2356)) (add_nonneg
    (zz (-458808) h.r2456) (zz (837120) h.r3456))))))))) (by ring1)

theorem ear5NN {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < -x.d24 + x.d25 - x.d45 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t145 : 0 < -x.d14 + x.d15 - x.d45 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t136 : 0 < x.d13 - x.d16 + x.d36 - 1)
    (t146 : 0 < x.d14 - x.d16 + x.d46 - 1)
    (t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    (w0 : 0 ≤ -x.d13 + x.d14 - x.d34 + 2)
    (w1 : 0 ≤ -2 * x.d23 + 2 * x.d24 - 2 * x.d34 + 3)
    : False := by
  exact reject (plus (pp 12983459 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 25555530 (unitPos x).le t123.le) (add_nonneg (nn 15700440 (unitPos x).le t235.le)
    (nn 613150 h.p16.le h.p16.le))) (add_nonneg (nn 315315 h.p16.le h.p36.le) (add_nonneg (nn 2904195
    h.p16.le h.p46.le) (nn 613150 h.p16.le t146.le)))) (add_nonneg (add_nonneg (nn 10395966 h.p16.le
    t346.le) (add_nonneg (nn 238510 h.p16.le t456.le) (nn 3346870 h.p16.le h.a123456))) (add_nonneg (nn
    639190 h.p16.le t123.le) (add_nonneg (nn 443055 h.p16.le t345.le) (nn 4104240 h.p16.le t125.le)))))
    (add_nonneg (add_nonneg (add_nonneg (nn 4104240 h.p16.le t145.le) (add_nonneg (nn 756315 h.p16.le
    h.p45.le) (nn 3491090 h.p16.le w0))) (add_nonneg (nn 3470145 h.p16.le w1) (add_nonneg (nn 920220
    h.p26.le t125.le) (nn 1073940 h.p36.le t126.le)))) (add_nonneg (add_nonneg (nn 315315 h.p36.le h.a12356)
    (add_nonneg (nn 689955 h.p36.le t123.le) (nn 315315 h.p36.le t345.le))) (add_nonneg (add_nonneg (nn
    187320 h.p36.le w1) (nn 2520210 h.p46.le t136.le)) (add_nonneg (nn 1073940 h.p46.le t236.le) (nn 2904195
    h.p46.le t346.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 7481775 h.p46.le t456.le)
    (add_nonneg (nn 2904195 h.p46.le h.a123456) (nn 3252795 h.p46.le t234.le))) (add_nonneg (nn 1737855
    h.p46.le t345.le) (add_nonneg (nn 2839725 h.p46.le t245.le) (nn 1830255 h.p46.le t125.le)))) (add_nonneg
    (add_nonneg (nn 4675860 h.p56.le t126.le) (add_nonneg (nn 1830255 h.p56.le w0) (nn 9205476 t126.le
    t346.le))) (add_nonneg (add_nonneg (nn 7784220 t126.le h.a12356) (nn 920220 t126.le h.p12.le))
    (add_nonneg (nn 4130280 t126.le t123.le) (nn 5357940 t126.le t345.le))))) (add_nonneg (add_nonneg
    (add_nonneg (nn 13707540 t126.le t235.le) (add_nonneg (nn 1448580 t136.le h.p12.le) (nn 1949115 t146.le
    t346.le))) (add_nonneg (nn 2681700 t156.le h.p12.le) (add_nonneg (nn 12787320 t236.le t235.le) (nn
    12787320 t236.le t145.le)))) (add_nonneg (add_nonneg (nn 22409310 t236.le w0) (add_nonneg (nn 8131536
    t246.le t346.le) (nn 3108360 t246.le h.a12356))) (add_nonneg (add_nonneg (nn 1294860 t246.le h.p12.le)
    (nn 374640 t246.le h.p23.le)) (add_nonneg (nn 4104240 t246.le t145.le) (nn 5018580 t246.le
    h.p45.le))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 1422540 t246.le w0)
    (add_nonneg (nn 9390696 t346.le t456.le) (nn 9706011 t346.le h.a12356))) (add_nonneg (nn 23099265
    t346.le t123.le) (add_nonneg (nn 11308311 t346.le t345.le) (nn 11185020 t346.le t235.le)))) (add_nonneg
    (add_nonneg (nn 1949115 t346.le t145.le) (add_nonneg (nn 315315 t346.le h.p45.le) (nn 5895477 t346.le
    w1))) (add_nonneg (nn 3887625 t456.le t456.le) (add_nonneg (nn 6621345 t456.le h.a12356) (nn 7012740
    t456.le h.p12.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 12379605 t456.le t123.le) (add_nonneg (nn
    8486940 t456.le t345.le) (nn 2681700 t456.le t145.le))) (add_nonneg (nn 756315 t456.le h.p45.le)
    (add_nonneg (nn 6914985 t456.le w1) (nn 2681700 h.a1256 t145.le)))) (add_nonneg (add_nonneg (nn 2733720
    h.a12356 h.a123456) (add_nonneg (nn 4599315 h.a12356 t345.le) (nn 756315 h.a12356 h.p45.le)))
    (add_nonneg (add_nonneg (nn 3371655 h.a12356 w0) (nn 2103285 h.a12356 w1)) (add_nonneg (nn 920220
    h.p12.le t245.le) (nn 3371655 t123.le t345.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn
    12787320 t123.le t245.le) (add_nonneg (nn 1830255 t123.le h.p45.le) (nn 689955 t123.le w0))) (add_nonneg
    (nn 9863805 t123.le w1) (add_nonneg (nn 4599315 t345.le t345.le) (nn 756315 t345.le h.p45.le))))
    (add_nonneg (add_nonneg (nn 9249975 t345.le w1) (add_nonneg (nn 689955 h.p13.le w0) (nn 1422540 t235.le
    h.p14.le))) (add_nonneg (add_nonneg (nn 2681700 t245.le t145.le) (nn 536970 h.p45.le w1)) (add_nonneg
    (zz (8362830) h.r1234) (zz (12787320) h.r1235))))) (add_nonneg (add_nonneg (add_nonneg (zz (-19701570)
    h.r1236) (add_nonneg (zz (1422540) h.r1245) (zz (6940290) h.r1246))) (add_nonneg (zz (17811780) h.r1256)
    (add_nonneg (zz (1949115) h.r1345) (zz (-9621990) h.r1346)))) (add_nonneg (add_nonneg (zz (-10838205)
    h.r1356) (add_nonneg (zz (-1541400) h.r1456) (zz (-11185020) h.r2345))) (add_nonneg (add_nonneg (zz
    (19547850) h.r2346) (zz (1602300) h.r2356)) (add_nonneg (zz (6515040) h.r2456) (zz (-9551220)
    h.r3456))))))))) (by ring1)

theorem leaf5 {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < -x.d24 + x.d25 - x.d45 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t145 : 0 < -x.d14 + x.d15 - x.d45 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t136 : 0 < x.d13 - x.d16 + x.d36 - 1)
    (t146 : 0 < x.d14 - x.d16 + x.d46 - 1)
    (t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    : False := by
  rcases le_total 0 (x.d13 - x.d14 + x.d34 - 2) with w0|hz
  · exact ear5P h t123 t234 t345 t456 t124 t134 t235 t245 t346 t356 t135 t145 t236 t246 t126 t136 t146 w0
  · have w0 : 0 ≤ -x.d13 + x.d14 - x.d34 + 2 := by linarith only [hz]
    rcases le_total 0 (2 * x.d23 - 2 * x.d24 + 2 * x.d34 - 3) with w1|hz
    · exact ear5NP h t123 t234 t345 t456 t124 t134 t235 t245 t346 t356 t125 t135 t145 t236 t246 t256 t126 t136 t146 t156 w0 w1
    · have w1 : 0 ≤ -2 * x.d23 + 2 * x.d24 - 2 * x.d34 + 3 := by linarith only [hz]
      exact ear5NN h t123 t234 t345 t456 t235 t245 t346 t125 t145 t236 t246 t126 t136 t146 t156 w0 w1

theorem ear7P {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < -x.d24 + x.d25 - x.d45 - 1)
    (t346 : 0 < -x.d34 + x.d36 - x.d46 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t145 : 0 < -x.d14 + x.d15 - x.d45 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t246 : 0 < -x.d24 + x.d26 - x.d46 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t136 : 0 < x.d13 - x.d16 + x.d36 - 1)
    (t146 : 0 < -x.d14 + x.d16 - x.d46 - 1)
    (t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    (w0 : 0 ≤ x.d13 - x.d14 + x.d34 - 2)
    : False := by
  exact reject (plus (pp 2711 (unitPos x) t235)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (nn 30130 (unitPos x).le h.a12356) (add_nonneg (nn 63732 (unitPos x).le t123.le) (nn 34390
    (unitPos x).le h.p34.le))) (add_nonneg (nn 49842 (unitPos x).le h.p45.le) (add_nonneg (nn 7004 t356.le t356.le)
    (nn 948 t356.le t256.le)))) (add_nonneg (add_nonneg (nn 4348 t356.le t156.le) (add_nonneg (nn 16163
    t356.le t456.le) (nn 5282 t356.le t236.le))) (add_nonneg (add_nonneg (nn 1722 t356.le t346.le) (nn 1926
    t356.le t126.le)) (add_nonneg (nn 4304 t356.le t246.le) (nn 23968 t356.le t146.le))))) (add_nonneg
    (add_nonneg (add_nonneg (nn 7004 t356.le h.a12356) (add_nonneg (nn 1868 t356.le t123.le) (nn 2772
    t356.le h.p12.le))) (add_nonneg (add_nonneg (nn 146 t356.le h.p34.le) (nn 1722 t356.le w0)) (add_nonneg
    (nn 948 t256.le t146.le) (nn 948 t256.le h.a12356)))) (add_nonneg (add_nonneg (nn 1532 t256.le t123.le)
    (add_nonneg (nn 11906 t256.le w0) (nn 4348 t156.le h.a12356))) (add_nonneg (add_nonneg (nn 5296 t156.le
    t123.le) (nn 5296 t156.le h.p14.le)) (add_nonneg (nn 9630 t156.le h.p34.le) (nn 5296 t156.le w0))))))
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 7004 t456.le t236.le) (add_nonneg (nn 21459 t456.le
    t136.le) (nn 7004 t456.le t126.le))) (add_nonneg (nn 16163 t456.le t146.le) (add_nonneg (nn 38837
    t456.le h.p46.le) (nn 16163 t456.le h.a1356)))) (add_nonneg (add_nonneg (nn 43959 t456.le h.p14.le)
    (add_nonneg (nn 11468 t456.le h.p24.le) (nn 10958 t236.le t146.le))) (add_nonneg (add_nonneg (nn 730
    t236.le h.a12356) (nn 584 t236.le t235.le)) (add_nonneg (nn 438 t236.le h.p14.le) (nn 3720 t236.le
    h.p45.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 6420 t136.le t235.le) (add_nonneg (nn 5910 t136.le
    h.p45.le) (nn 6736 t346.le t146.le))) (add_nonneg (add_nonneg (nn 6274 t346.le h.a12356) (nn 146 t346.le
    t123.le)) (add_nonneg (nn 10374 t346.le h.p12.le) (nn 146 t346.le h.p34.le)))) (add_nonneg (add_nonneg
    (nn 584 t126.le t235.le) (add_nonneg (nn 948 t126.le h.p45.le) (nn 11906 t246.le t146.le))) (add_nonneg
    (add_nonneg (nn 1678 t246.le h.a12356) (nn 1532 t246.le t123.le)) (add_nonneg (nn 7952 t246.le t135.le)
    (nn 7602 t246.le h.p34.le))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 11468
    t246.le h.p45.le) (add_nonneg (nn 6342 t146.le h.p46.le) (nn 316 t146.le h.a1356))) (add_nonneg (nn
    11322 t146.le t123.le) (add_nonneg (nn 11638 t146.le h.p14.le) (nn 438 t146.le h.p24.le)))) (add_nonneg
    (add_nonneg (nn 1444 t146.le h.p34.le) (add_nonneg (nn 11206 t146.le h.p45.le) (nn 10374 h.p16.le
    h.a12356))) (add_nonneg (add_nonneg (nn 146 h.p16.le h.p34.le) (nn 11638 h.p16.le w0)) (add_nonneg (nn
    10374 h.p46.le h.p46.le) (nn 7748 h.p46.le t235.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 10958
    h.p46.le t123.le) (add_nonneg (nn 29590 h.p46.le h.p14.le) (nn 2456 h.p46.le w0))) (add_nonneg
    (add_nonneg (nn 146 h.a1356 h.p34.le) (nn 9804 (unitPos x).le w0)) (add_nonneg (nn 4902 h.p14.le w0) (nn
    4902 h.a1256 w0)))) (add_nonneg (add_nonneg (nn 4902 t124.le w0) (add_nonneg (nn 8696 h.a12356 h.p14.le)
    (nn 146 h.a12356 h.p12.le))) (add_nonneg (add_nonneg (nn 146 h.a12356 h.p24.le) (nn 6274 (unitPos x).le w0))
    (add_nonneg (nn 6274 h.p14.le w0) (nn 6274 h.a12356 w0)))))) (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (nn 146 t123.le t123.le) (add_nonneg (nn 19216 t123.le h.p14.le) (nn 146 t123.le h.p13.le)))
    (add_nonneg (nn 5472 t124.le w0) (add_nonneg (nn 19216 h.p14.le h.p14.le) (nn 6776 h.p14.le w0))))
    (add_nonneg (add_nonneg (nn 948 t135.le h.p12.le) (add_nonneg (nn 146 t234.le h.p34.le) (nn 16590
    t134.le h.p45.le))) (add_nonneg (add_nonneg (nn 1094 h.p24.le w0) (nn 3720 t245.le h.p34.le))
    (add_nonneg (nn 12870 t145.le h.p34.le) (zz (-5048) h.r1234))))) (add_nonneg (add_nonneg (add_nonneg (zz
    (948) h.r1235) (add_nonneg (zz (3954) h.r1236) (zz (7952) h.r1245))) (add_nonneg (add_nonneg (zz
    (-11468) h.r1246) (zz (7952) h.r1256)) (add_nonneg (zz (27796) h.r1345) (zz (-8434) h.r1346))))
    (add_nonneg (add_nonneg (zz (4348) h.r1356) (add_nonneg (zz (-7952) h.r1456) (zz (10724) h.r2345)))
    (add_nonneg (add_nonneg (zz (-4304) h.r2346) (zz (7952) h.r2356)) (add_nonneg (zz (8696) h.r2456) (zz
    (21930) h.r3456))))))))) (by ring1)

theorem ear7NP {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t346 : 0 < -x.d34 + x.d36 - x.d46 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t246 : 0 < -x.d24 + x.d26 - x.d46 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t136 : 0 < x.d13 - x.d16 + x.d36 - 1)
    (t146 : 0 < -x.d14 + x.d16 - x.d46 - 1)
    (t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    (w0 : 0 ≤ -x.d13 + x.d14 - x.d34 + 2)
    (w1 : 0 ≤ 2 * x.d12 - 2 * x.d14 + 2 * x.d24 - 3)
    : False := by
  exact reject (plus (pp 3498771 (unitPos x) t235)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 647576 (unitPos x).le h.a12356) (nn 2934028 (unitPos x).le h.p34.le)) (add_nonneg
    (nn 1164068 (unitPos x).le h.p45.le) (add_nonneg (nn 371776 t356.le t356.le) (nn 189544 t356.le t256.le))))
    (add_nonneg (add_nonneg (nn 371776 t356.le t236.le) (add_nonneg (nn 750864 t356.le t246.le) (nn 1915032
    t356.le t146.le))) (add_nonneg (nn 371776 t356.le h.p46.le) (add_nonneg (nn 371776 t356.le h.a12356) (nn
    8544 t356.le h.p14.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 391780 t356.le h.p12.le) (add_nonneg
    (nn 1385551 t256.le t456.le) (nn 378312 t256.le t123.le))) (add_nonneg (nn 1178340 t256.le h.p14.le)
    (add_nonneg (nn 1428884 t256.le h.p23.le) (nn 725448 t256.le h.p34.le)))) (add_nonneg (add_nonneg (nn
    189544 t156.le h.a12356) (add_nonneg (nn 333668 t156.le h.p12.le) (nn 1103760 t456.le t236.le)))
    (add_nonneg (nn 703436 t456.le t346.le) (add_nonneg (nn 682115 t456.le t126.le) (nn 682115 t456.le
    t146.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 3253055 t456.le h.p46.le) (nn 1385551
    t456.le h.a1256)) (add_nonneg (nn 703436 t456.le t124.le) (add_nonneg (nn 1385551 t456.le h.p14.le) (nn
    1867504 t456.le h.p34.le)))) (add_nonneg (add_nonneg (nn 703436 h.p56.le t234.le) (add_nonneg (nn
    1915032 t236.le t146.le) (nn 1617652 t236.le h.p46.le))) (add_nonneg (nn 1617652 t236.le h.a12356)
    (add_nonneg (nn 1617652 t236.le t235.le) (nn 1971324 t236.le h.p12.le))))) (add_nonneg (add_nonneg
    (add_nonneg (nn 172672 t236.le h.p24.le) (add_nonneg (nn 1385436 t136.le w1) (nn 189544 t346.le
    t246.le))) (add_nonneg (nn 1164068 t346.le h.p45.le) (add_nonneg (nn 94772 t346.le w1) (nn 229404
    h.p36.le w1)))) (add_nonneg (add_nonneg (nn 1915032 t126.le t146.le) (add_nonneg (nn 369768 t126.le
    h.p12.le) (nn 703436 t126.le h.p34.le))) (add_nonneg (nn 3941660 t126.le w0) (add_nonneg (nn 1617652
    t246.le t235.le) (nn 189544 t246.le t123.le))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (nn 703436 t246.le h.p45.le) (nn 86336 h.p26.le w1)) (add_nonneg (nn 1915032 t146.le
    t146.le) (add_nonneg (nn 1915032 t146.le h.p46.le) (nn 753564 t146.le h.a1356)))) (add_nonneg
    (add_nonneg (nn 1369732 t146.le t123.le) (add_nonneg (nn 180224 t146.le t124.le) (nn 2618468 t146.le
    h.p14.le))) (add_nonneg (nn 458808 t146.le h.p23.le) (add_nonneg (nn 837120 t146.le h.p34.le) (nn 647576
    t146.le w0))))) (add_nonneg (add_nonneg (add_nonneg (nn 1351012 h.p16.le h.a12356) (add_nonneg (nn
    1170788 h.p16.le t123.le) (nn 1677960 h.p46.le h.p46.le))) (add_nonneg (nn 326948 h.p46.le h.a12356)
    (add_nonneg (nn 513892 h.p46.le t235.le) (nn 2561620 h.p46.le h.p14.le)))) (add_nonneg (add_nonneg (nn
    696716 h.p46.le t234.le) (add_nonneg (nn 467352 h.p46.le h.p13.le) (nn 467352 h.p46.le h.p34.le)))
    (add_nonneg (nn 790188 h.p46.le w1) (add_nonneg (nn 4272 (unitPos x).le w1) (nn 4272 h.p12.le w1))))))
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 4272 h.a1256 w1) (add_nonneg (nn 82064 (unitPos x).le
    w1) (nn 82064 h.p12.le w1))) (add_nonneg (nn 82064 h.a12356 w1) (add_nonneg (nn 378312 h.a1256 w0) (nn
    189544 h.a12356 t125.le)))) (add_nonneg (add_nonneg (nn 90112 (unitPos x).le w1) (add_nonneg (nn 90112
    h.p14.le w1) (nn 90112 h.a1256 w1))) (add_nonneg (nn 988796 t235.le h.p14.le) (add_nonneg (nn 1428884
    t235.le h.p24.le) (nn 369768 t123.le h.p24.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 1351012
    h.p14.le h.p14.le) (add_nonneg (nn 333668 t135.le h.p12.le) (nn 458808 t134.le h.p12.le))) (add_nonneg
    (zz (-2590648) h.r1234) (add_nonneg (zz (3752892) h.r1236) (zz (-2590648) h.r1246)))) (add_nonneg
    (add_nonneg (zz (3427768) h.r1346) (add_nonneg (zz (1103760) h.r2345) (zz (-4153216) h.r2346)))
    (add_nonneg (zz (1807196) h.r2356) (add_nonneg (zz (-1103760) h.r2456) (zz (2971264) h.r3456)))))))))
    (by ring1)

theorem ear7NN {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t346 : 0 < -x.d34 + x.d36 - x.d46 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t246 : 0 < -x.d24 + x.d26 - x.d46 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t136 : 0 < x.d13 - x.d16 + x.d36 - 1)
    (t146 : 0 < -x.d14 + x.d16 - x.d46 - 1)
    (t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    (w0 : 0 ≤ -x.d13 + x.d14 - x.d34 + 2)
    (w1 : 0 ≤ -2 * x.d12 + 2 * x.d14 - 2 * x.d24 + 3)
    : False := by
  exact reject (plus (pp 12983459 (unitPos x) t235)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 25555530 (unitPos x).le t123.le) (add_nonneg (nn 15700440 (unitPos x).le h.p12.le)
    (nn 613150 t356.le t356.le))) (add_nonneg (nn 315315 t356.le t156.le) (add_nonneg (nn 2904195 t356.le
    t456.le) (nn 613150 t356.le t346.le)))) (add_nonneg (add_nonneg (nn 10395966 t356.le t146.le)
    (add_nonneg (nn 238510 t356.le h.p46.le) (nn 3346870 t356.le (unitPos x).le))) (add_nonneg (add_nonneg (nn
    3346870 t356.le h.p14.le) (nn 3346870 t356.le h.a12356)) (add_nonneg (nn 639190 t356.le t123.le) (nn
    443055 t356.le h.p14.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 4104240 t356.le h.p23.le)
    (add_nonneg (nn 4104240 t356.le h.p34.le) (nn 756315 t356.le h.p45.le))) (add_nonneg (add_nonneg (nn
    3491090 t356.le w0) (nn 3470145 t356.le w1)) (add_nonneg (nn 920220 t256.le h.p23.le) (nn 1073940
    t156.le t236.le)))) (add_nonneg (add_nonneg (nn 315315 t156.le h.a12356) (add_nonneg (nn 689955 t156.le
    t123.le) (nn 315315 t156.le h.p14.le))) (add_nonneg (add_nonneg (nn 187320 t156.le w1) (nn 2520210
    t456.le t136.le)) (add_nonneg (nn 1073940 t456.le t126.le) (nn 2904195 t456.le t146.le)))))) (add_nonneg
    (add_nonneg (add_nonneg (add_nonneg (nn 7481775 t456.le h.p46.le) (add_nonneg (nn 2904195 t456.le
    (unitPos x).le) (nn 2904195 t456.le h.p14.le))) (add_nonneg (nn 2904195 t456.le h.a12356) (add_nonneg (nn
    3252795 t456.le t124.le) (nn 1737855 t456.le h.p14.le)))) (add_nonneg (add_nonneg (nn 2839725 t456.le
    h.p24.le) (add_nonneg (nn 1830255 t456.le h.p23.le) (nn 4675860 h.p56.le t236.le))) (add_nonneg
    (add_nonneg (nn 1830255 h.p56.le w0) (nn 9205476 t236.le t146.le)) (add_nonneg (nn 7784220 t236.le
    h.a12356) (nn 920220 t236.le t235.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 4130280 t236.le
    t123.le) (add_nonneg (nn 5357940 t236.le h.p14.le) (nn 13707540 t236.le h.p12.le))) (add_nonneg
    (add_nonneg (nn 1448580 t136.le t235.le) (nn 1949115 t346.le t146.le)) (add_nonneg (nn 2681700 h.p36.le
    t235.le) (nn 12787320 t126.le h.p12.le)))) (add_nonneg (add_nonneg (nn 12787320 t126.le h.p34.le)
    (add_nonneg (nn 22409310 t126.le w0) (nn 8131536 t246.le t146.le))) (add_nonneg (add_nonneg (nn 3108360
    t246.le h.a12356) (nn 1294860 t246.le t235.le)) (add_nonneg (nn 374640 t246.le t125.le) (nn 4104240
    t246.le h.p34.le))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 5018580 t246.le
    h.p45.le) (add_nonneg (nn 1422540 t246.le w0) (nn 9390696 t146.le h.p46.le))) (add_nonneg (nn 9706011
    t146.le h.a12356) (add_nonneg (nn 23099265 t146.le t123.le) (nn 11308311 t146.le h.p14.le))))
    (add_nonneg (add_nonneg (nn 11185020 t146.le h.p12.le) (add_nonneg (nn 1949115 t146.le h.p34.le) (nn
    315315 t146.le h.p45.le))) (add_nonneg (add_nonneg (nn 5895477 t146.le w1) (nn 3887625 h.p46.le
    h.p46.le)) (add_nonneg (nn 6621345 h.p46.le h.a12356) (nn 7012740 h.p46.le t235.le))))) (add_nonneg
    (add_nonneg (add_nonneg (nn 12379605 h.p46.le t123.le) (add_nonneg (nn 8486940 h.p46.le h.p14.le) (nn
    2681700 h.p46.le h.p34.le))) (add_nonneg (add_nonneg (nn 756315 h.p46.le h.p45.le) (nn 6914985 h.p46.le
    w1)) (add_nonneg (nn 2681700 (unitPos x).le h.p34.le) (nn 2681700 h.p12.le h.p34.le)))) (add_nonneg
    (add_nonneg (nn 2681700 h.a12356 h.p34.le) (add_nonneg (nn 2733720 h.a12356 (unitPos x).le) (nn 2733720
    h.a12356 h.p14.le))) (add_nonneg (add_nonneg (nn 2733720 h.a12356 h.a12356) (nn 4599315 h.a12356
    h.p14.le)) (add_nonneg (nn 756315 h.a12356 h.p45.le) (nn 3371655 h.a12356 w0)))))) (add_nonneg
    (add_nonneg (add_nonneg (add_nonneg (nn 2103285 h.a12356 w1) (add_nonneg (nn 920220 t235.le h.p24.le)
    (nn 3371655 t123.le h.p14.le))) (add_nonneg (nn 12787320 t123.le h.p24.le) (add_nonneg (nn 1830255
    t123.le h.p45.le) (nn 689955 t123.le w0)))) (add_nonneg (add_nonneg (nn 9863805 t123.le w1) (add_nonneg
    (nn 4599315 h.p14.le h.p14.le) (nn 756315 h.p14.le h.p45.le))) (add_nonneg (add_nonneg (nn 9249975
    h.p14.le w1) (nn 689955 t135.le w0)) (add_nonneg (nn 1422540 h.p12.le t345.le) (nn 2681700 h.p24.le
    h.p34.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 536970 h.p45.le w1) (add_nonneg (zz (-8362830)
    h.r1234) (zz (1448580) h.r1235))) (add_nonneg (add_nonneg (zz (19701570) h.r1236) (zz (-19547850)
    h.r1246)) (add_nonneg (zz (1448580) h.r1256) (zz (689955) h.r1345)))) (add_nonneg (add_nonneg (zz
    (9621990) h.r1346) (add_nonneg (zz (-758625) h.r1356) (zz (-374640) h.r1456))) (add_nonneg (add_nonneg
    (zz (-6940290) h.r2346) (zz (5050500) h.r2356)) (add_nonneg (zz (6092520) h.r2456) (zz (-1140300)
    h.r3456))))))))) (by ring1)

theorem leaf7 {x : Data F} (h : Feasible x)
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
    (t246 : 0 < -x.d24 + x.d26 - x.d46 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t136 : 0 < x.d13 - x.d16 + x.d36 - 1)
    (t146 : 0 < -x.d14 + x.d16 - x.d46 - 1)
    (t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    : False := by
  rcases le_total 0 (x.d13 - x.d14 + x.d34 - 2) with w0|hz
  · exact ear7P h t123 t234 t456 t124 t134 t235 t245 t346 t356 t135 t145 t236 t246 t256 t126 t136 t146 t156 w0
  · have w0 : 0 ≤ -x.d13 + x.d14 - x.d34 + 2 := by linarith only [hz]
    rcases le_total 0 (2 * x.d12 - 2 * x.d14 + 2 * x.d24 - 3) with w1|hz
    · exact ear7NP h t123 t234 t456 t124 t134 t235 t346 t356 t125 t135 t236 t246 t256 t126 t136 t146 t156 w0 w1
    · have w1 : 0 ≤ -2 * x.d12 + 2 * x.d14 - 2 * x.d24 + 3 := by linarith only [hz]
      exact ear7NN h t123 t345 t456 t124 t235 t346 t356 t125 t135 t236 t246 t256 t126 t136 t146 t156 w0 w1

theorem ear8P {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < -x.d23 + x.d25 - x.d35 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t136 : 0 < x.d13 - x.d16 + x.d36 - 1)
    (t146 : 0 < x.d14 - x.d16 + x.d46 - 1)
    (t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    (w0 : 0 ≤ x.d13 - x.d16 + x.d36 - 2)
    : False := by
  exact reject (plus (pp 2711 (unitPos x) h.p56)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (nn 30130 (unitPos x).le h.a12456) (add_nonneg (nn 63732 (unitPos x).le h.p16.le) (nn 34390
    (unitPos x).le t236.le))) (add_nonneg (add_nonneg (nn 49842 (unitPos x).le t235.le) (nn 7004 t456.le t456.le))
    (add_nonneg (nn 948 t456.le h.p45.le) (nn 4348 t456.le t145.le)))) (add_nonneg (add_nonneg (nn 16163
    t456.le t345.le) (add_nonneg (nn 5282 t456.le h.p46.le) (nn 1722 t456.le t346.le))) (add_nonneg
    (add_nonneg (nn 1926 t456.le h.p14.le) (nn 4304 t456.le h.p34.le)) (add_nonneg (nn 23968 t456.le
    t134.le) (nn 7004 t456.le h.a12456))))) (add_nonneg (add_nonneg (add_nonneg (nn 1868 t456.le h.p16.le)
    (add_nonneg (nn 2772 t456.le h.p12.le) (nn 146 t456.le t236.le))) (add_nonneg (add_nonneg (nn 1722
    t456.le w0) (nn 948 h.p45.le t134.le)) (add_nonneg (nn 948 h.p45.le h.a12456) (nn 1532 h.p45.le
    h.p16.le)))) (add_nonneg (add_nonneg (nn 11906 h.p45.le w0) (add_nonneg (nn 4348 t145.le h.a12456) (nn
    5296 t145.le h.p16.le))) (add_nonneg (add_nonneg (nn 5296 t145.le t123.le) (nn 9630 t145.le t236.le))
    (add_nonneg (nn 5296 t145.le w0) (nn 7004 t345.le h.p46.le)))))) (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (nn 21459 t345.le t146.le) (add_nonneg (nn 7004 t345.le h.p14.le) (nn 16163 t345.le
    t134.le))) (add_nonneg (add_nonneg (nn 38837 t345.le t234.le) (nn 16163 t345.le (unitPos x).le)) (add_nonneg
    (nn 16163 t345.le h.p16.le) (nn 16163 t345.le h.a12456)))) (add_nonneg (add_nonneg (nn 43959 t345.le
    t123.le) (add_nonneg (nn 11468 t345.le h.p23.le) (nn 10958 h.p46.le t134.le))) (add_nonneg (add_nonneg
    (nn 730 h.p46.le h.a12456) (nn 584 h.p46.le h.p56.le)) (add_nonneg (nn 438 h.p46.le t123.le) (nn 3720
    h.p46.le t235.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 6420 t146.le h.p56.le) (add_nonneg (nn
    5910 t146.le t235.le) (nn 6736 t346.le t134.le))) (add_nonneg (add_nonneg (nn 6274 t346.le h.a12456) (nn
    146 t346.le h.p16.le)) (add_nonneg (nn 10374 t346.le h.p12.le) (nn 146 t346.le t236.le)))) (add_nonneg
    (add_nonneg (add_nonneg (nn 584 h.p14.le h.p56.le) (nn 948 h.p14.le t235.le)) (add_nonneg (nn 11906
    h.p34.le t134.le) (nn 1678 h.p34.le h.a12456))) (add_nonneg (add_nonneg (nn 1532 h.p34.le h.p16.le) (nn
    7952 h.p34.le t156.le)) (add_nonneg (nn 7602 h.p34.le t236.le) (nn 11468 h.p34.le t235.le)))))))
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 6342 t134.le t234.le) (add_nonneg (nn
    316 t134.le (unitPos x).le) (nn 316 t134.le h.p16.le))) (add_nonneg (add_nonneg (nn 316 t134.le h.a12456)
    (nn 11322 t134.le h.p16.le)) (add_nonneg (nn 11638 t134.le t123.le) (nn 438 t134.le h.p23.le))))
    (add_nonneg (add_nonneg (nn 1444 t134.le t236.le) (add_nonneg (nn 11206 t134.le t235.le) (nn 10374
    t124.le h.a12456))) (add_nonneg (add_nonneg (nn 146 t124.le t236.le) (nn 11638 t124.le w0)) (add_nonneg
    (nn 10374 t234.le t234.le) (nn 7748 t234.le h.p56.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 10958
    t234.le h.p16.le) (add_nonneg (nn 29590 t234.le t123.le) (nn 2456 t234.le w0))) (add_nonneg (add_nonneg
    (nn 146 (unitPos x).le t236.le) (nn 146 h.p16.le t236.le)) (add_nonneg (nn 146 h.a12456 t236.le) (nn 14706
    (unitPos x).le w0)))) (add_nonneg (add_nonneg (add_nonneg (nn 4902 h.p13.le w0) (nn 4902 h.p56.le w0))
    (add_nonneg (nn 4902 h.a12456 w0) (nn 4902 t123.le w0))) (add_nonneg (add_nonneg (nn 8696 h.a12456
    t123.le) (nn 146 h.a12456 h.p12.le)) (add_nonneg (nn 146 h.a12456 h.p23.le) (nn 6274 (unitPos x).le w0))))))
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 6274 h.a12456 w0) (add_nonneg (nn 6274 t123.le w0)
    (nn 146 h.p16.le h.p16.le))) (add_nonneg (add_nonneg (nn 19216 h.p16.le t123.le) (nn 146 h.p16.le
    t126.le)) (add_nonneg (nn 5472 h.p13.le w0) (nn 19216 t123.le t123.le)))) (add_nonneg (add_nonneg (nn
    6776 t123.le w0) (add_nonneg (nn 948 t156.le h.p12.le) (nn 146 h.p36.le t236.le))) (add_nonneg
    (add_nonneg (nn 16590 t136.le t235.le) (nn 1094 h.p23.le w0)) (add_nonneg (nn 3720 h.p35.le t236.le) (nn
    12870 t135.le t236.le))))) (add_nonneg (add_nonneg (add_nonneg (zz (11950) h.r1234) (add_nonneg (zz
    (-27796) h.r1235) (zz (14314) h.r1236))) (add_nonneg (add_nonneg (zz (4348) h.r1245) (zz (8040)
    h.r1246)) (add_nonneg (zz (-22500) h.r1256) (zz (7952) h.r1345)))) (add_nonneg (add_nonneg (add_nonneg
    (zz (-8434) h.r1346) (zz (27796) h.r1356)) (add_nonneg (zz (-4348) h.r1456) (zz (22674) h.r2345)))
    (add_nonneg (add_nonneg (zz (-9192) h.r2346) (zz (-16590) h.r2356)) (add_nonneg (zz (-9630) h.r2456) (zz
    (21930) h.r3456))))))))) (by ring1)

theorem ear8NP {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < -x.d23 + x.d25 - x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t136 : 0 < x.d13 - x.d16 + x.d36 - 1)
    (t146 : 0 < x.d14 - x.d16 + x.d46 - 1)
    (t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    (w0 : 0 ≤ -x.d13 + x.d16 - x.d36 + 2)
    (w1 : 0 ≤ 2 * x.d13 - 3)
    : False := by
  exact reject (plus (pp 3498771 (unitPos x) h.p56)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 647576 (unitPos x).le h.a12456) (add_nonneg (nn 2934028 (unitPos x).le t236.le) (nn
    1164068 (unitPos x).le t235.le))) (add_nonneg (nn 371776 t456.le t456.le) (add_nonneg (nn 189544 t456.le
    h.p45.le) (nn 371776 t456.le h.p46.le)))) (add_nonneg (add_nonneg (nn 750864 t456.le h.p34.le)
    (add_nonneg (nn 1915032 t456.le t134.le) (nn 371776 t456.le t234.le))) (add_nonneg (nn 371776 t456.le
    h.a12456) (add_nonneg (nn 8544 t456.le t123.le) (nn 391780 t456.le h.p12.le))))) (add_nonneg (add_nonneg
    (add_nonneg (nn 1385551 h.p45.le t345.le) (add_nonneg (nn 378312 h.p45.le h.p16.le) (nn 1178340 h.p45.le
    t123.le))) (add_nonneg (nn 1428884 h.p45.le h.p26.le) (add_nonneg (nn 725448 h.p45.le t236.le) (nn
    189544 t145.le h.a12456)))) (add_nonneg (add_nonneg (nn 333668 t145.le h.p12.le) (add_nonneg (nn 1103760
    t345.le h.p46.le) (nn 703436 t345.le t346.le))) (add_nonneg (add_nonneg (nn 682115 t345.le h.p14.le) (nn
    682115 t345.le t134.le)) (add_nonneg (nn 3253055 t345.le t234.le) (nn 1385551 t345.le (unitPos x).le))))))
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 1385551 t345.le h.p56.le) (add_nonneg (nn 1385551
    t345.le h.a12456) (nn 703436 t345.le h.p13.le))) (add_nonneg (nn 1385551 t345.le t123.le) (add_nonneg
    (nn 1867504 t345.le t236.le) (nn 703436 t245.le h.p36.le)))) (add_nonneg (add_nonneg (nn 1915032
    h.p46.le t134.le) (add_nonneg (nn 1617652 h.p46.le t234.le) (nn 1617652 h.p46.le h.a12456))) (add_nonneg
    (nn 1617652 h.p46.le h.p56.le) (add_nonneg (nn 1971324 h.p46.le h.p12.le) (nn 172672 h.p46.le
    h.p23.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 1385436 t146.le w1) (add_nonneg (nn 189544 t346.le
    h.p34.le) (nn 1164068 t346.le t235.le))) (add_nonneg (nn 94772 t346.le w1) (add_nonneg (nn 229404
    t246.le w1) (nn 1915032 h.p14.le t134.le)))) (add_nonneg (add_nonneg (nn 369768 h.p14.le h.p12.le)
    (add_nonneg (nn 703436 h.p14.le t236.le) (nn 3941660 h.p14.le w0))) (add_nonneg (add_nonneg (nn 1617652
    h.p34.le h.p56.le) (nn 189544 h.p34.le h.p16.le)) (add_nonneg (nn 703436 h.p34.le t235.le) (nn 86336
    h.p24.le w1))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 1915032 t134.le
    t134.le) (add_nonneg (nn 1915032 t134.le t234.le) (nn 753564 t134.le (unitPos x).le))) (add_nonneg (nn
    753564 t134.le h.p16.le) (add_nonneg (nn 753564 t134.le h.a12456) (nn 1369732 t134.le h.p16.le))))
    (add_nonneg (add_nonneg (nn 180224 t134.le h.p13.le) (add_nonneg (nn 2618468 t134.le t123.le) (nn 458808
    t134.le h.p26.le))) (add_nonneg (nn 837120 t134.le t236.le) (add_nonneg (nn 647576 t134.le w0) (nn
    1351012 t124.le h.a12456))))) (add_nonneg (add_nonneg (add_nonneg (nn 1170788 t124.le h.p16.le)
    (add_nonneg (nn 1677960 t234.le t234.le) (nn 326948 t234.le h.a12456))) (add_nonneg (nn 513892 t234.le
    h.p56.le) (add_nonneg (nn 2561620 t234.le t123.le) (nn 696716 t234.le h.p36.le)))) (add_nonneg
    (add_nonneg (nn 467352 t234.le t126.le) (add_nonneg (nn 467352 t234.le t236.le) (nn 790188 t234.le w1)))
    (add_nonneg (add_nonneg (nn 8544 (unitPos x).le w1) (nn 4272 h.p12.le w1)) (add_nonneg (nn 4272 h.p56.le w1)
    (nn 4272 h.a12456 w1)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 82064 (unitPos x).le w1)
    (add_nonneg (nn 82064 h.p12.le w1) (nn 82064 h.a12456 w1))) (add_nonneg (nn 378312 (unitPos x).le w0)
    (add_nonneg (nn 378312 h.p56.le w0) (nn 378312 h.a12456 w0)))) (add_nonneg (add_nonneg (nn 189544
    h.a12456 h.p15.le) (add_nonneg (nn 180224 (unitPos x).le w1) (nn 90112 h.p56.le w1))) (add_nonneg
    (add_nonneg (nn 90112 h.a12456 w1) (nn 90112 t123.le w1)) (add_nonneg (nn 988796 h.p56.le t123.le) (nn
    1428884 h.p56.le h.p23.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 369768 h.p16.le h.p23.le)
    (add_nonneg (nn 1351012 t123.le t123.le) (nn 333668 t156.le h.p12.le))) (add_nonneg (nn 458808 t136.le
    h.p12.le) (add_nonneg (zz (-837120) h.r1234) (zz (837120) h.r1236)))) (add_nonneg (add_nonneg (zz
    (325124) h.r1246) (add_nonneg (zz (3427768) h.r1346) (zz (1867504) h.r2345))) (add_nonneg (add_nonneg
    (zz (-2245816) h.r2346) (zz (1867504) h.r2356)) (add_nonneg (zz (-1164068) h.r2456) (zz (2971264)
    h.r3456))))))))) (by ring1)

theorem ear8NN {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < -x.d23 + x.d25 - x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t146 : 0 < x.d14 - x.d16 + x.d46 - 1)
    (t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    (w0 : 0 ≤ -x.d13 + x.d16 - x.d36 + 2)
    (w1 : 0 ≤ -2 * x.d13 + 3)
    : False := by
  exact reject (plus (pp 12983459 (unitPos x) h.p56)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 25555530 (unitPos x).le h.p16.le) (add_nonneg (nn 15700440 (unitPos x).le h.p12.le)
    (nn 613150 t456.le t456.le))) (add_nonneg (nn 315315 t456.le t145.le) (add_nonneg (nn 2904195 t456.le
    t345.le) (nn 613150 t456.le t346.le)))) (add_nonneg (add_nonneg (nn 10395966 t456.le t134.le)
    (add_nonneg (nn 238510 t456.le t234.le) (nn 3346870 t456.le (unitPos x).le))) (add_nonneg (add_nonneg (nn
    3346870 t456.le h.a12456) (nn 3346870 t456.le t123.le)) (add_nonneg (nn 639190 t456.le h.p16.le) (nn
    443055 t456.le t123.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 4104240 t456.le h.p26.le)
    (add_nonneg (nn 4104240 t456.le t236.le) (nn 756315 t456.le t235.le))) (add_nonneg (add_nonneg (nn
    3491090 t456.le w0) (nn 3470145 t456.le w1)) (add_nonneg (nn 920220 h.p45.le h.p26.le) (nn 1073940
    t145.le h.p46.le)))) (add_nonneg (add_nonneg (nn 315315 t145.le h.a12456) (add_nonneg (nn 689955 t145.le
    h.p16.le) (nn 315315 t145.le t123.le))) (add_nonneg (add_nonneg (nn 187320 t145.le w1) (nn 2520210
    t345.le t146.le)) (add_nonneg (nn 1073940 t345.le h.p14.le) (nn 2904195 t345.le t134.le))))))
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 7481775 t345.le t234.le) (add_nonneg (nn 2904195
    t345.le (unitPos x).le) (nn 2904195 t345.le h.a12456))) (add_nonneg (nn 2904195 t345.le t123.le) (add_nonneg
    (nn 3252795 t345.le h.p13.le) (nn 1737855 t345.le t123.le)))) (add_nonneg (add_nonneg (nn 2839725
    t345.le h.p23.le) (add_nonneg (nn 1830255 t345.le h.p26.le) (nn 4675860 t245.le h.p46.le))) (add_nonneg
    (add_nonneg (nn 1830255 t245.le w0) (nn 9205476 h.p46.le t134.le)) (add_nonneg (nn 7784220 h.p46.le
    h.a12456) (nn 920220 h.p46.le h.p56.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 4130280 h.p46.le
    h.p16.le) (add_nonneg (nn 5357940 h.p46.le t123.le) (nn 13707540 h.p46.le h.p12.le))) (add_nonneg
    (add_nonneg (nn 1448580 t146.le h.p56.le) (nn 1949115 t346.le t134.le)) (add_nonneg (nn 2681700 t246.le
    h.p56.le) (nn 12787320 h.p14.le h.p12.le)))) (add_nonneg (add_nonneg (nn 12787320 h.p14.le t236.le)
    (add_nonneg (nn 22409310 h.p14.le w0) (nn 8131536 h.p34.le t134.le))) (add_nonneg (add_nonneg (nn
    3108360 h.p34.le h.a12456) (nn 1294860 h.p34.le h.p56.le)) (add_nonneg (nn 374640 h.p34.le h.p15.le) (nn
    4104240 h.p34.le t236.le))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 5018580
    h.p34.le t235.le) (add_nonneg (nn 1422540 h.p34.le w0) (nn 9390696 t134.le t234.le))) (add_nonneg (nn
    9706011 t134.le h.a12456) (add_nonneg (nn 23099265 t134.le h.p16.le) (nn 11308311 t134.le t123.le))))
    (add_nonneg (add_nonneg (nn 11185020 t134.le h.p12.le) (add_nonneg (nn 1949115 t134.le t236.le) (nn
    315315 t134.le t235.le))) (add_nonneg (add_nonneg (nn 5895477 t134.le w1) (nn 3887625 t234.le t234.le))
    (add_nonneg (nn 6621345 t234.le h.a12456) (nn 7012740 t234.le h.p56.le))))) (add_nonneg (add_nonneg
    (add_nonneg (nn 12379605 t234.le h.p16.le) (add_nonneg (nn 8486940 t234.le t123.le) (nn 2681700 t234.le
    t236.le))) (add_nonneg (add_nonneg (nn 756315 t234.le t235.le) (nn 6914985 t234.le w1)) (add_nonneg (nn
    2681700 (unitPos x).le t236.le) (nn 2681700 h.p12.le t236.le)))) (add_nonneg (add_nonneg (nn 2681700
    h.a12456 t236.le) (add_nonneg (nn 2733720 h.a12456 (unitPos x).le) (nn 2733720 h.a12456 h.a12456)))
    (add_nonneg (add_nonneg (nn 2733720 h.a12456 t123.le) (nn 4599315 h.a12456 t123.le)) (add_nonneg (nn
    756315 h.a12456 t235.le) (nn 3371655 h.a12456 w0)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (nn 2103285 h.a12456 w1) (add_nonneg (nn 920220 h.p56.le h.p23.le) (nn 3371655 h.p16.le t123.le)))
    (add_nonneg (add_nonneg (nn 12787320 h.p16.le h.p23.le) (nn 1830255 h.p16.le t235.le)) (add_nonneg (nn
    689955 h.p16.le w0) (nn 9863805 h.p16.le w1)))) (add_nonneg (add_nonneg (nn 4599315 t123.le t123.le)
    (add_nonneg (nn 756315 t123.le t235.le) (nn 9249975 t123.le w1))) (add_nonneg (add_nonneg (nn 689955
    t156.le w0) (nn 1422540 h.p12.le t356.le)) (add_nonneg (nn 2681700 h.p23.le t236.le) (nn 536970 t235.le
    w1))))) (add_nonneg (add_nonneg (add_nonneg (zz (9551220) h.r1234) (add_nonneg (zz (-315315) h.r1235)
    (zz (1949115) h.r1236))) (add_nonneg (add_nonneg (zz (315315) h.r1245) (zz (10838205) h.r1246))
    (add_nonneg (zz (374640) h.r1345) (zz (9621990) h.r1346)))) (add_nonneg (add_nonneg (zz (689955)
    h.r1356) (add_nonneg (zz (758625) h.r1456) (zz (4577580) h.r2345))) (add_nonneg (add_nonneg (zz
    (-1541400) h.r2346) (zz (-1830255) h.r2356)) (add_nonneg (zz (5432175) h.r2456) (zz (-1140300)
    h.r3456))))))))) (by ring1)

theorem leaf8 {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < -x.d23 + x.d25 - x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (_t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (_t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t136 : 0 < x.d13 - x.d16 + x.d36 - 1)
    (t146 : 0 < x.d14 - x.d16 + x.d46 - 1)
    (t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    : False := by
  rcases le_total 0 (x.d13 - x.d16 + x.d36 - 2) with w0|hz
  · exact ear8P h t123 t234 t345 t456 t124 t134 t235 t346 t135 t145 t236 t126 t136 t146 t156 w0
  · have w0 : 0 ≤ -x.d13 + x.d16 - x.d36 + 2 := by linarith only [hz]
    rcases le_total 0 (2 * x.d13 - 3) with w1|hz
    · exact ear8NP h t123 t234 t345 t456 t124 t134 t235 t245 t346 t145 t236 t246 t126 t136 t146 t156 w0 w1
    · have w1 : 0 ≤ -2 * x.d13 + 3 := by linarith only [hz]
      exact ear8NN h t123 t234 t345 t456 t134 t235 t245 t346 t356 t145 t236 t246 t146 t156 w0 w1

theorem ear9P {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < -x.d23 + x.d25 - x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t236 : 0 < -x.d23 + x.d26 - x.d36 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t136 : 0 < x.d13 - x.d16 + x.d36 - 1)
    (t146 : 0 < x.d14 - x.d16 + x.d46 - 1)
    (t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    (w0 : 0 ≤ x.d34 - x.d36 + x.d46 - 2)
    : False := by
  exact reject (plus (pp 2711 (unitPos x) h.p56)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (nn 30130 (unitPos x).le h.a12456) (add_nonneg (nn 63732 (unitPos x).le t456.le) (nn 34390
    (unitPos x).le t236.le))) (add_nonneg (nn 49842 (unitPos x).le h.p23.le) (add_nonneg (nn 7004 h.p16.le h.p16.le)
    (nn 948 h.p16.le h.p15.le)))) (add_nonneg (add_nonneg (nn 4348 h.p16.le h.p14.le) (add_nonneg (nn 16163
    h.p16.le h.p13.le) (nn 5282 h.p16.le t156.le))) (add_nonneg (add_nonneg (nn 1722 h.p16.le t136.le) (nn
    1926 h.p16.le t145.le)) (add_nonneg (nn 4304 h.p16.le t135.le) (nn 23968 h.p16.le t134.le)))))
    (add_nonneg (add_nonneg (add_nonneg (nn 7004 h.p16.le h.a12456) (add_nonneg (nn 1868 h.p16.le t456.le)
    (nn 2772 h.p16.le t245.le))) (add_nonneg (nn 146 h.p16.le t236.le) (add_nonneg (nn 1722 h.p16.le w0) (nn
    948 h.p15.le t134.le)))) (add_nonneg (add_nonneg (nn 948 h.p15.le h.a12456) (add_nonneg (nn 1532
    h.p15.le t456.le) (nn 11906 h.p15.le w0))) (add_nonneg (add_nonneg (nn 4348 h.p14.le h.a12456) (nn 5296
    h.p14.le t456.le)) (add_nonneg (nn 5296 h.p14.le t234.le) (nn 9630 h.p14.le t236.le)))))) (add_nonneg
    (add_nonneg (add_nonneg (add_nonneg (nn 5296 h.p14.le w0) (add_nonneg (nn 7004 h.p13.le t156.le) (nn
    21459 h.p13.le t146.le))) (add_nonneg (nn 7004 h.p13.le t145.le) (add_nonneg (nn 16163 h.p13.le t134.le)
    (nn 38837 h.p13.le t123.le)))) (add_nonneg (add_nonneg (nn 16163 h.p13.le h.a1246) (add_nonneg (nn 43959
    h.p13.le t234.le) (nn 11468 h.p13.le t235.le))) (add_nonneg (add_nonneg (nn 10958 t156.le t134.le) (nn
    730 t156.le h.a12456)) (add_nonneg (nn 584 t156.le h.p56.le) (nn 438 t156.le t234.le))))) (add_nonneg
    (add_nonneg (add_nonneg (nn 3720 t156.le h.p23.le) (add_nonneg (nn 6420 t146.le h.p56.le) (nn 5910
    t146.le h.p23.le))) (add_nonneg (nn 6736 t136.le t134.le) (add_nonneg (nn 6274 t136.le h.a12456) (nn 146
    t136.le t456.le)))) (add_nonneg (add_nonneg (nn 10374 t136.le t245.le) (add_nonneg (nn 146 t136.le
    t236.le) (nn 584 t145.le h.p56.le))) (add_nonneg (add_nonneg (nn 948 t145.le h.p23.le) (nn 11906 t135.le
    t134.le)) (add_nonneg (nn 1678 t135.le h.a12456) (nn 1532 t135.le t456.le))))))) (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (add_nonneg (nn 7952 t135.le h.p46.le) (add_nonneg (nn 7602 t135.le t236.le) (nn
    11468 t135.le h.p23.le))) (add_nonneg (nn 6342 t134.le t123.le) (add_nonneg (nn 316 t134.le h.a1246) (nn
    11322 t134.le t456.le)))) (add_nonneg (add_nonneg (nn 11638 t134.le t234.le) (add_nonneg (nn 438 t134.le
    t235.le) (nn 1444 t134.le t236.le))) (add_nonneg (add_nonneg (nn 11206 t134.le h.p23.le) (nn 10374
    t124.le h.a12456)) (add_nonneg (nn 146 t124.le t236.le) (nn 11638 t124.le w0))))) (add_nonneg
    (add_nonneg (add_nonneg (nn 10374 t123.le t123.le) (add_nonneg (nn 7748 t123.le h.p56.le) (nn 10958
    t123.le t456.le))) (add_nonneg (nn 29590 t123.le t234.le) (add_nonneg (nn 2456 t123.le w0) (nn 146
    h.a1246 t236.le)))) (add_nonneg (add_nonneg (nn 4902 (unitPos x).le w0) (add_nonneg (nn 4902 h.p56.le w0)
    (nn 4902 h.a12356 w0))) (add_nonneg (add_nonneg (nn 8696 h.a12456 t234.le) (nn 146 h.a12456 t245.le))
    (add_nonneg (nn 146 h.a12456 t235.le) (nn 6274 h.a123456 w0)))))) (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (nn 146 t456.le t456.le) (add_nonneg (nn 19216 t456.le t234.le) (nn 146 t456.le t246.le)))
    (add_nonneg (nn 5472 t345.le w0) (add_nonneg (nn 19216 t234.le t234.le) (nn 6776 t234.le w0))))
    (add_nonneg (add_nonneg (nn 948 h.p46.le t245.le) (add_nonneg (nn 146 t356.le t236.le) (nn 16590 t346.le
    h.p23.le))) (add_nonneg (add_nonneg (nn 1094 t235.le w0) (nn 3720 h.p35.le t236.le)) (add_nonneg (nn
    12870 h.p34.le t236.le) (zz (-11950) h.r1234))))) (add_nonneg (add_nonneg (add_nonneg (zz (-1532)
    h.r1235) (add_nonneg (zz (-9192) h.r1236) (zz (438) h.r1245))) (add_nonneg (add_nonneg (zz (-8040)
    h.r1246) (zz (7602) h.r1256)) (add_nonneg (zz (11468) h.r1345) (zz (8434) h.r1346)))) (add_nonneg
    (add_nonneg (zz (4304) h.r1356) (add_nonneg (zz (-3954) h.r1456) (zz (1532) h.r2345))) (add_nonneg
    (add_nonneg (zz (14314) h.r2346) (zz (11468) h.r2356)) (add_nonneg (zz (-146) h.r2456) (zz (5048)
    h.r3456))))))))) (by ring1)

theorem ear9NP {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < -x.d23 + x.d25 - x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t236 : 0 < -x.d23 + x.d26 - x.d36 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t136 : 0 < x.d13 - x.d16 + x.d36 - 1)
    (t146 : 0 < x.d14 - x.d16 + x.d46 - 1)
    (t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    (w0 : 0 ≤ -x.d34 + x.d36 - x.d46 + 2)
    (w1 : 0 ≤ 2 * x.d34 - 2 * x.d35 + 2 * x.d45 - 3)
    : False := by
  exact reject (plus (pp 3498771 (unitPos x) h.p56)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 647576 (unitPos x).le h.a12456) (add_nonneg (nn 2934028 (unitPos x).le t236.le) (nn
    1164068 (unitPos x).le h.p23.le))) (add_nonneg (nn 371776 h.p16.le h.p16.le) (add_nonneg (nn 189544 h.p16.le
    h.p15.le) (nn 371776 h.p16.le t156.le)))) (add_nonneg (add_nonneg (nn 750864 h.p16.le t135.le)
    (add_nonneg (nn 1915032 h.p16.le t134.le) (nn 371776 h.p16.le t123.le))) (add_nonneg (nn 371776 h.p16.le
    h.a12456) (add_nonneg (nn 8544 h.p16.le t234.le) (nn 391780 h.p16.le t245.le))))) (add_nonneg
    (add_nonneg (add_nonneg (nn 1385551 h.p15.le h.p13.le) (add_nonneg (nn 378312 h.p15.le t456.le) (nn
    1178340 h.p15.le t234.le))) (add_nonneg (nn 1428884 h.p15.le t256.le) (add_nonneg (nn 725448 h.p15.le
    t236.le) (nn 189544 h.p14.le h.a12456)))) (add_nonneg (add_nonneg (nn 333668 h.p14.le t245.le)
    (add_nonneg (nn 1103760 h.p13.le t156.le) (nn 703436 h.p13.le t136.le))) (add_nonneg (add_nonneg (nn
    682115 h.p13.le t145.le) (nn 682115 h.p13.le t134.le)) (add_nonneg (nn 3253055 h.p13.le t123.le) (nn
    1385551 h.p13.le (unitPos x).le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 1385551 h.p13.le
    h.p56.le) (add_nonneg (nn 1385551 h.p13.le h.a12456) (nn 703436 h.p13.le t345.le))) (add_nonneg (nn
    1385551 h.p13.le t234.le) (add_nonneg (nn 1867504 h.p13.le t236.le) (nn 703436 h.p12.le t356.le))))
    (add_nonneg (add_nonneg (nn 1915032 t156.le t134.le) (add_nonneg (nn 1617652 t156.le t123.le) (nn
    1617652 t156.le h.a12456))) (add_nonneg (nn 1617652 t156.le h.p56.le) (add_nonneg (nn 1971324 t156.le
    t245.le) (nn 172672 t156.le t235.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 1385436 t146.le w1)
    (add_nonneg (nn 189544 t136.le t135.le) (nn 1164068 t136.le h.p23.le))) (add_nonneg (nn 94772 t136.le
    w1) (add_nonneg (nn 229404 t126.le w1) (nn 1915032 t145.le t134.le)))) (add_nonneg (add_nonneg (nn
    369768 t145.le t245.le) (add_nonneg (nn 703436 t145.le t236.le) (nn 3941660 t145.le w0))) (add_nonneg
    (add_nonneg (nn 1617652 t135.le h.p56.le) (nn 189544 t135.le t456.le)) (add_nonneg (nn 703436 t135.le
    h.p23.le) (nn 86336 t125.le w1))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn
    1915032 t134.le t134.le) (add_nonneg (nn 1915032 t134.le t123.le) (nn 753564 t134.le h.a1246)))
    (add_nonneg (nn 1369732 t134.le t456.le) (add_nonneg (nn 180224 t134.le t345.le) (nn 2618468 t134.le
    t234.le)))) (add_nonneg (add_nonneg (nn 458808 t134.le t256.le) (add_nonneg (nn 837120 t134.le t236.le)
    (nn 647576 t134.le w0))) (add_nonneg (nn 1351012 t124.le h.a12456) (add_nonneg (nn 1170788 t124.le
    t456.le) (nn 1677960 t123.le t123.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 326948 t123.le
    h.a12456) (add_nonneg (nn 513892 t123.le h.p56.le) (nn 2561620 t123.le t234.le))) (add_nonneg (nn 696716
    t123.le t356.le) (add_nonneg (nn 467352 t123.le t246.le) (nn 467352 t123.le t236.le)))) (add_nonneg
    (add_nonneg (nn 790188 t123.le w1) (add_nonneg (nn 4272 (unitPos x).le w1) (nn 4272 h.p56.le w1)))
    (add_nonneg (add_nonneg (nn 4272 h.a1256 w1) (nn 82064 h.a1256 w1)) (add_nonneg (nn 378312 (unitPos x).le
    w0) (nn 378312 h.p56.le w0)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 378312 h.a12456 w0)
    (add_nonneg (nn 189544 h.a12456 h.p45.le) (nn 90112 (unitPos x).le w1))) (add_nonneg (nn 90112 h.p56.le w1)
    (add_nonneg (nn 90112 h.a123456 w1) (nn 988796 h.p56.le t234.le)))) (add_nonneg (add_nonneg (nn 1428884
    h.p56.le t235.le) (add_nonneg (nn 369768 t456.le t235.le) (nn 1351012 t234.le t234.le))) (add_nonneg (nn
    333668 h.p46.le t245.le) (add_nonneg (nn 458808 t346.le t245.le) (zz (837120) h.r1234))))) (add_nonneg
    (add_nonneg (add_nonneg (zz (-458808) h.r1235) (add_nonneg (zz (-2245816) h.r1236) (zz (1162244)
    h.r1245))) (add_nonneg (zz (-325124) h.r1246) (add_nonneg (zz (1406872) h.r1256) (zz (2590648)
    h.r1345)))) (add_nonneg (add_nonneg (zz (-3427768) h.r1346) (add_nonneg (zz (4153216) h.r1356) (zz
    (-3752892) h.r1456))) (add_nonneg (add_nonneg (zz (837120) h.r2346) (zz (-458808) h.r2356)) (add_nonneg
    (zz (1162244) h.r2456) (zz (2590648) h.r3456))))))))) (by ring1)

theorem ear9NN {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < -x.d23 + x.d25 - x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t236 : 0 < -x.d23 + x.d26 - x.d36 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t136 : 0 < x.d13 - x.d16 + x.d36 - 1)
    (t146 : 0 < x.d14 - x.d16 + x.d46 - 1)
    (t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    (w0 : 0 ≤ -x.d34 + x.d36 - x.d46 + 2)
    (w1 : 0 ≤ -2 * x.d34 + 2 * x.d35 - 2 * x.d45 + 3)
    : False := by
  exact reject (plus (pp 12983459 (unitPos x) h.p56)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 25555530 (unitPos x).le t456.le) (add_nonneg (nn 15700440 (unitPos x).le t245.le)
    (nn 613150 h.p16.le h.p16.le))) (add_nonneg (nn 315315 h.p16.le h.p14.le) (add_nonneg (nn 2904195
    h.p16.le h.p13.le) (nn 613150 h.p16.le t136.le)))) (add_nonneg (add_nonneg (nn 10395966 h.p16.le
    t134.le) (add_nonneg (nn 238510 h.p16.le t123.le) (nn 3346870 h.p16.le h.a123456))) (add_nonneg (nn
    639190 h.p16.le t456.le) (add_nonneg (nn 443055 h.p16.le t234.le) (nn 4104240 h.p16.le t256.le)))))
    (add_nonneg (add_nonneg (add_nonneg (nn 4104240 h.p16.le t236.le) (add_nonneg (nn 756315 h.p16.le
    h.p23.le) (nn 3491090 h.p16.le w0))) (add_nonneg (nn 3470145 h.p16.le w1) (add_nonneg (nn 920220
    h.p15.le t256.le) (nn 1073940 h.p14.le t156.le)))) (add_nonneg (add_nonneg (nn 315315 h.p14.le h.a12456)
    (add_nonneg (nn 689955 h.p14.le t456.le) (nn 315315 h.p14.le t234.le))) (add_nonneg (add_nonneg (nn
    187320 h.p14.le w1) (nn 2520210 h.p13.le t146.le)) (add_nonneg (nn 1073940 h.p13.le t145.le) (nn 2904195
    h.p13.le t134.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 7481775 h.p13.le t123.le)
    (add_nonneg (nn 2904195 h.p13.le h.a123456) (nn 3252795 h.p13.le t345.le))) (add_nonneg (nn 1737855
    h.p13.le t234.le) (add_nonneg (nn 2839725 h.p13.le t235.le) (nn 1830255 h.p13.le t256.le)))) (add_nonneg
    (add_nonneg (nn 4675860 h.p12.le t156.le) (add_nonneg (nn 1830255 h.p12.le w0) (nn 9205476 t156.le
    t134.le))) (add_nonneg (add_nonneg (nn 7784220 t156.le h.a12456) (nn 920220 t156.le h.p56.le))
    (add_nonneg (nn 4130280 t156.le t456.le) (nn 5357940 t156.le t234.le))))) (add_nonneg (add_nonneg
    (add_nonneg (nn 13707540 t156.le t245.le) (add_nonneg (nn 1448580 t146.le h.p56.le) (nn 1949115 t136.le
    t134.le))) (add_nonneg (nn 2681700 t126.le h.p56.le) (add_nonneg (nn 12787320 t145.le t245.le) (nn
    12787320 t145.le t236.le)))) (add_nonneg (add_nonneg (nn 22409310 t145.le w0) (add_nonneg (nn 8131536
    t135.le t134.le) (nn 3108360 t135.le h.a12456))) (add_nonneg (add_nonneg (nn 1294860 t135.le h.p56.le)
    (nn 374640 t135.le h.p45.le)) (add_nonneg (nn 4104240 t135.le t236.le) (nn 5018580 t135.le
    h.p23.le))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 1422540 t135.le w0)
    (add_nonneg (nn 9390696 t134.le t123.le) (nn 9706011 t134.le h.a12456))) (add_nonneg (nn 23099265
    t134.le t456.le) (add_nonneg (nn 11308311 t134.le t234.le) (nn 11185020 t134.le t245.le)))) (add_nonneg
    (add_nonneg (nn 1949115 t134.le t236.le) (add_nonneg (nn 315315 t134.le h.p23.le) (nn 5895477 t134.le
    w1))) (add_nonneg (nn 3887625 t123.le t123.le) (add_nonneg (nn 6621345 t123.le h.a12456) (nn 7012740
    t123.le h.p56.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 12379605 t123.le t456.le) (add_nonneg (nn
    8486940 t123.le t234.le) (nn 2681700 t123.le t236.le))) (add_nonneg (nn 756315 t123.le h.p23.le)
    (add_nonneg (nn 6914985 t123.le w1) (nn 2681700 h.a1256 t236.le)))) (add_nonneg (add_nonneg (nn 2733720
    h.a12456 h.a123456) (add_nonneg (nn 4599315 h.a12456 t234.le) (nn 756315 h.a12456 h.p23.le)))
    (add_nonneg (add_nonneg (nn 3371655 h.a12456 w0) (nn 2103285 h.a12456 w1)) (add_nonneg (nn 920220
    h.p56.le t235.le) (nn 3371655 t456.le t234.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn
    12787320 t456.le t235.le) (add_nonneg (nn 1830255 t456.le h.p23.le) (nn 689955 t456.le w0))) (add_nonneg
    (nn 9863805 t456.le w1) (add_nonneg (nn 4599315 t234.le t234.le) (nn 756315 t234.le h.p23.le))))
    (add_nonneg (add_nonneg (nn 9249975 t234.le w1) (add_nonneg (nn 689955 h.p46.le w0) (nn 1422540 t245.le
    h.p36.le))) (add_nonneg (add_nonneg (nn 2681700 t235.le t236.le) (nn 536970 h.p23.le w1)) (add_nonneg
    (zz (-9551220) h.r1234) (zz (6515040) h.r1235))))) (add_nonneg (add_nonneg (add_nonneg (zz (-1541400)
    h.r1236) (add_nonneg (zz (1602300) h.r1245) (zz (-10838205) h.r1246))) (add_nonneg (zz (17811780)
    h.r1256) (add_nonneg (zz (19547850) h.r1345) (zz (-9621990) h.r1346)))) (add_nonneg (add_nonneg (zz
    (6940290) h.r1356) (add_nonneg (zz (-19701570) h.r1456) (zz (-11185020) h.r2345))) (add_nonneg
    (add_nonneg (zz (1949115) h.r2346) (zz (1422540) h.r2356)) (add_nonneg (zz (12787320) h.r2456) (zz
    (8362830) h.r3456))))))))) (by ring1)

theorem leaf9 {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < -x.d23 + x.d25 - x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t236 : 0 < -x.d23 + x.d26 - x.d36 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t136 : 0 < x.d13 - x.d16 + x.d36 - 1)
    (t146 : 0 < x.d14 - x.d16 + x.d46 - 1)
    (t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    : False := by
  rcases le_total 0 (x.d34 - x.d36 + x.d46 - 2) with w0|hz
  · exact ear9P h t123 t234 t345 t456 t124 t134 t235 t245 t346 t356 t135 t145 t236 t246 t136 t146 t156 w0
  · have w0 : 0 ≤ -x.d34 + x.d36 - x.d46 + 2 := by linarith only [hz]
    rcases le_total 0 (2 * x.d34 - 2 * x.d35 + 2 * x.d45 - 3) with w1|hz
    · exact ear9NP h t123 t234 t345 t456 t124 t134 t235 t245 t346 t356 t125 t135 t145 t236 t246 t256 t126 t136 t146 t156 w0 w1
    · have w1 : 0 ≤ -2 * x.d34 + 2 * x.d35 - 2 * x.d45 + 3 := by linarith only [hz]
      exact ear9NN h t123 t234 t345 t456 t134 t235 t245 t135 t145 t236 t256 t126 t136 t146 t156 w0 w1

theorem ear10P {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t134 : 0 < -x.d13 + x.d14 - x.d34 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t136 : 0 < x.d13 - x.d16 + x.d36 - 1)
    (w0 : 0 ≤ x.d35 - 2)
    : False := by
  exact reject (plus (pp 2711 (unitPos x) h.p16)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (nn 30130 (unitPos x).le h.a12456) (add_nonneg (nn 63732 (unitPos x).le h.p56.le) (nn 34390
    (unitPos x).le h.p34.le))) (add_nonneg (add_nonneg (nn 49842 (unitPos x).le t134.le) (nn 7004 h.p12.le
    h.p12.le)) (add_nonneg (nn 948 h.p12.le t126.le) (nn 4348 h.p12.le t125.le)))) (add_nonneg (add_nonneg
    (nn 16163 h.p12.le t123.le) (add_nonneg (nn 5282 h.p12.le h.p26.le) (nn 1722 h.p12.le h.p23.le)))
    (add_nonneg (add_nonneg (nn 1926 h.p12.le t256.le) (nn 4304 h.p12.le t236.le)) (add_nonneg (nn 23968
    h.p12.le t235.le) (nn 7004 h.p12.le h.a12456))))) (add_nonneg (add_nonneg (add_nonneg (nn 1868 h.p12.le
    h.p56.le) (add_nonneg (nn 2772 h.p12.le t456.le) (nn 146 h.p12.le h.p34.le))) (add_nonneg (add_nonneg
    (nn 1722 h.p12.le w0) (nn 948 t126.le t235.le)) (add_nonneg (nn 948 t126.le h.a12456) (nn 1532 t126.le
    h.p56.le)))) (add_nonneg (add_nonneg (nn 11906 t126.le w0) (add_nonneg (nn 4348 t125.le h.a12456) (nn
    5296 t125.le h.p56.le))) (add_nonneg (add_nonneg (nn 5296 t125.le t345.le) (nn 9630 t125.le h.p34.le))
    (add_nonneg (nn 5296 t125.le w0) (nn 7004 t123.le h.p26.le)))))) (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (nn 21459 t123.le h.p25.le) (add_nonneg (nn 7004 t123.le t256.le) (nn 16163 t123.le
    t235.le))) (add_nonneg (add_nonneg (nn 38837 t123.le t234.le) (nn 16163 t123.le (unitPos x).le)) (add_nonneg
    (nn 16163 t123.le h.p56.le) (nn 16163 t123.le h.a12456)))) (add_nonneg (add_nonneg (nn 43959 t123.le
    t345.le) (add_nonneg (nn 11468 t123.le t346.le) (nn 10958 h.p26.le t235.le))) (add_nonneg (add_nonneg
    (nn 730 h.p26.le h.a12456) (nn 584 h.p26.le h.p16.le)) (add_nonneg (nn 438 h.p26.le t345.le) (nn 3720
    h.p26.le t134.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 6420 h.p25.le h.p16.le) (add_nonneg (nn
    5910 h.p25.le t134.le) (nn 6736 h.p23.le t235.le))) (add_nonneg (add_nonneg (nn 6274 h.p23.le h.a12456)
    (nn 146 h.p23.le h.p56.le)) (add_nonneg (nn 10374 h.p23.le t456.le) (nn 146 h.p23.le h.p34.le))))
    (add_nonneg (add_nonneg (add_nonneg (nn 584 t256.le h.p16.le) (nn 948 t256.le t134.le)) (add_nonneg (nn
    11906 t236.le t235.le) (nn 1678 t236.le h.a12456))) (add_nonneg (add_nonneg (nn 1532 t236.le h.p56.le)
    (nn 7952 t236.le h.p15.le)) (add_nonneg (nn 7602 t236.le h.p34.le) (nn 11468 t236.le t134.le)))))))
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 6342 t235.le t234.le) (add_nonneg (nn
    316 t235.le (unitPos x).le) (nn 316 t235.le h.p56.le))) (add_nonneg (add_nonneg (nn 316 t235.le h.a12456)
    (nn 11322 t235.le h.p56.le)) (add_nonneg (nn 11638 t235.le t345.le) (nn 438 t235.le t346.le))))
    (add_nonneg (add_nonneg (nn 1444 t235.le h.p34.le) (add_nonneg (nn 11206 t235.le t134.le) (nn 10374
    t245.le h.a12456))) (add_nonneg (add_nonneg (nn 146 t245.le h.p34.le) (nn 11638 t245.le w0)) (add_nonneg
    (nn 10374 t234.le t234.le) (nn 7748 t234.le h.p16.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 10958
    t234.le h.p56.le) (add_nonneg (nn 29590 t234.le t345.le) (nn 2456 t234.le w0))) (add_nonneg (add_nonneg
    (nn 146 (unitPos x).le h.p34.le) (nn 146 h.p56.le h.p34.le)) (add_nonneg (nn 146 h.a12456 h.p34.le) (nn 9804
    (unitPos x).le w0)))) (add_nonneg (add_nonneg (nn 4902 h.p16.le w0) (add_nonneg (nn 4902 h.a1246 w0) (nn
    4902 t346.le w0))) (add_nonneg (add_nonneg (nn 8696 h.a12456 t345.le) (nn 146 h.a12456 t456.le))
    (add_nonneg (nn 146 h.a12456 t346.le) (nn 6274 (unitPos x).le w0)))))) (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (nn 6274 h.a12456 w0) (add_nonneg (nn 6274 t345.le w0) (nn 146 h.p56.le h.p56.le)))
    (add_nonneg (add_nonneg (nn 19216 h.p56.le t345.le) (nn 146 h.p56.le h.p45.le)) (add_nonneg (nn 5472
    t356.le w0) (nn 19216 t345.le t345.le)))) (add_nonneg (add_nonneg (nn 6776 t345.le w0) (add_nonneg (nn
    948 h.p15.le t456.le) (nn 146 h.p36.le h.p34.le))) (add_nonneg (add_nonneg (nn 16590 h.p35.le t134.le)
    (nn 1094 t346.le w0)) (add_nonneg (nn 3720 t136.le h.p34.le) (nn 12870 t135.le h.p34.le))))) (add_nonneg
    (add_nonneg (add_nonneg (zz (22674) h.r1234) (add_nonneg (zz (7952) h.r1235) (zz (-8696) h.r1236)))
    (add_nonneg (add_nonneg (zz (4348) h.r1245) (zz (8696) h.r1246)) (add_nonneg (zz (7952) h.r1256) (zz
    (-27796) h.r1345)))) (add_nonneg (add_nonneg (add_nonneg (zz (-11468) h.r1346) (zz (-7952) h.r1356))
    (add_nonneg (zz (948) h.r1456) (zz (11950) h.r2345))) (add_nonneg (add_nonneg (zz (1532) h.r2346) (zz
    (11468) h.r2356)) (add_nonneg (zz (438) h.r2456) (zz (-1532) h.r3456))))))))) (by ring1)

theorem ear10NP {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < -x.d13 + x.d14 - x.d34 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    (w0 : 0 ≤ -x.d35 + 2)
    (w1 : 0 ≤ 2 * x.d35 - 2 * x.d36 + 2 * x.d56 - 3)
    : False := by
  exact reject (plus (pp 3498771 (unitPos x) h.p16)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 647576 (unitPos x).le h.a12456) (add_nonneg (nn 2934028 (unitPos x).le h.p34.le) (nn
    1164068 (unitPos x).le t134.le))) (add_nonneg (nn 371776 h.p12.le h.p12.le) (add_nonneg (nn 189544 h.p12.le
    t126.le) (nn 371776 h.p12.le h.p26.le)))) (add_nonneg (add_nonneg (nn 750864 h.p12.le t236.le)
    (add_nonneg (nn 1915032 h.p12.le t235.le) (nn 371776 h.p12.le t234.le))) (add_nonneg (nn 371776 h.p12.le
    h.a12456) (add_nonneg (nn 8544 h.p12.le t345.le) (nn 391780 h.p12.le t456.le))))) (add_nonneg
    (add_nonneg (add_nonneg (nn 1385551 t126.le t123.le) (add_nonneg (nn 378312 t126.le h.p56.le) (nn
    1178340 t126.le t345.le))) (add_nonneg (nn 1428884 t126.le h.p46.le) (add_nonneg (nn 725448 t126.le
    h.p34.le) (nn 189544 t125.le h.a12456)))) (add_nonneg (add_nonneg (nn 333668 t125.le t456.le)
    (add_nonneg (nn 1103760 t123.le h.p26.le) (nn 703436 t123.le h.p23.le))) (add_nonneg (nn 682115 t123.le
    t256.le) (add_nonneg (nn 682115 t123.le t235.le) (nn 3253055 t123.le t234.le)))))) (add_nonneg
    (add_nonneg (add_nonneg (add_nonneg (nn 1385551 t123.le (unitPos x).le) (add_nonneg (nn 1385551 t123.le
    h.p16.le) (nn 1385551 t123.le h.a12456))) (add_nonneg (nn 703436 t123.le t356.le) (add_nonneg (nn
    1385551 t123.le t345.le) (nn 1867504 t123.le h.p34.le)))) (add_nonneg (add_nonneg (nn 703436 t124.le
    h.p36.le) (add_nonneg (nn 1915032 h.p26.le t235.le) (nn 1617652 h.p26.le t234.le))) (add_nonneg (nn
    1617652 h.p26.le h.a12456) (add_nonneg (nn 1617652 h.p26.le h.p16.le) (nn 1971324 h.p26.le t456.le)))))
    (add_nonneg (add_nonneg (add_nonneg (nn 172672 h.p26.le t346.le) (add_nonneg (nn 1385436 h.p25.le w1)
    (nn 189544 h.p23.le t236.le))) (add_nonneg (nn 1164068 h.p23.le t134.le) (add_nonneg (nn 94772 h.p23.le
    w1) (nn 229404 h.p24.le w1)))) (add_nonneg (add_nonneg (nn 1915032 t256.le t235.le) (add_nonneg (nn
    369768 t256.le t456.le) (nn 703436 t256.le h.p34.le))) (add_nonneg (nn 3941660 t256.le w0) (add_nonneg
    (nn 1617652 t236.le h.p16.le) (nn 189544 t236.le h.p56.le))))))) (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 703436 t236.le t134.le) (add_nonneg (nn 86336 t246.le w1) (nn 1915032
    t235.le t235.le))) (add_nonneg (nn 1915032 t235.le t234.le) (add_nonneg (nn 753564 t235.le (unitPos x).le)
    (nn 753564 t235.le h.p56.le)))) (add_nonneg (add_nonneg (nn 753564 t235.le h.a12456) (add_nonneg (nn
    1369732 t235.le h.p56.le) (nn 180224 t235.le t356.le))) (add_nonneg (nn 2618468 t235.le t345.le)
    (add_nonneg (nn 458808 t235.le h.p46.le) (nn 837120 t235.le h.p34.le))))) (add_nonneg (add_nonneg
    (add_nonneg (nn 647576 t235.le w0) (add_nonneg (nn 1351012 t245.le h.a12456) (nn 1170788 t245.le
    h.p56.le))) (add_nonneg (nn 1677960 t234.le t234.le) (add_nonneg (nn 326948 t234.le h.a12456) (nn 513892
    t234.le h.p16.le)))) (add_nonneg (add_nonneg (nn 2561620 t234.le t345.le) (add_nonneg (nn 696716 t234.le
    h.p36.le) (nn 467352 t234.le h.p45.le))) (add_nonneg (nn 467352 t234.le h.p34.le) (add_nonneg (nn 790188
    t234.le w1) (nn 4272 (unitPos x).le w1)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 4272
    h.p16.le w1) (add_nonneg (nn 4272 h.a1246 w1) (nn 82064 h.a1246 w1))) (add_nonneg (nn 378312 (unitPos x).le
    w0) (add_nonneg (nn 378312 h.p16.le w0) (nn 378312 h.a12456 w0)))) (add_nonneg (add_nonneg (nn 189544
    h.a12456 t156.le) (add_nonneg (nn 180224 (unitPos x).le w1) (nn 90112 h.p16.le w1))) (add_nonneg (nn 90112
    h.a12456 w1) (add_nonneg (nn 90112 t345.le w1) (nn 988796 h.p16.le t345.le))))) (add_nonneg (add_nonneg
    (add_nonneg (nn 1428884 h.p16.le t346.le) (add_nonneg (nn 369768 h.p56.le t346.le) (nn 1351012 t345.le
    t345.le))) (add_nonneg (nn 333668 h.p15.le t456.le) (add_nonneg (nn 458808 h.p35.le t456.le) (zz
    (1867504) h.r1234)))) (add_nonneg (add_nonneg (zz (1103760) h.r1236) (add_nonneg (zz (703436) h.r1246)
    (zz (-837120) h.r2345))) (add_nonneg (zz (458808) h.r2346) (add_nonneg (zz (2590648) h.r2356) (zz
    (1162244) h.r2456))))))))) (by ring1)

theorem ear10NN {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < -x.d13 + x.d14 - x.d34 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    (w0 : 0 ≤ -x.d35 + 2)
    (w1 : 0 ≤ -2 * x.d35 + 2 * x.d36 - 2 * x.d56 + 3)
    : False := by
  exact reject (plus (pp 12983459 (unitPos x) h.p16)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 25555530 (unitPos x).le h.p56.le) (add_nonneg (nn 15700440 (unitPos x).le t456.le)
    (nn 613150 h.p12.le h.p12.le))) (add_nonneg (nn 315315 h.p12.le t125.le) (add_nonneg (nn 2904195
    h.p12.le t123.le) (nn 613150 h.p12.le h.p23.le)))) (add_nonneg (add_nonneg (nn 10395966 h.p12.le
    t235.le) (add_nonneg (nn 238510 h.p12.le t234.le) (nn 3346870 h.p12.le (unitPos x).le))) (add_nonneg
    (add_nonneg (nn 3346870 h.p12.le h.a12456) (nn 3346870 h.p12.le t345.le)) (add_nonneg (nn 639190
    h.p12.le h.p56.le) (nn 443055 h.p12.le t345.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 4104240
    h.p12.le h.p46.le) (add_nonneg (nn 4104240 h.p12.le h.p34.le) (nn 756315 h.p12.le t134.le))) (add_nonneg
    (nn 3491090 h.p12.le w0) (add_nonneg (nn 3470145 h.p12.le w1) (nn 920220 t126.le h.p46.le))))
    (add_nonneg (add_nonneg (nn 1073940 t125.le h.p26.le) (add_nonneg (nn 315315 t125.le h.a12456) (nn
    689955 t125.le h.p56.le))) (add_nonneg (add_nonneg (nn 315315 t125.le t345.le) (nn 187320 t125.le w1))
    (add_nonneg (nn 2520210 t123.le h.p25.le) (nn 1073940 t123.le t256.le)))))) (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 2904195 t123.le t235.le) (add_nonneg (nn 7481775 t123.le t234.le) (nn
    2904195 t123.le (unitPos x).le))) (add_nonneg (nn 2904195 t123.le h.a12456) (add_nonneg (nn 2904195 t123.le
    t345.le) (nn 3252795 t123.le t356.le)))) (add_nonneg (add_nonneg (nn 1737855 t123.le t345.le)
    (add_nonneg (nn 2839725 t123.le t346.le) (nn 1830255 t123.le h.p46.le))) (add_nonneg (add_nonneg (nn
    4675860 t124.le h.p26.le) (nn 1830255 t124.le w0)) (add_nonneg (nn 9205476 h.p26.le t235.le) (nn 7784220
    h.p26.le h.a12456))))) (add_nonneg (add_nonneg (add_nonneg (nn 920220 h.p26.le h.p16.le) (add_nonneg (nn
    4130280 h.p26.le h.p56.le) (nn 5357940 h.p26.le t345.le))) (add_nonneg (add_nonneg (nn 13707540 h.p26.le
    t456.le) (nn 1448580 h.p25.le h.p16.le)) (add_nonneg (nn 1949115 h.p23.le t235.le) (nn 2681700 h.p24.le
    h.p16.le)))) (add_nonneg (add_nonneg (nn 12787320 t256.le t456.le) (add_nonneg (nn 12787320 t256.le
    h.p34.le) (nn 22409310 t256.le w0))) (add_nonneg (add_nonneg (nn 8131536 t236.le t235.le) (nn 3108360
    t236.le h.a12456)) (add_nonneg (nn 1294860 t236.le h.p16.le) (nn 374640 t236.le t156.le)))))))
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 4104240 t236.le h.p34.le) (add_nonneg
    (nn 5018580 t236.le t134.le) (nn 1422540 t236.le w0))) (add_nonneg (nn 9390696 t235.le t234.le)
    (add_nonneg (nn 9706011 t235.le h.a12456) (nn 23099265 t235.le h.p56.le)))) (add_nonneg (add_nonneg (nn
    11308311 t235.le t345.le) (add_nonneg (nn 11185020 t235.le t456.le) (nn 1949115 t235.le h.p34.le)))
    (add_nonneg (add_nonneg (nn 315315 t235.le t134.le) (nn 5895477 t235.le w1)) (add_nonneg (nn 3887625
    t234.le t234.le) (nn 6621345 t234.le h.a12456))))) (add_nonneg (add_nonneg (add_nonneg (nn 7012740
    t234.le h.p16.le) (add_nonneg (nn 12379605 t234.le h.p56.le) (nn 8486940 t234.le t345.le))) (add_nonneg
    (nn 2681700 t234.le h.p34.le) (add_nonneg (nn 756315 t234.le t134.le) (nn 6914985 t234.le w1))))
    (add_nonneg (add_nonneg (nn 2681700 h.a1246 h.p34.le) (add_nonneg (nn 2733720 h.a12456 (unitPos x).le) (nn
    2733720 h.a12456 h.a12456))) (add_nonneg (add_nonneg (nn 2733720 h.a12456 t345.le) (nn 4599315 h.a12456
    t345.le)) (add_nonneg (nn 756315 h.a12456 t134.le) (nn 3371655 h.a12456 w0)))))) (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 2103285 h.a12456 w1) (add_nonneg (nn 920220 h.p16.le t346.le) (nn 3371655
    h.p56.le t345.le))) (add_nonneg (nn 12787320 h.p56.le t346.le) (add_nonneg (nn 1830255 h.p56.le t134.le)
    (nn 689955 h.p56.le w0)))) (add_nonneg (add_nonneg (nn 9863805 h.p56.le w1) (add_nonneg (nn 4599315
    t345.le t345.le) (nn 756315 t345.le t134.le))) (add_nonneg (add_nonneg (nn 9249975 t345.le w1) (nn
    689955 h.p15.le w0)) (add_nonneg (nn 1422540 t456.le h.p13.le) (nn 2681700 t346.le h.p34.le)))))
    (add_nonneg (add_nonneg (add_nonneg (nn 536970 t134.le w1) (add_nonneg (zz (4577580) h.r1234) (zz
    (374640) h.r1235))) (add_nonneg (add_nonneg (zz (-6092520) h.r1236) (zz (315315) h.r1245)) (add_nonneg
    (zz (9694440) h.r1246) (zz (1448580) h.r1256)))) (add_nonneg (add_nonneg (zz (-315315) h.r1345)
    (add_nonneg (zz (-6092520) h.r1346) (zz (9551220) h.r2345))) (add_nonneg (add_nonneg (zz (-6515040)
    h.r2346) (zz (19547850) h.r2356)) (add_nonneg (zz (1602300) h.r2456) (zz (11185020) h.r3456))))))))) (by
    ring1)

theorem leaf10 {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < -x.d13 + x.d14 - x.d34 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (_t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t136 : 0 < x.d13 - x.d16 + x.d36 - 1)
    (_t146 : 0 < x.d14 - x.d16 + x.d46 - 1)
    (t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    : False := by
  rcases le_total 0 (x.d35 - 2) with w0|hz
  · exact ear10P h t123 t234 t345 t456 t134 t235 t245 t346 t356 t125 t135 t236 t256 t126 t136 w0
  · have w0 : 0 ≤ -x.d35 + 2 := by linarith only [hz]
    rcases le_total 0 (2 * x.d35 - 2 * x.d36 + 2 * x.d56 - 3) with w1|hz
    · exact ear10NP h t123 t234 t345 t456 t124 t134 t235 t245 t346 t356 t125 t236 t246 t256 t126 t156 w0 w1
    · have w1 : 0 ≤ -2 * x.d35 + 2 * x.d36 - 2 * x.d56 + 3 := by linarith only [hz]
      exact ear10NN h t123 t234 t345 t456 t124 t134 t235 t346 t356 t125 t236 t256 t126 t156 w0 w1

theorem ear12P {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < -x.d13 + x.d14 - x.d34 - 1)
    (t235 : 0 < -x.d23 + x.d25 - x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t135 : 0 < -x.d13 + x.d15 - x.d35 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t236 : 0 < -x.d23 + x.d26 - x.d36 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t136 : 0 < -x.d13 + x.d16 - x.d36 - 1)
    (t146 : 0 < x.d14 - x.d16 + x.d46 - 1)
    (t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    (w0 : 0 ≤ x.d34 - x.d36 + x.d46 - 2)
    : False := by
  exact reject (plus (pp 2711 (unitPos x) t245)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (nn 30130 (unitPos x).le h.a12456) (add_nonneg (nn 63732 (unitPos x).le t456.le) (nn 34390
    (unitPos x).le h.p34.le))) (add_nonneg (nn 49842 (unitPos x).le h.p23.le) (add_nonneg (nn 7004 t124.le t124.le)
    (nn 948 t124.le t125.le)))) (add_nonneg (add_nonneg (nn 4348 t124.le t126.le) (add_nonneg (nn 16163
    t124.le t123.le) (nn 5282 t124.le t145.le))) (add_nonneg (add_nonneg (nn 1722 t124.le t134.le) (nn 1926
    t124.le t156.le)) (add_nonneg (nn 4304 t124.le t135.le) (nn 23968 t124.le t136.le))))) (add_nonneg
    (add_nonneg (add_nonneg (nn 7004 t124.le h.a12456) (add_nonneg (nn 1868 t124.le t456.le) (nn 2772
    t124.le h.p56.le))) (add_nonneg (add_nonneg (nn 146 t124.le h.p34.le) (nn 1722 t124.le w0)) (add_nonneg
    (nn 948 t125.le t136.le) (nn 948 t125.le h.a12456)))) (add_nonneg (add_nonneg (nn 1532 t125.le t456.le)
    (add_nonneg (nn 11906 t125.le w0) (nn 4348 t126.le h.a12456))) (add_nonneg (add_nonneg (nn 5296 t126.le
    t456.le) (nn 5296 t126.le h.p36.le)) (add_nonneg (nn 9630 t126.le h.p34.le) (nn 5296 t126.le w0))))))
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 7004 t123.le t145.le) (add_nonneg (nn 21459 t123.le
    t146.le) (nn 7004 t123.le t156.le))) (add_nonneg (nn 16163 t123.le t136.le) (add_nonneg (nn 38837
    t123.le h.p13.le) (nn 16163 t123.le h.a1246)))) (add_nonneg (add_nonneg (nn 43959 t123.le h.p36.le)
    (add_nonneg (nn 11468 t123.le h.p35.le) (nn 10958 t145.le t136.le))) (add_nonneg (add_nonneg (nn 730
    t145.le h.a12456) (nn 584 t145.le t245.le)) (add_nonneg (nn 438 t145.le h.p36.le) (nn 3720 t145.le
    h.p23.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 6420 t146.le t245.le) (add_nonneg (nn 5910 t146.le
    h.p23.le) (nn 6736 t134.le t136.le))) (add_nonneg (add_nonneg (nn 6274 t134.le h.a12456) (nn 146 t134.le
    t456.le)) (add_nonneg (nn 10374 t134.le h.p56.le) (nn 146 t134.le h.p34.le)))) (add_nonneg (add_nonneg
    (nn 584 t156.le t245.le) (add_nonneg (nn 948 t156.le h.p23.le) (nn 11906 t135.le t136.le))) (add_nonneg
    (add_nonneg (nn 1678 t135.le h.a12456) (nn 1532 t135.le t456.le)) (add_nonneg (nn 7952 t135.le t246.le)
    (nn 7602 t135.le h.p34.le))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 11468
    t135.le h.p23.le) (add_nonneg (nn 6342 t136.le h.p13.le) (nn 316 t136.le h.a1246))) (add_nonneg (nn
    11322 t136.le t456.le) (add_nonneg (nn 11638 t136.le h.p36.le) (nn 438 t136.le h.p35.le)))) (add_nonneg
    (add_nonneg (nn 1444 t136.le h.p34.le) (add_nonneg (nn 11206 t136.le h.p23.le) (nn 10374 h.p16.le
    h.a12456))) (add_nonneg (add_nonneg (nn 146 h.p16.le h.p34.le) (nn 11638 h.p16.le w0)) (add_nonneg (nn
    10374 h.p13.le h.p13.le) (nn 7748 h.p13.le t245.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 10958
    h.p13.le t456.le) (add_nonneg (nn 29590 h.p13.le h.p36.le) (nn 2456 h.p13.le w0))) (add_nonneg
    (add_nonneg (nn 146 h.a1246 h.p34.le) (nn 9804 (unitPos x).le w0)) (add_nonneg (nn 4902 h.p36.le w0) (nn
    4902 h.a1256 w0)))) (add_nonneg (add_nonneg (nn 4902 t356.le w0) (add_nonneg (nn 8696 h.a12456 h.p36.le)
    (nn 146 h.a12456 h.p56.le))) (add_nonneg (add_nonneg (nn 146 h.a12456 h.p35.le) (nn 6274 (unitPos x).le w0))
    (add_nonneg (nn 6274 h.p36.le w0) (nn 6274 h.a12456 w0)))))) (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (nn 146 t456.le t456.le) (add_nonneg (nn 19216 t456.le h.p36.le) (nn 146 t456.le h.p46.le)))
    (add_nonneg (nn 5472 t356.le w0) (add_nonneg (nn 19216 h.p36.le h.p36.le) (nn 6776 h.p36.le w0))))
    (add_nonneg (add_nonneg (nn 948 t246.le h.p56.le) (add_nonneg (nn 146 t345.le h.p34.le) (nn 16590
    t346.le h.p23.le))) (add_nonneg (add_nonneg (nn 1094 h.p35.le w0) (nn 3720 t235.le h.p34.le))
    (add_nonneg (nn 12870 t236.le h.p34.le) (zz (21930) h.r1234))))) (add_nonneg (add_nonneg (add_nonneg (zz
    (8696) h.r1235) (add_nonneg (zz (-7952) h.r1236) (zz (7952) h.r1245))) (add_nonneg (add_nonneg (zz
    (4348) h.r1246) (zz (7952) h.r1256)) (add_nonneg (zz (-4304) h.r1345) (zz (-8434) h.r1346))))
    (add_nonneg (add_nonneg (zz (-11468) h.r1356) (add_nonneg (zz (3954) h.r1456) (zz (10724) h.r2345)))
    (add_nonneg (add_nonneg (zz (27796) h.r2346) (zz (7952) h.r2356)) (add_nonneg (zz (948) h.r2456) (zz
    (-5048) h.r3456))))))))) (by ring1)

theorem ear12NP {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < -x.d13 + x.d14 - x.d34 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t135 : 0 < -x.d13 + x.d15 - x.d35 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t136 : 0 < -x.d13 + x.d16 - x.d36 - 1)
    (t146 : 0 < x.d14 - x.d16 + x.d46 - 1)
    (t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    (w0 : 0 ≤ -x.d34 + x.d36 - x.d46 + 2)
    (w1 : 0 ≤ 2 * x.d35 - 2 * x.d36 + 2 * x.d56 - 3)
    : False := by
  exact reject (plus (pp 3498771 (unitPos x) t245)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 647576 (unitPos x).le h.a12456) (nn 2934028 (unitPos x).le h.p34.le)) (add_nonneg
    (nn 1164068 (unitPos x).le h.p23.le) (add_nonneg (nn 371776 t124.le t124.le) (nn 189544 t124.le t125.le))))
    (add_nonneg (add_nonneg (nn 371776 t124.le t145.le) (add_nonneg (nn 750864 t124.le t135.le) (nn 1915032
    t124.le t136.le))) (add_nonneg (nn 371776 t124.le h.p13.le) (add_nonneg (nn 371776 t124.le h.a12456) (nn
    8544 t124.le h.p36.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 391780 t124.le h.p56.le) (add_nonneg
    (nn 1385551 t125.le t123.le) (nn 378312 t125.le t456.le))) (add_nonneg (nn 1178340 t125.le h.p36.le)
    (add_nonneg (nn 1428884 t125.le h.p45.le) (nn 725448 t125.le h.p34.le)))) (add_nonneg (add_nonneg (nn
    189544 t126.le h.a12456) (add_nonneg (nn 333668 t126.le h.p56.le) (nn 1103760 t123.le t145.le)))
    (add_nonneg (nn 703436 t123.le t134.le) (add_nonneg (nn 682115 t123.le t156.le) (nn 682115 t123.le
    t136.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 3253055 t123.le h.p13.le) (nn 1385551
    t123.le h.a1256)) (add_nonneg (nn 703436 t123.le t356.le) (add_nonneg (nn 1385551 t123.le h.p36.le) (nn
    1867504 t123.le h.p34.le)))) (add_nonneg (add_nonneg (nn 703436 h.p12.le t345.le) (add_nonneg (nn
    1915032 t145.le t136.le) (nn 1617652 t145.le h.p13.le))) (add_nonneg (nn 1617652 t145.le h.a12456)
    (add_nonneg (nn 1617652 t145.le t245.le) (nn 1971324 t145.le h.p56.le))))) (add_nonneg (add_nonneg
    (add_nonneg (nn 172672 t145.le h.p35.le) (add_nonneg (nn 1385436 t146.le w1) (nn 189544 t134.le
    t135.le))) (add_nonneg (nn 1164068 t134.le h.p23.le) (add_nonneg (nn 94772 t134.le w1) (nn 229404
    h.p14.le w1)))) (add_nonneg (add_nonneg (nn 1915032 t156.le t136.le) (add_nonneg (nn 369768 t156.le
    h.p56.le) (nn 703436 t156.le h.p34.le))) (add_nonneg (nn 3941660 t156.le w0) (add_nonneg (nn 1617652
    t135.le t245.le) (nn 189544 t135.le t456.le))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (nn 703436 t135.le h.p23.le) (nn 86336 h.p15.le w1)) (add_nonneg (nn 1915032 t136.le
    t136.le) (add_nonneg (nn 1915032 t136.le h.p13.le) (nn 753564 t136.le h.a1246)))) (add_nonneg
    (add_nonneg (nn 1369732 t136.le t456.le) (add_nonneg (nn 180224 t136.le t356.le) (nn 2618468 t136.le
    h.p36.le))) (add_nonneg (nn 458808 t136.le h.p45.le) (add_nonneg (nn 837120 t136.le h.p34.le) (nn 647576
    t136.le w0))))) (add_nonneg (add_nonneg (add_nonneg (nn 1351012 h.p16.le h.a12456) (add_nonneg (nn
    1170788 h.p16.le t456.le) (nn 1677960 h.p13.le h.p13.le))) (add_nonneg (nn 326948 h.p13.le h.a12456)
    (add_nonneg (nn 513892 h.p13.le t245.le) (nn 2561620 h.p13.le h.p36.le)))) (add_nonneg (add_nonneg (nn
    696716 h.p13.le t345.le) (add_nonneg (nn 467352 h.p13.le h.p46.le) (nn 467352 h.p13.le h.p34.le)))
    (add_nonneg (nn 790188 h.p13.le w1) (add_nonneg (nn 4272 (unitPos x).le w1) (nn 4272 h.p56.le w1))))))
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 4272 h.a1256 w1) (add_nonneg (nn 82064 (unitPos x).le
    w1) (nn 82064 h.p56.le w1))) (add_nonneg (nn 82064 h.a12456 w1) (add_nonneg (nn 378312 h.a1256 w0) (nn
    189544 h.a12456 t256.le)))) (add_nonneg (add_nonneg (nn 90112 (unitPos x).le w1) (add_nonneg (nn 90112
    h.p36.le w1) (nn 90112 h.a1256 w1))) (add_nonneg (nn 988796 t245.le h.p36.le) (add_nonneg (nn 1428884
    t245.le h.p35.le) (nn 369768 t456.le h.p35.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 1351012
    h.p36.le h.p36.le) (add_nonneg (nn 333668 t246.le h.p56.le) (nn 458808 t346.le h.p56.le))) (add_nonneg
    (zz (2971264) h.r1234) (add_nonneg (zz (-1103760) h.r1235) (zz (1807196) h.r1245)))) (add_nonneg
    (add_nonneg (zz (-4153216) h.r1345) (add_nonneg (zz (3427768) h.r1346) (zz (-2590648) h.r1356)))
    (add_nonneg (zz (3752892) h.r1456) (add_nonneg (zz (1103760) h.r2345) (zz (-2590648) h.r3456)))))))))
    (by ring1)

theorem ear12NN {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < -x.d13 + x.d14 - x.d34 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t135 : 0 < -x.d13 + x.d15 - x.d35 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t136 : 0 < -x.d13 + x.d16 - x.d36 - 1)
    (t146 : 0 < x.d14 - x.d16 + x.d46 - 1)
    (t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    (w0 : 0 ≤ -x.d34 + x.d36 - x.d46 + 2)
    (w1 : 0 ≤ -2 * x.d35 + 2 * x.d36 - 2 * x.d56 + 3)
    : False := by
  exact reject (plus (pp 12983459 (unitPos x) t245)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 25555530 (unitPos x).le t456.le) (add_nonneg (nn 15700440 (unitPos x).le h.p56.le)
    (nn 613150 t124.le t124.le))) (add_nonneg (nn 315315 t124.le t126.le) (add_nonneg (nn 2904195 t124.le
    t123.le) (nn 613150 t124.le t134.le)))) (add_nonneg (add_nonneg (nn 10395966 t124.le t136.le)
    (add_nonneg (nn 238510 t124.le h.p13.le) (nn 3346870 t124.le (unitPos x).le))) (add_nonneg (add_nonneg (nn
    3346870 t124.le h.p36.le) (nn 3346870 t124.le h.a12456)) (add_nonneg (nn 639190 t124.le t456.le) (nn
    443055 t124.le h.p36.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 4104240 t124.le h.p45.le)
    (add_nonneg (nn 4104240 t124.le h.p34.le) (nn 756315 t124.le h.p23.le))) (add_nonneg (add_nonneg (nn
    3491090 t124.le w0) (nn 3470145 t124.le w1)) (add_nonneg (nn 920220 t125.le h.p45.le) (nn 1073940
    t126.le t145.le)))) (add_nonneg (add_nonneg (nn 315315 t126.le h.a12456) (add_nonneg (nn 689955 t126.le
    t456.le) (nn 315315 t126.le h.p36.le))) (add_nonneg (add_nonneg (nn 187320 t126.le w1) (nn 2520210
    t123.le t146.le)) (add_nonneg (nn 1073940 t123.le t156.le) (nn 2904195 t123.le t136.le)))))) (add_nonneg
    (add_nonneg (add_nonneg (add_nonneg (nn 7481775 t123.le h.p13.le) (add_nonneg (nn 2904195 t123.le
    (unitPos x).le) (nn 2904195 t123.le h.p36.le))) (add_nonneg (nn 2904195 t123.le h.a12456) (add_nonneg (nn
    3252795 t123.le t356.le) (nn 1737855 t123.le h.p36.le)))) (add_nonneg (add_nonneg (nn 2839725 t123.le
    h.p35.le) (add_nonneg (nn 1830255 t123.le h.p45.le) (nn 4675860 h.p12.le t145.le))) (add_nonneg
    (add_nonneg (nn 1830255 h.p12.le w0) (nn 9205476 t145.le t136.le)) (add_nonneg (nn 7784220 t145.le
    h.a12456) (nn 920220 t145.le t245.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 4130280 t145.le
    t456.le) (add_nonneg (nn 5357940 t145.le h.p36.le) (nn 13707540 t145.le h.p56.le))) (add_nonneg
    (add_nonneg (nn 1448580 t146.le t245.le) (nn 1949115 t134.le t136.le)) (add_nonneg (nn 2681700 h.p14.le
    t245.le) (nn 12787320 t156.le h.p56.le)))) (add_nonneg (add_nonneg (nn 12787320 t156.le h.p34.le)
    (add_nonneg (nn 22409310 t156.le w0) (nn 8131536 t135.le t136.le))) (add_nonneg (add_nonneg (nn 3108360
    t135.le h.a12456) (nn 1294860 t135.le t245.le)) (add_nonneg (nn 374640 t135.le t256.le) (nn 4104240
    t135.le h.p34.le))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 5018580 t135.le
    h.p23.le) (add_nonneg (nn 1422540 t135.le w0) (nn 9390696 t136.le h.p13.le))) (add_nonneg (nn 9706011
    t136.le h.a12456) (add_nonneg (nn 23099265 t136.le t456.le) (nn 11308311 t136.le h.p36.le))))
    (add_nonneg (add_nonneg (nn 11185020 t136.le h.p56.le) (add_nonneg (nn 1949115 t136.le h.p34.le) (nn
    315315 t136.le h.p23.le))) (add_nonneg (add_nonneg (nn 5895477 t136.le w1) (nn 3887625 h.p13.le
    h.p13.le)) (add_nonneg (nn 6621345 h.p13.le h.a12456) (nn 7012740 h.p13.le t245.le))))) (add_nonneg
    (add_nonneg (add_nonneg (nn 12379605 h.p13.le t456.le) (add_nonneg (nn 8486940 h.p13.le h.p36.le) (nn
    2681700 h.p13.le h.p34.le))) (add_nonneg (add_nonneg (nn 756315 h.p13.le h.p23.le) (nn 6914985 h.p13.le
    w1)) (add_nonneg (nn 2681700 (unitPos x).le h.p34.le) (nn 2681700 h.p56.le h.p34.le)))) (add_nonneg
    (add_nonneg (nn 2681700 h.a12456 h.p34.le) (add_nonneg (nn 2733720 h.a12456 (unitPos x).le) (nn 2733720
    h.a12456 h.p36.le))) (add_nonneg (add_nonneg (nn 2733720 h.a12456 h.a12456) (nn 4599315 h.a12456
    h.p36.le)) (add_nonneg (nn 756315 h.a12456 h.p23.le) (nn 3371655 h.a12456 w0)))))) (add_nonneg
    (add_nonneg (add_nonneg (add_nonneg (nn 2103285 h.a12456 w1) (add_nonneg (nn 920220 t245.le h.p35.le)
    (nn 3371655 t456.le h.p36.le))) (add_nonneg (nn 12787320 t456.le h.p35.le) (add_nonneg (nn 1830255
    t456.le h.p23.le) (nn 689955 t456.le w0)))) (add_nonneg (add_nonneg (nn 9863805 t456.le w1) (add_nonneg
    (nn 4599315 h.p36.le h.p36.le) (nn 756315 h.p36.le h.p23.le))) (add_nonneg (add_nonneg (nn 9249975
    h.p36.le w1) (nn 689955 t246.le w0)) (add_nonneg (nn 1422540 h.p56.le t234.le) (nn 2681700 h.p35.le
    h.p34.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 536970 h.p23.le w1) (add_nonneg (zz (-1140300)
    h.r1234) (zz (6092520) h.r1235))) (add_nonneg (add_nonneg (zz (-374640) h.r1236) (zz (5050500) h.r1245))
    (add_nonneg (zz (-758625) h.r1246) (zz (1448580) h.r1256)))) (add_nonneg (add_nonneg (zz (-6940290)
    h.r1345) (add_nonneg (zz (9621990) h.r1346) (zz (-19547850) h.r1356))) (add_nonneg (add_nonneg (zz
    (19701570) h.r1456) (zz (689955) h.r2346)) (add_nonneg (zz (1448580) h.r2456) (zz (-8362830)
    h.r3456))))))))) (by ring1)

theorem leaf12 {x : Data F} (h : Feasible x)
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
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t135 : 0 < -x.d13 + x.d15 - x.d35 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t236 : 0 < -x.d23 + x.d26 - x.d36 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t136 : 0 < -x.d13 + x.d16 - x.d36 - 1)
    (t146 : 0 < x.d14 - x.d16 + x.d46 - 1)
    (t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    : False := by
  rcases le_total 0 (x.d34 - x.d36 + x.d46 - 2) with w0|hz
  · exact ear12P h t123 t345 t456 t124 t134 t235 t245 t346 t356 t125 t135 t145 t236 t246 t126 t136 t146 t156 w0
  · have w0 : 0 ≤ -x.d34 + x.d36 - x.d46 + 2 := by linarith only [hz]
    rcases le_total 0 (2 * x.d35 - 2 * x.d36 + 2 * x.d56 - 3) with w1|hz
    · exact ear12NP h t123 t345 t456 t124 t134 t245 t346 t356 t125 t135 t145 t246 t256 t126 t136 t146 t156 w0 w1
    · have w1 : 0 ≤ -2 * x.d35 + 2 * x.d36 - 2 * x.d56 + 3 := by linarith only [hz]
      exact ear12NN h t123 t234 t456 t124 t134 t245 t356 t125 t135 t145 t246 t256 t126 t136 t146 t156 w0 w1

theorem ear13P {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < -x.d12 + x.d14 - x.d24 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (w0 : 0 ≤ x.d25 - 2)
    : False := by
  exact reject (plus (pp 2711 (unitPos x) t456)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (nn 30130 (unitPos x).le h.a13456) (add_nonneg (nn 63732 (unitPos x).le h.p56.le) (nn 34390
    (unitPos x).le t125.le))) (add_nonneg (add_nonneg (nn 49842 (unitPos x).le t124.le) (nn 7004 t345.le t345.le))
    (add_nonneg (nn 948 t345.le t346.le) (nn 4348 t345.le h.p34.le)))) (add_nonneg (add_nonneg (nn 16163
    t345.le t234.le) (add_nonneg (nn 5282 t345.le t356.le) (nn 1722 t345.le t235.le))) (add_nonneg
    (add_nonneg (nn 1926 t345.le h.p36.le) (nn 4304 t345.le t236.le)) (add_nonneg (nn 23968 t345.le
    h.p23.le) (nn 7004 t345.le h.a13456))))) (add_nonneg (add_nonneg (add_nonneg (nn 1868 t345.le h.p56.le)
    (add_nonneg (nn 2772 t345.le h.p16.le) (nn 146 t345.le t125.le))) (add_nonneg (add_nonneg (nn 1722
    t345.le w0) (nn 948 t346.le h.p23.le)) (add_nonneg (nn 948 t346.le h.a13456) (nn 1532 t346.le
    h.p56.le)))) (add_nonneg (add_nonneg (nn 11906 t346.le w0) (add_nonneg (nn 4348 h.p34.le h.a13456) (nn
    5296 h.p34.le h.p56.le))) (add_nonneg (add_nonneg (nn 5296 h.p34.le h.p12.le) (nn 9630 h.p34.le
    t125.le)) (add_nonneg (nn 5296 h.p34.le w0) (nn 7004 t234.le t356.le)))))) (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 21459 t234.le h.p35.le) (add_nonneg (nn 7004 t234.le h.p36.le) (nn 16163
    t234.le h.p23.le))) (add_nonneg (add_nonneg (nn 38837 t234.le t123.le) (nn 16163 t234.le (unitPos x).le))
    (add_nonneg (nn 16163 t234.le h.p56.le) (nn 16163 t234.le h.a13456)))) (add_nonneg (add_nonneg (nn 43959
    t234.le h.p12.le) (add_nonneg (nn 11468 t234.le t126.le) (nn 10958 t356.le h.p23.le))) (add_nonneg
    (add_nonneg (nn 730 t356.le h.a13456) (nn 584 t356.le t456.le)) (add_nonneg (nn 438 t356.le h.p12.le)
    (nn 3720 t356.le t124.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 6420 h.p35.le t456.le) (add_nonneg
    (nn 5910 h.p35.le t124.le) (nn 6736 t235.le h.p23.le))) (add_nonneg (add_nonneg (nn 6274 t235.le
    h.a13456) (nn 146 t235.le h.p56.le)) (add_nonneg (nn 10374 t235.le h.p16.le) (nn 146 t235.le t125.le))))
    (add_nonneg (add_nonneg (add_nonneg (nn 584 h.p36.le t456.le) (nn 948 h.p36.le t124.le)) (add_nonneg (nn
    11906 t236.le h.p23.le) (nn 1678 t236.le h.a13456))) (add_nonneg (add_nonneg (nn 1532 t236.le h.p56.le)
    (nn 7952 t236.le h.p45.le)) (add_nonneg (nn 7602 t236.le t125.le) (nn 11468 t236.le t124.le)))))))
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 6342 h.p23.le t123.le) (add_nonneg (nn
    316 h.p23.le (unitPos x).le) (nn 316 h.p23.le h.p56.le))) (add_nonneg (add_nonneg (nn 316 h.p23.le h.a13456)
    (nn 11322 h.p23.le h.p56.le)) (add_nonneg (nn 11638 h.p23.le h.p12.le) (nn 438 h.p23.le t126.le))))
    (add_nonneg (add_nonneg (nn 1444 h.p23.le t125.le) (add_nonneg (nn 11206 h.p23.le t124.le) (nn 10374
    h.p13.le h.a13456))) (add_nonneg (add_nonneg (nn 146 h.p13.le t125.le) (nn 11638 h.p13.le w0))
    (add_nonneg (nn 10374 t123.le t123.le) (nn 7748 t123.le t456.le))))) (add_nonneg (add_nonneg (add_nonneg
    (nn 10958 t123.le h.p56.le) (add_nonneg (nn 29590 t123.le h.p12.le) (nn 2456 t123.le w0))) (add_nonneg
    (add_nonneg (nn 146 (unitPos x).le t125.le) (nn 146 h.p56.le t125.le)) (add_nonneg (nn 146 h.a13456 t125.le)
    (nn 9804 (unitPos x).le w0)))) (add_nonneg (add_nonneg (nn 4902 h.p16.le w0) (add_nonneg (nn 4902 h.a1346
    w0) (nn 4902 t126.le w0))) (add_nonneg (add_nonneg (nn 8696 h.a13456 h.p12.le) (nn 146 h.a13456
    h.p16.le)) (add_nonneg (nn 146 h.a13456 t126.le) (nn 6274 (unitPos x).le w0)))))) (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 6274 h.p12.le w0) (add_nonneg (nn 6274 h.a13456 w0) (nn 146 h.p56.le
    h.p56.le))) (add_nonneg (add_nonneg (nn 19216 h.p56.le h.p12.le) (nn 146 h.p56.le h.p15.le)) (add_nonneg
    (nn 5472 h.p26.le w0) (nn 19216 h.p12.le h.p12.le)))) (add_nonneg (add_nonneg (nn 6776 h.p12.le w0)
    (add_nonneg (nn 948 h.p45.le h.p16.le) (nn 146 t256.le t125.le))) (add_nonneg (add_nonneg (nn 16590
    h.p25.le t124.le) (nn 1094 t126.le w0)) (add_nonneg (nn 3720 t246.le t125.le) (nn 12870 h.p24.le
    t125.le))))) (add_nonneg (add_nonneg (add_nonneg (zz (22674) h.r1234) (add_nonneg (zz (-9192) h.r1235)
    (zz (-1532) h.r1236))) (add_nonneg (add_nonneg (zz (-16590) h.r1245) (zz (11468) h.r1246)) (add_nonneg
    (zz (-11468) h.r1256) (zz (-9630) h.r1345)))) (add_nonneg (add_nonneg (add_nonneg (zz (-8696) h.r1346)
    (zz (7602) h.r1356)) (add_nonneg (zz (3720) h.r1456) (zz (21930) h.r2345))) (add_nonneg (add_nonneg (zz
    (8696) h.r2346) (zz (4304) h.r2356)) (add_nonneg (zz (-10724) h.r2456) (zz (7952) h.r3456))))))))) (by
    ring1)

theorem ear13NP {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < -x.d12 + x.d14 - x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t136 : 0 < x.d13 - x.d16 + x.d36 - 1)
    (t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    (w0 : 0 ≤ -x.d25 + 2)
    (w1 : 0 ≤ 2 * x.d26 - 3)
    : False := by
  exact reject (plus (pp 3498771 (unitPos x) t456)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 647576 (unitPos x).le h.a13456) (add_nonneg (nn 2934028 (unitPos x).le t125.le) (nn
    1164068 (unitPos x).le t124.le))) (add_nonneg (nn 371776 t345.le t345.le) (add_nonneg (nn 189544 t345.le
    t346.le) (nn 371776 t345.le t356.le)))) (add_nonneg (add_nonneg (nn 750864 t345.le t236.le) (add_nonneg
    (nn 1915032 t345.le h.p23.le) (nn 371776 t345.le t123.le))) (add_nonneg (nn 371776 t345.le h.a13456)
    (add_nonneg (nn 8544 t345.le h.p12.le) (nn 391780 t345.le h.p16.le))))) (add_nonneg (add_nonneg
    (add_nonneg (nn 1385551 t346.le t234.le) (add_nonneg (nn 378312 t346.le h.p56.le) (nn 1178340 t346.le
    h.p12.le))) (add_nonneg (nn 1428884 t346.le t156.le) (add_nonneg (nn 725448 t346.le t125.le) (nn 189544
    h.p34.le h.a13456)))) (add_nonneg (add_nonneg (nn 333668 h.p34.le h.p16.le) (add_nonneg (nn 1103760
    t234.le t356.le) (nn 703436 t234.le t235.le))) (add_nonneg (add_nonneg (nn 682115 t234.le h.p36.le) (nn
    682115 t234.le h.p23.le)) (add_nonneg (nn 3253055 t234.le t123.le) (nn 1385551 t234.le h.a1346))))))
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 703436 t234.le h.p26.le) (add_nonneg (nn 1385551
    t234.le h.p12.le) (nn 1867504 t234.le t125.le))) (add_nonneg (nn 703436 t134.le t256.le) (add_nonneg (nn
    1915032 t356.le h.p23.le) (nn 1617652 t356.le t123.le)))) (add_nonneg (add_nonneg (nn 1617652 t356.le
    h.a13456) (add_nonneg (nn 1617652 t356.le t456.le) (nn 1971324 t356.le h.p16.le))) (add_nonneg (nn
    172672 t356.le t126.le) (add_nonneg (nn 1385436 h.p35.le w1) (nn 189544 t235.le t236.le))))) (add_nonneg
    (add_nonneg (add_nonneg (nn 1164068 t235.le t124.le) (add_nonneg (nn 94772 t235.le w1) (nn 229404
    t135.le w1))) (add_nonneg (nn 1915032 h.p36.le h.p23.le) (add_nonneg (nn 369768 h.p36.le h.p16.le) (nn
    703436 h.p36.le t125.le)))) (add_nonneg (add_nonneg (nn 3941660 h.p36.le w0) (add_nonneg (nn 1617652
    t236.le t456.le) (nn 189544 t236.le h.p56.le))) (add_nonneg (add_nonneg (nn 703436 t236.le t124.le) (nn
    86336 t136.le w1)) (add_nonneg (nn 1915032 h.p23.le h.p23.le) (nn 1915032 h.p23.le t123.le)))))))
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 753564 h.p23.le (unitPos x).le) (add_nonneg
    (nn 753564 h.p23.le h.p56.le) (nn 753564 h.p23.le h.a13456))) (add_nonneg (nn 1369732 h.p23.le h.p56.le)
    (add_nonneg (nn 180224 h.p23.le h.p26.le) (nn 2618468 h.p23.le h.p12.le)))) (add_nonneg (add_nonneg (nn
    458808 h.p23.le t156.le) (add_nonneg (nn 837120 h.p23.le t125.le) (nn 647576 h.p23.le w0))) (add_nonneg
    (nn 1351012 h.p13.le h.a13456) (add_nonneg (nn 1170788 h.p13.le h.p56.le) (nn 1677960 t123.le
    t123.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 326948 t123.le h.a13456) (add_nonneg (nn 513892
    t123.le t456.le) (nn 2561620 t123.le h.p12.le))) (add_nonneg (nn 696716 t123.le t256.le) (add_nonneg (nn
    467352 t123.le h.p15.le) (nn 467352 t123.le t125.le)))) (add_nonneg (add_nonneg (nn 790188 t123.le w1)
    (add_nonneg (nn 4272 (unitPos x).le w1) (nn 4272 h.p16.le w1))) (add_nonneg (add_nonneg (nn 4272 h.a1346 w1)
    (nn 82064 (unitPos x).le w1)) (add_nonneg (nn 82064 h.p16.le w1) (nn 82064 h.a13456 w1)))))) (add_nonneg
    (add_nonneg (add_nonneg (add_nonneg (nn 378312 h.a1346 w0) (add_nonneg (nn 189544 h.a13456 h.p46.le) (nn
    90112 (unitPos x).le w1))) (add_nonneg (nn 90112 h.p12.le w1) (add_nonneg (nn 90112 h.a1346 w1) (nn 988796
    t456.le h.p12.le)))) (add_nonneg (add_nonneg (nn 1428884 t456.le t126.le) (add_nonneg (nn 369768
    h.p56.le t126.le) (nn 1351012 h.p12.le h.p12.le))) (add_nonneg (nn 333668 h.p45.le h.p16.le) (add_nonneg
    (nn 458808 h.p25.le h.p16.le) (zz (1867504) h.r1234))))) (add_nonneg (add_nonneg (add_nonneg (zz
    (-2245816) h.r1235) (add_nonneg (zz (-458808) h.r1236) (zz (1867504) h.r1245))) (add_nonneg (zz (458808)
    h.r1256) (add_nonneg (zz (-1164068) h.r1345) (zz (-703436) h.r1346)))) (add_nonneg (add_nonneg (zz
    (1406872) h.r1356) (add_nonneg (zz (-703436) h.r1456) (zz (2971264) h.r2345))) (add_nonneg (add_nonneg
    (zz (-1103760) h.r2346) (zz (4153216) h.r2356)) (add_nonneg (zz (-1103760) h.r2456) (zz (1807196)
    h.r3456))))))))) (by ring1)

theorem ear13NN {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < -x.d12 + x.d14 - x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    (w0 : 0 ≤ -x.d25 + 2)
    (w1 : 0 ≤ -2 * x.d26 + 3)
    : False := by
  exact reject (plus (pp 12983459 (unitPos x) t456)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 25555530 (unitPos x).le h.p56.le) (add_nonneg (nn 15700440 (unitPos x).le h.p16.le)
    (nn 613150 t345.le t345.le))) (add_nonneg (nn 315315 t345.le h.p34.le) (add_nonneg (nn 2904195 t345.le
    t234.le) (nn 613150 t345.le t235.le)))) (add_nonneg (add_nonneg (nn 10395966 t345.le h.p23.le)
    (add_nonneg (nn 238510 t345.le t123.le) (nn 3346870 t345.le (unitPos x).le))) (add_nonneg (add_nonneg (nn
    3346870 t345.le h.p12.le) (nn 3346870 t345.le h.a13456)) (add_nonneg (nn 639190 t345.le h.p56.le) (nn
    443055 t345.le h.p12.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 4104240 t345.le t156.le)
    (add_nonneg (nn 4104240 t345.le t125.le) (nn 756315 t345.le t124.le))) (add_nonneg (add_nonneg (nn
    3491090 t345.le w0) (nn 3470145 t345.le w1)) (add_nonneg (nn 920220 t346.le t156.le) (nn 1073940
    h.p34.le t356.le)))) (add_nonneg (add_nonneg (nn 315315 h.p34.le h.a13456) (add_nonneg (nn 689955
    h.p34.le h.p56.le) (nn 315315 h.p34.le h.p12.le))) (add_nonneg (add_nonneg (nn 187320 h.p34.le w1) (nn
    2520210 t234.le h.p35.le)) (add_nonneg (nn 1073940 t234.le h.p36.le) (nn 2904195 t234.le h.p23.le))))))
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 7481775 t234.le t123.le) (add_nonneg (nn 2904195
    t234.le (unitPos x).le) (nn 2904195 t234.le h.p12.le))) (add_nonneg (nn 2904195 t234.le h.a13456)
    (add_nonneg (nn 3252795 t234.le h.p26.le) (nn 1737855 t234.le h.p12.le)))) (add_nonneg (add_nonneg (nn
    2839725 t234.le t126.le) (add_nonneg (nn 1830255 t234.le t156.le) (nn 4675860 t134.le t356.le)))
    (add_nonneg (add_nonneg (nn 1830255 t134.le w0) (nn 9205476 t356.le h.p23.le)) (add_nonneg (nn 7784220
    t356.le h.a13456) (nn 920220 t356.le t456.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 4130280
    t356.le h.p56.le) (add_nonneg (nn 5357940 t356.le h.p12.le) (nn 13707540 t356.le h.p16.le))) (add_nonneg
    (add_nonneg (nn 1448580 h.p35.le t456.le) (nn 1949115 t235.le h.p23.le)) (add_nonneg (nn 2681700 t135.le
    t456.le) (nn 12787320 h.p36.le h.p16.le)))) (add_nonneg (add_nonneg (nn 12787320 h.p36.le t125.le)
    (add_nonneg (nn 22409310 h.p36.le w0) (nn 8131536 t236.le h.p23.le))) (add_nonneg (add_nonneg (nn
    3108360 t236.le h.a13456) (nn 1294860 t236.le t456.le)) (add_nonneg (nn 374640 t236.le h.p46.le) (nn
    4104240 t236.le t125.le))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 5018580
    t236.le t124.le) (add_nonneg (nn 1422540 t236.le w0) (nn 9390696 h.p23.le t123.le))) (add_nonneg (nn
    9706011 h.p23.le h.a13456) (add_nonneg (nn 23099265 h.p23.le h.p56.le) (nn 11308311 h.p23.le
    h.p12.le)))) (add_nonneg (add_nonneg (nn 11185020 h.p23.le h.p16.le) (add_nonneg (nn 1949115 h.p23.le
    t125.le) (nn 315315 h.p23.le t124.le))) (add_nonneg (add_nonneg (nn 5895477 h.p23.le w1) (nn 3887625
    t123.le t123.le)) (add_nonneg (nn 6621345 t123.le h.a13456) (nn 7012740 t123.le t456.le))))) (add_nonneg
    (add_nonneg (add_nonneg (nn 12379605 t123.le h.p56.le) (add_nonneg (nn 8486940 t123.le h.p12.le) (nn
    2681700 t123.le t125.le))) (add_nonneg (add_nonneg (nn 756315 t123.le t124.le) (nn 6914985 t123.le w1))
    (add_nonneg (nn 2681700 (unitPos x).le t125.le) (nn 2681700 h.p16.le t125.le)))) (add_nonneg (add_nonneg (nn
    2681700 h.a13456 t125.le) (add_nonneg (nn 2733720 h.a13456 (unitPos x).le) (nn 2733720 h.a13456 h.p12.le)))
    (add_nonneg (add_nonneg (nn 2733720 h.a13456 h.a13456) (nn 4599315 h.a13456 h.p12.le)) (add_nonneg (nn
    756315 h.a13456 t124.le) (nn 3371655 h.a13456 w0)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (nn 2103285 h.a13456 w1) (add_nonneg (nn 920220 t456.le t126.le) (nn 3371655 h.p56.le h.p12.le)))
    (add_nonneg (add_nonneg (nn 12787320 h.p56.le t126.le) (nn 1830255 h.p56.le t124.le)) (add_nonneg (nn
    689955 h.p56.le w0) (nn 9863805 h.p56.le w1)))) (add_nonneg (add_nonneg (nn 4599315 h.p12.le h.p12.le)
    (add_nonneg (nn 756315 h.p12.le t124.le) (nn 9249975 h.p12.le w1))) (add_nonneg (add_nonneg (nn 689955
    h.p45.le w0) (nn 1422540 h.p16.le t245.le)) (add_nonneg (nn 2681700 t126.le t125.le) (nn 536970 t124.le
    w1))))) (add_nonneg (add_nonneg (add_nonneg (zz (4577580) h.r1234) (add_nonneg (zz (-1541400) h.r1235)
    (zz (6515040) h.r1236))) (add_nonneg (add_nonneg (zz (-1830255) h.r1245) (zz (6092520) h.r1246))
    (add_nonneg (zz (-1422540) h.r1256) (zz (5432175) h.r1345)))) (add_nonneg (add_nonneg (zz (-9694440)
    h.r1346) (add_nonneg (zz (17811780) h.r1356) (zz (-3601920) h.r1456))) (add_nonneg (add_nonneg (zz
    (-1140300) h.r2345) (zz (6092520) h.r2346)) (add_nonneg (zz (6940290) h.r2356) (zz (5050500)
    h.r3456))))))))) (by ring1)

theorem leaf13 {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < -x.d12 + x.d14 - x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (_t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t136 : 0 < x.d13 - x.d16 + x.d36 - 1)
    (_t146 : 0 < x.d14 - x.d16 + x.d46 - 1)
    (t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    : False := by
  rcases le_total 0 (x.d25 - 2) with w0|hz
  · exact ear13P h t123 t234 t345 t456 t124 t235 t346 t356 t125 t236 t246 t256 t126 w0
  · have w0 : 0 ≤ -x.d25 + 2 := by linarith only [hz]
    rcases le_total 0 (2 * x.d26 - 3) with w1|hz
    · exact ear13NP h t123 t234 t345 t456 t124 t134 t235 t346 t356 t125 t135 t236 t256 t126 t136 t156 w0 w1
    · have w1 : 0 ≤ -2 * x.d26 + 3 := by linarith only [hz]
      exact ear13NN h t123 t234 t345 t456 t124 t134 t235 t245 t346 t356 t125 t135 t236 t126 t156 w0 w1

theorem ear14P {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < -x.d12 + x.d14 - x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t125 : 0 < -x.d12 + x.d15 - x.d25 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (w0 : 0 ≤ x.d23 - x.d25 + x.d35 - 2)
    : False := by
  exact reject (plus (pp 2711 (unitPos x) t456)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (nn 30130 (unitPos x).le h.a13456) (add_nonneg (nn 63732 (unitPos x).le t345.le) (nn 34390
    (unitPos x).le t125.le))) (add_nonneg (nn 49842 (unitPos x).le t126.le) (add_nonneg (nn 7004 h.p56.le h.p56.le)
    (nn 948 h.p56.le h.p46.le)))) (add_nonneg (add_nonneg (nn 4348 h.p56.le h.p36.le) (add_nonneg (nn 16163
    h.p56.le h.p26.le) (nn 5282 h.p56.le h.p45.le))) (add_nonneg (nn 1722 h.p56.le h.p25.le) (add_nonneg (nn
    1926 h.p56.le h.p34.le) (nn 4304 h.p56.le h.p24.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 23968
    h.p56.le h.p23.le) (add_nonneg (nn 7004 h.p56.le h.a13456) (nn 1868 h.p56.le t345.le))) (add_nonneg (nn
    2772 h.p56.le t134.le) (add_nonneg (nn 146 h.p56.le t125.le) (nn 1722 h.p56.le w0)))) (add_nonneg
    (add_nonneg (nn 948 h.p46.le h.p23.le) (add_nonneg (nn 948 h.p46.le h.a13456) (nn 1532 h.p46.le
    t345.le))) (add_nonneg (add_nonneg (nn 11906 h.p46.le w0) (nn 4348 h.p36.le h.a13456)) (add_nonneg (nn
    5296 h.p36.le t345.le) (nn 5296 h.p36.le t123.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (nn 9630 h.p36.le t125.le) (add_nonneg (nn 5296 h.p36.le w0) (nn 7004 h.p26.le h.p45.le))) (add_nonneg
    (nn 21459 h.p26.le h.p35.le) (add_nonneg (nn 7004 h.p26.le h.p34.le) (nn 16163 h.p26.le h.p23.le))))
    (add_nonneg (add_nonneg (nn 38837 h.p26.le h.p12.le) (add_nonneg (nn 16163 h.p26.le h.a1356) (nn 43959
    h.p26.le t123.le))) (add_nonneg (add_nonneg (nn 11468 h.p26.le t124.le) (nn 10958 h.p45.le h.p23.le))
    (add_nonneg (nn 730 h.p45.le h.a13456) (nn 584 h.p45.le t456.le))))) (add_nonneg (add_nonneg (add_nonneg
    (nn 438 h.p45.le t123.le) (add_nonneg (nn 3720 h.p45.le t126.le) (nn 6420 h.p35.le t456.le)))
    (add_nonneg (nn 5910 h.p35.le t126.le) (add_nonneg (nn 6736 h.p25.le h.p23.le) (nn 6274 h.p25.le
    h.a13456)))) (add_nonneg (add_nonneg (nn 146 h.p25.le t345.le) (add_nonneg (nn 10374 h.p25.le t134.le)
    (nn 146 h.p25.le t125.le))) (add_nonneg (add_nonneg (nn 584 h.p34.le t456.le) (nn 948 h.p34.le t126.le))
    (add_nonneg (nn 11906 h.p24.le h.p23.le) (nn 1678 h.p24.le h.a13456))))))) (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (add_nonneg (nn 1532 h.p24.le t345.le) (add_nonneg (nn 7952 h.p24.le t356.le)
    (nn 7602 h.p24.le t125.le))) (add_nonneg (nn 11468 h.p24.le t126.le) (add_nonneg (nn 6342 h.p23.le
    h.p12.le) (nn 316 h.p23.le h.a1356)))) (add_nonneg (add_nonneg (nn 11322 h.p23.le t345.le) (add_nonneg
    (nn 11638 h.p23.le t123.le) (nn 438 h.p23.le t124.le))) (add_nonneg (add_nonneg (nn 1444 h.p23.le
    t125.le) (nn 11206 h.p23.le t126.le)) (add_nonneg (nn 10374 h.p13.le h.a13456) (nn 146 h.p13.le
    t125.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 11638 h.p13.le w0) (add_nonneg (nn 10374 h.p12.le
    h.p12.le) (nn 7748 h.p12.le t456.le))) (add_nonneg (nn 10958 h.p12.le t345.le) (add_nonneg (nn 29590
    h.p12.le t123.le) (nn 2456 h.p12.le w0)))) (add_nonneg (add_nonneg (nn 146 h.a1356 t125.le) (add_nonneg
    (nn 4902 h.a1246 w0) (nn 8696 h.a13456 t123.le))) (add_nonneg (add_nonneg (nn 146 h.a13456 t134.le) (nn
    146 h.a13456 t124.le)) (add_nonneg (nn 6274 h.a123456 w0) (nn 146 t345.le t345.le)))))) (add_nonneg
    (add_nonneg (add_nonneg (add_nonneg (nn 19216 t345.le t123.le) (add_nonneg (nn 146 t345.le t135.le) (nn
    5472 t234.le w0))) (add_nonneg (nn 19216 t123.le t123.le) (add_nonneg (nn 6776 t123.le w0) (nn 948
    t356.le t134.le)))) (add_nonneg (add_nonneg (nn 146 t245.le t125.le) (add_nonneg (nn 16590 t235.le
    t126.le) (nn 1094 t124.le w0))) (add_nonneg (add_nonneg (nn 3720 t246.le t125.le) (nn 12870 t236.le
    t125.le)) (add_nonneg (zz (1532) h.r1234) (zz (14314) h.r1235))))) (add_nonneg (add_nonneg (add_nonneg
    (zz (-27796) h.r1236) (add_nonneg (zz (11468) h.r1245) (zz (-11468) h.r1246))) (add_nonneg (zz (16590)
    h.r1256) (add_nonneg (zz (-146) h.r1345) (zz (-948) h.r1346)))) (add_nonneg (add_nonneg (zz (-22500)
    h.r1356) (add_nonneg (zz (-3720) h.r1456) (zz (5048) h.r2345))) (add_nonneg (add_nonneg (zz (7952)
    h.r2346) (zz (27796) h.r2356)) (add_nonneg (zz (10724) h.r2456) (zz (948) h.r3456))))))))) (by ring1)

theorem ear14NP {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < -x.d12 + x.d14 - x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t125 : 0 < -x.d12 + x.d15 - x.d25 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (w0 : 0 ≤ -x.d23 + x.d25 - x.d35 + 2)
    (w1 : 0 ≤ 2 * x.d23 - 2 * x.d24 + 2 * x.d34 - 3)
    : False := by
  exact reject (plus (pp 3498771 (unitPos x) t456)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 647576 (unitPos x).le h.a13456) (nn 2934028 (unitPos x).le t125.le)) (add_nonneg (nn
    1164068 (unitPos x).le t126.le) (add_nonneg (nn 371776 h.p56.le h.p56.le) (nn 189544 h.p56.le h.p46.le))))
    (add_nonneg (add_nonneg (nn 371776 h.p56.le h.p45.le) (nn 750864 h.p56.le h.p24.le)) (add_nonneg (nn
    1915032 h.p56.le h.p23.le) (add_nonneg (nn 371776 h.p56.le h.p12.le) (nn 371776 h.p56.le h.a13456)))))
    (add_nonneg (add_nonneg (add_nonneg (nn 8544 h.p56.le t123.le) (nn 391780 h.p56.le t134.le)) (add_nonneg
    (nn 1385551 h.p46.le h.p26.le) (add_nonneg (nn 378312 h.p46.le t345.le) (nn 1178340 h.p46.le t123.le))))
    (add_nonneg (add_nonneg (nn 1428884 h.p46.le t145.le) (add_nonneg (nn 725448 h.p46.le t125.le) (nn
    189544 h.p36.le h.a13456))) (add_nonneg (nn 333668 h.p36.le t134.le) (add_nonneg (nn 1103760 h.p26.le
    h.p45.le) (nn 703436 h.p26.le h.p25.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 682115
    h.p26.le h.p34.le) (nn 682115 h.p26.le h.p23.le)) (add_nonneg (nn 3253055 h.p26.le h.p12.le) (add_nonneg
    (nn 1385551 h.p26.le h.a1346) (nn 703436 h.p26.le t234.le)))) (add_nonneg (add_nonneg (nn 1385551
    h.p26.le t123.le) (nn 1867504 h.p26.le t125.le)) (add_nonneg (nn 703436 h.p16.le t245.le) (add_nonneg
    (nn 1915032 h.p45.le h.p23.le) (nn 1617652 h.p45.le h.p12.le))))) (add_nonneg (add_nonneg (add_nonneg
    (nn 1617652 h.p45.le h.a13456) (nn 1617652 h.p45.le t456.le)) (add_nonneg (nn 1971324 h.p45.le t134.le)
    (add_nonneg (nn 172672 h.p45.le t124.le) (nn 1385436 h.p35.le w1)))) (add_nonneg (add_nonneg (nn 189544
    h.p25.le h.p24.le) (add_nonneg (nn 1164068 h.p25.le t126.le) (nn 94772 h.p25.le w1))) (add_nonneg (nn
    229404 h.p15.le w1) (add_nonneg (nn 1915032 h.p34.le h.p23.le) (nn 369768 h.p34.le t134.le)))))))
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 703436 h.p34.le t125.le) (nn 3941660
    h.p34.le w0)) (add_nonneg (nn 1617652 h.p24.le t456.le) (add_nonneg (nn 189544 h.p24.le t345.le) (nn
    703436 h.p24.le t126.le)))) (add_nonneg (add_nonneg (nn 86336 h.p14.le w1) (nn 1915032 h.p23.le
    h.p23.le)) (add_nonneg (nn 1915032 h.p23.le h.p12.le) (add_nonneg (nn 753564 h.p23.le h.a1356) (nn
    1369732 h.p23.le t345.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 180224 h.p23.le t234.le) (nn
    2618468 h.p23.le t123.le)) (add_nonneg (nn 458808 h.p23.le t145.le) (add_nonneg (nn 837120 h.p23.le
    t125.le) (nn 647576 h.p23.le w0)))) (add_nonneg (add_nonneg (nn 1351012 h.p13.le h.a13456) (add_nonneg
    (nn 1170788 h.p13.le t345.le) (nn 1677960 h.p12.le h.p12.le))) (add_nonneg (nn 326948 h.p12.le h.a13456)
    (add_nonneg (nn 513892 h.p12.le t456.le) (nn 2561620 h.p12.le t123.le)))))) (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 696716 h.p12.le t245.le) (nn 467352 h.p12.le t135.le)) (add_nonneg (nn
    467352 h.p12.le t125.le) (add_nonneg (nn 790188 h.p12.le w1) (nn 4272 h.a146 w1)))) (add_nonneg
    (add_nonneg (nn 82064 h.a1456 w1) (add_nonneg (nn 378312 h.a1346 w0) (nn 189544 h.a13456 t346.le)))
    (add_nonneg (nn 90112 h.a12346 w1) (add_nonneg (nn 988796 t456.le t123.le) (nn 1428884 t456.le
    t124.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 369768 t345.le t124.le) (nn 1351012 t123.le
    t123.le)) (add_nonneg (nn 333668 t356.le t134.le) (add_nonneg (nn 458808 t235.le t134.le) (zz (837120)
    h.r1235)))) (add_nonneg (add_nonneg (zz (-458808) h.r1245) (add_nonneg (zz (-1867504) h.r1256) (zz
    (1162244) h.r1345))) (add_nonneg (zz (703436) h.r1456) (add_nonneg (zz (2590648) h.r2345) (zz (1103760)
    h.r2456))))))))) (by ring1)

theorem ear14NN {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < -x.d12 + x.d14 - x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t125 : 0 < -x.d12 + x.d15 - x.d25 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (w0 : 0 ≤ -x.d23 + x.d25 - x.d35 + 2)
    (w1 : 0 ≤ -2 * x.d23 + 2 * x.d24 - 2 * x.d34 + 3)
    : False := by
  exact reject (plus (pp 12983459 (unitPos x) t456)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 25555530 (unitPos x).le t345.le) (add_nonneg (nn 15700440 (unitPos x).le t134.le)
    (nn 613150 h.p56.le h.p56.le))) (add_nonneg (nn 315315 h.p56.le h.p36.le) (add_nonneg (nn 2904195
    h.p56.le h.p26.le) (nn 613150 h.p56.le h.p25.le)))) (add_nonneg (add_nonneg (nn 10395966 h.p56.le
    h.p23.le) (add_nonneg (nn 238510 h.p56.le h.p12.le) (nn 3346870 h.p56.le h.a123456))) (add_nonneg (nn
    639190 h.p56.le t345.le) (add_nonneg (nn 443055 h.p56.le t123.le) (nn 4104240 h.p56.le t145.le)))))
    (add_nonneg (add_nonneg (add_nonneg (nn 4104240 h.p56.le t125.le) (add_nonneg (nn 756315 h.p56.le
    t126.le) (nn 3491090 h.p56.le w0))) (add_nonneg (nn 3470145 h.p56.le w1) (add_nonneg (nn 920220 h.p46.le
    t145.le) (nn 1073940 h.p36.le h.p45.le)))) (add_nonneg (add_nonneg (nn 315315 h.p36.le h.a13456)
    (add_nonneg (nn 689955 h.p36.le t345.le) (nn 315315 h.p36.le t123.le))) (add_nonneg (nn 187320 h.p36.le
    w1) (add_nonneg (nn 2520210 h.p26.le h.p35.le) (nn 1073940 h.p26.le h.p34.le)))))) (add_nonneg
    (add_nonneg (add_nonneg (add_nonneg (nn 2904195 h.p26.le h.p23.le) (add_nonneg (nn 7481775 h.p26.le
    h.p12.le) (nn 2904195 h.p26.le h.a123456))) (add_nonneg (nn 3252795 h.p26.le t234.le) (add_nonneg (nn
    1737855 h.p26.le t123.le) (nn 2839725 h.p26.le t124.le)))) (add_nonneg (add_nonneg (nn 1830255 h.p26.le
    t145.le) (add_nonneg (nn 4675860 h.p16.le h.p45.le) (nn 1830255 h.p16.le w0))) (add_nonneg (nn 9205476
    h.p45.le h.p23.le) (add_nonneg (nn 7784220 h.p45.le h.a13456) (nn 920220 h.p45.le t456.le)))))
    (add_nonneg (add_nonneg (add_nonneg (nn 4130280 h.p45.le t345.le) (add_nonneg (nn 5357940 h.p45.le
    t123.le) (nn 13707540 h.p45.le t134.le))) (add_nonneg (nn 1448580 h.p35.le t456.le) (add_nonneg (nn
    1949115 h.p25.le h.p23.le) (nn 2681700 h.p15.le t456.le)))) (add_nonneg (add_nonneg (nn 12787320
    h.p34.le t134.le) (add_nonneg (nn 12787320 h.p34.le t125.le) (nn 22409310 h.p34.le w0))) (add_nonneg
    (add_nonneg (nn 8131536 h.p24.le h.p23.le) (nn 3108360 h.p24.le h.a13456)) (add_nonneg (nn 1294860
    h.p24.le t456.le) (nn 374640 h.p24.le t346.le))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (nn 4104240 h.p24.le t125.le) (add_nonneg (nn 5018580 h.p24.le t126.le) (nn 1422540 h.p24.le
    w0))) (add_nonneg (nn 9390696 h.p23.le h.p12.le) (add_nonneg (nn 9706011 h.p23.le h.a13456) (nn 23099265
    h.p23.le t345.le)))) (add_nonneg (add_nonneg (nn 11308311 h.p23.le t123.le) (add_nonneg (nn 11185020
    h.p23.le t134.le) (nn 1949115 h.p23.le t125.le))) (add_nonneg (nn 315315 h.p23.le t126.le) (add_nonneg
    (nn 5895477 h.p23.le w1) (nn 3887625 h.p12.le h.p12.le))))) (add_nonneg (add_nonneg (add_nonneg (nn
    6621345 h.p12.le h.a13456) (add_nonneg (nn 7012740 h.p12.le t456.le) (nn 12379605 h.p12.le t345.le)))
    (add_nonneg (nn 8486940 h.p12.le t123.le) (add_nonneg (nn 2681700 h.p12.le t125.le) (nn 756315 h.p12.le
    t126.le)))) (add_nonneg (add_nonneg (nn 6914985 h.p12.le w1) (add_nonneg (nn 2681700 h.a1456 t125.le)
    (nn 2733720 h.a13456 h.a123456))) (add_nonneg (nn 4599315 h.a13456 t123.le) (add_nonneg (nn 756315
    h.a13456 t126.le) (nn 3371655 h.a13456 w0)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn
    2103285 h.a13456 w1) (add_nonneg (nn 920220 t456.le t124.le) (nn 3371655 t345.le t123.le))) (add_nonneg
    (nn 12787320 t345.le t124.le) (add_nonneg (nn 1830255 t345.le t126.le) (nn 689955 t345.le w0))))
    (add_nonneg (add_nonneg (nn 9863805 t345.le w1) (add_nonneg (nn 4599315 t123.le t123.le) (nn 756315
    t123.le t126.le))) (add_nonneg (nn 9249975 t123.le w1) (add_nonneg (nn 689955 t356.le w0) (nn 1422540
    t134.le t256.le))))) (add_nonneg (add_nonneg (add_nonneg (nn 2681700 t124.le t125.le) (add_nonneg (nn
    536970 t126.le w1) (zz (-11185020) h.r1234))) (add_nonneg (zz (1949115) h.r1235) (add_nonneg (zz
    (-315315) h.r1236) (zz (1422540) h.r1245)))) (add_nonneg (add_nonneg (zz (-6092520) h.r1246) (add_nonneg
    (zz (1830255) h.r1256) (zz (12787320) h.r1345))) (add_nonneg (add_nonneg (zz (3601920) h.r1456) (zz
    (8362830) h.r2345)) (add_nonneg (zz (689955) h.r2356) (zz (1448580) h.r3456))))))))) (by ring1)

theorem leaf14 {x : Data F} (h : Feasible x)
    (t123 : 0 < -x.d12 + x.d13 - x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < -x.d12 + x.d14 - x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t125 : 0 < -x.d12 + x.d15 - x.d25 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (_t136 : 0 < x.d13 - x.d16 + x.d36 - 1)
    (_t146 : 0 < x.d14 - x.d16 + x.d46 - 1)
    (_t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    : False := by
  rcases le_total 0 (x.d23 - x.d25 + x.d35 - 2) with w0|hz
  · exact ear14P h t123 t234 t345 t456 t124 t134 t235 t245 t356 t125 t135 t236 t246 t126 w0
  · have w0 : 0 ≤ -x.d23 + x.d25 - x.d35 + 2 := by linarith only [hz]
    rcases le_total 0 (2 * x.d23 - 2 * x.d24 + 2 * x.d34 - 3) with w1|hz
    · exact ear14NP h t123 t234 t345 t456 t124 t134 t235 t245 t346 t356 t125 t135 t145 t126 w0 w1
    · have w1 : 0 ≤ -2 * x.d23 + 2 * x.d24 - 2 * x.d34 + 3 := by linarith only [hz]
      exact ear14NN h t123 t234 t345 t456 t124 t134 t346 t356 t125 t145 t256 t126 w0 w1

end Soifer.Fan
