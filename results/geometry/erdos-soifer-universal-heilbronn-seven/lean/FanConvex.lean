import Mathlib.Data.Finset.Max
import FanData
noncomputable section
namespace Soifer.Fan
variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

/- In convex cyclic order choose a maximum in the dihedral orbit of
[013] - [356], where [ijk] is the scaled (positive) area and 0 is the
initial vertex. This gives weak linear inequalities even in a tie. -/

theorem rot0 {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t136 : 0 < x.d13 - x.d16 + x.d36 - 1)
    (t146 : 0 < x.d14 - x.d16 + x.d46 - 1)
    (t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    (w0 : 0 ≤ -x.d12 + x.d13 + x.d14 - x.d24 - x.d35 + x.d36 + x.d46 - x.d56)
    (w1 : 0 ≤ x.d13 + x.d15 - x.d23 + x.d25 - 2 * x.d35 + x.d36 - x.d56)
    (w3 : 0 ≤ x.d13 + x.d23 - x.d35 + x.d36 - x.d45 - x.d56)
    (w4 : 0 ≤ 2 * x.d13 - x.d14 - x.d15 + x.d16 + x.d34 - x.d35 + x.d36 - 2 * x.d56)
    (w6 : 0 ≤ x.d13 - x.d23 - x.d35 + x.d36 + x.d45 - x.d56)
    (w7 : 0 ≤ x.d14 + x.d15 - x.d16 - x.d34 - x.d35 + x.d36)
    (w8 : 0 ≤ x.d13 - x.d24 + x.d25 + x.d26 - x.d35 + x.d36 - x.d45 - x.d56)
    (w9 : 0 ≤ 2 * x.d13 - 2 * x.d35 + 2 * x.d36 - 2 * x.d56)
    (w10 : 0 ≤ x.d12 + x.d13 - x.d14 + x.d24 - x.d35 + x.d36 - x.d46 - x.d56)
    (w11 : 0 ≤ x.d13 - x.d15 + x.d23 - x.d25 + x.d36 - x.d56)
    (w12 : 0 ≤ -x.d12 + x.d13 + x.d16 - x.d26 + x.d34 - x.d35 + x.d46 - x.d56)
    : False := by
  exact reject (plus (pp 1180704471 (unitPos x) h.p56)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 1074625488 (unitPos x).le h.a123456) (add_nonneg (nn 1025988264 (unitPos x).le
    t234.le) (nn 1023251094 (unitPos x).le t345.le))) (add_nonneg (add_nonneg (nn 2446050912 (unitPos x).le t456.le)
    (nn 210524942 h.p12.le h.p16.le)) (add_nonneg (nn 125552800 h.p12.le h.p35.le) (nn 20616648 h.p12.le
    h.p36.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 397616200 h.p12.le h.p56.le) (nn 349774032 h.p12.le
    h.a123456)) (add_nonneg (nn 189225280 h.p12.le t234.le) (nn 263601130 h.p12.le t345.le))) (add_nonneg
    (add_nonneg (nn 69041968 h.p12.le t134.le) (nn 213994136 h.p12.le t256.le)) (add_nonneg (nn 232028728
    h.p12.le t156.le) (nn 22923280 h.p12.le w1))))) (add_nonneg (add_nonneg (add_nonneg (nn 210505840
    h.p13.le t123.le) (add_nonneg (nn 83052064 h.p13.le t234.le) (nn 171650224 h.p14.le t456.le)))
    (add_nonneg (add_nonneg (nn 101470814 h.p16.le h.p16.le) (nn 148722606 h.p16.le h.p23.le)) (add_nonneg
    (nn 8109728 h.p16.le h.p25.le) (nn 377769512 h.p16.le h.p35.le)))) (add_nonneg (add_nonneg (add_nonneg
    (nn 182117688 h.p16.le h.p45.le) (nn 283771638 h.p16.le h.a123456)) (add_nonneg (nn 66843282 h.p16.le
    t123.le) (nn 171650224 h.p16.le t124.le))) (add_nonneg (add_nonneg (nn 93361086 h.p16.le t346.le) (nn
    212892144 h.p16.le t356.le)) (add_nonneg (nn 171650224 h.p16.le t125.le) (nn 101470814 h.p16.le
    t236.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 8109728 h.p16.le t246.le) (add_nonneg
    (nn 70179410 h.p16.le w12) (nn 276040408 h.p23.le h.a123456))) (add_nonneg (add_nonneg (nn 189225280
    h.p23.le t234.le) (nn 167915089 h.p23.le t345.le)) (add_nonneg (nn 453276888 h.p24.le h.p56.le) (nn
    59820688 h.p25.le h.a123456)))) (add_nonneg (add_nonneg (add_nonneg (nn 102783984 h.p25.le t123.le) (nn
    284459433 h.p25.le t345.le)) (add_nonneg (nn 250590560 h.p25.le t456.le) (nn 100047352 h.p26.le
    h.p56.le))) (add_nonneg (add_nonneg (nn 8109728 h.p26.le w4) (nn 352855256 h.p34.le h.a123456))
    (add_nonneg (nn 515246720 h.p34.le t123.le) (nn 46282895 h.p34.le t234.le))))) (add_nonneg (add_nonneg
    (add_nonneg (nn 139627408 h.p34.le t456.le) (add_nonneg (nn 40920080 h.p34.le t124.le) (nn 272698280
    h.p34.le t346.le))) (add_nonneg (add_nonneg (nn 119091616 h.p34.le w1) (nn 311960664 h.p35.le h.p56.le))
    (add_nonneg (nn 392080681 h.p35.le t234.le) (nn 67266704 h.p35.le w8)))) (add_nonneg (add_nonneg
    (add_nonneg (nn 227793736 h.p36.le t123.le) (nn 822465256 h.p36.le t456.le)) (add_nonneg (nn 214853560
    h.p36.le w4) (nn 118050928 h.p36.le w6))) (add_nonneg (add_nonneg (nn 22739208 h.p36.le w8) (nn 1982928
    h.p45.le h.a123456)) (add_nonneg (nn 5362815 h.p45.le t234.le) (nn 1982928 h.p45.le t456.le)))))))
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 226625208 h.p46.le h.a123456)
    (add_nonneg (nn 87212072 h.p46.le t123.le) (nn 156186432 h.p46.le t345.le))) (add_nonneg (add_nonneg (nn
    325133976 h.p56.le h.p56.le) (nn 67855656 h.p56.le h.a123456)) (add_nonneg (nn 367442344 h.p56.le
    t234.le) (nn 600533680 h.p56.le t345.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 492570056 h.p56.le
    t346.le) (nn 231556112 h.p56.le t356.le)) (add_nonneg (nn 54093392 h.p56.le t125.le) (nn 356009032
    h.p56.le t146.le))) (add_nonneg (add_nonneg (nn 223744104 h.p56.le w11) (nn 70223642 h.a12356 t345.le))
    (add_nonneg (nn 147572088 h.a123456 t123.le) (nn 56973392 h.a123456 t256.le))))) (add_nonneg (add_nonneg
    (add_nonneg (nn 162483304 h.a123456 t136.le) (add_nonneg (nn 18786960 h.a123456 w4) (nn 7760448
    h.a123456 w9))) (add_nonneg (add_nonneg (nn 28861152 h.a123456 w10) (nn 369215888 t123.le t123.le))
    (add_nonneg (nn 412651504 t123.le t245.le) (nn 59723528 t123.le t126.le)))) (add_nonneg (add_nonneg
    (add_nonneg (nn 290311936 t123.le t146.le) (nn 97297216 t123.le w8)) (add_nonneg (nn 165052892 t123.le
    w9) (nn 102088744 t123.le w11))) (add_nonneg (add_nonneg (nn 796410472 t234.le t356.le) (nn 194535712
    t234.le t125.le)) (add_nonneg (nn 224311265 t345.le t134.le) (nn 431856481 t345.le t236.le))))))
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 34223967 t345.le t246.le) (add_nonneg (nn 45933009
    t345.le t146.le) (nn 4622425 t345.le t156.le))) (add_nonneg (add_nonneg (nn 361632839 t345.le w1) (nn
    542971336 t456.le t235.le)) (add_nonneg (nn 69894448 t456.le t356.le) (nn 107204728 t456.le t135.le))))
    (add_nonneg (add_nonneg (add_nonneg (nn 97267856 t124.le t125.le) (nn 264166520 t356.le w1)) (add_nonneg
    (nn 466582528 t356.le w10) (nn 177397712 t126.le w6))) (add_nonneg (add_nonneg (nn 87504744 w0 w11) (nn
    9763112 w1 w10)) (add_nonneg (nn 40920080 w3 w7) (nn 36596424 w3 w12))))) (add_nonneg (add_nonneg
    (add_nonneg (nn 236917416 w6 w11) (add_nonneg (nn 171650224 w7 w12) (zz (476147984) h.r1234)))
    (add_nonneg (add_nonneg (zz (194535712) h.r1245) (zz (179759952) h.r1246)) (add_nonneg (zz (179759952)
    h.r1256) (zz (481248352) h.r1345)))) (add_nonneg (add_nonneg (add_nonneg (zz (-370390680) h.r1346) (zz
    (752759048) h.r1356)) (add_nonneg (zz (-181587096) h.r1456) (zz (842925520) h.r2345))) (add_nonneg
    (add_nonneg (zz (-229347104) h.r2346) (zz (556086360) h.r2356)) (add_nonneg (zz (-195112920) h.r2456)
    (zz (1611716872) h.r3456))))))))) (by ring1)

theorem rot1 {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t136 : 0 < x.d13 - x.d16 + x.d36 - 1)
    (t146 : 0 < x.d14 - x.d16 + x.d46 - 1)
    (t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    (w0 : 0 ≤ x.d12 - x.d14 + x.d15 - x.d23 + x.d24 + x.d25 - x.d35 - x.d46)
    (w1 : 0 ≤ 2 * x.d12 - x.d14 - x.d16 + x.d24 + x.d26 - x.d34 + x.d36 - 2 * x.d46)
    (w3 : 0 ≤ x.d12 + x.d13 - 2 * x.d14 - x.d15 + x.d16 + x.d24 + x.d34 - x.d46 - x.d56)
    (w4 : 0 ≤ x.d12 - x.d14 + 2 * x.d24 - x.d25 - x.d26 + x.d45 - x.d46)
    (w6 : 0 ≤ x.d12 - x.d13 + x.d15 - x.d16 + x.d24 - x.d34 - x.d46 + x.d56)
    (w7 : 0 ≤ x.d12 - x.d14 + x.d25 + x.d26 - x.d45 - x.d46)
    (w8 : 0 ≤ x.d12 + x.d13 - x.d14 + x.d24 - x.d35 + x.d36 - x.d46 - x.d56)
    (w9 : 0 ≤ 2 * x.d12 - 2 * x.d14 + 2 * x.d24 - 2 * x.d46)
    (w10 : 0 ≤ x.d12 - x.d14 - x.d15 + x.d23 + x.d24 - x.d25 + x.d35 - x.d46)
    (w11 : 0 ≤ -x.d14 + x.d16 + x.d24 - x.d26 + x.d34 - x.d36)
    (w12 : 0 ≤ x.d12 - x.d14 - x.d23 + x.d24 + x.d45 - x.d46)
    : False := by
  exact reject (plus (pp 1180704471 (unitPos x) h.p16)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 1074625488 (unitPos x).le h.a123456) (add_nonneg (nn 1025988264 (unitPos x).le
    t345.le) (nn 1023251094 (unitPos x).le t456.le))) (add_nonneg (add_nonneg (nn 2446050912 (unitPos x).le
    h.p56.le) (nn 210524942 t123.le h.p12.le)) (add_nonneg (nn 125552800 t123.le t146.le) (nn 20616648
    t123.le h.p14.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 397616200 t123.le h.p16.le) (nn 349774032
    t123.le h.a123456)) (add_nonneg (nn 189225280 t123.le t345.le) (nn 263601130 t123.le t456.le)))
    (add_nonneg (add_nonneg (nn 69041968 t123.le t245.le) (nn 213994136 t123.le h.p36.le)) (add_nonneg (nn
    232028728 t123.le h.p26.le) (nn 22923280 t123.le w1))))) (add_nonneg (add_nonneg (add_nonneg (nn
    210505840 t124.le t234.le) (add_nonneg (nn 83052064 t124.le t345.le) (nn 171650224 t125.le h.p56.le)))
    (add_nonneg (add_nonneg (nn 101470814 h.p12.le h.p12.le) (nn 148722606 h.p12.le t134.le)) (add_nonneg
    (nn 8109728 h.p12.le t136.le) (nn 377769512 h.p12.le t146.le)))) (add_nonneg (add_nonneg (add_nonneg (nn
    182117688 h.p12.le t156.le) (nn 283771638 h.p12.le h.a123456)) (add_nonneg (nn 66843282 h.p12.le
    t234.le) (nn 171650224 h.p12.le t235.le))) (add_nonneg (add_nonneg (nn 93361086 h.p12.le h.p45.le) (nn
    212892144 h.p12.le h.p46.le)) (add_nonneg (nn 171650224 h.p12.le t236.le) (nn 101470814 h.p12.le
    h.p34.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 8109728 h.p12.le h.p35.le)
    (add_nonneg (nn 70179410 h.p12.le w12) (nn 276040408 t134.le h.a123456))) (add_nonneg (add_nonneg (nn
    189225280 t134.le t345.le) (nn 167915089 t134.le t456.le)) (add_nonneg (nn 453276888 t135.le h.p16.le)
    (nn 59820688 t136.le h.a123456)))) (add_nonneg (add_nonneg (add_nonneg (nn 102783984 t136.le t234.le)
    (nn 284459433 t136.le t456.le)) (add_nonneg (nn 250590560 t136.le h.p56.le) (nn 100047352 h.p13.le
    h.p16.le))) (add_nonneg (add_nonneg (nn 8109728 h.p13.le w4) (nn 352855256 t145.le h.a123456))
    (add_nonneg (nn 515246720 t145.le t234.le) (nn 46282895 t145.le t345.le))))) (add_nonneg (add_nonneg
    (add_nonneg (nn 139627408 t145.le h.p56.le) (add_nonneg (nn 40920080 t145.le t235.le) (nn 272698280
    t145.le h.p45.le))) (add_nonneg (add_nonneg (nn 119091616 t145.le w1) (nn 311960664 t146.le h.p16.le))
    (add_nonneg (nn 392080681 t146.le t345.le) (nn 67266704 t146.le w8)))) (add_nonneg (add_nonneg
    (add_nonneg (nn 227793736 h.p14.le t234.le) (nn 822465256 h.p14.le h.p56.le)) (add_nonneg (nn 214853560
    h.p14.le w4) (nn 118050928 h.p14.le w6))) (add_nonneg (add_nonneg (nn 22739208 h.p14.le w8) (nn 1982928
    t156.le h.a123456)) (add_nonneg (nn 5362815 t156.le t345.le) (nn 1982928 t156.le h.p56.le)))))))
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 226625208 h.p15.le h.a123456)
    (add_nonneg (nn 87212072 h.p15.le t234.le) (nn 156186432 h.p15.le t456.le))) (add_nonneg (add_nonneg (nn
    325133976 h.p16.le h.p16.le) (nn 67855656 h.p16.le h.a123456)) (add_nonneg (nn 367442344 h.p16.le
    t345.le) (nn 600533680 h.p16.le t456.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 492570056 h.p16.le
    h.p45.le) (nn 231556112 h.p16.le h.p46.le)) (add_nonneg (nn 54093392 h.p16.le t236.le) (nn 356009032
    h.p16.le h.p25.le))) (add_nonneg (add_nonneg (nn 223744104 h.p16.le w11) (nn 70223642 h.a12346 t456.le))
    (add_nonneg (nn 147572088 h.a123456 t234.le) (nn 56973392 h.a123456 h.p36.le))))) (add_nonneg
    (add_nonneg (add_nonneg (nn 162483304 h.a123456 h.p24.le) (add_nonneg (nn 18786960 h.a123456 w4) (nn
    7760448 h.a123456 w9))) (add_nonneg (add_nonneg (nn 28861152 h.a123456 w10) (nn 369215888 t234.le
    t234.le)) (add_nonneg (nn 412651504 t234.le t356.le) (nn 59723528 t234.le h.p23.le)))) (add_nonneg
    (add_nonneg (add_nonneg (nn 290311936 t234.le h.p25.le) (nn 97297216 t234.le w8)) (add_nonneg (nn
    165052892 t234.le w9) (nn 102088744 t234.le w11))) (add_nonneg (add_nonneg (nn 796410472 t345.le
    h.p46.le) (nn 194535712 t345.le t236.le)) (add_nonneg (nn 224311265 t456.le t245.le) (nn 431856481
    t456.le h.p34.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 34223967 t456.le h.p35.le)
    (add_nonneg (nn 45933009 t456.le h.p25.le) (nn 4622425 t456.le h.p26.le))) (add_nonneg (add_nonneg (nn
    361632839 t456.le w1) (nn 542971336 h.p56.le t346.le)) (add_nonneg (nn 69894448 h.p56.le h.p46.le) (nn
    107204728 h.p56.le t246.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 97267856 t235.le t236.le) (nn
    264166520 h.p46.le w1)) (add_nonneg (nn 466582528 h.p46.le w10) (nn 177397712 h.p23.le w6))) (add_nonneg
    (add_nonneg (nn 87504744 w0 w11) (nn 9763112 w1 w10)) (add_nonneg (nn 40920080 w3 w7) (nn 36596424 w3
    w12))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 236917416 w6 w11) (nn 171650224 w7 w12))
    (add_nonneg (zz (476147984) h.r1234) (zz (-101852320) h.r1235))) (add_nonneg (add_nonneg (zz (-14775760)
    h.r1236) (zz (587005656) h.r1245)) (add_nonneg (zz (271510696) h.r1246) (zz (494196968) h.r1256))))
    (add_nonneg (add_nonneg (add_nonneg (zz (137430432) h.r1345) (zz (-286839160) h.r1346)) (add_nonneg (zz
    (453276888) h.r1356) (zz (287543000) h.r1456))) (add_nonneg (add_nonneg (zz (476147984) h.r2345) (zz
    (194535712) h.r2356)) (add_nonneg (zz (481248352) h.r2456) (zz (842925520) h.r3456))))))))) (by ring1)

theorem rot2 {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t136 : 0 < x.d13 - x.d16 + x.d36 - 1)
    (t146 : 0 < x.d14 - x.d16 + x.d46 - 1)
    (t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    (w0 : 0 ≤ x.d12 - x.d15 - x.d16 + x.d23 - x.d25 + x.d26 - x.d34 + x.d35 + x.d36 - x.d46)
    (w1 : 0 ≤ -x.d15 + 2 * x.d23 - x.d25 + x.d35 - x.d45)
    (w3 : 0 ≤ -x.d15 + x.d23 + x.d24 - 2 * x.d25 - x.d26 + x.d35 + x.d45)
    (w4 : 0 ≤ -x.d13 - x.d15 + x.d23 - x.d25 + 2 * x.d35 - x.d36 + x.d56)
    (w6 : 0 ≤ -x.d15 + x.d23 - x.d24 + x.d26 + x.d35 - x.d45)
    (w7 : 0 ≤ x.d13 - x.d15 + x.d23 - x.d25 + x.d36 - x.d56)
    (w8 : 0 ≤ x.d12 - x.d14 - x.d15 + x.d23 + x.d24 - x.d25 + x.d35 - x.d46)
    (w9 : 0 ≤ -2 * x.d15 + 2 * x.d23 - 2 * x.d25 + 2 * x.d35)
    (w10 : 0 ≤ -x.d12 - x.d15 + x.d16 + x.d23 - x.d25 - x.d26 + x.d34 + x.d35 - x.d36 + x.d46)
    (w11 : 0 ≤ -x.d15 - x.d25 + x.d35 + x.d45)
    (w12 : 0 ≤ -x.d13 + x.d14 - x.d16 + x.d23 - x.d25 - x.d34 + x.d35 + x.d56)
    : False := by
  exact reject (plus (pp 1180704471 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 1074625488 (unitPos x).le h.a123456) (add_nonneg (nn 1025988264 (unitPos x).le
    t456.le) (nn 1023251094 (unitPos x).le h.p56.le))) (add_nonneg (add_nonneg (nn 2446050912 (unitPos x).le
    h.p16.le) (nn 210524942 t234.le t123.le)) (add_nonneg (nn 125552800 t234.le h.p25.le) (nn 20616648
    t234.le t125.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 397616200 t234.le h.p12.le) (nn 349774032
    t234.le h.a123456)) (add_nonneg (nn 189225280 t234.le t456.le) (nn 263601130 t234.le h.p56.le)))
    (add_nonneg (add_nonneg (nn 69041968 t234.le t356.le) (nn 213994136 t234.le h.p14.le)) (add_nonneg (nn
    232028728 t234.le h.p13.le) (nn 22923280 t234.le w1))))) (add_nonneg (add_nonneg (add_nonneg (nn
    210505840 t235.le t345.le) (add_nonneg (nn 83052064 t235.le t456.le) (nn 171650224 t236.le h.p16.le)))
    (add_nonneg (add_nonneg (nn 101470814 t123.le t123.le) (nn 148722606 t123.le t245.le)) (add_nonneg (nn
    8109728 t123.le h.p24.le) (nn 377769512 t123.le h.p25.le)))) (add_nonneg (add_nonneg (add_nonneg (nn
    182117688 t123.le h.p26.le) (nn 283771638 t123.le h.a123456)) (add_nonneg (nn 66843282 t123.le t345.le)
    (nn 171650224 t123.le t346.le))) (add_nonneg (add_nonneg (nn 93361086 t123.le t156.le) (nn 212892144
    t123.le h.p15.le)) (add_nonneg (nn 171650224 t123.le h.p34.le) (nn 101470814 t123.le t145.le))))))
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 8109728 t123.le t146.le) (add_nonneg (nn 70179410
    t123.le w12) (nn 276040408 t245.le h.a123456))) (add_nonneg (add_nonneg (nn 189225280 t245.le t456.le)
    (nn 167915089 t245.le h.p56.le)) (add_nonneg (nn 453276888 t246.le h.p12.le) (nn 59820688 h.p24.le
    h.a123456)))) (add_nonneg (add_nonneg (add_nonneg (nn 102783984 h.p24.le t345.le) (nn 284459433 h.p24.le
    h.p56.le)) (add_nonneg (nn 250590560 h.p24.le h.p16.le) (nn 100047352 t124.le h.p12.le))) (add_nonneg
    (add_nonneg (nn 8109728 t124.le w4) (nn 352855256 t256.le h.a123456)) (add_nonneg (nn 515246720 t256.le
    t345.le) (nn 46282895 t256.le t456.le))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 139627408
    t256.le h.p16.le) (nn 40920080 t256.le t346.le)) (add_nonneg (nn 272698280 t256.le t156.le) (nn
    119091616 t256.le w1))) (add_nonneg (add_nonneg (nn 311960664 h.p25.le h.p12.le) (nn 392080681 h.p25.le
    t456.le)) (add_nonneg (nn 67266704 h.p25.le w8) (nn 227793736 t125.le t345.le)))) (add_nonneg
    (add_nonneg (add_nonneg (nn 822465256 t125.le h.p16.le) (nn 214853560 t125.le w4)) (add_nonneg (nn
    118050928 t125.le w6) (nn 22739208 t125.le w8))) (add_nonneg (add_nonneg (nn 1982928 h.p26.le h.a123456)
    (nn 5362815 h.p26.le t456.le)) (add_nonneg (nn 1982928 h.p26.le h.p16.le) (nn 226625208 t126.le
    h.a123456))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 87212072 t126.le
    t345.le) (add_nonneg (nn 156186432 t126.le h.p56.le) (nn 325133976 h.p12.le h.p12.le))) (add_nonneg
    (add_nonneg (nn 67855656 h.p12.le h.a123456) (nn 367442344 h.p12.le t456.le)) (add_nonneg (nn 600533680
    h.p12.le h.p56.le) (nn 492570056 h.p12.le t156.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 231556112
    h.p12.le h.p15.le) (nn 54093392 h.p12.le h.p34.le)) (add_nonneg (nn 356009032 h.p12.le t136.le) (nn
    223744104 h.p12.le w11))) (add_nonneg (add_nonneg (nn 70223642 (unitPos x).le h.p56.le) (nn 70223642
    h.p56.le h.p56.le)) (add_nonneg (nn 70223642 h.a123456 h.p56.le) (nn 147572088 h.a123456 t345.le)))))
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 56973392 h.a123456 h.p14.le) (nn 162483304 h.a123456
    t135.le)) (add_nonneg (nn 18786960 h.a123456 w4) (nn 7760448 h.a123456 w9))) (add_nonneg (add_nonneg (nn
    28861152 h.a123456 w10) (nn 369215888 t345.le t345.le)) (add_nonneg (nn 412651504 t345.le h.p46.le) (nn
    59723528 t345.le t134.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 290311936 t345.le t136.le) (nn
    97297216 t345.le w8)) (add_nonneg (nn 165052892 t345.le w9) (nn 102088744 t345.le w11))) (add_nonneg
    (add_nonneg (nn 796410472 t456.le h.p15.le) (nn 194535712 t456.le h.p34.le)) (add_nonneg (nn 224311265
    h.p56.le t356.le) (nn 431856481 h.p56.le t145.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (nn 34223967 h.p56.le t146.le) (add_nonneg (nn 45933009 h.p56.le t136.le) (nn 4622425 h.p56.le
    h.p13.le))) (add_nonneg (add_nonneg (nn 361632839 h.p56.le w1) (nn 542971336 h.p16.le h.p45.le))
    (add_nonneg (nn 69894448 h.p16.le h.p15.le) (nn 107204728 h.p16.le h.p35.le)))) (add_nonneg (add_nonneg
    (add_nonneg (nn 97267856 t346.le h.p34.le) (nn 264166520 h.p15.le w1)) (add_nonneg (nn 466582528
    h.p15.le w10) (nn 177397712 t134.le w6))) (add_nonneg (add_nonneg (nn 87504744 w0 w11) (nn 9763112 w1
    w10)) (add_nonneg (nn 40920080 w3 w7) (nn 36596424 w3 w12))))) (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (nn 236917416 w6 w11) (nn 171650224 w7 w12)) (add_nonneg (zz (359519904) h.r1234) (zz
    (382368368) h.r1235))) (add_nonneg (add_nonneg (zz (9043632) h.r1236) (zz (326739256) h.r1245))
    (add_nonneg (zz (213994136) h.r1246) (zz (1011979088) h.r1256)))) (add_nonneg (add_nonneg (add_nonneg
    (zz (-179759952) h.r1346) (zz (370390680) h.r1356)) (add_nonneg (zz (229347104) h.r1456) (zz (476147984)
    h.r2345))) (add_nonneg (add_nonneg (zz (-101852320) h.r2346) (zz (587005656) h.r2356)) (add_nonneg (zz
    (137430432) h.r2456) (zz (476147984) h.r3456))))))))) (by ring1)

theorem rot3 {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t136 : 0 < x.d13 - x.d16 + x.d36 - 1)
    (t146 : 0 < x.d14 - x.d16 + x.d46 - 1)
    (t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    (w0 : 0 ≤ -x.d12 + x.d16 + x.d23 - x.d26 + x.d34 - x.d36 - x.d45 + x.d46)
    (w1 : 0 ≤ -x.d12 + x.d13 - x.d14 - x.d15 + 2 * x.d16 - x.d26 + 2 * x.d34 - x.d36 + x.d46 - x.d56)
    (w3 : 0 ≤ -x.d12 - x.d13 + x.d16 - x.d26 + x.d34 + x.d35 - 2 * x.d36 + x.d46 + x.d56)
    (w4 : 0 ≤ -2 * x.d12 + x.d14 + x.d16 - x.d24 - x.d26 + x.d34 - x.d36 + 2 * x.d46)
    (w6 : 0 ≤ -x.d12 + x.d13 + x.d16 - x.d26 + x.d34 - x.d35 + x.d46 - x.d56)
    (w7 : 0 ≤ -x.d14 + x.d16 + x.d24 - x.d26 + x.d34 - x.d36)
    (w8 : 0 ≤ -x.d12 - x.d15 + x.d16 + x.d23 - x.d25 - x.d26 + x.d34 + x.d35 - x.d36 + x.d46)
    (w9 : 0 ≤ -2 * x.d12 + 2 * x.d16 - 2 * x.d26 + 2 * x.d34 - 2 * x.d36 + 2 * x.d46)
    (w10 : 0 ≤ -x.d12 + x.d16 - x.d23 - x.d26 + x.d34 - x.d36 + x.d45 + x.d46)
    (w11 : 0 ≤ -x.d12 - x.d13 + x.d14 + x.d15 - x.d26 - x.d36 + x.d46 + x.d56)
    (w12 : 0 ≤ -x.d12 + x.d16 - x.d24 + x.d25 + x.d34 - x.d36 - x.d45 + x.d46)
    : False := by
  exact reject (plus (pp 1180704471 (unitPos x) t123)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 1074625488 (unitPos x).le h.a123456) (add_nonneg (nn 1025988264 (unitPos x).le
    h.p56.le) (nn 1023251094 (unitPos x).le h.p16.le))) (add_nonneg (add_nonneg (nn 2446050912 (unitPos x).le
    h.p12.le) (nn 210524942 t345.le t234.le)) (add_nonneg (nn 125552800 t345.le t136.le) (nn 20616648
    t345.le t236.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 397616200 t345.le t123.le) (nn 349774032
    t345.le h.a123456)) (add_nonneg (nn 189225280 t345.le h.p56.le) (nn 263601130 t345.le h.p16.le)))
    (add_nonneg (add_nonneg (nn 69041968 t345.le h.p46.le) (nn 213994136 t345.le t125.le)) (add_nonneg (nn
    232028728 t345.le t124.le) (nn 22923280 t345.le w1))))) (add_nonneg (add_nonneg (add_nonneg (nn
    210505840 t346.le t456.le) (add_nonneg (nn 83052064 t346.le h.p56.le) (nn 171650224 h.p34.le h.p12.le)))
    (add_nonneg (add_nonneg (nn 101470814 t234.le t234.le) (nn 148722606 t234.le t356.le)) (add_nonneg (nn
    8109728 t234.le t135.le) (nn 377769512 t234.le t136.le)))) (add_nonneg (add_nonneg (add_nonneg (nn
    182117688 t234.le h.p13.le) (nn 283771638 t234.le h.a123456)) (add_nonneg (nn 66843282 t234.le t456.le)
    (nn 171650224 t234.le h.p45.le))) (add_nonneg (add_nonneg (nn 93361086 t234.le h.p26.le) (nn 212892144
    t234.le t126.le)) (add_nonneg (nn 171650224 t234.le t145.le) (nn 101470814 t234.le t256.le))))))
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 8109728 t234.le h.p25.le) (add_nonneg (nn 70179410
    t234.le w12) (nn 276040408 t356.le h.a123456))) (add_nonneg (add_nonneg (nn 189225280 t356.le h.p56.le)
    (nn 167915089 t356.le h.p16.le)) (add_nonneg (nn 453276888 h.p35.le t123.le) (nn 59820688 t135.le
    h.a123456)))) (add_nonneg (add_nonneg (add_nonneg (nn 102783984 t135.le t456.le) (nn 284459433 t135.le
    h.p16.le)) (add_nonneg (nn 250590560 t135.le h.p12.le) (nn 100047352 t235.le t123.le))) (add_nonneg
    (add_nonneg (nn 8109728 t235.le w4) (nn 352855256 h.p36.le h.a123456)) (add_nonneg (nn 515246720
    h.p36.le t456.le) (nn 46282895 h.p36.le h.p56.le))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (nn 139627408 h.p36.le h.p12.le) (nn 40920080 h.p36.le h.p45.le)) (add_nonneg (nn 272698280 h.p36.le
    h.p26.le) (nn 119091616 h.p36.le w1))) (add_nonneg (add_nonneg (nn 311960664 t136.le t123.le) (nn
    392080681 t136.le h.p56.le)) (add_nonneg (nn 67266704 t136.le w8) (nn 227793736 t236.le t456.le))))
    (add_nonneg (add_nonneg (add_nonneg (nn 822465256 t236.le h.p12.le) (nn 214853560 t236.le w4))
    (add_nonneg (nn 118050928 t236.le w6) (nn 22739208 t236.le w8))) (add_nonneg (add_nonneg (nn 1982928
    h.p13.le h.a123456) (nn 5362815 h.p13.le h.p56.le)) (add_nonneg (nn 1982928 h.p13.le h.p12.le) (nn
    226625208 h.p23.le h.a123456))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn
    87212072 h.p23.le t456.le) (add_nonneg (nn 156186432 h.p23.le h.p16.le) (nn 325133976 t123.le t123.le)))
    (add_nonneg (add_nonneg (nn 67855656 t123.le h.a123456) (nn 367442344 t123.le h.p56.le)) (add_nonneg (nn
    600533680 t123.le h.p16.le) (nn 492570056 t123.le h.p26.le)))) (add_nonneg (add_nonneg (add_nonneg (nn
    231556112 t123.le t126.le) (nn 54093392 t123.le t145.le)) (add_nonneg (nn 356009032 t123.le h.p24.le)
    (nn 223744104 t123.le w11))) (add_nonneg (add_nonneg (nn 70223642 (unitPos x).le h.p16.le) (nn 70223642
    h.p16.le h.p16.le)) (add_nonneg (nn 70223642 h.a123456 h.p16.le) (nn 147572088 h.a123456 t456.le)))))
    (add_nonneg (add_nonneg (add_nonneg (nn 56973392 h.a123456 t125.le) (add_nonneg (nn 162483304 h.a123456
    t246.le) (nn 18786960 h.a123456 w4))) (add_nonneg (add_nonneg (nn 7760448 h.a123456 w9) (nn 28861152
    h.a123456 w10)) (add_nonneg (nn 369215888 t456.le t456.le) (nn 412651504 t456.le h.p15.le))))
    (add_nonneg (add_nonneg (add_nonneg (nn 59723528 t456.le t245.le) (nn 290311936 t456.le h.p24.le))
    (add_nonneg (nn 97297216 t456.le w8) (nn 165052892 t456.le w9))) (add_nonneg (add_nonneg (nn 102088744
    t456.le w11) (nn 796410472 h.p56.le t126.le)) (add_nonneg (nn 194535712 h.p56.le t145.le) (nn 224311265
    h.p16.le h.p46.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 431856481 h.p16.le t256.le)
    (add_nonneg (nn 34223967 h.p16.le h.p25.le) (nn 45933009 h.p16.le h.p24.le))) (add_nonneg (add_nonneg
    (nn 4622425 h.p16.le t124.le) (nn 361632839 h.p16.le w1)) (add_nonneg (nn 542971336 h.p12.le t156.le)
    (nn 69894448 h.p12.le t126.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 107204728 h.p12.le t146.le)
    (nn 97267856 h.p45.le t145.le)) (add_nonneg (nn 264166520 t126.le w1) (nn 466582528 t126.le w10)))
    (add_nonneg (add_nonneg (nn 177397712 t245.le w6) (nn 87504744 w0 w11)) (add_nonneg (nn 9763112 w1 w10)
    (nn 40920080 w3 w7))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 36596424 w3 w12) (nn
    236917416 w6 w11)) (add_nonneg (nn 171650224 w7 w12) (zz (750931904) h.r1234))) (add_nonneg (add_nonneg
    (zz (181213488) h.r1235) (zz (302871464) h.r1236)) (add_nonneg (zz (179759952) h.r1245) (zz (752759048)
    h.r1246)))) (add_nonneg (add_nonneg (add_nonneg (zz (556086360) h.r1256) (zz (14775760) h.r1345))
    (add_nonneg (zz (-271510696) h.r1346) (zz (286839160) h.r1356))) (add_nonneg (add_nonneg (zz (359519904)
    h.r2345) (zz (382368368) h.r2346)) (add_nonneg (zz (326739256) h.r2356) (zz (476147984) h.r3456)))))))))
    (by ring1)

theorem rot4 {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t136 : 0 < x.d13 - x.d16 + x.d36 - 1)
    (t146 : 0 < x.d14 - x.d16 + x.d46 - 1)
    (t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    (w0 : 0 ≤ x.d13 - x.d14 - x.d15 + x.d16 - x.d23 + x.d34 + x.d45 - x.d56)
    (w1 : 0 ≤ -x.d23 + x.d24 - x.d25 - x.d26 + 2 * x.d45)
    (w3 : 0 ≤ -x.d12 + x.d14 - x.d23 - x.d24 + x.d45 + x.d46)
    (w4 : 0 ≤ x.d15 - 2 * x.d23 + x.d25 - x.d35 + x.d45)
    (w6 : 0 ≤ x.d12 - x.d14 - x.d23 + x.d24 + x.d45 - x.d46)
    (w7 : 0 ≤ -x.d15 - x.d25 + x.d35 + x.d45)
    (w8 : 0 ≤ -x.d12 + x.d16 - x.d23 - x.d26 + x.d34 - x.d36 + x.d45 + x.d46)
    (w9 : 0 ≤ -2 * x.d23 + 2 * x.d45)
    (w10 : 0 ≤ -x.d13 + x.d14 + x.d15 - x.d16 - x.d23 - x.d34 + x.d45 + x.d56)
    (w11 : 0 ≤ -x.d23 - x.d24 + x.d25 + x.d26)
    (w12 : 0 ≤ x.d13 - x.d23 - x.d35 + x.d36 + x.d45 - x.d56)
    : False := by
  exact reject (plus (pp 1180704471 (unitPos x) t234)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 1074625488 (unitPos x).le h.a123456) (add_nonneg (nn 1025988264 (unitPos x).le
    h.p16.le) (nn 1023251094 (unitPos x).le h.p12.le))) (add_nonneg (add_nonneg (nn 2446050912 (unitPos x).le
    t123.le) (nn 210524942 t456.le t345.le)) (add_nonneg (nn 125552800 t456.le h.p24.le) (nn 20616648
    t456.le h.p34.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 397616200 t456.le t234.le) (nn 349774032
    t456.le h.a123456)) (add_nonneg (nn 189225280 t456.le h.p16.le) (nn 263601130 t456.le h.p12.le)))
    (add_nonneg (add_nonneg (nn 69041968 t456.le h.p15.le) (nn 213994136 t456.le t236.le)) (add_nonneg (nn
    232028728 t456.le t235.le) (nn 22923280 t456.le w1))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (nn 210505840 h.p45.le h.p56.le) (nn 83052064 h.p45.le h.p16.le)) (add_nonneg (nn 171650224 t145.le
    t123.le) (nn 101470814 t345.le t345.le))) (add_nonneg (add_nonneg (nn 148722606 t345.le h.p46.le) (nn
    8109728 t345.le t246.le)) (add_nonneg (nn 377769512 t345.le h.p24.le) (nn 182117688 t345.le t124.le))))
    (add_nonneg (add_nonneg (add_nonneg (nn 283771638 t345.le h.a123456) (nn 66843282 t345.le h.p56.le))
    (add_nonneg (nn 171650224 t345.le t156.le) (nn 93361086 t345.le h.p13.le))) (add_nonneg (add_nonneg (nn
    212892144 t345.le h.p23.le) (nn 171650224 t345.le t256.le)) (add_nonneg (nn 101470814 t345.le h.p36.le)
    (nn 8109728 t345.le t136.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 70179410 t345.le
    w12) (add_nonneg (nn 276040408 h.p46.le h.a123456) (nn 189225280 h.p46.le h.p16.le))) (add_nonneg
    (add_nonneg (nn 167915089 h.p46.le h.p12.le) (nn 453276888 t146.le t234.le)) (add_nonneg (nn 59820688
    t246.le h.a123456) (nn 102783984 t246.le h.p56.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 284459433
    t246.le h.p12.le) (nn 250590560 t246.le t123.le)) (add_nonneg (nn 100047352 t346.le t234.le) (nn 8109728
    t346.le w4))) (add_nonneg (add_nonneg (nn 352855256 h.p14.le h.a123456) (nn 515246720 h.p14.le
    h.p56.le)) (add_nonneg (nn 46282895 h.p14.le h.p16.le) (nn 139627408 h.p14.le t123.le))))) (add_nonneg
    (add_nonneg (add_nonneg (add_nonneg (nn 40920080 h.p14.le t156.le) (nn 272698280 h.p14.le h.p13.le))
    (add_nonneg (nn 119091616 h.p14.le w1) (nn 311960664 h.p24.le t234.le))) (add_nonneg (add_nonneg (nn
    392080681 h.p24.le h.p16.le) (nn 67266704 h.p24.le w8)) (add_nonneg (nn 227793736 h.p34.le h.p56.le) (nn
    822465256 h.p34.le t123.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 214853560 h.p34.le w4) (nn
    118050928 h.p34.le w6)) (add_nonneg (nn 22739208 h.p34.le w8) (nn 1982928 t124.le h.a123456)))
    (add_nonneg (add_nonneg (nn 5362815 t124.le h.p16.le) (nn 1982928 t124.le t123.le)) (add_nonneg (nn
    226625208 t134.le h.a123456) (nn 87212072 t134.le h.p56.le))))))) (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 156186432 t134.le h.p12.le) (add_nonneg (nn 325133976 t234.le t234.le) (nn
    67855656 t234.le h.a123456))) (add_nonneg (add_nonneg (nn 367442344 t234.le h.p16.le) (nn 600533680
    t234.le h.p12.le)) (add_nonneg (nn 492570056 t234.le h.p13.le) (nn 231556112 t234.le h.p23.le))))
    (add_nonneg (add_nonneg (add_nonneg (nn 54093392 t234.le t256.le) (nn 356009032 t234.le t135.le))
    (add_nonneg (nn 223744104 t234.le w11) (nn 70223642 (unitPos x).le h.p12.le))) (add_nonneg (add_nonneg (nn
    70223642 h.p12.le h.p12.le) (nn 70223642 h.a123456 h.p12.le)) (add_nonneg (nn 147572088 h.a123456
    h.p56.le) (nn 56973392 h.a123456 t236.le))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn
    162483304 h.a123456 h.p35.le) (nn 18786960 h.a123456 w4)) (add_nonneg (nn 7760448 h.a123456 w9) (nn
    28861152 h.a123456 w10))) (add_nonneg (add_nonneg (nn 369215888 h.p56.le h.p56.le) (nn 412651504
    h.p56.le t126.le)) (add_nonneg (nn 59723528 h.p56.le t356.le) (nn 290311936 h.p56.le t135.le))))
    (add_nonneg (add_nonneg (add_nonneg (nn 97297216 h.p56.le w8) (nn 165052892 h.p56.le w9)) (add_nonneg
    (nn 102088744 h.p56.le w11) (nn 796410472 h.p16.le h.p23.le))) (add_nonneg (add_nonneg (nn 194535712
    h.p16.le t256.le) (nn 224311265 h.p12.le h.p15.le)) (add_nonneg (nn 431856481 h.p12.le h.p36.le) (nn
    34223967 h.p12.le t136.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 45933009 h.p12.le
    t135.le) (add_nonneg (nn 4622425 h.p12.le t235.le) (nn 361632839 h.p12.le w1))) (add_nonneg (add_nonneg
    (nn 542971336 t123.le h.p26.le) (nn 69894448 t123.le h.p23.le)) (add_nonneg (nn 107204728 t123.le
    h.p25.le) (nn 97267856 t156.le t256.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 264166520 h.p23.le
    w1) (nn 466582528 h.p23.le w10)) (add_nonneg (nn 177397712 t356.le w6) (nn 87504744 w0 w11)))
    (add_nonneg (add_nonneg (nn 9763112 w1 w10) (nn 40920080 w3 w7)) (add_nonneg (nn 36596424 w3 w12) (nn
    236917416 w6 w11))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 171650224 w7 w12) (zz
    (1235016856) h.r1234)) (add_nonneg (zz (181587096) h.r1235) (zz (195112920) h.r1236))) (add_nonneg
    (add_nonneg (zz (494196968) h.r1245) (zz (453276888) h.r1246)) (add_nonneg (zz (194535712) h.r1256) (zz
    (-9043632) h.r1345)))) (add_nonneg (add_nonneg (add_nonneg (zz (-213994136) h.r1346) (zz (179759952)
    h.r1356)) (add_nonneg (zz (101852320) h.r1456) (zz (750931904) h.r2345))) (add_nonneg (add_nonneg (zz
    (181213488) h.r2346) (zz (179759952) h.r2356)) (add_nonneg (zz (14775760) h.r2456) (zz (359519904)
    h.r3456))))))))) (by ring1)

theorem rot5 {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t136 : 0 < x.d13 - x.d16 + x.d36 - 1)
    (t146 : 0 < x.d14 - x.d16 + x.d46 - 1)
    (t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    (w0 : 0 ≤ -x.d13 + x.d14 + x.d15 - x.d16 + x.d24 - x.d25 - x.d26 - x.d34 + x.d45 + x.d56)
    (w1 : 0 ≤ -2 * x.d13 + x.d14 + x.d15 - x.d16 - x.d34 + x.d35 - x.d36 + 2 * x.d56)
    (w3 : 0 ≤ -x.d13 + x.d14 + 2 * x.d15 - x.d16 - x.d23 + x.d25 - x.d34 - x.d35 + x.d56)
    (w4 : 0 ≤ x.d12 - x.d13 + x.d14 + x.d15 - 2 * x.d16 + x.d26 - 2 * x.d34 + x.d36 - x.d46 + x.d56)
    (w6 : 0 ≤ -x.d13 + x.d14 - x.d16 + x.d23 - x.d25 - x.d34 + x.d35 + x.d56)
    (w7 : 0 ≤ -x.d12 - x.d13 + x.d14 + x.d15 - x.d26 - x.d36 + x.d46 + x.d56)
    (w8 : 0 ≤ -x.d13 + x.d14 + x.d15 - x.d16 - x.d23 - x.d34 + x.d45 + x.d56)
    (w9 : 0 ≤ -2 * x.d13 + 2 * x.d14 + 2 * x.d15 - 2 * x.d16 - 2 * x.d34 + 2 * x.d56)
    (w10 : 0 ≤ -x.d13 + x.d14 + x.d15 - x.d16 - x.d24 + x.d25 + x.d26 - x.d34 - x.d45 + x.d56)
    (w11 : 0 ≤ x.d14 + x.d15 - x.d16 - x.d34 - x.d35 + x.d36)
    (w12 : 0 ≤ x.d12 - x.d13 + x.d15 - x.d16 + x.d24 - x.d34 - x.d46 + x.d56)
    : False := by
  exact reject (plus (pp 1180704471 (unitPos x) t345)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 1074625488 (unitPos x).le h.a123456) (add_nonneg (nn 1025988264 (unitPos x).le
    h.p12.le) (nn 1023251094 (unitPos x).le t123.le))) (add_nonneg (add_nonneg (nn 2446050912 (unitPos x).le
    t234.le) (nn 210524942 h.p56.le t456.le)) (add_nonneg (nn 125552800 h.p56.le t135.le) (nn 20616648
    h.p56.le t145.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 397616200 h.p56.le t345.le) (nn 349774032
    h.p56.le h.a123456)) (add_nonneg (nn 189225280 h.p56.le h.p12.le) (nn 263601130 h.p56.le t123.le)))
    (add_nonneg (add_nonneg (nn 69041968 h.p56.le t126.le) (nn 213994136 h.p56.le h.p34.le)) (add_nonneg (nn
    232028728 h.p56.le t346.le) (nn 22923280 h.p56.le w1))))) (add_nonneg (add_nonneg (add_nonneg (nn
    210505840 t156.le h.p16.le) (add_nonneg (nn 83052064 t156.le h.p12.le) (nn 171650224 t256.le t234.le)))
    (add_nonneg (add_nonneg (nn 101470814 t456.le t456.le) (nn 148722606 t456.le h.p15.le)) (add_nonneg (nn
    8109728 t456.le h.p35.le) (nn 377769512 t456.le t135.le)))) (add_nonneg (add_nonneg (add_nonneg (nn
    182117688 t456.le t235.le) (nn 283771638 t456.le h.a123456)) (add_nonneg (nn 66843282 t456.le h.p16.le)
    (nn 171650224 t456.le h.p26.le))) (add_nonneg (add_nonneg (nn 93361086 t456.le t124.le) (nn 212892144
    t456.le t134.le)) (add_nonneg (nn 171650224 t456.le h.p36.le) (nn 101470814 t456.le h.p14.le))))))
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 8109728 t456.le h.p24.le) (add_nonneg (nn 70179410
    t456.le w12) (nn 276040408 h.p15.le h.a123456))) (add_nonneg (add_nonneg (nn 189225280 h.p15.le
    h.p12.le) (nn 167915089 h.p15.le t123.le)) (add_nonneg (nn 453276888 h.p25.le t345.le) (nn 59820688
    h.p35.le h.a123456)))) (add_nonneg (add_nonneg (add_nonneg (nn 102783984 h.p35.le h.p16.le) (nn
    284459433 h.p35.le t123.le)) (add_nonneg (nn 250590560 h.p35.le t234.le) (nn 100047352 h.p45.le
    t345.le))) (add_nonneg (add_nonneg (nn 8109728 h.p45.le w4) (nn 352855256 t125.le h.a123456))
    (add_nonneg (nn 515246720 t125.le h.p16.le) (nn 46282895 t125.le h.p12.le))))) (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 139627408 t125.le t234.le) (nn 40920080 t125.le h.p26.le)) (add_nonneg (nn
    272698280 t125.le t124.le) (nn 119091616 t125.le w1))) (add_nonneg (add_nonneg (nn 311960664 t135.le
    t345.le) (nn 392080681 t135.le h.p12.le)) (add_nonneg (nn 67266704 t135.le w8) (nn 227793736 t145.le
    h.p16.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 822465256 t145.le t234.le) (nn 214853560 t145.le
    w4)) (add_nonneg (nn 118050928 t145.le w6) (nn 22739208 t145.le w8))) (add_nonneg (add_nonneg (nn
    1982928 t235.le h.a123456) (nn 5362815 t235.le h.p12.le)) (add_nonneg (nn 1982928 t235.le t234.le) (nn
    226625208 t245.le h.a123456))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn
    87212072 t245.le h.p16.le) (add_nonneg (nn 156186432 t245.le t123.le) (nn 325133976 t345.le t345.le)))
    (add_nonneg (add_nonneg (nn 67855656 t345.le h.a123456) (nn 367442344 t345.le h.p12.le)) (add_nonneg (nn
    600533680 t345.le t123.le) (nn 492570056 t345.le t124.le)))) (add_nonneg (add_nonneg (add_nonneg (nn
    231556112 t345.le t134.le) (nn 54093392 t345.le h.p36.le)) (add_nonneg (nn 356009032 t345.le t246.le)
    (nn 223744104 t345.le w11))) (add_nonneg (add_nonneg (nn 70223642 h.a13456 t123.le) (nn 147572088
    h.a123456 h.p16.le)) (add_nonneg (nn 56973392 h.a123456 h.p34.le) (nn 162483304 h.a123456 t146.le)))))
    (add_nonneg (add_nonneg (add_nonneg (nn 18786960 h.a123456 w4) (add_nonneg (nn 7760448 h.a123456 w9) (nn
    28861152 h.a123456 w10))) (add_nonneg (add_nonneg (nn 369215888 h.p16.le h.p16.le) (nn 412651504
    h.p16.le h.p23.le)) (add_nonneg (nn 59723528 h.p16.le h.p46.le) (nn 290311936 h.p16.le t246.le))))
    (add_nonneg (add_nonneg (add_nonneg (nn 97297216 h.p16.le w8) (nn 165052892 h.p16.le w9)) (add_nonneg
    (nn 102088744 h.p16.le w11) (nn 796410472 h.p12.le t134.le))) (add_nonneg (add_nonneg (nn 194535712
    h.p12.le h.p36.le) (nn 224311265 t123.le t126.le)) (add_nonneg (nn 431856481 t123.le h.p14.le) (nn
    34223967 t123.le h.p24.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 45933009 t123.le
    t246.le) (add_nonneg (nn 4622425 t123.le t346.le) (nn 361632839 t123.le w1))) (add_nonneg (add_nonneg
    (nn 542971336 t234.le h.p13.le) (nn 69894448 t234.le t134.le)) (add_nonneg (nn 107204728 t234.le
    t136.le) (nn 97267856 h.p26.le h.p36.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 264166520 t134.le
    w1) (nn 466582528 t134.le w10)) (add_nonneg (nn 177397712 h.p46.le w6) (nn 87504744 w0 w11)))
    (add_nonneg (add_nonneg (nn 9763112 w1 w10) (nn 40920080 w3 w7)) (add_nonneg (nn 36596424 w3 w12) (nn
    236917416 w6 w11))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 171650224 w7 w12) (zz
    (1611716872) h.r1234)) (add_nonneg (zz (-287543000) h.r1235) (zz (-481248352) h.r1236))) (add_nonneg
    (add_nonneg (zz (1011979088) h.r1245) (zz (370390680) h.r1246)) (add_nonneg (zz (587005656) h.r1256) (zz
    (-302871464) h.r1345)))) (add_nonneg (add_nonneg (add_nonneg (zz (-752759048) h.r1346) (zz (271510696)
    h.r1356)) (add_nonneg (zz (-382368368) h.r1456) (zz (1235016856) h.r2345))) (add_nonneg (add_nonneg (zz
    (181587096) h.r2346) (zz (494196968) h.r2356)) (add_nonneg (zz (-9043632) h.r2456) (zz (750931904)
    h.r3456))))))))) (by ring1)

theorem rot6 {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t136 : 0 < x.d13 - x.d16 + x.d36 - 1)
    (t146 : 0 < x.d14 - x.d16 + x.d46 - 1)
    (t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    (w0 : 0 ≤ -x.d13 - x.d24 + x.d25 + x.d26 + x.d35 - x.d36 - x.d45 + x.d56)
    (w1 : 0 ≤ -x.d12 + x.d14 - 2 * x.d24 + x.d25 + x.d26 - x.d45 + x.d46)
    (w3 : 0 ≤ x.d12 - x.d16 - x.d24 + x.d25 + 2 * x.d26 - x.d34 + x.d36 - x.d45 - x.d46)
    (w4 : 0 ≤ x.d23 - x.d24 + x.d25 + x.d26 - 2 * x.d45)
    (w6 : 0 ≤ -x.d12 + x.d16 - x.d24 + x.d25 + x.d34 - x.d36 - x.d45 + x.d46)
    (w7 : 0 ≤ -x.d23 - x.d24 + x.d25 + x.d26)
    (w8 : 0 ≤ -x.d13 + x.d14 + x.d15 - x.d16 - x.d24 + x.d25 + x.d26 - x.d34 - x.d45 + x.d56)
    (w9 : 0 ≤ -2 * x.d24 + 2 * x.d25 + 2 * x.d26 - 2 * x.d45)
    (w10 : 0 ≤ x.d13 - x.d24 + x.d25 + x.d26 - x.d35 + x.d36 - x.d45 - x.d56)
    (w11 : 0 ≤ x.d12 - x.d14 + x.d25 + x.d26 - x.d45 - x.d46)
    (w12 : 0 ≤ -x.d15 + x.d23 - x.d24 + x.d26 + x.d35 - x.d45)
    : False := by
  exact reject (plus (pp 1180704471 (unitPos x) t456)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 1074625488 (unitPos x).le h.a123456) (add_nonneg (nn 1025988264 (unitPos x).le
    t123.le) (nn 1023251094 (unitPos x).le t234.le))) (add_nonneg (add_nonneg (nn 2446050912 (unitPos x).le t345.le)
    (nn 210524942 h.p16.le h.p56.le)) (add_nonneg (nn 125552800 h.p16.le t246.le) (nn 20616648 h.p16.le
    t256.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 397616200 h.p16.le t456.le) (nn 349774032 h.p16.le
    h.a123456)) (add_nonneg (nn 189225280 h.p16.le t123.le) (nn 263601130 h.p16.le t234.le))) (add_nonneg
    (add_nonneg (nn 69041968 h.p16.le h.p23.le) (nn 213994136 h.p16.le t145.le)) (add_nonneg (nn 232028728
    h.p16.le h.p45.le) (nn 22923280 h.p16.le w1))))) (add_nonneg (add_nonneg (add_nonneg (nn 210505840
    h.p26.le h.p12.le) (add_nonneg (nn 83052064 h.p26.le t123.le) (nn 171650224 h.p36.le t345.le)))
    (add_nonneg (add_nonneg (nn 101470814 h.p56.le h.p56.le) (nn 148722606 h.p56.le t126.le)) (add_nonneg
    (nn 8109728 h.p56.le t146.le) (nn 377769512 h.p56.le t246.le)))) (add_nonneg (add_nonneg (add_nonneg (nn
    182117688 h.p56.le t346.le) (nn 283771638 h.p56.le h.a123456)) (add_nonneg (nn 66843282 h.p56.le
    h.p12.le) (nn 171650224 h.p56.le h.p13.le))) (add_nonneg (add_nonneg (nn 93361086 h.p56.le t235.le) (nn
    212892144 h.p56.le t245.le)) (add_nonneg (nn 171650224 h.p56.le h.p14.le) (nn 101470814 h.p56.le
    t125.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 8109728 h.p56.le t135.le) (add_nonneg
    (nn 70179410 h.p56.le w12) (nn 276040408 t126.le h.a123456))) (add_nonneg (add_nonneg (nn 189225280
    t126.le t123.le) (nn 167915089 t126.le t234.le)) (add_nonneg (nn 453276888 t136.le t456.le) (nn 59820688
    t146.le h.a123456)))) (add_nonneg (add_nonneg (add_nonneg (nn 102783984 t146.le h.p12.le) (nn 284459433
    t146.le t234.le)) (add_nonneg (nn 250590560 t146.le t345.le) (nn 100047352 t156.le t456.le)))
    (add_nonneg (add_nonneg (nn 8109728 t156.le w4) (nn 352855256 t236.le h.a123456)) (add_nonneg (nn
    515246720 t236.le h.p12.le) (nn 46282895 t236.le t123.le))))) (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (nn 139627408 t236.le t345.le) (nn 40920080 t236.le h.p13.le)) (add_nonneg (nn 272698280
    t236.le t235.le) (nn 119091616 t236.le w1))) (add_nonneg (add_nonneg (nn 311960664 t246.le t456.le) (nn
    392080681 t246.le t123.le)) (add_nonneg (nn 67266704 t246.le w8) (nn 227793736 t256.le h.p12.le))))
    (add_nonneg (add_nonneg (add_nonneg (nn 822465256 t256.le t345.le) (nn 214853560 t256.le w4))
    (add_nonneg (nn 118050928 t256.le w6) (nn 22739208 t256.le w8))) (add_nonneg (add_nonneg (nn 1982928
    t346.le h.a123456) (nn 5362815 t346.le t123.le)) (add_nonneg (nn 1982928 t346.le t345.le) (nn 226625208
    t356.le h.a123456))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 87212072
    t356.le h.p12.le) (add_nonneg (nn 156186432 t356.le t234.le) (nn 325133976 t456.le t456.le)))
    (add_nonneg (add_nonneg (nn 67855656 t456.le h.a123456) (nn 367442344 t456.le t123.le)) (add_nonneg (nn
    600533680 t456.le t234.le) (nn 492570056 t456.le t235.le)))) (add_nonneg (add_nonneg (add_nonneg (nn
    231556112 t456.le t245.le) (nn 54093392 t456.le h.p14.le)) (add_nonneg (nn 356009032 t456.le h.p35.le)
    (nn 223744104 t456.le w11))) (add_nonneg (add_nonneg (nn 70223642 h.a12456 t234.le) (nn 147572088
    h.a123456 h.p12.le)) (add_nonneg (nn 56973392 h.a123456 t145.le) (nn 162483304 h.a123456 h.p25.le)))))
    (add_nonneg (add_nonneg (add_nonneg (nn 18786960 h.a123456 w4) (add_nonneg (nn 7760448 h.a123456 w9) (nn
    28861152 h.a123456 w10))) (add_nonneg (add_nonneg (nn 369215888 h.p12.le h.p12.le) (nn 412651504
    h.p12.le t134.le)) (add_nonneg (nn 59723528 h.p12.le h.p15.le) (nn 290311936 h.p12.le h.p35.le))))
    (add_nonneg (add_nonneg (add_nonneg (nn 97297216 h.p12.le w8) (nn 165052892 h.p12.le w9)) (add_nonneg
    (nn 102088744 h.p12.le w11) (nn 796410472 t123.le t245.le))) (add_nonneg (add_nonneg (nn 194535712
    t123.le h.p14.le) (nn 224311265 t234.le h.p23.le)) (add_nonneg (nn 431856481 t234.le t125.le) (nn
    34223967 t234.le t135.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 45933009 t234.le
    h.p35.le) (add_nonneg (nn 4622425 t234.le h.p45.le) (nn 361632839 t234.le w1))) (add_nonneg (add_nonneg
    (nn 542971336 t345.le t124.le) (nn 69894448 t345.le t245.le)) (add_nonneg (nn 107204728 t345.le
    h.p24.le) (nn 97267856 h.p13.le h.p14.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 264166520 t245.le
    w1) (nn 466582528 t245.le w10)) (add_nonneg (nn 177397712 h.p15.le w6) (nn 87504744 w0 w11)))
    (add_nonneg (add_nonneg (nn 9763112 w1 w10) (nn 40920080 w3 w7)) (add_nonneg (nn 36596424 w3 w12) (nn
    236917416 w6 w11))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 171650224 w7 w12) (zz
    (842925520) h.r1234)) (add_nonneg (zz (-229347104) h.r1235) (zz (-137430432) h.r1236))) (add_nonneg
    (add_nonneg (zz (556086360) h.r1245) (zz (286839160) h.r1246)) (add_nonneg (zz (326739256) h.r1256) (zz
    (-195112920) h.r1345)))) (add_nonneg (add_nonneg (add_nonneg (zz (-453276888) h.r1346) (zz (213994136)
    h.r1356)) (add_nonneg (zz (-181213488) h.r1456) (zz (1611716872) h.r2345))) (add_nonneg (add_nonneg (zz
    (-287543000) h.r2346) (zz (1011979088) h.r2356)) (add_nonneg (zz (-302871464) h.r2456) (zz (1235016856)
    h.r3456))))))))) (by ring1)

theorem rot7 {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t136 : 0 < x.d13 - x.d16 + x.d36 - 1)
    (t146 : 0 < x.d14 - x.d16 + x.d46 - 1)
    (t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    (w0 : 0 ≤ -x.d12 + x.d13 + x.d14 - x.d24 - x.d35 + x.d36 + x.d46 - x.d56)
    (w1 : 0 ≤ -x.d12 + x.d14 - 2 * x.d24 + x.d25 + x.d26 - x.d45 + x.d46)
    (w3 : 0 ≤ -x.d12 + x.d14 - x.d23 - x.d24 + x.d45 + x.d46)
    (w4 : 0 ≤ -2 * x.d12 + x.d14 + x.d16 - x.d24 - x.d26 + x.d34 - x.d36 + 2 * x.d46)
    (w6 : 0 ≤ -x.d12 + x.d14 + x.d23 - x.d24 - x.d45 + x.d46)
    (w7 : 0 ≤ x.d14 - x.d16 - x.d24 + x.d26 - x.d34 + x.d36)
    (w8 : 0 ≤ -x.d12 + x.d14 + x.d15 - x.d23 - x.d24 + x.d25 - x.d35 + x.d46)
    (w9 : 0 ≤ -2 * x.d12 + 2 * x.d14 - 2 * x.d24 + 2 * x.d46)
    (w10 : 0 ≤ -x.d12 - x.d13 + x.d14 - x.d24 + x.d35 - x.d36 + x.d46 + x.d56)
    (w11 : 0 ≤ -x.d12 + x.d14 - x.d25 - x.d26 + x.d45 + x.d46)
    (w12 : 0 ≤ -x.d12 + x.d13 - x.d15 + x.d16 - x.d24 + x.d34 + x.d46 - x.d56)
    : False := by
  exact reject (plus (pp 1180704471 (unitPos x) h.p12)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 1074625488 (unitPos x).le h.a123456) (add_nonneg (nn 1025988264 (unitPos x).le
    t345.le) (nn 1023251094 (unitPos x).le t234.le))) (add_nonneg (add_nonneg (nn 2446050912 (unitPos x).le t123.le)
    (nn 210524942 h.p56.le h.p16.le)) (add_nonneg (nn 125552800 h.p56.le h.p24.le) (nn 20616648 h.p56.le
    h.p14.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 397616200 h.p56.le h.p12.le) (nn 349774032 h.p56.le
    h.a123456)) (add_nonneg (nn 189225280 h.p56.le t345.le) (nn 263601130 h.p56.le t234.le))) (add_nonneg
    (add_nonneg (nn 69041968 h.p56.le t346.le) (nn 213994136 h.p56.le t125.le)) (add_nonneg (nn 232028728
    h.p56.le t126.le) (nn 22923280 h.p56.le w1))))) (add_nonneg (add_nonneg (add_nonneg (nn 210505840
    h.p46.le t456.le) (add_nonneg (nn 83052064 h.p46.le t345.le) (nn 171650224 h.p36.le t123.le)))
    (add_nonneg (add_nonneg (nn 101470814 h.p16.le h.p16.le) (nn 148722606 h.p16.le h.p45.le)) (add_nonneg
    (nn 8109728 h.p16.le h.p25.le) (nn 377769512 h.p16.le h.p24.le)))) (add_nonneg (add_nonneg (add_nonneg
    (nn 182117688 h.p16.le h.p23.le) (nn 283771638 h.p16.le h.a123456)) (add_nonneg (nn 66843282 h.p16.le
    t456.le) (nn 171650224 h.p16.le t356.le))) (add_nonneg (add_nonneg (nn 93361086 h.p16.le t134.le) (nn
    212892144 h.p16.le t124.le)) (add_nonneg (nn 171650224 h.p16.le t256.le) (nn 101470814 h.p16.le
    t145.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 8109728 h.p16.le t135.le) (add_nonneg
    (nn 70179410 h.p16.le w12) (nn 276040408 h.p45.le h.a123456))) (add_nonneg (add_nonneg (nn 189225280
    h.p45.le t345.le) (nn 167915089 h.p45.le t234.le)) (add_nonneg (nn 453276888 h.p35.le h.p12.le) (nn
    59820688 h.p25.le h.a123456)))) (add_nonneg (add_nonneg (add_nonneg (nn 102783984 h.p25.le t456.le) (nn
    284459433 h.p25.le t234.le)) (add_nonneg (nn 250590560 h.p25.le t123.le) (nn 100047352 h.p15.le
    h.p12.le))) (add_nonneg (add_nonneg (nn 8109728 h.p15.le w4) (nn 352855256 h.p34.le h.a123456))
    (add_nonneg (nn 515246720 h.p34.le t456.le) (nn 46282895 h.p34.le t345.le))))) (add_nonneg (add_nonneg
    (add_nonneg (nn 139627408 h.p34.le t123.le) (add_nonneg (nn 40920080 h.p34.le t356.le) (nn 272698280
    h.p34.le t134.le))) (add_nonneg (add_nonneg (nn 119091616 h.p34.le w1) (nn 311960664 h.p24.le h.p12.le))
    (add_nonneg (nn 392080681 h.p24.le t345.le) (nn 67266704 h.p24.le w8)))) (add_nonneg (add_nonneg
    (add_nonneg (nn 227793736 h.p14.le t456.le) (nn 822465256 h.p14.le t123.le)) (add_nonneg (nn 214853560
    h.p14.le w4) (nn 118050928 h.p14.le w6))) (add_nonneg (add_nonneg (nn 22739208 h.p14.le w8) (nn 1982928
    h.p23.le h.a123456)) (add_nonneg (nn 5362815 h.p23.le t345.le) (nn 1982928 h.p23.le t123.le)))))))
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 226625208 h.p13.le h.a123456)
    (add_nonneg (nn 87212072 h.p13.le t456.le) (nn 156186432 h.p13.le t234.le))) (add_nonneg (add_nonneg (nn
    325133976 h.p12.le h.p12.le) (nn 67855656 h.p12.le h.a123456)) (add_nonneg (nn 367442344 h.p12.le
    t345.le) (nn 600533680 h.p12.le t234.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 492570056 h.p12.le
    t134.le) (nn 231556112 h.p12.le t124.le)) (add_nonneg (nn 54093392 h.p12.le t256.le) (nn 356009032
    h.p12.le t136.le))) (add_nonneg (add_nonneg (nn 223744104 h.p12.le w11) (nn 70223642 h.a12456 t234.le))
    (add_nonneg (nn 147572088 h.a123456 t456.le) (nn 56973392 h.a123456 t125.le))))) (add_nonneg (add_nonneg
    (add_nonneg (nn 162483304 h.a123456 t146.le) (add_nonneg (nn 18786960 h.a123456 w4) (nn 7760448
    h.a123456 w9))) (add_nonneg (add_nonneg (nn 28861152 h.a123456 w10) (nn 369215888 t456.le t456.le))
    (add_nonneg (nn 412651504 t456.le t235.le) (nn 59723528 t456.le t156.le)))) (add_nonneg (add_nonneg
    (add_nonneg (nn 290311936 t456.le t136.le) (nn 97297216 t456.le w8)) (add_nonneg (nn 165052892 t456.le
    w9) (nn 102088744 t456.le w11))) (add_nonneg (add_nonneg (nn 796410472 t345.le t124.le) (nn 194535712
    t345.le t256.le)) (add_nonneg (nn 224311265 t234.le t346.le) (nn 431856481 t234.le t145.le))))))
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 34223967 t234.le t135.le) (add_nonneg (nn 45933009
    t234.le t136.le) (nn 4622425 t234.le t126.le))) (add_nonneg (add_nonneg (nn 361632839 t234.le w1) (nn
    542971336 t123.le t245.le)) (add_nonneg (nn 69894448 t123.le t124.le) (nn 107204728 t123.le t246.le))))
    (add_nonneg (add_nonneg (add_nonneg (nn 97267856 t356.le t256.le) (nn 264166520 t124.le w1)) (add_nonneg
    (nn 466582528 t124.le w10) (nn 177397712 t156.le w6))) (add_nonneg (add_nonneg (nn 87504744 w0 w11) (nn
    9763112 w1 w10)) (add_nonneg (nn 40920080 w3 w7) (nn 36596424 w3 w12))))) (add_nonneg (add_nonneg
    (add_nonneg (nn 236917416 w6 w11) (add_nonneg (nn 171650224 w7 w12) (zz (1611716872) h.r1234)))
    (add_nonneg (add_nonneg (zz (-195112920) h.r1235) (zz (-181587096) h.r1236)) (add_nonneg (zz (556086360)
    h.r1245) (zz (752759048) h.r1246)))) (add_nonneg (add_nonneg (add_nonneg (zz (179759952) h.r1256) (zz
    (-229347104) h.r1345)) (add_nonneg (zz (-370390680) h.r1346) (zz (179759952) h.r1356))) (add_nonneg
    (add_nonneg (zz (842925520) h.r2345) (zz (481248352) h.r2346)) (add_nonneg (zz (194535712) h.r2356) (zz
    (476147984) h.r3456))))))))) (by ring1)

theorem rot8 {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t136 : 0 < x.d13 - x.d16 + x.d36 - 1)
    (t146 : 0 < x.d14 - x.d16 + x.d46 - 1)
    (t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    (w0 : 0 ≤ x.d12 - x.d14 + x.d15 - x.d23 + x.d24 + x.d25 - x.d35 - x.d46)
    (w1 : 0 ≤ x.d13 + x.d15 - x.d23 + x.d25 - 2 * x.d35 + x.d36 - x.d56)
    (w3 : 0 ≤ -x.d13 + x.d14 + 2 * x.d15 - x.d16 - x.d23 + x.d25 - x.d34 - x.d35 + x.d56)
    (w4 : 0 ≤ x.d15 - 2 * x.d23 + x.d25 - x.d35 + x.d45)
    (w6 : 0 ≤ x.d13 - x.d14 + x.d16 - x.d23 + x.d25 + x.d34 - x.d35 - x.d56)
    (w7 : 0 ≤ x.d15 + x.d25 - x.d35 - x.d45)
    (w8 : 0 ≤ x.d12 + x.d15 - x.d16 - x.d23 + x.d25 + x.d26 - x.d34 - x.d35 + x.d36 - x.d46)
    (w9 : 0 ≤ 2 * x.d15 - 2 * x.d23 + 2 * x.d25 - 2 * x.d35)
    (w10 : 0 ≤ -x.d12 + x.d14 + x.d15 - x.d23 - x.d24 + x.d25 - x.d35 + x.d46)
    (w11 : 0 ≤ -x.d13 + x.d15 - x.d23 + x.d25 - x.d36 + x.d56)
    (w12 : 0 ≤ x.d15 - x.d23 + x.d24 - x.d26 - x.d35 + x.d45)
    : False := by
  exact reject (plus (pp 1180704471 (unitPos x) t123)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 1074625488 (unitPos x).le h.a123456) (add_nonneg (nn 1025988264 (unitPos x).le
    t456.le) (nn 1023251094 (unitPos x).le t345.le))) (add_nonneg (add_nonneg (nn 2446050912 (unitPos x).le t234.le)
    (nn 210524942 h.p16.le h.p12.le)) (add_nonneg (nn 125552800 h.p16.le t135.le) (nn 20616648 h.p16.le
    t125.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 397616200 h.p16.le t123.le) (nn 349774032 h.p16.le
    h.a123456)) (add_nonneg (nn 189225280 h.p16.le t456.le) (nn 263601130 h.p16.le t345.le))) (add_nonneg
    (add_nonneg (nn 69041968 h.p16.le h.p45.le) (nn 213994136 h.p16.le t236.le)) (add_nonneg (nn 232028728
    h.p16.le h.p23.le) (nn 22923280 h.p16.le w1))))) (add_nonneg (add_nonneg (add_nonneg (nn 210505840
    h.p15.le h.p56.le) (add_nonneg (nn 83052064 h.p15.le t456.le) (nn 171650224 h.p14.le t234.le)))
    (add_nonneg (add_nonneg (nn 101470814 h.p12.le h.p12.le) (nn 148722606 h.p12.le t156.le)) (add_nonneg
    (nn 8109728 h.p12.le t136.le) (nn 377769512 h.p12.le t135.le)))) (add_nonneg (add_nonneg (add_nonneg (nn
    182117688 h.p12.le t134.le) (nn 283771638 h.p12.le h.a123456)) (add_nonneg (nn 66843282 h.p12.le
    h.p56.le) (nn 171650224 h.p12.le h.p46.le))) (add_nonneg (add_nonneg (nn 93361086 h.p12.le t245.le) (nn
    212892144 h.p12.le t235.le)) (add_nonneg (nn 171650224 h.p12.le h.p36.le) (nn 101470814 h.p12.le
    t256.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 8109728 h.p12.le t246.le) (add_nonneg
    (nn 70179410 h.p12.le w12) (nn 276040408 t156.le h.a123456))) (add_nonneg (add_nonneg (nn 189225280
    t156.le t456.le) (nn 167915089 t156.le t345.le)) (add_nonneg (nn 453276888 t146.le t123.le) (nn 59820688
    t136.le h.a123456)))) (add_nonneg (add_nonneg (add_nonneg (nn 102783984 t136.le h.p56.le) (nn 284459433
    t136.le t345.le)) (add_nonneg (nn 250590560 t136.le t234.le) (nn 100047352 t126.le t123.le)))
    (add_nonneg (add_nonneg (nn 8109728 t126.le w4) (nn 352855256 t145.le h.a123456)) (add_nonneg (nn
    515246720 t145.le h.p56.le) (nn 46282895 t145.le t456.le))))) (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (nn 139627408 t145.le t234.le) (nn 40920080 t145.le h.p46.le)) (add_nonneg (nn 272698280
    t145.le t245.le) (nn 119091616 t145.le w1))) (add_nonneg (add_nonneg (nn 311960664 t135.le t123.le) (nn
    392080681 t135.le t456.le)) (add_nonneg (nn 67266704 t135.le w8) (nn 227793736 t125.le h.p56.le))))
    (add_nonneg (add_nonneg (add_nonneg (nn 822465256 t125.le t234.le) (nn 214853560 t125.le w4))
    (add_nonneg (nn 118050928 t125.le w6) (nn 22739208 t125.le w8))) (add_nonneg (add_nonneg (nn 1982928
    t134.le h.a123456) (nn 5362815 t134.le t456.le)) (add_nonneg (nn 1982928 t134.le t234.le) (nn 226625208
    t124.le h.a123456))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 87212072
    t124.le h.p56.le) (add_nonneg (nn 156186432 t124.le t345.le) (nn 325133976 t123.le t123.le)))
    (add_nonneg (add_nonneg (nn 67855656 t123.le h.a123456) (nn 367442344 t123.le t456.le)) (add_nonneg (nn
    600533680 t123.le t345.le) (nn 492570056 t123.le t245.le)))) (add_nonneg (add_nonneg (add_nonneg (nn
    231556112 t123.le t235.le) (nn 54093392 t123.le h.p36.le)) (add_nonneg (nn 356009032 t123.le h.p24.le)
    (nn 223744104 t123.le w11))) (add_nonneg (add_nonneg (nn 70223642 h.a12356 t345.le) (nn 147572088
    h.a123456 h.p56.le)) (add_nonneg (nn 56973392 h.a123456 t236.le) (nn 162483304 h.a123456 h.p25.le)))))
    (add_nonneg (add_nonneg (add_nonneg (nn 18786960 h.a123456 w4) (add_nonneg (nn 7760448 h.a123456 w9) (nn
    28861152 h.a123456 w10))) (add_nonneg (add_nonneg (nn 369215888 h.p56.le h.p56.le) (nn 412651504
    h.p56.le t346.le)) (add_nonneg (nn 59723528 h.p56.le h.p26.le) (nn 290311936 h.p56.le h.p24.le))))
    (add_nonneg (add_nonneg (add_nonneg (nn 97297216 h.p56.le w8) (nn 165052892 h.p56.le w9)) (add_nonneg
    (nn 102088744 h.p56.le w11) (nn 796410472 t456.le t235.le))) (add_nonneg (add_nonneg (nn 194535712
    t456.le h.p36.le) (nn 224311265 t345.le h.p45.le)) (add_nonneg (nn 431856481 t345.le t256.le) (nn
    34223967 t345.le t246.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 45933009 t345.le
    h.p24.le) (add_nonneg (nn 4622425 t345.le h.p23.le) (nn 361632839 t345.le w1))) (add_nonneg (add_nonneg
    (nn 542971336 t234.le t356.le) (nn 69894448 t234.le t235.le)) (add_nonneg (nn 107204728 t234.le
    h.p35.le) (nn 97267856 h.p46.le h.p36.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 264166520 t235.le
    w1) (nn 466582528 t235.le w10)) (add_nonneg (nn 177397712 h.p26.le w6) (nn 87504744 w0 w11)))
    (add_nonneg (add_nonneg (nn 9763112 w1 w10) (nn 40920080 w3 w7)) (add_nonneg (nn 36596424 w3 w12) (nn
    236917416 w6 w11))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 171650224 w7 w12) (zz
    (1235016856) h.r1234)) (add_nonneg (zz (-302871464) h.r1235) (zz (-181213488) h.r1236))) (add_nonneg
    (add_nonneg (zz (1011979088) h.r1245) (zz (213994136) h.r1246)) (add_nonneg (zz (326739256) h.r1256) (zz
    (-287543000) h.r1345)))) (add_nonneg (add_nonneg (add_nonneg (zz (-453276888) h.r1346) (zz (286839160)
    h.r1356)) (add_nonneg (zz (-137430432) h.r1456) (zz (1611716872) h.r2345))) (add_nonneg (add_nonneg (zz
    (-195112920) h.r2346) (zz (556086360) h.r2356)) (add_nonneg (zz (-229347104) h.r2456) (zz (842925520)
    h.r3456))))))))) (by ring1)

theorem rot9 {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t136 : 0 < x.d13 - x.d16 + x.d36 - 1)
    (t146 : 0 < x.d14 - x.d16 + x.d46 - 1)
    (t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    (w0 : 0 ≤ x.d12 - x.d15 - x.d16 + x.d23 - x.d25 + x.d26 - x.d34 + x.d35 + x.d36 - x.d46)
    (w1 : 0 ≤ 2 * x.d12 - x.d14 - x.d16 + x.d24 + x.d26 - x.d34 + x.d36 - 2 * x.d46)
    (w3 : 0 ≤ x.d12 - x.d16 - x.d24 + x.d25 + 2 * x.d26 - x.d34 + x.d36 - x.d45 - x.d46)
    (w4 : 0 ≤ x.d12 - x.d13 + x.d14 + x.d15 - 2 * x.d16 + x.d26 - 2 * x.d34 + x.d36 - x.d46 + x.d56)
    (w6 : 0 ≤ x.d12 - x.d16 + x.d24 - x.d25 - x.d34 + x.d36 + x.d45 - x.d46)
    (w7 : 0 ≤ x.d12 + x.d13 - x.d14 - x.d15 + x.d26 + x.d36 - x.d46 - x.d56)
    (w8 : 0 ≤ x.d12 - x.d16 + x.d23 + x.d26 - x.d34 + x.d36 - x.d45 - x.d46)
    (w9 : 0 ≤ 2 * x.d12 - 2 * x.d16 + 2 * x.d26 - 2 * x.d34 + 2 * x.d36 - 2 * x.d46)
    (w10 : 0 ≤ x.d12 + x.d15 - x.d16 - x.d23 + x.d25 + x.d26 - x.d34 - x.d35 + x.d36 - x.d46)
    (w11 : 0 ≤ x.d14 - x.d16 - x.d24 + x.d26 - x.d34 + x.d36)
    (w12 : 0 ≤ x.d12 - x.d13 - x.d16 + x.d26 - x.d34 + x.d35 - x.d46 + x.d56)
    : False := by
  exact reject (plus (pp 1180704471 (unitPos x) t234)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 1074625488 (unitPos x).le h.a123456) (add_nonneg (nn 1025988264 (unitPos x).le
    h.p56.le) (nn 1023251094 (unitPos x).le t456.le))) (add_nonneg (add_nonneg (nn 2446050912 (unitPos x).le
    t345.le) (nn 210524942 h.p12.le t123.le)) (add_nonneg (nn 125552800 h.p12.le t246.le) (nn 20616648
    h.p12.le t236.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 397616200 h.p12.le t234.le) (nn 349774032
    h.p12.le h.a123456)) (add_nonneg (nn 189225280 h.p12.le h.p56.le) (nn 263601130 h.p12.le t456.le)))
    (add_nonneg (add_nonneg (nn 69041968 h.p12.le t156.le) (nn 213994136 h.p12.le h.p34.le)) (add_nonneg (nn
    232028728 h.p12.le t134.le) (nn 22923280 h.p12.le w1))))) (add_nonneg (add_nonneg (add_nonneg (nn
    210505840 t126.le h.p16.le) (add_nonneg (nn 83052064 t126.le h.p56.le) (nn 171650224 t125.le t345.le)))
    (add_nonneg (add_nonneg (nn 101470814 t123.le t123.le) (nn 148722606 t123.le h.p26.le)) (add_nonneg (nn
    8109728 t123.le h.p24.le) (nn 377769512 t123.le t246.le)))) (add_nonneg (add_nonneg (add_nonneg (nn
    182117688 t123.le t245.le) (nn 283771638 t123.le h.a123456)) (add_nonneg (nn 66843282 t123.le h.p16.le)
    (nn 171650224 t123.le h.p15.le))) (add_nonneg (add_nonneg (nn 93361086 t123.le t356.le) (nn 212892144
    t123.le t346.le)) (add_nonneg (nn 171650224 t123.le h.p14.le) (nn 101470814 t123.le h.p36.le))))))
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 8109728 t123.le h.p35.le) (add_nonneg (nn 70179410
    t123.le w12) (nn 276040408 h.p26.le h.a123456))) (add_nonneg (add_nonneg (nn 189225280 h.p26.le
    h.p56.le) (nn 167915089 h.p26.le t456.le)) (add_nonneg (nn 453276888 h.p25.le t234.le) (nn 59820688
    h.p24.le h.a123456)))) (add_nonneg (add_nonneg (add_nonneg (nn 102783984 h.p24.le h.p16.le) (nn
    284459433 h.p24.le t456.le)) (add_nonneg (nn 250590560 h.p24.le t345.le) (nn 100047352 h.p23.le
    t234.le))) (add_nonneg (add_nonneg (nn 8109728 h.p23.le w4) (nn 352855256 t256.le h.a123456))
    (add_nonneg (nn 515246720 t256.le h.p16.le) (nn 46282895 t256.le h.p56.le))))) (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 139627408 t256.le t345.le) (nn 40920080 t256.le h.p15.le)) (add_nonneg (nn
    272698280 t256.le t356.le) (nn 119091616 t256.le w1))) (add_nonneg (add_nonneg (nn 311960664 t246.le
    t234.le) (nn 392080681 t246.le h.p56.le)) (add_nonneg (nn 67266704 t246.le w8) (nn 227793736 t236.le
    h.p16.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 822465256 t236.le t345.le) (nn 214853560 t236.le
    w4)) (add_nonneg (nn 118050928 t236.le w6) (nn 22739208 t236.le w8))) (add_nonneg (add_nonneg (nn
    1982928 t245.le h.a123456) (nn 5362815 t245.le h.p56.le)) (add_nonneg (nn 1982928 t245.le t345.le) (nn
    226625208 t235.le h.a123456))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn
    87212072 t235.le h.p16.le) (add_nonneg (nn 156186432 t235.le t456.le) (nn 325133976 t234.le t234.le)))
    (add_nonneg (add_nonneg (nn 67855656 t234.le h.a123456) (nn 367442344 t234.le h.p56.le)) (add_nonneg (nn
    600533680 t234.le t456.le) (nn 492570056 t234.le t356.le)))) (add_nonneg (add_nonneg (add_nonneg (nn
    231556112 t234.le t346.le) (nn 54093392 t234.le h.p14.le)) (add_nonneg (nn 356009032 t234.le t135.le)
    (nn 223744104 t234.le w11))) (add_nonneg (add_nonneg (nn 70223642 h.a12346 t456.le) (nn 147572088
    h.a123456 h.p16.le)) (add_nonneg (nn 56973392 h.a123456 h.p34.le) (nn 162483304 h.a123456 t136.le)))))
    (add_nonneg (add_nonneg (add_nonneg (nn 18786960 h.a123456 w4) (add_nonneg (nn 7760448 h.a123456 w9) (nn
    28861152 h.a123456 w10))) (add_nonneg (add_nonneg (nn 369215888 h.p16.le h.p16.le) (nn 412651504
    h.p16.le h.p45.le)) (add_nonneg (nn 59723528 h.p16.le h.p13.le) (nn 290311936 h.p16.le t135.le))))
    (add_nonneg (add_nonneg (add_nonneg (nn 97297216 h.p16.le w8) (nn 165052892 h.p16.le w9)) (add_nonneg
    (nn 102088744 h.p16.le w11) (nn 796410472 h.p56.le t346.le))) (add_nonneg (add_nonneg (nn 194535712
    h.p56.le h.p14.le) (nn 224311265 t456.le t156.le)) (add_nonneg (nn 431856481 t456.le h.p36.le) (nn
    34223967 t456.le h.p35.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 45933009 t456.le
    t135.le) (add_nonneg (nn 4622425 t456.le t134.le) (nn 361632839 t456.le w1))) (add_nonneg (add_nonneg
    (nn 542971336 t345.le h.p46.le) (nn 69894448 t345.le t346.le)) (add_nonneg (nn 107204728 t345.le
    t146.le) (nn 97267856 h.p15.le h.p14.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 264166520 t346.le
    w1) (nn 466582528 t346.le w10)) (add_nonneg (nn 177397712 h.p13.le w6) (nn 87504744 w0 w11)))
    (add_nonneg (add_nonneg (nn 9763112 w1 w10) (nn 40920080 w3 w7)) (add_nonneg (nn 36596424 w3 w12) (nn
    236917416 w6 w11))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 171650224 w7 w12) (zz
    (750931904) h.r1234)) (add_nonneg (zz (-9043632) h.r1235) (zz (-382368368) h.r1236))) (add_nonneg
    (add_nonneg (zz (494196968) h.r1245) (zz (271510696) h.r1246)) (add_nonneg (zz (587005656) h.r1256) (zz
    (181587096) h.r1345)))) (add_nonneg (add_nonneg (add_nonneg (zz (-752759048) h.r1346) (zz (370390680)
    h.r1356)) (add_nonneg (zz (-481248352) h.r1456) (zz (1235016856) h.r2345))) (add_nonneg (add_nonneg (zz
    (-302871464) h.r2346) (zz (1011979088) h.r2356)) (add_nonneg (zz (-287543000) h.r2456) (zz (1611716872)
    h.r3456))))))))) (by ring1)

theorem rot10 {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t136 : 0 < x.d13 - x.d16 + x.d36 - 1)
    (t146 : 0 < x.d14 - x.d16 + x.d46 - 1)
    (t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    (w0 : 0 ≤ -x.d12 + x.d16 + x.d23 - x.d26 + x.d34 - x.d36 - x.d45 + x.d46)
    (w1 : 0 ≤ -x.d15 + 2 * x.d23 - x.d25 + x.d35 - x.d45)
    (w3 : 0 ≤ x.d13 + x.d23 - x.d35 + x.d36 - x.d45 - x.d56)
    (w4 : 0 ≤ x.d23 - x.d24 + x.d25 + x.d26 - 2 * x.d45)
    (w6 : 0 ≤ -x.d13 + x.d23 + x.d35 - x.d36 - x.d45 + x.d56)
    (w7 : 0 ≤ x.d23 + x.d24 - x.d25 - x.d26)
    (w8 : 0 ≤ x.d13 - x.d14 - x.d15 + x.d16 + x.d23 + x.d34 - x.d45 - x.d56)
    (w9 : 0 ≤ 2 * x.d23 - 2 * x.d45)
    (w10 : 0 ≤ x.d12 - x.d16 + x.d23 + x.d26 - x.d34 + x.d36 - x.d45 - x.d46)
    (w11 : 0 ≤ x.d15 + x.d25 - x.d35 - x.d45)
    (w12 : 0 ≤ -x.d12 + x.d14 + x.d23 - x.d24 - x.d45 + x.d46)
    : False := by
  exact reject (plus (pp 1180704471 (unitPos x) t345)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 1074625488 (unitPos x).le h.a123456) (add_nonneg (nn 1025988264 (unitPos x).le
    h.p16.le) (nn 1023251094 (unitPos x).le h.p56.le))) (add_nonneg (add_nonneg (nn 2446050912 (unitPos x).le
    t456.le) (nn 210524942 t123.le t234.le)) (add_nonneg (nn 125552800 t123.le h.p35.le) (nn 20616648
    t123.le h.p34.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 397616200 t123.le t345.le) (nn 349774032
    t123.le h.a123456)) (add_nonneg (nn 189225280 t123.le h.p16.le) (nn 263601130 t123.le h.p56.le)))
    (add_nonneg (add_nonneg (nn 69041968 t123.le h.p26.le) (nn 213994136 t123.le t145.le)) (add_nonneg (nn
    232028728 t123.le t245.le) (nn 22923280 t123.le w1))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (nn 210505840 h.p23.le h.p12.le) (nn 83052064 h.p23.le h.p16.le)) (add_nonneg (nn 171650224 t236.le
    t456.le) (nn 101470814 t234.le t234.le))) (add_nonneg (add_nonneg (nn 148722606 t234.le h.p13.le) (nn
    8109728 t234.le t135.le)) (add_nonneg (nn 377769512 t234.le h.p35.le) (nn 182117688 t234.le t356.le))))
    (add_nonneg (add_nonneg (add_nonneg (nn 283771638 t234.le h.a123456) (nn 66843282 t234.le h.p12.le))
    (add_nonneg (nn 171650224 t234.le t126.le) (nn 93361086 t234.le h.p46.le))) (add_nonneg (add_nonneg (nn
    212892144 t234.le h.p45.le) (nn 171650224 t234.le t125.le)) (add_nonneg (nn 101470814 t234.le h.p14.le)
    (nn 8109728 t234.le t146.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 70179410 t234.le
    w12) (add_nonneg (nn 276040408 h.p13.le h.a123456) (nn 189225280 h.p13.le h.p16.le))) (add_nonneg
    (add_nonneg (nn 167915089 h.p13.le h.p56.le) (nn 453276888 t136.le t345.le)) (add_nonneg (nn 59820688
    t135.le h.a123456) (nn 102783984 t135.le h.p12.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 284459433
    t135.le h.p56.le) (nn 250590560 t135.le t456.le)) (add_nonneg (nn 100047352 t134.le t345.le) (nn 8109728
    t134.le w4))) (add_nonneg (add_nonneg (nn 352855256 h.p36.le h.a123456) (nn 515246720 h.p36.le
    h.p12.le)) (add_nonneg (nn 46282895 h.p36.le h.p16.le) (nn 139627408 h.p36.le t456.le))))) (add_nonneg
    (add_nonneg (add_nonneg (add_nonneg (nn 40920080 h.p36.le t126.le) (nn 272698280 h.p36.le h.p46.le))
    (add_nonneg (nn 119091616 h.p36.le w1) (nn 311960664 h.p35.le t345.le))) (add_nonneg (add_nonneg (nn
    392080681 h.p35.le h.p16.le) (nn 67266704 h.p35.le w8)) (add_nonneg (nn 227793736 h.p34.le h.p12.le) (nn
    822465256 h.p34.le t456.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 214853560 h.p34.le w4) (nn
    118050928 h.p34.le w6)) (add_nonneg (nn 22739208 h.p34.le w8) (nn 1982928 t356.le h.a123456)))
    (add_nonneg (add_nonneg (nn 5362815 t356.le h.p16.le) (nn 1982928 t356.le t456.le)) (add_nonneg (nn
    226625208 t346.le h.a123456) (nn 87212072 t346.le h.p12.le))))))) (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 156186432 t346.le h.p56.le) (add_nonneg (nn 325133976 t345.le t345.le) (nn
    67855656 t345.le h.a123456))) (add_nonneg (add_nonneg (nn 367442344 t345.le h.p16.le) (nn 600533680
    t345.le h.p56.le)) (add_nonneg (nn 492570056 t345.le h.p46.le) (nn 231556112 t345.le h.p45.le))))
    (add_nonneg (add_nonneg (add_nonneg (nn 54093392 t345.le t125.le) (nn 356009032 t345.le t246.le))
    (add_nonneg (nn 223744104 t345.le w11) (nn 70223642 (unitPos x).le h.p56.le))) (add_nonneg (add_nonneg (nn
    70223642 h.p56.le h.p56.le) (nn 70223642 h.a123456 h.p56.le)) (add_nonneg (nn 147572088 h.a123456
    h.p12.le) (nn 56973392 h.a123456 t145.le))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn
    162483304 h.a123456 h.p24.le) (nn 18786960 h.a123456 w4)) (add_nonneg (nn 7760448 h.a123456 w9) (nn
    28861152 h.a123456 w10))) (add_nonneg (add_nonneg (nn 369215888 h.p12.le h.p12.le) (nn 412651504
    h.p12.le t156.le)) (add_nonneg (nn 59723528 h.p12.le t124.le) (nn 290311936 h.p12.le t246.le))))
    (add_nonneg (add_nonneg (add_nonneg (nn 97297216 h.p12.le w8) (nn 165052892 h.p12.le w9)) (add_nonneg
    (nn 102088744 h.p12.le w11) (nn 796410472 h.p16.le h.p45.le))) (add_nonneg (add_nonneg (nn 194535712
    h.p16.le t125.le) (nn 224311265 h.p56.le h.p26.le)) (add_nonneg (nn 431856481 h.p56.le h.p14.le) (nn
    34223967 h.p56.le t146.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 45933009 h.p56.le
    t246.le) (add_nonneg (nn 4622425 h.p56.le t245.le) (nn 361632839 h.p56.le w1))) (add_nonneg (add_nonneg
    (nn 542971336 t456.le h.p15.le) (nn 69894448 t456.le h.p45.le)) (add_nonneg (nn 107204728 t456.le
    h.p25.le) (nn 97267856 t126.le t125.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 264166520 h.p45.le
    w1) (nn 466582528 h.p45.le w10)) (add_nonneg (nn 177397712 t124.le w6) (nn 87504744 w0 w11)))
    (add_nonneg (add_nonneg (nn 9763112 w1 w10) (nn 40920080 w3 w7)) (add_nonneg (nn 36596424 w3 w12) (nn
    236917416 w6 w11))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 171650224 w7 w12) (zz
    (359519904) h.r1234)) (add_nonneg (zz (14775760) h.r1235) (zz (101852320) h.r1236))) (add_nonneg
    (add_nonneg (zz (179759952) h.r1245) (zz (179759952) h.r1246)) (add_nonneg (zz (194535712) h.r1256) (zz
    (181213488) h.r1345)))) (add_nonneg (add_nonneg (add_nonneg (zz (-213994136) h.r1346) (zz (453276888)
    h.r1356)) (add_nonneg (zz (195112920) h.r1456) (zz (750931904) h.r2345))) (add_nonneg (add_nonneg (zz
    (-9043632) h.r2346) (zz (494196968) h.r2356)) (add_nonneg (zz (181587096) h.r2456) (zz (1235016856)
    h.r3456))))))))) (by ring1)

theorem rot11 {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t136 : 0 < x.d13 - x.d16 + x.d36 - 1)
    (t146 : 0 < x.d14 - x.d16 + x.d46 - 1)
    (t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    (w0 : 0 ≤ x.d13 - x.d14 - x.d15 + x.d16 - x.d23 + x.d34 + x.d45 - x.d56)
    (w1 : 0 ≤ -x.d12 + x.d13 - x.d14 - x.d15 + 2 * x.d16 - x.d26 + 2 * x.d34 - x.d36 + x.d46 - x.d56)
    (w3 : 0 ≤ x.d12 + x.d13 - 2 * x.d14 - x.d15 + x.d16 + x.d24 + x.d34 - x.d46 - x.d56)
    (w4 : 0 ≤ 2 * x.d13 - x.d14 - x.d15 + x.d16 + x.d34 - x.d35 + x.d36 - 2 * x.d56)
    (w6 : 0 ≤ -x.d12 + x.d13 - x.d15 + x.d16 - x.d24 + x.d34 + x.d46 - x.d56)
    (w7 : 0 ≤ -x.d14 - x.d15 + x.d16 + x.d34 + x.d35 - x.d36)
    (w8 : 0 ≤ x.d13 - x.d14 - x.d15 + x.d16 + x.d24 - x.d25 - x.d26 + x.d34 + x.d45 - x.d56)
    (w9 : 0 ≤ 2 * x.d13 - 2 * x.d14 - 2 * x.d15 + 2 * x.d16 + 2 * x.d34 - 2 * x.d56)
    (w10 : 0 ≤ x.d13 - x.d14 - x.d15 + x.d16 + x.d23 + x.d34 - x.d45 - x.d56)
    (w11 : 0 ≤ x.d12 + x.d13 - x.d14 - x.d15 + x.d26 + x.d36 - x.d46 - x.d56)
    (w12 : 0 ≤ x.d13 - x.d14 + x.d16 - x.d23 + x.d25 + x.d34 - x.d35 - x.d56)
    : False := by
  exact reject (plus (pp 1180704471 (unitPos x) t456)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 1074625488 (unitPos x).le h.a123456) (add_nonneg (nn 1025988264 (unitPos x).le
    h.p12.le) (nn 1023251094 (unitPos x).le h.p16.le))) (add_nonneg (add_nonneg (nn 2446050912 (unitPos x).le
    h.p56.le) (nn 210524942 t234.le t345.le)) (add_nonneg (nn 125552800 t234.le t146.le) (nn 20616648
    t234.le t145.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 397616200 t234.le t456.le) (nn 349774032
    t234.le h.a123456)) (add_nonneg (nn 189225280 t234.le h.p12.le) (nn 263601130 t234.le h.p16.le)))
    (add_nonneg (add_nonneg (nn 69041968 t234.le h.p13.le) (nn 213994136 t234.le t256.le)) (add_nonneg (nn
    232028728 t234.le t356.le) (nn 22923280 t234.le w1))))) (add_nonneg (add_nonneg (add_nonneg (nn
    210505840 t134.le t123.le) (add_nonneg (nn 83052064 t134.le h.p12.le) (nn 171650224 h.p34.le h.p56.le)))
    (add_nonneg (add_nonneg (nn 101470814 t345.le t345.le) (nn 148722606 t345.le t124.le)) (add_nonneg (nn
    8109728 t345.le t246.le) (nn 377769512 t345.le t146.le)))) (add_nonneg (add_nonneg (add_nonneg (nn
    182117688 t345.le h.p46.le) (nn 283771638 t345.le h.a123456)) (add_nonneg (nn 66843282 t345.le t123.le)
    (nn 171650224 t345.le h.p23.le))) (add_nonneg (add_nonneg (nn 93361086 t345.le h.p15.le) (nn 212892144
    t345.le t156.le)) (add_nonneg (nn 171650224 t345.le t236.le) (nn 101470814 t345.le t125.le))))))
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 8109728 t345.le h.p25.le) (add_nonneg (nn 70179410
    t345.le w12) (nn 276040408 t124.le h.a123456))) (add_nonneg (add_nonneg (nn 189225280 t124.le h.p12.le)
    (nn 167915089 t124.le h.p16.le)) (add_nonneg (nn 453276888 h.p24.le t456.le) (nn 59820688 t246.le
    h.a123456)))) (add_nonneg (add_nonneg (add_nonneg (nn 102783984 t246.le t123.le) (nn 284459433 t246.le
    h.p16.le)) (add_nonneg (nn 250590560 t246.le h.p56.le) (nn 100047352 t245.le t456.le))) (add_nonneg
    (add_nonneg (nn 8109728 t245.le w4) (nn 352855256 h.p14.le h.a123456)) (add_nonneg (nn 515246720
    h.p14.le t123.le) (nn 46282895 h.p14.le h.p12.le))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (nn 139627408 h.p14.le h.p56.le) (nn 40920080 h.p14.le h.p23.le)) (add_nonneg (nn 272698280 h.p14.le
    h.p15.le) (nn 119091616 h.p14.le w1))) (add_nonneg (add_nonneg (nn 311960664 t146.le t456.le) (nn
    392080681 t146.le h.p12.le)) (add_nonneg (nn 67266704 t146.le w8) (nn 227793736 t145.le t123.le))))
    (add_nonneg (add_nonneg (add_nonneg (nn 822465256 t145.le h.p56.le) (nn 214853560 t145.le w4))
    (add_nonneg (nn 118050928 t145.le w6) (nn 22739208 t145.le w8))) (add_nonneg (add_nonneg (nn 1982928
    h.p46.le h.a123456) (nn 5362815 h.p46.le h.p12.le)) (add_nonneg (nn 1982928 h.p46.le h.p56.le) (nn
    226625208 h.p45.le h.a123456))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn
    87212072 h.p45.le t123.le) (add_nonneg (nn 156186432 h.p45.le h.p16.le) (nn 325133976 t456.le t456.le)))
    (add_nonneg (add_nonneg (nn 67855656 t456.le h.a123456) (nn 367442344 t456.le h.p12.le)) (add_nonneg (nn
    600533680 t456.le h.p16.le) (nn 492570056 t456.le h.p15.le)))) (add_nonneg (add_nonneg (add_nonneg (nn
    231556112 t456.le t156.le) (nn 54093392 t456.le t236.le)) (add_nonneg (nn 356009032 t456.le h.p35.le)
    (nn 223744104 t456.le w11))) (add_nonneg (add_nonneg (nn 70223642 (unitPos x).le h.p16.le) (nn 70223642
    h.p16.le h.p16.le)) (add_nonneg (nn 70223642 h.a123456 h.p16.le) (nn 147572088 h.a123456 t123.le)))))
    (add_nonneg (add_nonneg (add_nonneg (nn 56973392 h.a123456 t256.le) (add_nonneg (nn 162483304 h.a123456
    t135.le) (nn 18786960 h.a123456 w4))) (add_nonneg (add_nonneg (nn 7760448 h.a123456 w9) (nn 28861152
    h.a123456 w10)) (add_nonneg (nn 369215888 t123.le t123.le) (nn 412651504 t123.le h.p26.le))))
    (add_nonneg (add_nonneg (add_nonneg (nn 59723528 t123.le t235.le) (nn 290311936 t123.le h.p35.le))
    (add_nonneg (nn 97297216 t123.le w8) (nn 165052892 t123.le w9))) (add_nonneg (add_nonneg (nn 102088744
    t123.le w11) (nn 796410472 h.p12.le t156.le)) (add_nonneg (nn 194535712 h.p12.le t236.le) (nn 224311265
    h.p16.le h.p13.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 431856481 h.p16.le t125.le)
    (add_nonneg (nn 34223967 h.p16.le h.p25.le) (nn 45933009 h.p16.le h.p35.le))) (add_nonneg (add_nonneg
    (nn 4622425 h.p16.le t356.le) (nn 361632839 h.p16.le w1)) (add_nonneg (nn 542971336 h.p56.le t126.le)
    (nn 69894448 h.p56.le t156.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 107204728 h.p56.le t136.le)
    (nn 97267856 h.p23.le t236.le)) (add_nonneg (nn 264166520 t156.le w1) (nn 466582528 t156.le w10)))
    (add_nonneg (add_nonneg (nn 177397712 t235.le w6) (nn 87504744 w0 w11)) (add_nonneg (nn 9763112 w1 w10)
    (nn 40920080 w3 w7))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 36596424 w3 w12) (nn
    236917416 w6 w11)) (add_nonneg (nn 171650224 w7 w12) (zz (476147984) h.r1234))) (add_nonneg (add_nonneg
    (zz (326739256) h.r1245) (zz (286839160) h.r1246)) (add_nonneg (zz (556086360) h.r1256) (zz (382368368)
    h.r1345)))) (add_nonneg (add_nonneg (add_nonneg (zz (-271510696) h.r1346) (zz (752759048) h.r1356))
    (add_nonneg (zz (302871464) h.r1456) (zz (359519904) h.r2345))) (add_nonneg (add_nonneg (zz (14775760)
    h.r2346) (zz (179759952) h.r2356)) (add_nonneg (zz (181213488) h.r2456) (zz (750931904) h.r3456)))))))))
    (by ring1)

theorem rot12 {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t136 : 0 < x.d13 - x.d16 + x.d36 - 1)
    (t146 : 0 < x.d14 - x.d16 + x.d46 - 1)
    (t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    (w0 : 0 ≤ -x.d13 + x.d14 + x.d15 - x.d16 + x.d24 - x.d25 - x.d26 - x.d34 + x.d45 + x.d56)
    (w1 : 0 ≤ -x.d23 + x.d24 - x.d25 - x.d26 + 2 * x.d45)
    (w3 : 0 ≤ -x.d15 + x.d23 + x.d24 - 2 * x.d25 - x.d26 + x.d35 + x.d45)
    (w4 : 0 ≤ x.d12 - x.d14 + 2 * x.d24 - x.d25 - x.d26 + x.d45 - x.d46)
    (w6 : 0 ≤ x.d15 - x.d23 + x.d24 - x.d26 - x.d35 + x.d45)
    (w7 : 0 ≤ -x.d12 + x.d14 - x.d25 - x.d26 + x.d45 + x.d46)
    (w8 : 0 ≤ -x.d13 + x.d24 - x.d25 - x.d26 + x.d35 - x.d36 + x.d45 + x.d56)
    (w9 : 0 ≤ 2 * x.d24 - 2 * x.d25 - 2 * x.d26 + 2 * x.d45)
    (w10 : 0 ≤ x.d13 - x.d14 - x.d15 + x.d16 + x.d24 - x.d25 - x.d26 + x.d34 + x.d45 - x.d56)
    (w11 : 0 ≤ x.d23 + x.d24 - x.d25 - x.d26)
    (w12 : 0 ≤ x.d12 - x.d16 + x.d24 - x.d25 - x.d34 + x.d36 + x.d45 - x.d46)
    : False := by
  exact reject (plus (pp 1180704471 (unitPos x) h.p56)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 1074625488 (unitPos x).le h.a123456) (add_nonneg (nn 1025988264 (unitPos x).le
    t123.le) (nn 1023251094 (unitPos x).le h.p12.le))) (add_nonneg (add_nonneg (nn 2446050912 (unitPos x).le
    h.p16.le) (nn 210524942 t345.le t456.le)) (add_nonneg (nn 125552800 t345.le h.p25.le) (nn 20616648
    t345.le t256.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 397616200 t345.le h.p56.le) (nn 349774032
    t345.le h.a123456)) (add_nonneg (nn 189225280 t345.le t123.le) (nn 263601130 t345.le h.p12.le)))
    (add_nonneg (add_nonneg (nn 69041968 t345.le t124.le) (nn 213994136 t345.le h.p36.le)) (add_nonneg (nn
    232028728 t345.le h.p46.le) (nn 22923280 t345.le w1))))) (add_nonneg (add_nonneg (add_nonneg (nn
    210505840 t245.le t234.le) (add_nonneg (nn 83052064 t245.le t123.le) (nn 171650224 t145.le h.p16.le)))
    (add_nonneg (add_nonneg (nn 101470814 t456.le t456.le) (nn 148722606 t456.le t235.le)) (add_nonneg (nn
    8109728 t456.le h.p35.le) (nn 377769512 t456.le h.p25.le)))) (add_nonneg (add_nonneg (add_nonneg (nn
    182117688 t456.le h.p15.le) (nn 283771638 t456.le h.a123456)) (add_nonneg (nn 66843282 t456.le t234.le)
    (nn 171650224 t456.le t134.le))) (add_nonneg (add_nonneg (nn 93361086 t456.le t126.le) (nn 212892144
    t456.le h.p26.le)) (add_nonneg (nn 171650224 t456.le h.p34.le) (nn 101470814 t456.le t236.le))))))
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 8109728 t456.le t136.le) (add_nonneg (nn 70179410
    t456.le w12) (nn 276040408 t235.le h.a123456))) (add_nonneg (add_nonneg (nn 189225280 t235.le t123.le)
    (nn 167915089 t235.le h.p12.le)) (add_nonneg (nn 453276888 t135.le h.p56.le) (nn 59820688 h.p35.le
    h.a123456)))) (add_nonneg (add_nonneg (add_nonneg (nn 102783984 h.p35.le t234.le) (nn 284459433 h.p35.le
    h.p12.le)) (add_nonneg (nn 250590560 h.p35.le h.p16.le) (nn 100047352 t356.le h.p56.le))) (add_nonneg
    (add_nonneg (nn 8109728 t356.le w4) (nn 352855256 t125.le h.a123456)) (add_nonneg (nn 515246720 t125.le
    t234.le) (nn 46282895 t125.le t123.le))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 139627408
    t125.le h.p16.le) (nn 40920080 t125.le t134.le)) (add_nonneg (nn 272698280 t125.le t126.le) (nn
    119091616 t125.le w1))) (add_nonneg (add_nonneg (nn 311960664 h.p25.le h.p56.le) (nn 392080681 h.p25.le
    t123.le)) (add_nonneg (nn 67266704 h.p25.le w8) (nn 227793736 t256.le t234.le)))) (add_nonneg
    (add_nonneg (add_nonneg (nn 822465256 t256.le h.p16.le) (nn 214853560 t256.le w4)) (add_nonneg (nn
    118050928 t256.le w6) (nn 22739208 t256.le w8))) (add_nonneg (add_nonneg (nn 1982928 h.p15.le h.a123456)
    (nn 5362815 h.p15.le t123.le)) (add_nonneg (nn 1982928 h.p15.le h.p16.le) (nn 226625208 t156.le
    h.a123456))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 87212072 t156.le
    t234.le) (add_nonneg (nn 156186432 t156.le h.p12.le) (nn 325133976 h.p56.le h.p56.le))) (add_nonneg
    (add_nonneg (nn 67855656 h.p56.le h.a123456) (nn 367442344 h.p56.le t123.le)) (add_nonneg (nn 600533680
    h.p56.le h.p12.le) (nn 492570056 h.p56.le t126.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 231556112
    h.p56.le h.p26.le) (nn 54093392 h.p56.le h.p34.le)) (add_nonneg (nn 356009032 h.p56.le t146.le) (nn
    223744104 h.p56.le w11))) (add_nonneg (add_nonneg (nn 70223642 (unitPos x).le h.p12.le) (nn 70223642
    h.p12.le h.p12.le)) (add_nonneg (nn 70223642 h.a123456 h.p12.le) (nn 147572088 h.a123456 t234.le)))))
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 56973392 h.a123456 h.p36.le) (nn 162483304 h.a123456
    t246.le)) (add_nonneg (nn 18786960 h.a123456 w4) (nn 7760448 h.a123456 w9))) (add_nonneg (add_nonneg (nn
    28861152 h.a123456 w10) (nn 369215888 t234.le t234.le)) (add_nonneg (nn 412651504 t234.le h.p13.le) (nn
    59723528 t234.le t346.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 290311936 t234.le t146.le) (nn
    97297216 t234.le w8)) (add_nonneg (nn 165052892 t234.le w9) (nn 102088744 t234.le w11))) (add_nonneg
    (add_nonneg (nn 796410472 t123.le h.p26.le) (nn 194535712 t123.le h.p34.le)) (add_nonneg (nn 224311265
    h.p12.le t124.le) (nn 431856481 h.p12.le t236.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (nn 34223967 h.p12.le t136.le) (add_nonneg (nn 45933009 h.p12.le t146.le) (nn 4622425 h.p12.le
    h.p46.le))) (add_nonneg (add_nonneg (nn 361632839 h.p12.le w1) (nn 542971336 h.p16.le h.p23.le))
    (add_nonneg (nn 69894448 h.p16.le h.p26.le) (nn 107204728 h.p16.le h.p24.le)))) (add_nonneg (add_nonneg
    (add_nonneg (nn 97267856 t134.le h.p34.le) (nn 264166520 h.p26.le w1)) (add_nonneg (nn 466582528
    h.p26.le w10) (nn 177397712 t346.le w6))) (add_nonneg (add_nonneg (nn 87504744 w0 w11) (nn 9763112 w1
    w10)) (add_nonneg (nn 40920080 w3 w7) (nn 36596424 w3 w12))))) (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (nn 236917416 w6 w11) (nn 171650224 w7 w12)) (add_nonneg (zz (476147984) h.r1234) (zz
    (137430432) h.r1235))) (add_nonneg (add_nonneg (zz (229347104) h.r1236) (zz (587005656) h.r1245))
    (add_nonneg (zz (370390680) h.r1246) (zz (1011979088) h.r1256)))) (add_nonneg (add_nonneg (add_nonneg
    (zz (-101852320) h.r1345) (zz (-179759952) h.r1346)) (add_nonneg (zz (213994136) h.r1356) (zz (9043632)
    h.r1456))) (add_nonneg (add_nonneg (zz (476147984) h.r2345) (zz (326739256) h.r2356)) (add_nonneg (zz
    (382368368) h.r2456) (zz (359519904) h.r3456))))))))) (by ring1)

theorem rot13 {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t136 : 0 < x.d13 - x.d16 + x.d36 - 1)
    (t146 : 0 < x.d14 - x.d16 + x.d46 - 1)
    (w0 : 0 ≤ -x.d13 - x.d24 + x.d25 + x.d26 + x.d35 - x.d36 - x.d45 + x.d56)
    (w1 : 0 ≤ -2 * x.d13 + x.d14 + x.d15 - x.d16 - x.d34 + x.d35 - x.d36 + 2 * x.d56)
    (w3 : 0 ≤ -x.d12 - x.d13 + x.d16 - x.d26 + x.d34 + x.d35 - 2 * x.d36 + x.d46 + x.d56)
    (w4 : 0 ≤ -x.d13 - x.d15 + x.d23 - x.d25 + 2 * x.d35 - x.d36 + x.d56)
    (w6 : 0 ≤ x.d12 - x.d13 - x.d16 + x.d26 - x.d34 + x.d35 - x.d46 + x.d56)
    (w7 : 0 ≤ -x.d13 + x.d15 - x.d23 + x.d25 - x.d36 + x.d56)
    (w8 : 0 ≤ -x.d12 - x.d13 + x.d14 - x.d24 + x.d35 - x.d36 + x.d46 + x.d56)
    (w9 : 0 ≤ -2 * x.d13 + 2 * x.d35 - 2 * x.d36 + 2 * x.d56)
    (w10 : 0 ≤ -x.d13 + x.d24 - x.d25 - x.d26 + x.d35 - x.d36 + x.d45 + x.d56)
    (w11 : 0 ≤ -x.d14 - x.d15 + x.d16 + x.d34 + x.d35 - x.d36)
    (w12 : 0 ≤ -x.d13 + x.d23 + x.d35 - x.d36 - x.d45 + x.d56)
    : False := by
  exact reject (plus (pp 1180704471 (unitPos x) h.p16)     (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (nn 1074625488 (unitPos x).le h.a123456) (add_nonneg (nn 1025988264 (unitPos x).le
    t234.le) (nn 1023251094 (unitPos x).le t123.le))) (add_nonneg (add_nonneg (nn 2446050912 (unitPos x).le
    h.p12.le) (nn 210524942 t456.le h.p56.le)) (add_nonneg (nn 125552800 t456.le t136.le) (nn 20616648
    t456.le h.p36.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 397616200 t456.le h.p16.le) (nn 349774032
    t456.le h.a123456)) (add_nonneg (nn 189225280 t456.le t234.le) (nn 263601130 t456.le t123.le)))
    (add_nonneg (add_nonneg (nn 69041968 t456.le t235.le) (nn 213994136 t456.le h.p14.le)) (add_nonneg (nn
    232028728 t456.le h.p15.le) (nn 22923280 t456.le w1))))) (add_nonneg (add_nonneg (add_nonneg (nn
    210505840 t356.le t345.le) (add_nonneg (nn 83052064 t356.le t234.le) (nn 171650224 t256.le h.p12.le)))
    (add_nonneg (add_nonneg (nn 101470814 h.p56.le h.p56.le) (nn 148722606 h.p56.le t346.le)) (add_nonneg
    (nn 8109728 h.p56.le t146.le) (nn 377769512 h.p56.le t136.le)))) (add_nonneg (add_nonneg (add_nonneg (nn
    182117688 h.p56.le t126.le) (nn 283771638 h.p56.le h.a123456)) (add_nonneg (nn 66843282 h.p56.le
    t345.le) (nn 171650224 h.p56.le t245.le))) (add_nonneg (add_nonneg (nn 93361086 h.p56.le h.p23.le) (nn
    212892144 h.p56.le h.p13.le)) (add_nonneg (nn 171650224 h.p56.le t145.le) (nn 101470814 h.p56.le
    h.p34.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 8109728 h.p56.le h.p24.le)
    (add_nonneg (nn 70179410 h.p56.le w12) (nn 276040408 t346.le h.a123456))) (add_nonneg (add_nonneg (nn
    189225280 t346.le t234.le) (nn 167915089 t346.le t123.le)) (add_nonneg (nn 453276888 t246.le h.p16.le)
    (nn 59820688 t146.le h.a123456)))) (add_nonneg (add_nonneg (add_nonneg (nn 102783984 t146.le t345.le)
    (nn 284459433 t146.le t123.le)) (add_nonneg (nn 250590560 t146.le h.p12.le) (nn 100047352 h.p46.le
    h.p16.le))) (add_nonneg (add_nonneg (nn 8109728 h.p46.le w4) (nn 352855256 t236.le h.a123456))
    (add_nonneg (nn 515246720 t236.le t345.le) (nn 46282895 t236.le t234.le))))) (add_nonneg (add_nonneg
    (add_nonneg (nn 139627408 t236.le h.p12.le) (add_nonneg (nn 40920080 t236.le t245.le) (nn 272698280
    t236.le h.p23.le))) (add_nonneg (add_nonneg (nn 119091616 t236.le w1) (nn 311960664 t136.le h.p16.le))
    (add_nonneg (nn 392080681 t136.le t234.le) (nn 67266704 t136.le w8)))) (add_nonneg (add_nonneg
    (add_nonneg (nn 227793736 h.p36.le t345.le) (nn 822465256 h.p36.le h.p12.le)) (add_nonneg (nn 214853560
    h.p36.le w4) (nn 118050928 h.p36.le w6))) (add_nonneg (add_nonneg (nn 22739208 h.p36.le w8) (nn 1982928
    t126.le h.a123456)) (add_nonneg (nn 5362815 t126.le t234.le) (nn 1982928 t126.le h.p12.le)))))))
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 226625208 h.p26.le h.a123456)
    (add_nonneg (nn 87212072 h.p26.le t345.le) (nn 156186432 h.p26.le t123.le))) (add_nonneg (add_nonneg (nn
    325133976 h.p16.le h.p16.le) (nn 67855656 h.p16.le h.a123456)) (add_nonneg (nn 367442344 h.p16.le
    t234.le) (nn 600533680 h.p16.le t123.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 492570056 h.p16.le
    h.p23.le) (nn 231556112 h.p16.le h.p13.le)) (add_nonneg (nn 54093392 h.p16.le t145.le) (nn 356009032
    h.p16.le h.p25.le))) (add_nonneg (add_nonneg (nn 223744104 h.p16.le w11) (nn 70223642 h.a13456 t123.le))
    (add_nonneg (nn 147572088 h.a123456 t345.le) (nn 56973392 h.a123456 h.p14.le))))) (add_nonneg
    (add_nonneg (add_nonneg (nn 162483304 h.a123456 h.p35.le) (add_nonneg (nn 18786960 h.a123456 w4) (nn
    7760448 h.a123456 w9))) (add_nonneg (add_nonneg (nn 28861152 h.a123456 w10) (nn 369215888 t345.le
    t345.le)) (add_nonneg (nn 412651504 t345.le t124.le) (nn 59723528 t345.le h.p45.le)))) (add_nonneg
    (add_nonneg (add_nonneg (nn 290311936 t345.le h.p25.le) (nn 97297216 t345.le w8)) (add_nonneg (nn
    165052892 t345.le w9) (nn 102088744 t345.le w11))) (add_nonneg (add_nonneg (nn 796410472 t234.le
    h.p13.le) (nn 194535712 t234.le t145.le)) (add_nonneg (nn 224311265 t123.le t235.le) (nn 431856481
    t123.le h.p34.le)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 34223967 t123.le h.p24.le)
    (add_nonneg (nn 45933009 t123.le h.p25.le) (nn 4622425 t123.le h.p15.le))) (add_nonneg (add_nonneg (nn
    361632839 t123.le w1) (nn 542971336 h.p12.le t134.le)) (add_nonneg (nn 69894448 h.p12.le h.p13.le) (nn
    107204728 h.p12.le t135.le)))) (add_nonneg (add_nonneg (add_nonneg (nn 97267856 t245.le t145.le) (nn
    264166520 h.p13.le w1)) (add_nonneg (nn 466582528 h.p13.le w10) (nn 177397712 h.p45.le w6))) (add_nonneg
    (add_nonneg (nn 87504744 w0 w11) (nn 9763112 w1 w10)) (add_nonneg (nn 40920080 w3 w7) (nn 36596424 w3
    w12))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn 236917416 w6 w11) (nn 171650224 w7 w12))
    (add_nonneg (zz (842925520) h.r1234) (zz (481248352) h.r1235))) (add_nonneg (add_nonneg (zz (287543000)
    h.r1236) (zz (194535712) h.r1245)) (add_nonneg (zz (453276888) h.r1246) (zz (494196968) h.r1256))))
    (add_nonneg (add_nonneg (add_nonneg (zz (-286839160) h.r1346) (zz (271510696) h.r1356)) (add_nonneg (zz
    (-14775760) h.r1456) (zz (476147984) h.r2345))) (add_nonneg (add_nonneg (zz (137430432) h.r2346) (zz
    (587005656) h.r2356)) (add_nonneg (zz (-101852320) h.r2456) (zz (476147984) h.r3456))))))))) (by ring1)

omit [Field F] [IsStrictOrderedRing F] in
private theorem max14 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : F) :
    ∃ m : F, (m = a0 ∨ m = a1 ∨ m = a2 ∨ m = a3 ∨ m = a4 ∨ m = a5 ∨ m = a6 ∨ m = a7 ∨ m = a8 ∨ m = a9 ∨ m = a10 ∨ m = a11 ∨ m = a12 ∨ m = a13) ∧
      a0 ≤ m ∧ a1 ≤ m ∧ a2 ≤ m ∧ a3 ≤ m ∧ a4 ≤ m ∧ a5 ≤ m ∧ a6 ≤ m ∧ a7 ≤ m ∧ a8 ≤ m ∧ a9 ≤ m ∧ a10 ≤ m ∧ a11 ≤ m ∧ a12 ≤ m ∧ a13 ≤ m := by
  let S : Finset F := {a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13}
  obtain ⟨m,hm,h⟩ := Finset.exists_max_image S id (by exact ⟨a0,by simp [S]⟩)
  refine ⟨m, by simpa [S] using hm, ?_⟩
  exact ⟨h a0 (by simp [S]), h a1 (by simp [S]), h a2 (by simp [S]), h a3 (by simp [S]), h a4 (by simp [S]), h a5 (by simp [S]), h a6 (by simp [S]), h a7 (by simp [S]), h a8 (by simp [S]), h a9 (by simp [S]), h a10 (by simp [S]), h a11 (by simp [S]), h a12 (by simp [S]), h a13 (by simp [S])⟩

theorem leaf0 {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (t136 : 0 < x.d13 - x.d16 + x.d36 - 1)
    (t146 : 0 < x.d14 - x.d16 + x.d46 - 1)
    (t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    : False := by
  obtain ⟨m, hm, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
    max14
      (x.d13 - x.d35 + x.d36 - x.d56)
      (x.d12 - x.d14 + x.d24 - x.d46)
      (-x.d15 + x.d23 - x.d25 + x.d35)
      (-x.d12 + x.d16 - x.d26 + x.d34 - x.d36 + x.d46)
      (-x.d23 + x.d45)
      (-x.d13 + x.d14 + x.d15 - x.d16 - x.d34 + x.d56)
      (-x.d24 + x.d25 + x.d26 - x.d45)
      (x.d23 - x.d45)
      (x.d13 - x.d14 - x.d15 + x.d16 + x.d34 - x.d56)
      (x.d24 - x.d25 - x.d26 + x.d45)
      (-x.d13 + x.d35 - x.d36 + x.d56)
      (-x.d12 + x.d14 - x.d24 + x.d46)
      (x.d15 - x.d23 + x.d25 - x.d35)
      (x.d12 - x.d16 + x.d26 - x.d34 + x.d36 - x.d46)
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply rot0 h
    · exact t123
    · exact t234
    · exact t345
    · exact t456
    · exact t124
    · exact t134
    · exact t235
    · exact t245
    · exact t346
    · exact t356
    · exact t125
    · exact t135
    · exact t236
    · exact t246
    · exact t256
    · exact t126
    · exact t136
    · exact t146
    · exact t156
    · linarith only [h1]
    · linarith only [h2]
    · linarith only [h4]
    · linarith only [h5]
    · linarith only [h7]
    · linarith only [h8]
    · linarith only [h9]
    · linarith only [h10]
    · linarith only [h11]
    · linarith only [h12]
    · linarith only [h13]
  · apply rot1 h
    · exact t123
    · exact t234
    · exact t345
    · exact t456
    · exact t124
    · exact t134
    · exact t235
    · exact t245
    · exact t346
    · exact t356
    · exact t125
    · exact t135
    · exact t145
    · exact t236
    · exact t246
    · exact t136
    · exact t146
    · exact t156
    · linarith only [h2]
    · linarith only [h3]
    · linarith only [h5]
    · linarith only [h6]
    · linarith only [h8]
    · linarith only [h9]
    · linarith only [h10]
    · linarith only [h11]
    · linarith only [h12]
    · linarith only [h13]
    · linarith only [h7]
  · apply rot2 h
    · exact t123
    · exact t234
    · exact t345
    · exact t456
    · exact t124
    · exact t134
    · exact t235
    · exact t245
    · exact t346
    · exact t356
    · exact t125
    · exact t135
    · exact t145
    · exact t236
    · exact t246
    · exact t256
    · exact t126
    · exact t136
    · exact t146
    · exact t156
    · linarith only [h3]
    · linarith only [h4]
    · linarith only [h6]
    · linarith only [h0]
    · linarith only [h9]
    · linarith only [h10]
    · linarith only [h11]
    · linarith only [h12]
    · linarith only [h13]
    · linarith only [h7]
    · linarith only [h8]
  · apply rot3 h
    · exact t123
    · exact t234
    · exact t345
    · exact t456
    · exact t124
    · exact t235
    · exact t245
    · exact t346
    · exact t356
    · exact t125
    · exact t135
    · exact t145
    · exact t236
    · exact t246
    · exact t256
    · exact t126
    · exact t136
    · exact t146
    · exact t156
    · linarith only [h4]
    · linarith only [h5]
    · linarith only [h0]
    · linarith only [h1]
    · linarith only [h10]
    · linarith only [h11]
    · linarith only [h12]
    · linarith only [h13]
    · linarith only [h7]
    · linarith only [h8]
    · linarith only [h9]
  · apply rot4 h
    · exact t123
    · exact t234
    · exact t345
    · exact t456
    · exact t124
    · exact t134
    · exact t235
    · exact t346
    · exact t356
    · exact t135
    · exact t145
    · exact t236
    · exact t246
    · exact t256
    · exact t126
    · exact t136
    · exact t146
    · exact t156
    · linarith only [h5]
    · linarith only [h6]
    · linarith only [h1]
    · linarith only [h2]
    · linarith only [h11]
    · linarith only [h12]
    · linarith only [h13]
    · linarith only [h7]
    · linarith only [h8]
    · linarith only [h9]
    · linarith only [h10]
  · apply rot5 h
    · exact t123
    · exact t234
    · exact t345
    · exact t456
    · exact t124
    · exact t134
    · exact t235
    · exact t245
    · exact t346
    · exact t125
    · exact t135
    · exact t145
    · exact t246
    · exact t256
    · exact t126
    · exact t136
    · exact t146
    · exact t156
    · linarith only [h6]
    · linarith only [h0]
    · linarith only [h2]
    · linarith only [h3]
    · linarith only [h12]
    · linarith only [h13]
    · linarith only [h7]
    · linarith only [h8]
    · linarith only [h9]
    · linarith only [h10]
    · linarith only [h11]
  · apply rot6 h
    · exact t123
    · exact t234
    · exact t345
    · exact t456
    · exact t124
    · exact t134
    · exact t235
    · exact t245
    · exact t346
    · exact t356
    · exact t125
    · exact t135
    · exact t145
    · exact t236
    · exact t246
    · exact t256
    · exact t126
    · exact t136
    · exact t146
    · exact t156
    · linarith only [h0]
    · linarith only [h1]
    · linarith only [h3]
    · linarith only [h4]
    · linarith only [h13]
    · linarith only [h7]
    · linarith only [h8]
    · linarith only [h9]
    · linarith only [h10]
    · linarith only [h11]
    · linarith only [h12]
  · apply rot10 h
    · exact t123
    · exact t234
    · exact t345
    · exact t456
    · exact t124
    · exact t134
    · exact t245
    · exact t346
    · exact t356
    · exact t125
    · exact t135
    · exact t145
    · exact t236
    · exact t246
    · exact t126
    · exact t136
    · exact t146
    · exact t156
    · linarith only [h13]
    · linarith only [h12]
    · linarith only [h10]
    · linarith only [h9]
    · linarith only [h0]
    · linarith only [h6]
    · linarith only [h5]
    · linarith only [h4]
    · linarith only [h3]
    · linarith only [h2]
    · linarith only [h1]
  · apply rot11 h
    · exact t123
    · exact t234
    · exact t345
    · exact t456
    · exact t124
    · exact t134
    · exact t235
    · exact t245
    · exact t356
    · exact t125
    · exact t135
    · exact t145
    · exact t236
    · exact t246
    · exact t256
    · exact t126
    · exact t136
    · exact t146
    · exact t156
    · linarith only [h7]
    · linarith only [h13]
    · linarith only [h11]
    · linarith only [h10]
    · linarith only [h1]
    · linarith only [h0]
    · linarith only [h6]
    · linarith only [h5]
    · linarith only [h4]
    · linarith only [h3]
    · linarith only [h2]
  · apply rot12 h
    · exact t123
    · exact t234
    · exact t345
    · exact t456
    · exact t124
    · exact t134
    · exact t235
    · exact t245
    · exact t346
    · exact t356
    · exact t125
    · exact t135
    · exact t145
    · exact t236
    · exact t246
    · exact t256
    · exact t126
    · exact t136
    · exact t146
    · exact t156
    · linarith only [h8]
    · linarith only [h7]
    · linarith only [h12]
    · linarith only [h11]
    · linarith only [h2]
    · linarith only [h1]
    · linarith only [h0]
    · linarith only [h6]
    · linarith only [h5]
    · linarith only [h4]
    · linarith only [h3]
  · apply rot13 h
    · exact t123
    · exact t234
    · exact t345
    · exact t456
    · exact t124
    · exact t134
    · exact t235
    · exact t245
    · exact t346
    · exact t356
    · exact t135
    · exact t145
    · exact t236
    · exact t246
    · exact t256
    · exact t126
    · exact t136
    · exact t146
    · linarith only [h9]
    · linarith only [h8]
    · linarith only [h13]
    · linarith only [h12]
    · linarith only [h3]
    · linarith only [h2]
    · linarith only [h1]
    · linarith only [h0]
    · linarith only [h6]
    · linarith only [h5]
    · linarith only [h4]
  · apply rot7 h
    · exact t123
    · exact t234
    · exact t345
    · exact t456
    · exact t124
    · exact t134
    · exact t235
    · exact t245
    · exact t346
    · exact t356
    · exact t125
    · exact t135
    · exact t145
    · exact t246
    · exact t256
    · exact t126
    · exact t136
    · exact t146
    · exact t156
    · linarith only [h10]
    · linarith only [h9]
    · linarith only [h7]
    · linarith only [h13]
    · linarith only [h4]
    · linarith only [h3]
    · linarith only [h2]
    · linarith only [h1]
    · linarith only [h0]
    · linarith only [h6]
    · linarith only [h5]
  · apply rot8 h
    · exact t123
    · exact t234
    · exact t345
    · exact t456
    · exact t124
    · exact t134
    · exact t235
    · exact t245
    · exact t346
    · exact t356
    · exact t125
    · exact t135
    · exact t145
    · exact t236
    · exact t246
    · exact t256
    · exact t126
    · exact t136
    · exact t146
    · exact t156
    · linarith only [h11]
    · linarith only [h10]
    · linarith only [h8]
    · linarith only [h7]
    · linarith only [h5]
    · linarith only [h4]
    · linarith only [h3]
    · linarith only [h2]
    · linarith only [h1]
    · linarith only [h0]
    · linarith only [h6]
  · apply rot9 h
    · exact t123
    · exact t234
    · exact t345
    · exact t456
    · exact t134
    · exact t235
    · exact t245
    · exact t346
    · exact t356
    · exact t125
    · exact t135
    · exact t236
    · exact t246
    · exact t256
    · exact t126
    · exact t136
    · exact t146
    · exact t156
    · linarith only [h12]
    · linarith only [h11]
    · linarith only [h9]
    · linarith only [h8]
    · linarith only [h6]
    · linarith only [h5]
    · linarith only [h4]
    · linarith only [h3]
    · linarith only [h2]
    · linarith only [h1]
    · linarith only [h0]
end Soifer.Fan
