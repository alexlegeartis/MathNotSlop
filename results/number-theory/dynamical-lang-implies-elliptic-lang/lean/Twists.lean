import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace DynamicalLang

section Field
variable {K L : Type*} [Field K] [Field L]

/-- Short Weierstrass scaling of the coefficients. -/
def scaled (a b u : K) : K × K := (a*u^4,b*u^6)

theorem scale_point {a b x y u : K}
    (h : y^2 = x^3+a*x+b) :
    (y*u^3)^2 = (x*u^2)^3 + (scaled a b u).1*(x*u^2) + (scaled a b u).2 := by
  dsimp [scaled]
  calc
    _ = y^2*u^6 := by ring
    _ = _ := by rw [h]; ring

theorem quadratic_twist_rep (d y : K) (f : K →+* L)
    (u Y : L) (hd : d ≠ 0) (hy : y ≠ 0) (hu : u^2 = f d)
    (hY : Y = f y/u^3) :
    ∃ r v : K, v ≠ 0 ∧ f r = Y^2 ∧ r = d*v^2 := by
  have hd' : f d ≠ 0 := (map_ne_zero f).mpr hd
  have hu' : u ≠ 0 := by intro h; simp [h] at hu; exact hd' hu.symm
  refine ⟨y^2/d^3,y/d^2,div_ne_zero hy (pow_ne_zero _ hd),?_,?_⟩
  · rw [map_div₀,map_pow,map_pow,hY,div_pow, ← pow_mul, show 3*2=2*3 by decide,
      pow_mul,hu]
  · field_simp [hd]

theorem quartic_twist_rep (a y : K) (f : K →+* L)
    (u Y : L) (ha : a ≠ 0) (hy : y ≠ 0) (hu : u^4 = f a)
    (hY : Y = f y/u^3) :
    ∃ r v : K, v ≠ 0 ∧ f r = Y^4 ∧ r = a*v^4 := by
  refine ⟨a*(y/a)^4,y/a,div_ne_zero hy ha,?_,rfl⟩
  have ha' : f a ≠ 0 := (map_ne_zero f).mpr ha
  have hu' : u ≠ 0 := by intro h; simp [h] at hu; exact ha' hu.symm
  rw [map_mul,map_pow,map_div₀,hY,div_pow,div_pow,← pow_mul,
      show 3*4=4*3 by decide,pow_mul,hu]
  field_simp [ha']

theorem sextic_twist_rep (b x y : K) (f : K →+* L)
    (u X Y : L) (hb : b ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hu : u^6 = f b) (hX : X = f x/u^2) (hY : Y = f y/u^3) :
    ∃ r v : K, v ≠ 0 ∧ f r = (X^3)^2*(Y^2)^3 ∧ r = b*v^6 := by
  refine ⟨b*(x*y/b)^6,x*y/b,div_ne_zero (mul_ne_zero hx hy) hb,?_,rfl⟩
  have hb' : f b ≠ 0 := (map_ne_zero f).mpr hb
  have hX' : X^3 = (f x)^3 / f b := by rw [hX,div_pow,← pow_mul,show 2*3=6 by decide,hu]
  have hY' : Y^2 = (f y)^2 / f b := by rw [hY,div_pow,← pow_mul,show 3*2=6 by decide,hu]
  rw [map_mul,map_pow,map_div₀,map_mul,hX',hY']
  field_simp [hb']

theorem quadratic_change {a b d r v : K} (hr : r = d*v^2) :
    scaled (a*d^2) (b*d^3) v = (a*r^2,b*r^3) := by
  subst r
  unfold scaled
  congr 1 <;> ring

#print axioms quadratic_twist_rep
#print axioms quartic_twist_rep
#print axioms sextic_twist_rep
end Field
end DynamicalLang
