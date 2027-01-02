import Quad
namespace Langi.Data
variable (D : Data) {a b c : ℝ}
lemma atFoot (H : ∀ x, D.F x ^ 2 = PlanarJohn.quad a b c x)
    (P Q Z A R S : V) (u t w : ℝ) (hd : Q-P ≠ 0) (hu : 0<u) (hv : u<1)
    (ht : 0<t) (hw : 0<w)
    (ea : A = P + u • (Q-P)) (er : R = Q+t • (Z-Q)) (es : S = P+w • (Z-P))
    (ha : B a b c (Z-A) (Q-P)=0) (hr : B a b c (P-R) (Z-Q)=0)
    (hs : B a b c (Q-S) (Z-P)=0) :
    dot (D.g (R-A)) (Q-P) + dot (D.g (S-A)) (Q-P) = 0 := by
  have e1 : ((1-t)*(1-u)) • (Q-P) + t • (Z-A) = R-A := by rw [er,ea]; module
  have e2 : (-(1-w)*u) • (Q-P) + w • (Z-A) = S-A := by rw [es,ea]; module
  have hh := D.pair_bounce H (Q-P) (Z-A) hd u (1-u) t w hu (sub_pos.mpr hv) ht hw ha
  rw [e1,e2,show (-u) • (Q-P) - (R-A) = P-R by rw [ea]; module,
      show Z-A-(1-u) • (Q-P) = Z-Q by rw [ea]; module,
      show (1-u) • (Q-P)-(S-A) = Q-S by rw [ea]; module,
      show Z-A+u • (Q-P) = Z-P by rw [ea]; module] at hh
  exact hh hr hs
lemma quad_billiard (H : ∀ x, D.F x ^ 2 = PlanarJohn.quad a b c x) : D.Billiard := by
  intro x y h
  obtain ⟨hne,⟨hu,hv⟩,⟨ht,ht'⟩,hw,hw'⟩ := h
  have hx : x ≠ 0 := by intro e; subst x; simp [det] at hne
  have hy : y ≠ 0 := by intro e; subst y; simp [det] at hne
  have hd : y-x ≠ 0 := by intro e; rw [sub_eq_zero.mp e] at hne; exact hne (by unfold det; ring)
  have pa : dot (D.g (D.ha x y)) (y-x) = 0 := D.ha_orth hd
  have pb : dot (D.g (x-D.hb x y)) y = 0 := D.par_res hy x
  have pc : dot (D.g (y-D.hc x y)) x = 0 := D.par_res hx y
  have oa : B a b c (0-D.ha x y) (y-x) = 0 := by
    rw [D.polar H,zero_sub,D.g_neg,neg_dot,pa,neg_zero,mul_zero]
  have ob : B a b c (x-D.hb x y) y = 0 := by rw [D.polar H,pb,mul_zero]
  have oc : B a b c (y-D.hc x y) x = 0 := by rw [D.polar H,pc,mul_zero]
  have flip (z d : V) (e : B a b c z d = 0) : B a b c z (-d) = 0 := by
    rw [D.polar H] at e ⊢
    rw [dot_neg,mul_neg,e,neg_zero]
  refine ⟨?_,?_,?_⟩
  · exact D.atFoot H x y 0 (D.ha x y) (D.hb x y) (D.hc x y) (D.ba x y) (1-D.bc x y) (1-D.cb x y) hd hu hv
      (sub_pos.mpr ht') (sub_pos.mpr hw') rfl (by unfold hb; module) (by unfold hc; module) oa
      (by rw [zero_sub]; exact flip _ _ ob) (by rw [zero_sub]; exact flip _ _ oc)
  · have z := D.atFoot H 0 y x (D.hb x y) (D.ha x y) (D.hc x y)
      (D.bc x y) (1-D.ba x y) (D.cb x y) (by simpa using hy) ht ht' (sub_pos.mpr hv) hw
      (by simp [hb]) (by unfold ha; module) (by simp [hc])
      (by simpa using ob) (by rw [← neg_sub y x]; exact flip _ _ oa) (by simpa using oc)
    simpa using z
  · have z := D.atFoot H 0 x y (D.hc x y) (D.ha x y) (D.hb x y)
      (D.cb x y) (D.ba x y) (D.bc x y) (by simpa using hx) hw hw' hu ht
      (by simp [hc]) rfl (by simp [hb])
      (by simpa using oc) oa (by simpa using ob)
    simpa using z
end Langi.Data
