import Scalar
import Jensen
noncomputable section
namespace MF
open MeasureTheory Set Filter
open scoped Topology BigOperators
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
def PosBound (H : X→ℝ) : Prop := Measurable H ∧ ∃ l u : ℝ, 0<l ∧ ∀ x,l≤H x ∧ H x≤u
theorem PosBound.int {H : X→ℝ} (h : PosBound H) : Integrable H μ := by
  obtain ⟨hm,l,u,hl,hb⟩:=h
  apply Integrable.of_bound hm.aestronglyMeasurable u
  filter_upwards [] with x
  rw [Real.norm_eq_abs,abs_of_pos (hl.trans_le (hb x).1)]
  exact (hb x).2
theorem PosBound.mean_pos {H : X→ℝ} (h : PosBound H) : 0<E μ H := by
  obtain ⟨hm,l,u,hl,hb⟩:=h
  have hh : E μ (fun _=>l)≤E μ H := integral_mono (integrable_const _) (PosBound.int ⟨hm,l,u,hl,hb⟩) (fun x=>(hb x).1)
  rw [E_const] at hh
  exact hl.trans_le hh
theorem PosBound.mul {H G : X→ℝ} (hH : PosBound H) (hG : PosBound G) :
    PosBound (fun x=>H x*G x) := by
  obtain ⟨hH,l,u,hl,hb⟩:=hH
  obtain ⟨hG,r,v,hr,hc⟩:=hG
  refine ⟨hH.mul hG,l*r,u*v,mul_pos hl hr,fun x=>?_⟩
  exact ⟨mul_le_mul (hb x).1 (hc x).1 hr.le (hl.trans_le (hb x).1).le,
    mul_le_mul (hb x).2 (hc x).2 (hr.trans_le (hc x).1).le (hl.trans_le ((hb x).1.trans (hb x).2)).le⟩
theorem PosBound.rpow {H : X→ℝ} (hH : PosBound H) (p : ℝ) :
    PosBound (fun x=>H x^p) := by
  obtain ⟨hH,l,u,hl,hb⟩:=hH
  by_cases hp : 0≤p
  · exact ⟨hH.pow_const p,l^p,u^p,Real.rpow_pos_of_pos hl _,fun x=>
      ⟨Real.rpow_le_rpow hl.le (hb x).1 hp,Real.rpow_le_rpow (hl.trans_le (hb x).1).le (hb x).2 hp⟩⟩
  · by_cases hX : Nonempty X
    · obtain ⟨x⟩:=hX
      have hu:=hl.trans_le ((hb x).1.trans (hb x).2)
      exact ⟨hH.pow_const p,u^p,l^p,Real.rpow_pos_of_pos hu _,fun x=>
        ⟨Real.rpow_le_rpow_of_nonpos (hl.trans_le (hb x).1) (hb x).2 (le_of_not_ge hp),
        Real.rpow_le_rpow_of_nonpos hl (hb x).1 (le_of_not_ge hp)⟩⟩
    · exact ⟨hH.pow_const p,1,1,by norm_num,fun x=>False.elim (hX ⟨x⟩)⟩

theorem Jet.uniform_pos {F : ℝ→X→ℝ} {b c : X→ℝ} (h : Jet F 1 b c)
    (hm : ∀ e, Measurable (F e)) : ∃ δ>0, ∀ e, 0<e → e<δ → PosBound (F e) := by
  obtain ⟨R,hR,δ,hδ,hr⟩:=h.rem
  obtain ⟨B,hB,hb⟩:=h.bb.lift_bound
  obtain ⟨C,hC,hc⟩:=h.bc.lift_bound
  obtain ⟨M,hM,η,hη,hR⟩:=hR
  let L:=B+C+M+1
  have hL : 0<L := by unfold L; linarith
  refine ⟨min δ (min η (min 1 (1/(2*L)))),lt_min hδ (lt_min hη (lt_min (by norm_num) (by positivity))),?_⟩
  intro e he hes
  have hh:=lt_min_iff.mp hes
  have hh' :=lt_min_iff.mp hh.2
  have hh'' :=lt_min_iff.mp hh'.2
  have heL: e*L<1/2 := by
    have hh := (lt_div_iff₀ (by positivity : 0<2*L)).mp hh''.2
    linarith
  refine ⟨hm e,1/2,3/2,by norm_num,fun x=>?_⟩
  have hBr := abs_le.mp (hb x)
  have hCr := abs_le.mp (hc x)
  have hMr := abs_le.mp (hR e he hh'.1 x)
  have he2 : e^2≤e := by nlinarith
  have he3 : e^3≤e := by
    calc
      e^3 = e^2*e := by ring
      _≤e*e := mul_le_mul_of_nonneg_right he2 he.le
      _≤e := by nlinarith
  have h1:=mul_le_mul_of_nonneg_left hBr.1 he.le
  have h2:=mul_le_mul_of_nonneg_left hBr.2 he.le
  have h3:=mul_le_mul_of_nonneg_left hCr.1 (sq_nonneg e)
  have h4:=mul_le_mul_of_nonneg_left hCr.2 (sq_nonneg e)
  have h5:=mul_le_mul_of_nonneg_left hMr.1 (pow_nonneg he.le 3)
  have h6:=mul_le_mul_of_nonneg_left hMr.2 (pow_nonneg he.le 3)
  have h7:=mul_le_mul_of_nonneg_right he2 hC
  have h8:=mul_le_mul_of_nonneg_right he3 hM
  rw [hr e he hh.1 x]
  change 1/2≤1+e*b x+e^2*c x+e^3*R e x ∧ 1+e*b x+e^2*c x+e^3*R e x≤3/2
  unfold L at heL
  constructor <;> nlinarith

theorem F_pos_small (tr : TaylorRpow) {N k : ℕ} {f g : X→ℝ}
    (hd : Moments μ N f g) (hN:0<N) :
    ∃ δ>0, ∀ e, 0<e → e<δ → PosBound (F N k f g e) := by
  by_cases hk : k=0
  · subst k
    refine ⟨1,by norm_num,fun e _ _=>?_⟩
    rw [F_zero]; exact ⟨measurable_const,1,1,by norm_num,fun x=>by simp⟩
  · exact (F_jet tr hd.nb_f hd.nb_g N k hN (by omega)).uniform_pos (F_meas hd.mf hd.mg N k)

-- General source-normalized functionals on positive support/density data.
def Wfun (μ : Measure X) (H D : X→ℝ) : ℝ := E μ (fun x=>H x*D x)
def Ofun (μ : Measure X) (m p : ℝ) (H D : X→ℝ) : ℝ :=
  E μ (fun x=>(H x^(1-p)*D x)^(m/(m+p)))
def dualfun (μ : Measure X) (m : ℝ) (H : X→ℝ) : ℝ := E μ (fun x=>H x^(-m))
def ratiofun (μ : Measure X) (m p : ℝ) (H D : X→ℝ) : ℝ :=
  (Ofun μ m p H D)^(m+p)/(Wfun μ H D)^(m-p)

theorem Wfun_pos {H D : X→ℝ} (hH : PosBound H) (hD : PosBound D) : 0<Wfun μ H D :=
  (hH.mul hD).mean_pos
theorem Ofun_pos {H D : X→ℝ} (hH : PosBound H) (hD : PosBound D) (m p : ℝ) : 0<Ofun μ m p H D :=
  (((hH.rpow (1-p)).mul hD).rpow (m/(m+p))).mean_pos
theorem ratiofun_pos {H D : X→ℝ} (hH : PosBound H) (hD : PosBound D) (m p : ℝ) : 0<ratiofun μ m p H D := by
  unfold ratiofun
  exact div_pos (Real.rpow_pos_of_pos (Ofun_pos hH hD m p) _) (Real.rpow_pos_of_pos (Wfun_pos hH hD) _)
theorem ratiofun_gt_iff {H D : X→ℝ} (hH : PosBound H) (hD : PosBound D) (m p : ℝ) :
    1<ratiofun μ m p H D ↔ (Wfun μ H D)^(m-p)<(Ofun μ m p H D)^(m+p) := by
  unfold ratiofun
  rw [lt_div_iff₀ (Real.rpow_pos_of_pos (Wfun_pos hH hD) _),one_mul]

-- The standard positive-function power mean comparison underlying Ma–Feng
-- Prop.4.9 (2015), expressed with their normalized integral formula.
def AffineMonotonicity : Prop :=
  ∀ (m p q : ℝ) (H D : X→ℝ), 0<m → 1≤p → p≤q → PosBound H → PosBound D →
    (ratiofun μ m p H D)^(1/p)≤(ratiofun μ m q H D)^(1/q)

theorem all_p_from_one (mon : AffineMonotonicity (μ:=μ)) {H D : X→ℝ}
    (hH : PosBound H) (hD : PosBound D) {m : ℝ} (hm : 0<m)
    (h1 : (Wfun μ H D)^(m-1)<(Ofun μ m 1 H D)^(m+1)) :
    ∀ p≥1, (Wfun μ H D)^(m-p)<(Ofun μ m p H D)^(m+p) := by
  intro p hp
  have hh := (ratiofun_gt_iff hH hD m 1).2 h1
  have ho := mon m 1 p H D hm (by norm_num) hp hH hD
  norm_num at ho
  apply (ratiofun_gt_iff hH hD m p).1
  by_contra hn
  have hr := Real.rpow_le_rpow (ratiofun_pos hH hD m p).le (le_of_not_gt hn) (by positivity : 0≤1/p)
  rw [Real.one_rpow] at hr
  rw [one_div] at hr
  linarith

#print axioms MF.Jet.uniform_pos
#print axioms MF.all_p_from_one
