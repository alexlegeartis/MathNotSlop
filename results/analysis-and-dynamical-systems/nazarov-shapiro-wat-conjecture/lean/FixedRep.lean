import Core
open Complex MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical
namespace WAT
noncomputable section

-- Abi-Khuzam--Shayya 2009, recorded verbatim as the functional equation
-- and generating identity in Abi-Khuzam (2019), §3, p.1759.
structure FixData (φ a:ℂ→ℂ) : Prop where
  analytic : DifferentiableOn ℂ a disk
  at_zero : a 0=0
  deriv_zero : deriv a 0=φ 0
  root : ∀ z∈disk, a z∈disk ∧ a z=z*φ (a z)
  unique : ∀ z∈disk, ∀ b∈disk, b=z*φ b → b=a z
  series : ∀ z∈disk, z≠0 → HasSum (fun n:ℕ=>coef φ n n*z^n) (z*deriv a z/a z)

def FixedPrior : Prop := ∀ φ:ℂ→ℂ, DiskMap φ → φ 0≠0 → ∃ a:ℂ→ℂ, FixData φ a

-- Classical Schwarz-Pick derivative inequality.
def SchwarzPick : Prop := ∀ φ:ℂ→ℂ, DiskMap φ → ∀ z∈disk,
  ‖deriv φ z‖≤(1-‖φ z‖^2)/(1-‖z‖^2)

def poisson (z:ℂ) (s:ℝ) : ℝ := (1-‖z‖^2)/‖kernel z s‖^2

def LogRep (a:ℂ→ℂ) (μ:Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ μ anglesᶜ=0 ∧
  (∀ z∈disk, a z=deriv a 0*z*Complex.exp (-(∫ s,Complex.log (kernel z s) ∂μ))) ∧
  (∀ z∈disk, z≠0→HasSum (fun n:ℕ=>moment μ n*z^n) (z*deriv a z/a z)) ∧
  (∀ z∈disk, z≠0→(z*deriv a z/a z).re=(1+∫ s,poisson z s ∂μ)/2)

-- Standard order-1/2 starlike integral representation, i.e. classical
-- Herglotz for 2za'/a−1 and its integrated logarithmic form. 1974
-- Aharonov--Friedland, §2 (2.2),(2.6),(2.7); geometric series form.
def StarlikePrior : Prop := ∀ a:ℂ→ℂ, DifferentiableOn ℂ a disk → a 0=0 → deriv a 0≠0 →
  (∀ z∈disk,z≠0→a z≠0 ∧ 1/2<(z*deriv a z/a z).re) → ∃ μ:Measure ℝ, LogRep a μ

-- Classical uniqueness of convergent power series on a punctured disk.
def SeriesUnique : Prop := ∀ (c d:ℕ→ℂ),
  (∀ z∈disk, z≠0→∃ L:ℂ, HasSum (fun n=>c n*z^n) L ∧ HasSum (fun n=>d n*z^n) L) → c=d

theorem fixed_nonzero {φ a:ℂ→ℂ} (h:FixData φ a) (h0:φ 0≠0) {z:ℂ} (hz:z∈disk) (hne:z≠0) : a z≠0 := by
  intro ha
  have he := (h.root z hz).2
  rw [ha] at he
  exact (mul_ne_zero hne h0) he.symm

theorem fixed_norm {φ a:ℂ→ℂ} (h:FixData φ a) (hf:DiskMap φ) {z:ℂ} (hz:z∈disk) (hne:z≠0) : ‖a z‖<‖z‖ := by
  have hh := hf.2 (h.root z hz).1
  have he : ‖a z‖=‖z‖*‖φ (a z)‖ := by
    have he := congrArg norm (h.root z hz).2
    rw [norm_mul] at he; exact he
  rw [he]
  exact (mul_lt_iff_lt_one_right (norm_pos_iff.2 hne)).2 (disk_mem.1 hh)

theorem fixed_deriv_bound {φ a:ℂ→ℂ} (h:FixData φ a) (hf:DiskMap φ) (sp:SchwarzPick) {z:ℂ} (hz:z∈disk) (hne:z≠0) :
    ‖z*deriv φ (a z)‖<1 := by
  have ha := (h.root z hz).1
  have hb := hf.2 ha
  have hroot : ‖a z‖=‖z‖*‖φ (a z)‖ := by
    have he := congrArg norm (h.root z hz).2
    rw [norm_mul] at he; exact he
  have hal : ‖a z‖≤‖φ (a z)‖ := by rw [hroot]; exact mul_le_of_le_one_left (norm_nonneg _) (disk_mem.1 hz).le
  have hsq : ‖a z‖^2≤‖φ (a z)‖^2 := by gcongr
  have hden : 0<1-‖a z‖^2 := by nlinarith [disk_mem.1 ha,norm_nonneg (a z)]
  have hratio : (1-‖φ (a z)‖^2)/(1-‖a z‖^2)≤1 := (div_le_iff₀ hden).2 (by linarith)
  have hd := (sp φ hf (a z) ha).trans hratio
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg z) hd).trans_lt (disk_mem.1 hz)

theorem deriv_identity {φ a:ℂ→ℂ} (h:FixData φ a) (hf:DiskMap φ) {z:ℂ} (hz:z∈disk) :
    deriv a z*(1-z*deriv φ (a z))=φ (a z) := by
  have ha := (h.root z hz).1
  have hd := (h.analytic z hz).differentiableAt (disk_open.mem_nhds hz)
  have hdφ := (hf.1 (a z) ha).differentiableAt (disk_open.mem_nhds ha)
  have hh := (hasDerivAt_id z).mul (hdφ.hasDerivAt.comp z hd.hasDerivAt)
  have hh' : HasDerivAt a (1*φ (a z)+z*(deriv φ (a z)*deriv a z)) z := by
    apply hh.congr_of_eventuallyEq
    filter_upwards [disk_open.mem_nhds hz] with u hu
    exact (h.root u hu).2
  have he := hd.hasDerivAt.unique hh'
  linear_combination he

theorem logDeriv_eq {φ a:ℂ→ℂ} (h:FixData φ a) (hf:DiskMap φ) (h0:φ 0≠0) (sp:SchwarzPick) {z:ℂ} (hz:z∈disk) (hne:z≠0) :
    z*deriv a z/a z=boundaryF φ a z := by
  have hden : 1-z*deriv φ (a z)≠0 := by
    intro H
    have H' : z*deriv φ (a z)=1 := by linear_combination -H
    have hh := fixed_deriv_bound h hf sp hz hne
    rw [H',norm_one] at hh; exact lt_irrefl _ hh
  have ha := fixed_nonzero h h0 hz hne
  have he := congrArg (fun x:ℂ=>z*x) (deriv_identity h hf hz)
  rw [←(h.root z hz).2] at he
  unfold boundaryF
  apply (div_eq_div_iff ha hden).2
  simpa [mul_assoc] using he

theorem inverse_re_pos {c:ℂ} (hc:‖c‖<1) : 1/2<(1/(1-c)).re := by
  have hne : 1-c≠0 := by
    intro h
    have h' : c=1 := by linear_combination -h
    rw [h',norm_one] at hc
    exact lt_irrefl _ hc
  have hs : 0<Complex.normSq (1-c) := by rw [Complex.normSq_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.2 hne)
  have hv : c.re*c.re+c.im*c.im<1 := by
    have h := Complex.normSq_eq_norm_sq c
    rw [Complex.normSq_apply] at h
    nlinarith [norm_nonneg c]
  rw [show (1:ℂ)/(1-c)=(1-c)⁻¹ from one_div _]
  rw [Complex.inv_re]
  apply (lt_div_iff₀ hs).2
  rw [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
  nlinarith

theorem fixed_starlike {φ a:ℂ→ℂ} (h:FixData φ a) (hf:DiskMap φ) (h0:φ 0≠0) (sp:SchwarzPick) {z:ℂ} (hz:z∈disk) (hne:z≠0) :
    1/2<(z*deriv a z/a z).re := by
  rw [logDeriv_eq h hf h0 sp hz hne,boundaryF]
  exact inverse_re_pos (fixed_deriv_bound h hf sp hz hne)

theorem rep_exists {φ a:ℂ→ℂ} (h:FixData φ a) (hf:DiskMap φ) (h0:φ 0≠0) (sp:SchwarzPick) (st:StarlikePrior) :
    ∃ μ:Measure ℝ, LogRep a μ :=
  st a h.analytic h.at_zero (by rwa [h.deriv_zero]) (fun z hz hne=>⟨fixed_nonzero h h0 hz hne,fixed_starlike h hf h0 sp hz hne⟩)

theorem moment_coef {φ a:ℂ→ℂ} {μ:Measure ℝ} (h:FixData φ a) (hr:LogRep a μ) (su:SeriesUnique) (n:ℕ) :
    moment μ n=coef φ n n := by
  have H := su (moment μ) (fun n=>coef φ n n) (fun z hz hn=>⟨z*deriv a z/a z,hr.2.2.2.1 z hz hn,h.series z hz hn⟩)
  exact congrFun H n

end
end WAT
