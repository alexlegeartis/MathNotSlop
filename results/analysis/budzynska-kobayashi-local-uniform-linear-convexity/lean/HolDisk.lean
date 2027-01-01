import Chain
import DiskPick
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.Module
open Set Metric
namespace BK
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

lemma scalar_contract (hD : DTV X) {x y : X} (hx : x ∈ B X) (hy : y ∈ B X)
    {ψ : X → ℂ} (hψ : ScalarMap ψ) (hψ0 : ψ x = 0) :
    ‖ψ y‖ ≤ Real.tanh (kob x y) := by
  obtain ⟨f,hf,h0,hr⟩ := hD.1 x hx y hy
  let g := ψ ∘ f
  have hd : DifferentiableOn ℂ g (ball (0:ℂ) 1) := hψ.1.comp hf.1 hf.2
  have hm : MapsTo g (ball (0:ℂ) 1) (closedBall 0 1) :=
    (hψ.2.comp hf.2).mono_right ball_subset_closedBall
  have hg0 : g 0 = 0 := by simp [g,h0,hψ0]
  have hn := tanh_nonneg (kob_nonneg_of_mem hD hx hy)
  have he := Complex.norm_le_norm_of_mapsTo_ball hd hm hg0 (tanh_mem_disk (kob x y))
  simpa only [g,Function.comp_apply,hr,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn] using he

lemma cara_eq_kob (hD : DTV X) {x y : X} (hx : x ∈ B X) (hy : y ∈ B X) : cara x y = kob x y := by
  obtain ⟨ψ,hψ,hψ0,hψy⟩ := hD.2 x hx y hy
  have he : kob x y ∈ tests x y := ⟨ψ,hψ,hψ0,hψy.symm⟩
  have hb : ∀ t ∈ tests x y, t ≤ kob x y := by
    rintro t ⟨p,hp,hp0,rfl⟩
    exact artanh_le_of_le_tanh (norm_nonneg _) (scalar_contract hD hx hy hp hp0)
  exact le_antisymm (csSup_le ⟨_,he⟩ hb) (le_csSup ⟨_,hb⟩ he)

def mid (x y : X) : X := (1/2:ℂ) • (x+y)
lemma norm_mid (x y : X) : ‖mid x y‖ = ‖x+y‖/2 := by
  rw [mid,norm_smul,norm_div,norm_one]
  norm_num [div_eq_mul_inv]
  <;> ring
lemma mid_B {x y : X} (hx : x ∈ B X) (hy : y ∈ B X) : mid x y ∈ B X := by
  rw [mem_B] at hx hy ⊢
  rw [norm_mid]
  linarith [norm_add_le x y]
lemma mid_disk {f g : ℂ → X} (hf : DiskMap f) (hg : DiskMap g) :
    DiskMap (fun ζ => mid (f ζ) (g ζ)) := by
  constructor
  · exact (hf.1.add hg.1).const_smul (1/2:ℂ)
  · intro ζ hζ
    exact mid_B (hf.2 hζ) (hg.2 hζ)
@[simp] lemma mid_self (x : X) : mid x x = x := by unfold mid; module

lemma disk_at_radius (hD : DTV X) {z x : X} (hz : z ∈ B X) (hx : x ∈ B X)
    {R : ℝ} (hR : 0 < R) (hk : kob z x ≤ R) :
    ∃ f : ℂ → X, DiskMap f ∧ f 0 = z ∧ f (↑(Real.tanh R)) = x := by
  obtain ⟨g,hg,h0,hr⟩ := hD.1 z hz x hx
  let e := Real.tanh (kob z x) / Real.tanh R
  have hRp := tanh_pos hR
  have he : 0 ≤ e := div_nonneg (tanh_nonneg (kob_nonneg_of_mem hD hz hx)) hRp.le
  have he' : e ≤ 1 := (div_le_one hRp).mpr (tanh_le_iff.mpr hk)
  let c : ℂ → ℂ := fun v => (↑e:ℂ)*v
  have hc : DifferentiableOn ℂ c (B ℂ) := by dsimp [c]; fun_prop
  have hcm : MapsTo c (B ℂ) (B ℂ) := by
    intro v hv
    rw [mem_B] at hv ⊢
    dsimp [c]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg he]
    exact (mul_le_mul_of_nonneg_right he' (norm_nonneg _)).trans_lt (by simpa using hv)
  refine ⟨g ∘ c, ⟨hg.1.comp hc hcm,hg.2.comp hcm⟩, ?_, ?_⟩
  · simp [c,h0]
  · have hh : c (↑(Real.tanh R)) = (↑(Real.tanh (kob z x)):ℂ) := by
      unfold c
      rw [← Complex.ofReal_mul]
      congr 1
      dsimp [e]
      exact div_mul_cancel₀ _ hRp.ne'
    simpa only [Function.comp_apply,hh] using hr

lemma affine_disk_bound {u v : X} (hu : u ∈ B X) (hv : v ∈ B X)
    (h : ‖v-u‖ < 1-‖u‖) : kob u v ≤ Real.artanh (‖v-u‖/(1-‖u‖)) := by
  by_cases huv : u = v
  · subst v
    simp [kob_self hu]
  have hp : 0 < ‖v-u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm huv))
  have hq : 0 < 1-‖u‖ := hp.trans h
  let q := ‖v-u‖/(1-‖u‖)
  let w := (↑((1-‖u‖)/‖v-u‖):ℂ) • (v-u)
  have hw : ‖w‖ = 1-‖u‖ := by
    dsimp [w]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hq.le hp.le)]
    exact div_mul_cancel₀ _ hp.ne'
  have hqn : 0 ≤ q := div_nonneg hp.le hq.le
  have hqd : inDisk (↑q:ℂ) := by
    rw [inDisk,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hqn]
    exact (div_lt_one hq).mpr h
  let f : ℂ → X := fun ζ => u + ζ • w
  have hf : DiskMap f := by
    constructor
    · dsimp [f]; fun_prop
    · intro ζ hζ
      have hh := mem_B.mp hζ
      rw [mem_B]
      calc
        ‖f ζ‖ ≤ ‖u‖ + ‖ζ • w‖ := norm_add_le _ _
        _ = ‖u‖ + ‖ζ‖*(1-‖u‖) := by rw [norm_smul,hw]
        _ < 1 := by nlinarith [mul_pos (sub_pos.mpr hh) hq]
  have h0 : f 0 = u := by simp [f]
  have h1 : f (↑q) = v := by
    have hh : (↑q:ℂ) * (↑((1-‖u‖)/‖v-u‖):ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_one]
      congr 1
      unfold q
      field_simp [hp.ne',hq.ne']
    change u + (↑q:ℂ) • ((↑((1-‖u‖)/‖v-u‖):ℂ) • (v-u)) = v
    rw [smul_smul,hh,one_smul]
    abel
  have he := Chain.edge f hf 0 (↑q) zero_disk hqd
  rw [h0,h1,diskDist_zero,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hqn] at he
  exact kob_le_chain he

lemma radial (hD : DTV X) {x : X} (hx : x ∈ B X) : kob 0 x = Real.artanh ‖x‖ := by
  apply le_antisymm
  · simpa using affine_disk_bound (zero_B : (0:X) ∈ B X) hx (by simpa using mem_B.mp hx)
  obtain ⟨f,hf,h0,hr⟩ := hD.1 0 zero_B x hx
  have hm : MapsTo f (ball (0:ℂ) 1) (closedBall (0:X) 1) := hf.2.mono_right ball_subset_closedBall
  have he := Complex.norm_le_norm_of_mapsTo_ball hf.1 hm h0 (tanh_mem_disk (kob 0 x))
  rw [hr,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (tanh_nonneg (kob_nonneg_of_mem hD zero_B hx))] at he
  exact artanh_le_of_le_tanh (norm_nonneg _) he
#print axioms radial
#print axioms disk_at_radius
#print axioms cara_eq_kob
end
end BK
