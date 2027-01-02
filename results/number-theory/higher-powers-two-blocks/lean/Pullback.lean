import BaseDiff
import Ramification

noncomputable section
open Set Polynomial
open scoped Polynomial BigOperators Classical
namespace HB

theorem om_ne (pl : PullbackLaw) {f : RF} (hf : 0<dgr f) : om f≠0 := by
  rw [←pull_base f]
  exact pl.pullNonzero f baseDiff hf base_nonzero

theorem om_ord (pl : PullbackLaw) {f : RF} (hf : 0<dgr f) (z : Sphere) :
    diffOrd (om f) z =
      if z∈poles f then 2*(localDeg f z:ℤ)-1
      else if z∈preMark f 3 then -1 else (localDeg f z:ℤ)-1 := by
  rw [←pull_base f,pl.pullOrd f baseDiff hf base_nonzero z]
  cases hv : sphereVal f z with
  | none =>
    have hp : z∈poles f := hv
    rw [if_pos hp,base_ord_none]; ring
  | some a =>
    have hp : z∉poles f := by simp [poles,fiber,hv]
    have hm : z∈preMark f 3 ↔ a=0 ∨ a=1 ∨ a=2 := by
      change sphereVal f z∈marked 3 ↔ _
      rw [hv,marked_some]
      constructor
      · rintro ⟨i,hi,rfl⟩
        interval_cases i <;> norm_num
      · rintro (rfl|rfl|rfl)
        · exact ⟨0,by decide,by simp⟩
        · exact ⟨1,by decide,by simp⟩
        · exact ⟨2,by decide,by norm_num⟩
    rw [if_neg hp,base_ord_some,hm]
    split <;> ring

theorem om_res (pl : PullbackLaw) {f : RF} (hf : 0<dgr f) {z : Sphere}
    {a : ℂ} (ha : a=0 ∨ a=1 ∨ a=2) (hv : sphereVal f z=some a) :
    res (om f) z=(localDeg f z:ℂ)*res baseDiff (some a) := by
  rw [←pull_base f,pl.pullRes f baseDiff hf base_nonzero z]
  · rw [hv]
  · rw [hv,base_ord_some,if_pos ha]

def finiteMarked (f : RF) (h : RH f) : Finset Sphere :=
  (Finset.range 3).biUnion fun i => fibersFin f h (some (i:ℂ))

theorem mem_finiteMarked {f : RF} (h : RH f) {z : Sphere} :
    z∈finiteMarked f h ↔ z∈preMark f 3 ∧ z∉poles f := by
  simp only [finiteMarked,Finset.mem_biUnion,Finset.mem_range,mem_fiberFin]
  constructor
  · rintro ⟨i,hi,he⟩
    constructor
    · change sphereVal f z∈marked 3
      rw [he,marked_some]
      exact ⟨i,hi,rfl⟩
    · simp [poles,fiber,he]
  · rintro ⟨hm,hp⟩
    change sphereVal f z∈marked 3 at hm
    cases he : sphereVal f z with
    | none => exact False.elim (hp he)
    | some a =>
      rw [he,marked_some] at hm
      obtain ⟨i,hi,h⟩ := hm
      exact ⟨i,hi,by rw [h]⟩

theorem finiteMarked_eq {f g : RF} (hf : RH f) (hg : RH g)
    (hmark : preMark f 3=preMark g 3) (hpole : poles f=poles g) :
    finiteMarked f hf=finiteMarked g hg := by
  ext z
  rw [mem_finiteMarked hf,mem_finiteMarked hg,hmark,hpole]

theorem om_res_norm (pl : PullbackLaw) {f : RF} (hf : 0<dgr f) {z : Sphere}
    {i : ℕ} (hi : i<3) (hv : sphereVal f z=some (i:ℂ)) :
    ‖res (om f) z‖ = (localDeg f z:ℝ)*(if i=1 then 1 else 1/2) := by
  have ha : (i:ℂ)=0 ∨ (i:ℂ)=1 ∨ (i:ℂ)=2 := by interval_cases i <;> norm_num
  rw [om_res pl hf ha hv,norm_mul,Complex.norm_natCast]
  interval_cases i <;> norm_num [base_res0,base_res1,base_res2]

theorem sum_res_fiber (pl : PullbackLaw) {f : RF} (hf : 0<dgr f) (rh : RH f)
    {i : ℕ} (hi : i<3) :
    ∑ z∈fibersFin f rh (some (i:ℂ)), ‖res (om f) z‖ =
      (dgr f:ℝ)*(if i=1 then 1 else 1/2) := by
  calc
    _ = ∑ z∈fibersFin f rh (some (i:ℂ)), (localDeg f z:ℝ)*(if i=1 then 1 else 1/2) := by
      apply Finset.sum_congr rfl
      intro z hz
      exact om_res_norm pl hf hi ((mem_fiberFin rh).mp hz)
    _ = _ := by
      rw [←Finset.sum_mul]
      have h := rh.fiberSum (some (i:ℂ))
      have h' : (∑ z∈fibersFin f rh (some (i:ℂ)), (localDeg f z:ℝ))=dgr f := by
        exact_mod_cast h
      rw [h']

theorem sum_res (pl : PullbackLaw) {f : RF} (hf : 0<dgr f) (rh : RH f) :
    ∑ z∈finiteMarked f rh, ‖res (om f) z‖ = 2*(dgr f:ℝ) := by
  unfold finiteMarked
  rw [Finset.sum_biUnion]
  · calc
      _ = ∑ i∈Finset.range 3,(dgr f:ℝ)*(if i=1 then 1 else 1/2) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact sum_res_fiber pl hf rh (Finset.mem_range.mp hi)
      _ = _ := by norm_num [Finset.sum_range_succ]; ring
  · intro i hi j hj hij
    apply fiber_disjoint rh
    intro he
    apply hij
    exact_mod_cast Option.some.inj he

theorem equal_diff_ord (pl : PullbackLaw) {f g : RF}
    (hf : 0<dgr f) (hg : 0<dgr g)
    (he : preMark f 3=preMark g 3) (hp : poles f=poles g)
    (hdeg : ∀ z∈poles f,localDeg f z=localDeg g z)
    (hu : ∀ z∉preMark f 3,localDeg f z=1)
    (hv : ∀ z∉preMark g 3,localDeg g z=1) :
    ∀ z,diffOrd (om f) z=diffOrd (om g) z := by
  intro z
  rw [om_ord pl hf,om_ord pl hg,←hp,←he]
  by_cases h : z∈poles f
  · rw [if_pos h,if_pos h,hdeg z h]
  · rw [if_neg h,if_neg h]
    by_cases h' : z∈preMark f 3
    · simp [h']
    · rw [if_neg h',if_neg h',hu z h',hv z (he ▸ h')]

theorem scale_eq_sign (pl : PullbackLaw) (dl : DivisorLaw) {f g : RF}
    (hf : 0<dgr f) (hg : 0<dgr g) (rf : RH f) (rg : RH g)
    (hm : dgr f=dgr g)
    (hmark : preMark f 3=preMark g 3) (hp : poles f=poles g)
    (hdeg : ∀ z∈poles f,localDeg f z=localDeg g z)
    (hu : ∀ z∉preMark f 3,localDeg f z=1)
    (hv : ∀ z∉preMark g 3,localDeg g z=1) :
    om f=om g ∨ om f= -om g := by
  obtain ⟨c,hc,he⟩ := dl.constRatio (om f) (om g) (om_ne pl hf) (om_ne pl hg)
      (equal_diff_ord pl hf hg hmark hp hdeg hu hv)
  have heF := finiteMarked_eq rf rg hmark hp
  have hsum : ∑ z∈finiteMarked g rg, ‖res (om f) z‖ =
      ‖(c:ℂ)‖ * (∑ z∈finiteMarked g rg, ‖res (om g) z‖) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z hz
    obtain ⟨h1,h2⟩ := (mem_finiteMarked rg).mp hz
    have ho : diffOrd (om g) z= -1 := by rw [om_ord pl hg,if_neg h2,if_pos h1]
    rw [he,dl.resScale (om g) c hc (om_ne pl hg) z ho,norm_mul]
  rw [←heF,sum_res pl hf rf,heF,sum_res pl hg rg,←hm] at hsum
  have hmpos : 0<2*(dgr f:ℝ) := by positivity
  have hcn : ‖(c:ℂ)‖=1 := by nlinarith
  have hcr : |(c:ℝ)|=1 := by simpa [Complex.norm_real,Complex.ofReal_ratCast] using hcn
  have hc' : (c:ℝ)=1 ∨ (c:ℝ)= -1 := by
    by_cases hs : 0≤(c:ℝ)
    · left; simpa [abs_of_nonneg hs] using hcr
    · right; rw [abs_of_neg (lt_of_not_ge hs)] at hcr; linarith
  rcases hc' with hc'|hc'
  · have eq : c=1 := by exact_mod_cast hc'
    left; simpa [eq] using he
  · have eq : c= -1 := by exact_mod_cast hc'
    right; simpa [eq] using he
end HB
