import Ultra
namespace LowerAssouad
open Set
open scoped BigOperators
noncomputable section

def rayCyl (v : Word) : Set Ray := {x | pref x.val v.length=v}

theorem rayCyl_iff (v : Word) (x : Ray) : x∈rayCyl v ↔ encode x∈cyl v := by
  constructor
  · intro H
    have hx := code_mem_interval x.val v.length
    change pref x.val v.length=v at H
    rw [H] at hx
    exact hx
  · intro H
    change pref x.val v.length=v
    exact unique_word (encode x) (by simp) (code_mem_interval _ _) H

theorem rayCyl_nonempty {v : Word} (hv : valid root v) : (rayCyl v).Nonempty := by
  obtain ⟨x,hx⟩ := cyl_nonempty hv
  exact ⟨decode x,(rayCyl_iff _ _).mpr (by simpa [encode_decode] using hx)⟩

theorem rayCyl_partition {v : Word} (hv : valid root v) (L : ℕ) :
    rayCyl v = ⋃ w∈desc (walk root v) L,rayCyl (v++w) := by
  ext x
  simp only [rayCyl_iff,Set.mem_iUnion]
  rw [cyl_partition hv L]
  simp only [Set.mem_iUnion]

theorem ball_prefix (x y : Ray) (k : ℕ) {R : ℝ}
    (hR : scale k≤R) (hR' : R<5*scale k) :
    dist y x≤R ↔ pref y.val k=pref x.val k := by
  constructor
  · intro H
    by_cases hk : k=0
    · simp [hk,pref]
    · have he : k-1+1=k := by omega
      have H' := scale_succ (k-1)
      rw [he] at H'
      have hlt : dist y x<scale (k-1) := by linarith
      have HH := (dist_lt_scale_iff y x (k-1)).mp hlt
      rwa [he] at HH
  · intro H
    exact ((dist_le_scale_iff y x k).mpr H).trans hR

def rayCovers (x : Ray) (R r : ℝ) (S : Finset Ray) : Prop :=
  ∀ y : Ray, dist y x≤R → ∃ z∈S, dist y z≤r

def descRayPoint (v : Word) (hv : valid root v) (L : ℕ)
    (w : ↥(desc (walk root v) L)) : Ray :=
  decode (descPoint v hv L w)

theorem descRayPoint_mem (v : Word) (hv : valid root v) (L : ℕ)
    (w : ↥(desc (walk root v) L)) :
    descRayPoint v hv L w ∈ rayCyl (v++w.val) :=
  (rayCyl_iff _ _).mpr (by simpa [descRayPoint,encode_decode] using descPoint_mem v hv L w)

theorem ray_cover_upper_at {x : Ray} {R r : ℝ} {k j : ℕ} (hkj : k≤j)
    (hR : scale k≤R) (hR' : R<5*scale k) (hr : scale j≤r) :
    ∃ S : Finset Ray, rayCovers x R r S ∧ S.card≤N (walk root (pref x.val k)) (j-k) := by
  classical
  let v := pref x.val k
  have hv := x.property k
  let L := j-k
  have hj : k+L=j := by dsimp [L]; omega
  let D := desc (walk root v) L
  let S := D.attach.image (descRayPoint v hv L)
  refine ⟨S,?_,Finset.card_image_le.trans_eq Finset.card_attach⟩
  intro y hy
  have hyv : y∈rayCyl v := by
    change pref y.val v.length=v
    dsimp [v]
    rw [prefix_length]
    exact (ball_prefix x y k hR hR').mp hy
  rw [rayCyl_partition hv L] at hyv
  obtain ⟨w,hww⟩ := Set.mem_iUnion.mp hyv
  obtain ⟨hw,hyw⟩ := Set.mem_iUnion.mp hww
  let u : ↥D := ⟨w,hw⟩
  refine ⟨descRayPoint v hv L u,Finset.mem_image.mpr ⟨u,by simp,rfl⟩,?_⟩
  have hlen : (v++w).length=j := by simp [v,(mem_desc.mp hw).1,hj]
  have Hy : pref y.val j=v++w := by
    change pref y.val (v++w).length=v++w at hyw
    simpa only [hlen] using hyw
  have Hz := descRayPoint_mem v hv L u
  change pref (descRayPoint v hv L u).val (v++w).length=v++w at Hz
  rw [hlen] at Hz
  exact ((dist_le_scale_iff _ _ _).mpr (Hy.trans Hz.symm)).trans hr

theorem ray_cover_lower_at {x : Ray} {R r : ℝ} {k j : ℕ} (hkj : k≤j)
    (hR : scale k≤R) (hr : scale j≤r) (hr' : r<5*scale j)
    (S : Finset Ray) (hS : rayCovers x R r S) :
    N (walk root (pref x.val k)) (j-k)≤S.card := by
  classical
  let v := pref x.val k
  have hv := x.property k
  let L := j-k
  have hj : k+L=j := by dsimp [L]; omega
  let D := desc (walk root v) L
  have hp (u : ↥D) : dist (descRayPoint v hv L u) x≤R := by
    have H : descRayPoint v hv L u∈rayCyl (v++u.val) := descRayPoint_mem v hv L u
    have HF := (rayCyl_iff _ _).mp H
    have H' := cyl_nested v u.val HF
    have H'' := (rayCyl_iff _ _).mpr H'
    change pref (descRayPoint v hv L u).val v.length=v at H''
    dsimp [v] at H''
    rw [prefix_length] at H''
    exact ((dist_le_scale_iff _ _ k).mpr H'').trans hR
  let p (u : ↥D) : Ray := Classical.choose (hS _ (hp u))
  have hP (u : ↥D) := Classical.choose_spec (hS _ (hp u))
  let f : ↥D → ↥S := fun u => ⟨p u,(hP u).1⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have hab' : p a=p b := congrArg Subtype.val hab
    have H1 := (ball_prefix (p a) (descRayPoint v hv L a) j hr hr').mp (hP a).2
    have H2 := (ball_prefix (p b) (descRayPoint v hv L b) j hr hr').mp (hP b).2
    rw [hab'] at H1
    have hEq := H1.trans H2.symm
    have ha := descRayPoint_mem v hv L a
    have hb := descRayPoint_mem v hv L b
    have hla : (v++a.val).length=j := by simp [v,(mem_desc.mp a.property).1,hj]
    have hlb : (v++b.val).length=j := by simp [v,(mem_desc.mp b.property).1,hj]
    change pref (descRayPoint v hv L a).val (v++a.val).length=v++a.val at ha
    change pref (descRayPoint v hv L b).val (v++b.val).length=v++b.val at hb
    rw [hla] at ha
    rw [hlb] at hb
    have H := ha.symm.trans (hEq.trans hb)
    exact Subtype.ext (by simpa using H)
  have H := Fintype.card_le_of_injective f hinj
  simpa [D,N] using H

/-- Exact optimal finite-cover cardinality, including outer radius 1. -/
theorem ray_exact_cover (x : Ray) (r R : ℝ) (hr : 0<r) (hrr : r<R) (hR : R≤1) :
    ∃ k j : ℕ, k≤j ∧ scale k≤R ∧ R<5*scale k ∧ scale j≤r ∧ r<5*scale j ∧
      (∃ S : Finset Ray, rayCovers x R r S ∧ S.card=N (walk root (pref x.val k)) (j-k)) ∧
      ∀ S : Finset Ray, rayCovers x R r S → N (walk root (pref x.val k)) (j-k)≤S.card := by
  obtain ⟨k,hk,hk'⟩ := depth_below (hr.trans hrr) hR
  obtain ⟨j,hj,hj'⟩ := depth_below hr (hrr.le.trans hR)
  have hkj : k≤j := by
    by_contra H
    have he : j+1≤k := by omega
    have h := scale_mono he
    rw [scale_succ] at h
    linarith
  obtain ⟨S,hS,hC⟩ := ray_cover_upper_at (x:=x) hkj hk hk' hj
  have H := ray_cover_lower_at (x:=x) hkj hk hj hj'
  exact ⟨k,j,hkj,hk,hk',hj,hj',⟨S,hS,le_antisymm hC (H S hS)⟩,H⟩

theorem ray_scale_bounds {r R : ℝ} {k j : ℕ} (hr0 : 0<r) (hkj : k≤j)
    (hk : scale k≤R) (hk' : R<5*scale k) (hj : scale j≤r) (hj' : r<5*scale j) :
    R/r≤5*(5:ℝ)^(j-k) ∧ (5:ℝ)^(j-k)≤5*(R/r) := by
  rw [←scale_ratio hkj]
  constructor
  · have h := div_le_div_of_nonneg_left (by linarith [scale_pos k] : 0≤R) (scale_pos j) hj
    calc
      _ ≤ R/scale j := h
      _ ≤ (5*scale k)/scale j := div_le_div_of_nonneg_right hk'.le (scale_pos j).le
      _ = _ := by ring
  · have h : scale k/scale j≤R/scale j := div_le_div_of_nonneg_right hk (scale_pos j).le
    have h' : R/scale j≤5*(R/r) := by
      have hrq : r*(R/r)=R := by field_simp
      have hq : 0≤R/r := div_nonneg ((scale_pos k).le.trans hk) hr0.le
      apply (div_le_iff₀ (scale_pos j)).mpr
      nlinarith
    exact h.trans h'

def rayLowerExp (t : ℝ) : Prop :=
  0≤t ∧ ∃ c>0, ∀ (x : Ray) (r R : ℝ), 0<r → r<R → R<1 →
    ∀ S : Finset Ray, rayCovers x R r S → c*(R/r)^t≤(S.card:ℝ)

def rayUpperExp (t : ℝ) : Prop :=
  0≤t ∧ ∃ C>0, ∀ (x : Ray) (r R : ℝ), 0<r → r<R → R<1 →
    ∃ S : Finset Ray, rayCovers x R r S ∧ (S.card:ℝ)≤C*(R/r)^t

theorem ray_all_lower_le_one (t : ℝ) (ht : 0≤t) (hts : t<sDim) :
    ∃ c>0, ∀ (x : Ray) (r R : ℝ), 0<r → r<R → R≤1 →
      ∀ S : Finset Ray, rayCovers x R r S → c*(R/r)^t≤(S.card:ℝ) := by
  let rate := (5:ℝ)^t
  have hrate1 : 1≤rate := Real.one_le_rpow (by norm_num) ht
  have hrate3 : rate<3 := by
    rw [←five_pow_s]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hts
  obtain ⟨c,hc,H⟩ := uniform_count hrate1 hrate3
  refine ⟨c/rate,by positivity,?_⟩
  intro x r R hr hrr hR S hS
  obtain ⟨k,j,hkj,hk,hk',hj,hj',_,hN⟩ := ray_exact_cover x r R hr hrr hR
  have h := H (walk root (pref x.val k)) (legal_walk root (by trivial) (pref x.val k)) (j-k)
  have hS' : (N (walk root (pref x.val k)) (j-k):ℝ)≤S.card := by exact_mod_cast hN S hS
  have hrat := (ray_scale_bounds hr hkj hk hk' hj hj').1
  have hrpow := Real.rpow_le_rpow (div_nonneg (hr.trans hrr).le hr.le) hrat ht
  rw [Real.mul_rpow (by norm_num) (by positivity),pow_rpow_swap] at hrpow
  change (R/r)^t≤rate*rate^(j-k) at hrpow
  calc
    _ ≤ (c/rate)*(rate*rate^(j-k)) := mul_le_mul_of_nonneg_left hrpow (by positivity)
    _ = c*rate^(j-k) := by field_simp
    _ ≤ _ := h.trans hS'

theorem ray_all_lower (t : ℝ) (ht : 0≤t) (hts : t<sDim) : rayLowerExp t := by
  obtain ⟨c,hc,H⟩ := ray_all_lower_le_one t ht hts
  exact ⟨ht,c,hc,fun x r R hr hrr hR => H x r R hr hrr hR.le⟩

theorem ray_upper_s_le_one :
    ∃ C>0, ∀ (x : Ray) (r R : ℝ), 0<r → r<R → R≤1 →
      ∃ S : Finset Ray, rayCovers x R r S ∧ (S.card:ℝ)≤C*(R/r)^sDim := by
  refine ⟨3,by norm_num,?_⟩
  intro x r R hr hrr hR
  obtain ⟨k,j,hkj,hk,hk',hj,hj',⟨S,hS,hC⟩,_⟩ := ray_exact_cover x r R hr hrr hR
  refine ⟨S,hS,?_⟩
  have H : (S.card:ℝ)≤(3:ℝ)^(j-k) := by rw [hC]; exact_mod_cast N_upper _ _
  have hrpow := Real.rpow_le_rpow (by positivity : 0≤(5:ℝ)^(j-k))
    (ray_scale_bounds hr hkj hk hk' hj hj').2 sDim_pos.le
  rw [Real.mul_rpow (by norm_num) (div_nonneg (hr.trans hrr).le hr.le),pow_rpow_swap,five_pow_s] at hrpow
  exact H.trans hrpow

theorem ray_upper_s : rayUpperExp sDim := by
  obtain ⟨C,hC,H⟩ := ray_upper_s_le_one
  exact ⟨sDim_pos.le,C,hC,fun x r R hr hrr hR => H x r R hr hrr hR.le⟩

#print axioms ray_exact_cover
#print axioms ray_all_lower
#print axioms ray_upper_s
end
end LowerAssouad
