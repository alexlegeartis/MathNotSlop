import Density
noncomputable section
namespace MF
open MeasureTheory Set Filter
open scoped Topology BigOperators

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

structure Moments (N : ℕ) (f g : X→ℝ) : Prop where
  mf : Measurable f
  mg : Measurable g
  bf : ∀ x, |f x|≤1
  bg : ∀ x, 0≤g x ∧ g x≤1
  mean_f : E μ f = 0
  mean_f2 : E μ (fun x=>f x^2)=v N
  mean_g : E μ g = 2/(N+1:ℝ)

variable {μ}
theorem Moments.nb_f {N : ℕ} {f g : X→ℝ} (hd : Moments μ N f g) : NB (liftF f) :=
  NB.lift (by norm_num) hd.bf
theorem Moments.nb_g {N : ℕ} {f g : X→ℝ} (hd : Moments μ N f g) : NB (liftF g) := by
  apply NB.lift (show (0:ℝ)≤1 by norm_num)
  intro x; rw [abs_of_nonneg (hd.bg x).1]; exact (hd.bg x).2

theorem E_f_square_combo {N : ℕ} {f g : X→ℝ} (hd : Moments μ N f g) (r t : ℝ) :
    E μ (fun x=>r*f x^2+t*(g x-1))=r*v N+t*(2/(N+1:ℝ)-1) := by
  have hf2b : NB (liftF (fun x=>f x^2)) := hd.nb_f.pow 2
  have hf2 : Integrable (fun x=>f x^2) μ := hf2b.integrable_lift μ (hd.mf.pow_const 2)
  have hg := hd.nb_g.integrable_lift μ hd.mg
  unfold E
  rw [integral_add (f:=fun x=>r*f x^2) (g:=fun x=>t*(g x-1)) (hf2.const_mul r) ((hg.sub (integrable_const 1)).const_mul t),
    integral_const_mul,integral_const_mul,integral_sub (f:=g) (g:=fun _ : X=>1) hg (integrable_const 1)]
  have he := E_const μ 1
  have hgmean := hd.mean_g
  have hfmean := hd.mean_f2
  unfold E at he hgmean hfmean
  rw [hfmean,hgmean,he]

theorem E_f_linear {N : ℕ} {f g : X→ℝ} (hd : Moments μ N f g) (r : ℝ) :
    E μ (fun x=>r*f x)=0 := by rw [E_smul,hd.mean_f,mul_zero]

theorem E_B_combo {N k : ℕ} {f g : X→ℝ} (hd : Moments μ N f g)
    (hN : 2≤N) (r t : ℝ) :
    E μ (fun x=>r*B N k f g x+t*(f x)^2)= (r*((k:ℝ)-1)*s N k/2+t)*v N := by
  have he : (fun x=>r*B N k f g x+t*(f x)^2) =
      fun x=>(r*b1 N k+t)*(f x)^2+(r*c2 N k)*(g x-1) := by
    funext x; unfold B; ring
  rw [he,E_f_square_combo hd]
  unfold b1 c2 s v
  have hN0 : (N:ℝ)≠0 := by exact_mod_cast (show N≠0 by omega)
  have hN1 : (N:ℝ)-1≠0 := by
    have hh : (2:ℝ)≤N := by exact_mod_cast hN
    linarith
  have hp : (N:ℝ)+1≠0 := by positivity
  have hp3 : (N:ℝ)+3≠0 := by positivity
  field_simp [hN0,hN1,hp,hp3]
  <;> ring

def W (μ : Measure X) (N k : ℕ) (f g : X→ℝ) (e : ℝ) : ℝ :=
  E μ ((h f*F N k f g) e)
def Dual (μ : Measure X) (m : ℝ) (f : X→ℝ) (e : ℝ) : ℝ :=
  E μ (fun x=>h f e x ^ (-m))
def O (μ : Measure X) (N k : ℕ) (f g : X→ℝ) (p e : ℝ) : ℝ :=
  E μ (fun x => (h f e x ^ (1-p)*F N k f g e x)^(((k:ℝ)+1)/((k:ℝ)+1+p)))

theorem h_meas {f : X→ℝ} (hf : Measurable f) (e : ℝ) : Measurable (h f e) := by
  change Measurable (fun x=>1+e*f x); fun_prop
theorem hminus_meas {f : X→ℝ} (hf : Measurable f) (e : ℝ) : Measurable (hminus f e) := by
  change Measurable (fun x=>1-e*f x); fun_prop
theorem F_meas {f g : X→ℝ} (hf : Measurable f) (hg : Measurable g) (N k : ℕ) (e : ℝ) :
    Measurable (F N k f g e) := by
  change Measurable (fun x=>(1-e*f x)^k-c1 N k*e*f x*(1-e*f x)^(k-1)+c2 N k*e^2*(g x-1)*(1-e*f x)^(k-2))
  fun_prop

theorem W_jet (tr : TaylorRpow) {N k : ℕ} {f g : X→ℝ}
    (hd : Moments μ N f g) (hN : 2≤N) (hk : 1≤k) :
    SJ (W μ N k f g) 1 0 (((k:ℝ)+1)*s N k*v N/2) := by
  have hF := F_jet tr hd.nb_f hd.nb_g N k (by omega) hk
  have hJ : Jet (h f*F N k f g) 1 (fun x => (s N k+1)*f x)
      (fun x=>B N k f g x+s N k*(f x)^2) := by
    convert (h_jet hd.nb_f).mul hF using 1
    · funext x; simp
    · funext x; simp; ring
    · funext x; simp; ring
  have hf := hd.mf
  have hg := hd.mg
  have hI := hJ.integral μ (fun e => (h_meas hd.mf e).mul (F_meas hd.mf hd.mg N k e))
    measurable_const (by fun_prop) (by unfold B; fun_prop)
  have he : E μ (fun x=>B N k f g x+s N k*f x^2) =
      ((k:ℝ)+1)*s N k*v N/2 := by
    have hh:=E_B_combo hd hN (k:=k) 1 (s N k)
    simpa [one_mul] using (show E μ (fun x=>1*B N k f g x+s N k*f x^2)=_ by rw [hh]; ring)
  have hE1 : E μ (1:X→ℝ)=1 := E_const μ 1
  rw [hE1,E_f_linear hd,he] at hI
  exact hI

theorem Dual_jet (tr : TaylorRpow) {N : ℕ} {f g : X→ℝ} (hd : Moments μ N f g) (m : ℝ) :
    SJ (Dual μ m f) 1 0 (m*(m+1)*v N/2) := by
  have hJ : Jet (fun e x => h f e x ^ (-m)) 1 (fun x=>-m*f x) (fun x=>m*(m+1)/2*(f x)^2) := by
    convert (h_jet hd.nb_f).rpow tr (-m) using 1
    funext x; simp <;> ring <;> simp
  have hf := hd.mf
  have hHM : ∀ e, Measurable (fun x=>h f e x^(-m)) := by
    intro e
    have hm := h_meas hf e
    fun_prop
  have hI:=hJ.integral μ hHM
    measurable_const (by fun_prop) (by fun_prop)
  have he : E μ (fun x=>m*(m+1)/2*f x^2)=m*(m+1)*v N/2 := by rw [E_smul,hd.mean_f2]; ring
  have hE1 : E μ (1:X→ℝ)=1 := E_const μ 1
  rw [hE1,E_f_linear hd,he] at hI
  exact hI

def m (k : ℕ) : ℝ := (k:ℝ)+1
def a (k : ℕ) (p : ℝ) : ℝ := m k/(m k+p)
def bO (N k : ℕ) (p : ℝ) : ℝ :=
  a k p * (((k:ℝ)-1)*s N k/2+(1-p)*s N k+p*(p-1)/2) +
  a k p*(a k p-1)/2*(s N k+1-p)^2

theorem O_jet (tr : TaylorRpow) {N k : ℕ} {f g : X→ℝ}
    (hd : Moments μ N f g) (hN : 2≤N) (hk : 1≤k) (p : ℝ) :
    SJ (O μ N k f g p) 1 0 (bO N k p * v N) := by
  have hF := F_jet tr hd.nb_f hd.nb_g N k (by omega) hk
  have hH := (h_jet hd.nb_f).rpow tr (1-p)
  have hJ : Jet ((fun e x=>h f e x^(1-p))*F N k f g) 1
      (fun x=>(s N k+1-p)*f x)
      (fun x=>B N k f g x+((1-p)*s N k+p*(p-1)/2)*(f x)^2) := by
    convert hH.mul hF using 1
    · funext x; simp
    · funext x; simp; ring
    · funext x; simp; ring
  let r:=a k p
  let c:=r*((1-p)*s N k+p*(p-1)/2)+r*(r-1)/2*(s N k+1-p)^2
  have hR : Jet (fun e x=>(h f e x^(1-p)*F N k f g e x)^r) 1
      (fun x=>r*(s N k+1-p)*f x)
      (fun x=>r*B N k f g x+c*(f x)^2) := by
    convert hJ.rpow tr r using 1
    · funext e x; rfl
    · funext x; ring
    · funext x; unfold c; ring
  have hMeas : ∀ e, Measurable (fun x=>(h f e x^(1-p)*F N k f g e x)^r) := by
    intro e
    have hh := h_meas hd.mf e
    have hf := F_meas hd.mf hd.mg N k e
    fun_prop
  have hf := hd.mf
  have hg := hd.mg
  have hI:=hR.integral μ hMeas measurable_const (by fun_prop) (by unfold B; fun_prop)
  have hE1 : E μ (1:X→ℝ)=1 := E_const μ 1
  rw [hE1,E_f_linear hd,E_B_combo hd hN] at hI
  have hh : (r*((k:ℝ)-1)*s N k/2+c)*v N = bO N k p*v N := by unfold c r bO; ring
  rw [hh] at hI
  exact hI

theorem s_identity {N k : ℕ} (hN : 0<N) :
    m k+1+s N k = 2*((N:ℝ)-k)/N := by
  unfold m s
  have h : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  field_simp [h]
  <;> ring

theorem positive_intermediate {N k : ℕ} (hN : 0<N) (hk : 1≤k) (hik : k<N) :
    0<m k ∧ s N k<0 ∧ 0<m k+1+s N k := by
  have hN' : (0:ℝ)<N := by exact_mod_cast hN
  have hk' : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  refine ⟨by unfold m; positivity, ?_, ?_⟩
  · unfold s
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by positivity)) hN'
  · rw [s_identity hN]
    have h : (k:ℝ)<N := by exact_mod_cast hik
    positivity

-- The two inequalities are strict for all sufficiently small positive epsilon.
theorem santalo_small (tr : TaylorRpow) {N k : ℕ} {f g : X→ℝ}
    (hd : Moments μ N f g) (hN : 2≤N) (hk : 1≤k) (hik : k<N) :
    ∃ δ>0, ∀ e, 0<e → e<δ → 1<W μ N k f g e*Dual μ (m k) f e := by
  have hW:=W_jet tr hd hN hk
  have hD:=Dual_jet tr hd (m k)
  have hh := (hW.mul hD).sub (SJ.const 1)
  have hJ : SJ (fun e=>W μ N k f g e*Dual μ (m k) f e-1) 0 0
      (m k*v N*(m k+1+s N k)/2) := by
    change SJ (W μ N k f g * Dual μ (m k) f - (fun _=>1)) 0 0 _
    convert hh using 1 <;> simp [m] <;> ring
  have hc : 0<m k*v N*(m k+1+s N k)/2 := by
    have hh:=positive_intermediate (by omega : 0<N) hk hik
    exact div_pos (mul_pos (mul_pos hh.1 (v_pos N)) hh.2.2) (by norm_num)
  obtain ⟨δ,hδ,hr⟩:=hJ.eventually_pos hc
  exact ⟨δ,hδ,fun e he hs=>by linarith [hr e he hs]⟩

theorem affine_coeff_identity (N k : ℕ) (p : ℝ) (hm : m k+p≠0) :
    (m k+p)*bO N k p-(m k-p)*m k*s N k/2 =
      (m k*p/2)*(p-1-s N k)*(1-(p-1-s N k)/(m k+p)) := by
  unfold bO a
  have he : (k:ℝ)-1=m k-2 := by unfold m; ring
  rw [he]
  field_simp [hm]
  <;> ring

theorem affine_small (tr : TaylorRpow) {N k : ℕ} {f g : X→ℝ}
    (hd : Moments μ N f g) (hN : 2≤N) (hk : 1≤k) (hik : k<N) (p : ℝ) (hp : 1≤p) :
    ∃ δ>0, ∀ e, 0<e → e<δ → (W μ N k f g e)^(m k-p)<(O μ N k f g p e)^(m k+p) := by
  have hW:=W_jet tr hd hN hk
  have hO:=O_jet tr hd hN hk p
  have hm := positive_intermediate (by omega : 0<N) hk hik
  have hmpos : 0<m k+p := by linarith [hm.1]
  have hW' : SJ (fun e=>W μ N k f g e^(m k-p)) 1 0 ((m k-p)*m k*s N k*v N/2) := by
    convert hW.rpow tr (m k-p) using 1 <;> simp [m] <;> ring
  have hO' : SJ (fun e=>O μ N k f g p e^(m k+p)) 1 0 ((m k+p)*bO N k p*v N) := by
    simpa [mul_assoc] using hO.rpow tr (m k+p)
  let t:=p-1-s N k
  let c:=m k*p/2*t*(1-t/(m k+p))*v N
  have hJ : SJ (fun e=>O μ N k f g p e^(m k+p)-W μ N k f g e^(m k-p)) 0 0 c := by
    have hh:=hO'.sub hW'
    have hc' : c=(m k+p)*bO N k p*v N-(m k-p)*m k*s N k*v N/2 := by
      unfold c t
      rw [← affine_coeff_identity N k p hmpos.ne']
      ring
    change SJ ((fun e=>O μ N k f g p e^(m k+p))-(fun e=>W μ N k f g e^(m k-p))) 0 0 c
    rw [hc']
    convert hh using 1 <;> ring
  have ht : 0<t := by unfold t; linarith [hm.2.1]
  have ht1 : t<m k+p := by unfold t; linarith [hm.2.2]
  have hc : 0<c := by
    unfold c
    have h1:=sub_pos.mpr ((div_lt_one hmpos).2 ht1)
    exact mul_pos (mul_pos (mul_pos (div_pos (mul_pos hm.1 (by linarith)) (by norm_num)) ht) h1) (v_pos N)
  obtain ⟨δ,hδ,hr⟩:=hJ.eventually_pos hc
  exact ⟨δ,hδ,fun e he hs=>by linarith [hr e he hs]⟩

#print axioms MF.W_jet
#print axioms MF.O_jet
#print axioms MF.santalo_small
#print axioms MF.affine_small
