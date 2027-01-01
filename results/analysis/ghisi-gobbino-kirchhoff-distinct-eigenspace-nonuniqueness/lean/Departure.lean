import Limit
import Mathlib.Tactic.Ring
open Set Filter Topology
namespace Kirchhoff

/-- Two scalar equations with the same initial conditions, one with the
departing coefficient 1+t^k and one with constant coefficient 1. -/
theorem departure {r lam:ℝ} (hr:0<r) (k:ℕ)
    (u v up vp:ℝ→ℝ) (hu0:u 0=v 0) (hp0:up 0=vp 0)
    (hu:∀ t∈Ioo (-r) r, HasDerivAt u (up t) t)
    (hv:∀ t∈Ioo (-r) r, HasDerivAt v (vp t) t)
    (hup:∀ t∈Ioo (-r) r, HasDerivAt up (-lam*(1+t^k)*u t) t)
    (hvp:∀ t∈Ioo (-r) r, HasDerivAt vp (-lam*v t) t) :
    Tendsto (fun t=>(u t-v t)/t^(k+1)) rightZero (𝓝 0) ∧
    Tendsto (fun t=>(up t-vp t)/t^(k+1)) rightZero
      (𝓝 (-lam*u 0/((k:ℝ)+1))) ∧
    Tendsto (fun t=>(u t-v t)/t^(k+2)) rightZero
      (𝓝 ((-lam*u 0/((k:ℝ)+1))/((k:ℝ)+2))) := by
  let w (t:ℝ):=u t-v t
  let p (t:ℝ):=up t-vp t
  let q (t:ℝ):= -lam*(w t+t^k*u t)
  have w0:w 0=0 := by simp [w,hu0]
  have p0:p 0=0 := by simp [p,hp0]
  have wd (t:ℝ) (ht:t∈Ioo (-r) r) : HasDerivAt w (p t) t := (hu t ht).sub (hv t ht)
  have pd (t:ℝ) (ht:t∈Ioo (-r) r) : HasDerivAt p (q t) t := by
    have E : -lam*(1+t^k)*u t-(-lam*v t)=q t := by unfold q w; ring
    rw [←E]
    exact (hup t ht).sub (hvp t ht)
  have H0 : (0:ℝ)∈Ioo (-r) r := ⟨neg_lt_zero.mpr hr,hr⟩
  have U : Tendsto u rightZero (𝓝 (u 0)) := (hu 0 H0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have W : Tendsto w rightZero (𝓝 0) := by
    simpa [w0] using (wd 0 H0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have P : Tendsto p rightZero (𝓝 0) := by
    simpa [p0] using (pd 0 H0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have step (n:ℕ) (hn:n≤k) (hw:Tendsto (fun t=>w t/t^n) rightZero (𝓝 0)) :
      Tendsto (fun t=>q t/t^n) rightZero (𝓝 (-lam*(0+(0:ℝ)^(k-n)*u 0))) := by
    have H := ((hw.add ((right_id.pow (k-n)).mul U)).const_mul (-lam))
    apply H.congr'
    filter_upwards [right_pos] with t ht
    dsimp [q]
    have E : t^k=t^n*t^(k-n) := by rw [←pow_add,Nat.add_sub_of_le hn]
    rw [E]
    field_simp [pow_ne_zero _ ht.ne']
  have both (n:ℕ) (hn:n≤k) :
      Tendsto (fun t=>w t/t^n) rightZero (𝓝 0) ∧
      Tendsto (fun t=>p t/t^n) rightZero (𝓝 0) := by
    induction n with
    | zero => simpa using And.intro W P
    | succ n ih =>
      have hn' : n≤k := Nat.le_of_succ_le hn
      obtain ⟨a,b⟩:=ih hn'
      have c := step n hn' a
      rw [zero_pow (by omega : k-n≠0)] at c
      simp only [zero_mul,add_zero,mul_zero] at c
      exact ⟨by simpa using primitive_limit hr w0 wd n b,by simpa using primitive_limit hr p0 pd n c⟩
  obtain ⟨hW,hP⟩:=both k le_rfl
  have H1 : Tendsto (fun t=>w t/t^(k+1)) rightZero (𝓝 0) := by
    simpa using primitive_limit hr w0 wd k hP
  have H2 : Tendsto (fun t=>q t/t^k) rightZero (𝓝 (-lam*u 0)) := by
    simpa using step k le_rfl hW
  have H3 := primitive_limit hr p0 pd k H2
  have H4 := primitive_limit hr w0 wd (k+1) H3
  refine ⟨H1,H3,?_⟩
  convert H4 using 2 <;> push_cast <;> ring
end Kirchhoff
