import NearIdentity
namespace NearIdentity
open Set Filter Topology Metric
noncomputable section
variable {A:Type} [NormedRing A] [NormedAlgebra ℝ A] [ProperSpace A]

theorem pow_mem_custom {O:Set A} (h1:(1:A)∈O)
    (hm:∀a∈O,∀b∈O,a*b∈O) {a:A} (ha:a∈O) (m:ℕ) : a^m∈O:=by
  induction m with
  | zero=>simpa using h1
  | succ m ih=>rw [pow_succ]; exact hm _ ih _ ha

theorem pow_cost {O:Set A} {p:A→ℝ} (h1:(1:A)∈O) (hp1:p 1=0)
    (hm:∀a∈O,∀b∈O,a*b∈O) (hs:∀a∈O,∀b∈O,p (a*b)≤p a+p b)
    {a:A} (ha:a∈O) (m:ℕ) : p (a^m)≤(m:ℝ)*p a:=by
  induction m with
  | zero=>simp [hp1]
  | succ m ih=>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact (hs _ (pow_mem_custom h1 hm ha m) _ ha).trans (add_le_add ih le_rfl)

/-- No sequence normalized by a nearest symmetry can have its
cost asymptotically smaller than its distance. -/
theorem no_bad_normalized (O:Set A) (hc:IsCompact O) (h1:(1:A)∈O)
    (hm:∀a∈O,∀b∈O,a*b∈O) (hn:∀a∈O,‖a‖≤1)
    (p:A→ℝ) (hpc:Continuous p) (hp1:p 1=0)
    (hp:∀a∈O,0≤p a) (hs:∀a∈O,∀b∈O,p (a*b)≤p a+p b)
    (a:ℕ→A) (δ:ℕ→ℝ) (ha:∀n,a n∈O)
    (hδ:∀n,δ n=‖a n-1‖) (hδpos:∀n,0<δ n) (hδlim:Tendsto δ atTop (𝓝 0))
    (hsmall:Tendsto (fun n=>p (a n)/δ n) atTop (𝓝 0))
    (hnear:∀n,∀B∈O,p B=0→δ n≤‖a n-B‖) : False := by
  let d:ℕ→A:=fun n=>(δ n)⁻¹ • (a n-1)
  have hdrel(n:ℕ):δ n • d n=a n-1:=by
    simp [d,smul_smul,(hδpos n).ne']
  have hd(n:ℕ):d n∈sphere (0:A) 1:=by
    change dist (d n) 0=1
    rw [dist_zero_right]
    change ‖(δ n)⁻¹ • (a n-1)‖=1
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (hδpos n).le),←hδ]
    exact inv_mul_cancel₀ (hδpos n).ne'
  obtain ⟨D,hD,s,hs',hDlim⟩:=(isCompact_sphere (0:A) 1).tendsto_subseq hd
  let G:Set A:={b∈O|p b=0}
  have close_for (t:ℝ) (ht:0≤t) : ∃B∈G,‖B-1-t•D‖≤t^2 := by
    let a':ℕ→A:=a∘s
    let δ':ℕ→ℝ:=δ∘s
    let d':ℕ→A:=d∘s
    have hδpos':∀n,0<δ' n:=fun n=>hδpos (s n)
    have hδlim':Tendsto δ' atTop (𝓝 0):=hδlim.comp hs'.tendsto_atTop
    have hsmall':Tendsto (fun n=>p (a' n)/δ' n) atTop (𝓝 0):=hsmall.comp hs'.tendsto_atTop
    let m:ℕ→ℕ:=fun n=>⌊t/δ' n⌋₊
    let b:ℕ→A:=fun n=>(a' n)^(m n)
    let u:ℕ→ℝ:=fun n=>(m n:ℝ)*δ' n
    have hB(n:ℕ):b n∈O:=pow_mem_custom h1 hm (ha (s n)) _
    have hu:Tendsto u atTop (𝓝 t):=scale_floor hδpos' hδlim' ht
    have hz:Tendsto (fun n=>p (b n)) atTop (𝓝 0):=
      vanish_cost hδpos' hδlim' ht hsmall'
        (fun n=>hp _ (hB n)) (fun n=>pow_cost h1 hp1 hm hs (ha (s n)) (m n))
    have herr(n:ℕ):‖b n-1-u n•d' n‖≤(u n)^2:=by
      have hh:=(power_error (a' n) (hn _ (ha (s n))) (m n)).2
      have he:u n•d' n=(m n:ℝ)•(a' n-1):=by
        change ((m n:ℝ)*δ (s n))•d (s n)=_
        rw [mul_smul,hdrel]
        rfl
      rw [he]
      simpa only [u,b,a',δ',Function.comp_apply,hδ] using hh
    obtain ⟨B,hBO,hBp,hBe⟩:=compact_step hc hpc hB hz hDlim hu herr
    exact ⟨B,⟨hBO,hBp⟩,hBe⟩
  have hhδ := (hδlim.comp hs'.tendsto_atTop).eventually (gt_mem_nhds (by norm_num: (0:ℝ)<1/3))
  have hdlim0:Tendsto (fun n=>d (s n)-D) atTop (𝓝 0):=by
    simpa only [sub_self,Function.comp_apply] using hDlim.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ=>D) atTop (𝓝 D))
  have hhd := hdlim0.norm.eventually (gt_mem_nhds (by norm_num: (‖(0:A)‖:ℝ)<1/3))
  have hev:∀ᶠ n in atTop, δ (s n)<1/3 ∧ ‖d (s n)-D‖<1/3 := hhδ.and (by simpa using hhd)
  obtain ⟨n,hn'⟩:=hev.exists
  obtain ⟨B,hB,hlt⟩:=closer (hδpos (s n)) hn'.1 (hdrel (s n)).symm hn'.2
    (close_for (δ (s n)) (hδpos (s n)).le)
  exact (not_lt_of_ge (hnear _ B hB.1 hB.2)) hlt

end
end NearIdentity
namespace NearIdentity

theorem nearest_normalize {A : Type*} [NormedRing A] {O G : Set A} {p : A → ℝ}
    (mulO : ∀ x ∈ O, ∀ y ∈ O, x*y ∈ O)
    (mulG : ∀ x ∈ G, ∀ y ∈ G, x*y ∈ G)
    (sub : ∀ x ∈ O, ∀ y ∈ O, p (x*y) ≤ p x + p y)
    {a g u : A} (ha : a ∈ O) (hg : g ∈ O) (hu : u ∈ O)
    (hgG : g ∈ G) (pg : p g = 0) (pu : p u = 0)
    (gu : g*u = 1) (ug : u*g = 1)
    (ng : ‖g‖ ≤ 1) (nu : ‖u‖ ≤ 1)
    (near : ∀ b ∈ G, ‖a-g‖ ≤ ‖a-b‖) :
    a*u ∈ O ∧ ‖a*u-1‖ = ‖a-g‖ ∧
    (∀ b ∈ G, ‖a-g‖ ≤ ‖a*u-b‖) ∧ p (a*u) = p a := by
  have h := mulO a ha u hu
  have right (x y : A) (hy : ‖y‖ ≤ 1) : ‖x*y‖ ≤ ‖x‖ :=
    (norm_mul_le x y).trans (mul_le_of_le_one_right (norm_nonneg _) hy)
  have back (b : A) : ‖a-b*g‖ ≤ ‖a*u-b‖ := by
    simpa only [sub_mul,mul_assoc,ug,mul_one] using right (a*u-b) g ng
  refine ⟨h, le_antisymm ?_ ?_, fun b hb => (near _ (mulG b hb g hgG)).trans (back b),
    le_antisymm ?_ ?_⟩
  · simpa only [sub_mul,gu] using right (a-g) u nu
  · simpa only [one_mul] using back 1
  · simpa only [pu,add_zero] using sub a ha u hu
  · simpa only [mul_assoc,ug,mul_one,pg,add_zero] using sub (a*u) h g hg
end NearIdentity

namespace NearIdentity
open Set Filter Topology Metric
noncomputable section
variable {A:Type} [NormedRing A] [NormedAlgebra ℝ A] [ProperSpace A]

/-- Compact normed-algebra group displacement has a linear lower
bound in the distance to its zero subgroup. No Lie-group theorem is used. -/
theorem group_separation (O:Set A) (hc:IsCompact O) (h1:(1:A)∈O)
    (hm:∀a∈O,∀b∈O,a*b∈O) (hn:∀a∈O,‖a‖≤1)
    (p:A→ℝ) (hpc:Continuous p) (hp1:p 1=0)
    (hp:∀a∈O,0≤p a) (hs:∀a∈O,∀b∈O,p (a*b)≤p a+p b)
    (hinv:∀g∈O,p g=0→∃u∈O,p u=0 ∧ g*u=1 ∧ u*g=1) :
    ∃c:ℝ,0<c ∧ ∀a∈O,∃g∈{x∈O|p x=0},c*‖a-g‖≤p a := by
  let G:Set A:={x∈O|p x=0}
  have hG:IsCompact G:=hc.inter_right (isClosed_eq hpc continuous_const)
  have h1G:(1:A)∈G:=⟨h1,hp1⟩
  have hmG:∀a∈G,∀b∈G,a*b∈G:=by
    intro a ha b hb
    refine ⟨hm a ha.1 b hb.1,?_⟩
    exact le_antisymm (by simpa [ha.2,hb.2] using hs a ha.1 b hb.1)
      (hp _ (hm a ha.1 b hb.1))
  by_contra! hh
  have hseq(n:ℕ):∃a∈O,∀g∈G,p a<(1/((n:ℝ)+1))*‖a-g‖ := hh _ (by positivity)
  choose a ha hbad using hseq
  have hlim0:Tendsto (fun n=>p (a n)) atTop (𝓝 0):=by
    have hu := tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (2:ℝ)
    rw [zero_mul] at hu
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun n=>hp _ (ha n))
    intro n
    refine (hbad n 1 h1G).le.trans ?_
    have hb:‖a n-1‖≤2:= (norm_sub_le _ _).trans (by linarith [hn _ (ha n),hn _ h1])
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  obtain ⟨B,hBO,s,hsm,hBlim⟩:=hc.tendsto_subseq ha
  have hpB:p B=0:=tendsto_nhds_unique (hpc.continuousAt.tendsto.comp hBlim)
    (hlim0.comp hsm.tendsto_atTop)
  have hBG:B∈G:=⟨hBO,hpB⟩
  let b:ℕ→A:=a∘s
  have hnearest(n:ℕ):∃g∈G,∀x∈G,‖b n-g‖≤‖b n-x‖:=by
    obtain ⟨g,hg,hmin⟩:=hG.exists_isMinOn ⟨1,h1G⟩ ((continuous_const.sub continuous_id).norm.continuousOn : ContinuousOn (fun x:A=>‖b n-x‖) G)
    exact ⟨g,hg,fun x hx=>hmin hx⟩
  choose g hg hnear using hnearest
  let δ:ℕ→ℝ:=fun n=>‖b n-g n‖
  have hδpos(n:ℕ):0<δ n:=by
    have he:=hbad (s n) (g n) (hg n)
    change p (b n)<(1/((s n:ℝ)+1))*δ n at he
    have hpos:0<(1/((s n:ℝ)+1)):=by positivity
    by_contra! h
    have hnon:0≤p (b n):=hp _ (ha (s n))
    exact (not_lt_of_ge ((mul_nonpos_of_nonneg_of_nonpos hpos.le h).trans hnon)) he
  have hδlim:Tendsto δ atTop (𝓝 0):=by
    have hv: Tendsto (fun n=>‖b n-B‖) atTop (𝓝 0):=by
      simpa only [sub_self,norm_zero,b,Function.comp_apply] using
        (hBlim.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ=>B) atTop (𝓝 B))).norm
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv
      (fun n=>norm_nonneg _) (fun n=>hnear n B hBG)
  have hcost:Tendsto (fun n=>p (b n)/δ n) atTop (𝓝 0):=by
    have hv : Tendsto (fun n : ℕ=>1/((s n : ℝ)+1)) atTop (𝓝 0):= (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ=>1/((n:ℝ)+1)) atTop (𝓝 0)).comp hsm.tendsto_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv
      (fun n=>div_nonneg (hp _ (ha (s n))) (hδpos n).le) ?_
    intro n
    apply (div_le_iff₀ (hδpos n)).mpr
    exact (hbad (s n) (g n) (hg n)).le
  have hinverse(n:ℕ):∃u∈O,p u=0∧g n*u=1∧u*g n=1:=hinv _ (hg n).1 (hg n).2
  choose u hu hpu hgu hug using hinverse
  let a':ℕ→A:=fun n=>b n*u n
  have hnorm(n:ℕ):a' n∈O ∧ ‖a' n-1‖=δ n ∧
      (∀B∈G,δ n≤‖a' n-B‖) ∧ p (a' n)=p (b n):=
    nearest_normalize hm hmG hs (ha (s n)) (hg n).1 (hu n) (hg n) (hg n).2
      (hpu n) (hgu n) (hug n) (hn _ (hg n).1) (hn _ (hu n)) (hnear n)
  apply no_bad_normalized O hc h1 hm hn p hpc hp1 hp hs a' δ
    (fun n=>(hnorm n).1) (fun n=>(hnorm n).2.1.symm) hδpos hδlim
  · have he:(fun n=>p (a' n)/δ n)=(fun n=>p (b n)/δ n):=by funext n; rw [(hnorm n).2.2.2]
    rwa [he]
  · intro n B hBO' hBp'
    exact (hnorm n).2.2.1 B ⟨hBO',hBp'⟩

theorem group_infDist_separation (O:Set A) (hc:IsCompact O) (h1:(1:A)∈O)
    (hm:∀a∈O,∀b∈O,a*b∈O) (hn:∀a∈O,‖a‖≤1)
    (p:A→ℝ) (hpc:Continuous p) (hp1:p 1=0)
    (hp:∀a∈O,0≤p a) (hs:∀a∈O,∀b∈O,p (a*b)≤p a+p b)
    (hinv:∀g∈O,p g=0→∃u∈O,p u=0 ∧ g*u=1 ∧ u*g=1) :
    ∃c:ℝ,0<c ∧ ∀a∈O,c*infDist a {x∈O|p x=0}≤p a := by
  obtain ⟨c,hc',h⟩:=group_separation O hc h1 hm hn p hpc hp1 hp hs hinv
  refine ⟨c,hc',?_⟩
  intro a ha
  obtain ⟨g,hg,hag⟩:=h a ha
  exact (mul_le_mul_of_nonneg_left (infDist_le_dist_of_mem hg) hc'.le).trans (by simpa [dist_eq_norm] using hag)

end
end NearIdentity
