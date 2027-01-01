import Near
import Ratio

noncomputable section
open Filter Finset Set Metric Real
open scoped BigOperators Topology
namespace DivisorMode

lemma lip_ball {f:ℝ→ℝ} (hf:ContDiff ℝ 1 f) : ∃ L δ:ℝ,0≤L ∧ 0<δ ∧
    ∀ x y,|x-1|<δ→|y-1|<δ→|f x-f y|≤L*|x-y| := by
  obtain ⟨L,hL,s,hs,H⟩:=nearOne hf.contDiffAt
  obtain ⟨δ,hδ,hi⟩:=Metric.mem_nhds_iff.mp hs
  refine ⟨L,δ,hL,hδ,?_⟩; intro x y hx hy
  exact H x (hi (by simpa [Metric.mem_ball,Real.dist_eq] using hx)) y (hi (by simpa [Metric.mem_ball,Real.dist_eq] using hy))

-- A common exact local estimate for normalized coefficients and their
-- adjacent differences. The second-order correction cancels to first order.
theorem local_coeff_estimates {N:ℕ→ℕ→ℕ} {H:ℂ→ℂ} (hd:Differentiable ℂ H) (h:RealExpanded N H) :
  ∃ D δ:ℝ,0≤D ∧ 0<δ ∧ δ≤1/4 ∧ ∀ᶠ x:ℕ in atTop,
    ∀ k:ℕ, |(k:ℝ)/lam x-1|<δ →
      |ratioCount N x k-realF H 1|≤D*(|(k:ℝ)/lam x-1|+1/lam x) ∧
      (|((k+1:ℕ):ℝ)/lam x-1|<δ →
        |lam x*(ratioCount N x (k+1)-ratioCount N x k)-realF (deriv H) 1|≤D*(|(k:ℝ)/lam x-1|+1/lam x)) := by
  let f:=realF H; let u:=shiftReal H; let g:=realF (deriv H)
  obtain ⟨K,hK,Hexp⟩:=h
  obtain ⟨Lf,δf,hLf,hδf,Hf⟩:=lip_ball (realF_contDiff hd (n:=1))
  obtain ⟨Lg,δg,hLg,hδg,Hg⟩:=lip_ball (realF_contDiff hd.deriv (n:=1))
  obtain ⟨Lu,δu,hLu,hδu,Hu⟩:=lip_ball (shift_contDiff hd)
  let δ:=min (min (min δf δg) δu) (1/4:ℝ)
  have hδ:0<δ:=lt_min (lt_min (lt_min hδf hδg) hδu) (by norm_num)
  have hδf':δ≤δf:=((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hδg':δ≤δg:=((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hδu':δ≤δu:=(min_le_left _ _).trans (min_le_right _ _)
  have hδmax:δ≤1/4:=min_le_right _ _
  let D:=2*K+Lf+Lg+Lu+|u 1|
  refine ⟨D,δ,by unfold D;positivity,hδ,hδmax,?_⟩
  filter_upwards [Hexp,lam_tendsto.eventually (eventually_ge_atTop (1:ℝ))] with x hex hl
  let l:=lam x
  have hl0:0<l:=by linarith
  have h1l:0≤1/l:=by positivity
  have hl1:1≤l:=hl
  have Hcentral (i:ℕ) (hi:|(i:ℝ)/l-1|<δ):central x i:=by
    have H:=abs_lt.mp hi
    have hpos:0<(i:ℝ)/l:=by linarith
    refine ⟨Nat.pos_of_ne_zero (fun he=>by simp [he] at hpos),by change 1/2≤(i:ℝ)/l;linarith,by change (i:ℝ)/l≤3/2;linarith⟩
  intro k hk
  let r:ℝ:=(k:ℝ)/l; let s:ℝ:=((k+1:ℕ):ℝ)/l
  have hk':|r-1|<δ:=hk
  have Hk:=hex k (Hcentral k hk')
  have Hfk:|f r-f 1|≤Lf*|r-1|:=Hf r 1 (hk'.trans_le hδf') (by simpa using hδf)
  have Huk:|u r-u 1|≤Lu*|r-1|:=Hu r 1 (hk'.trans_le hδu') (by simpa using hδu)
  have HabsU:|u r|≤Lu+|u 1|:=by
    have H0:= (abs_add_le (u r-u 1) (u 1)); rw [sub_add_cancel] at H0
    nlinarith [mul_le_mul_of_nonneg_left (show |r-1|≤1 by linarith [hk',hδmax]) hLu]
  constructor
  · have HE:|ratioCount N x k-f 1|≤|ratioCount N x k-(f r+u r/l)|+|f r-f 1|+|u r/l|:=by
      rw [show ratioCount N x k-f 1=ratioCount N x k-(f r+u r/l)+(f r-f 1)+u r/l by ring]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have Hk':|ratioCount N x k-(f r+u r/l)|≤K/l^2:=Hk
    rw [abs_div,abs_of_pos hl0] at HE
    have Hb:K/l^2≤K/l:=div_le_div_of_nonneg_left hK hl0 (by nlinarith)
    have HUb:=div_le_div_of_nonneg_right HabsU hl0.le
    change |ratioCount N x k-f 1|≤D*(|r-1|+1/l)
    unfold D
    simp only [div_eq_mul_inv] at *
    nlinarith [mul_nonneg hK (abs_nonneg (r-1)),mul_nonneg hLg (abs_nonneg (r-1)),mul_nonneg hLu (abs_nonneg (r-1)),mul_nonneg (abs_nonneg (u 1)) (abs_nonneg (r-1)),mul_nonneg hLf h1l,mul_nonneg hLg h1l,mul_nonneg hK h1l]
  · intro hs
    have hs':|s-1|<δ:=hs
    have Hs:=hex (k+1) (Hcentral (k+1) hs')
    have hdiff:s-r=1/l:=by unfold s r; push_cast; ring
    have hrs:r<s:=by linarith [show 0<1/l by positivity]
    have Hsu:=Hu s r (hs'.trans_le hδu') (hk'.trans_le hδu')
    rw [abs_of_pos (sub_pos.mpr hrs),hdiff] at Hsu
    obtain ⟨t,ht,htval⟩:=exists_hasDerivAt_eq_slope f g hrs (realF_contDiff hd (n:=0)).continuous.continuousOn (fun t _=>realF_deriv hd t)
    have htδ:|t-1|<δ:=by
      have H1:=abs_lt.mp hk'; have H2:=abs_lt.mp hs'
      exact abs_lt.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have Htg:=Hg t 1 (htδ.trans_le hδg') (by simpa using hδg)
    have Habt:|t-1|≤|r-1|+1/l:=by
      have HH:=abs_add_le (t-r) (r-1)
      rw [show t-r+(r-1)=t-1 by ring,abs_of_pos (sub_pos.mpr ht.1)] at HH
      linarith [ht.2]
    have Hmul:l*(f s-f r)=g t:=by rw [htval,hdiff]; field_simp [hl0.ne']
    have Hferr:|l*(f s-f r)-g 1|≤Lg*(|r-1|+1/l):=by rw [Hmul]; exact Htg.trans (mul_le_mul_of_nonneg_left Habt hLg)
    let ero:=ratioCount N x k-(f r+u r/l)
    let ern:=ratioCount N x (k+1)-(f s+u s/l)
    have Hero:|ero|≤K/l^2:=Hk
    have Hern:|ern|≤K/l^2:=Hs
    have HE:l*(ratioCount N x (k+1)-ratioCount N x k)-g 1 = (l*ern-l*ero)+(l*(f s-f r)-g 1)+(u s-u r):=by unfold ero ern; field_simp [hl0.ne']; ring
    change |l*(ratioCount N x (k+1)-ratioCount N x k)-g 1|≤D*(|r-1|+1/l)
    rw [HE]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    have Hel: |l*ern-l*ero|≤2*K/l:=by
      refine (show |l*ern-l*ero|≤|l*ern|+|l*ero| by rw [sub_eq_add_neg,←abs_neg (l*ero)]; exact abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_pos hl0]
      calc
        _≤l*(K/l^2)+l*(K/l^2):=add_le_add (mul_le_mul_of_nonneg_left Hern hl0.le) (mul_le_mul_of_nonneg_left Hero hl0.le)
        _=_:=by field_simp [hl0.ne'] <;> ring
    unfold D
    simp only [div_eq_mul_inv] at *
    nlinarith [mul_nonneg hK (abs_nonneg (r-1)),mul_nonneg hLf (abs_nonneg (r-1)),mul_nonneg hLu (abs_nonneg (r-1)),mul_nonneg (abs_nonneg (u 1)) (abs_nonneg (r-1)),mul_nonneg hLf h1l,mul_nonneg (abs_nonneg (u 1)) h1l]
end DivisorMode
