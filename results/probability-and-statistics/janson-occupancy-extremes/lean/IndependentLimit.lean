import ObsBridge
import Regular
import TopFromRecord
open scoped BigOperators ENNReal NNReal Topology
open Filter Set Function Finset
namespace Janson
noncomputable section

theorem finite_obs_top (p q : DLaw ℕ) (h b n j : ℕ) (d : ℝ≥0∞) (H : RelativeClose p q b d) :
    TVClose (topLaw p n j) (topLaw q n j)
      ((iid p n).prob {x|geCount h x<j}+
        (d*((n:ℝ≥0∞)*p.prob (upperSet h))+(n:ℝ≥0∞)*p.prob (tailSet b)+(n:ℝ≥0∞)*q.prob (tailSet b))+
        (iid q n).prob {x|geCount h x<j}) := by
  let f : (Fin n→ℕ)→Fin j→ℕ := fun x=>topVector x j
  let f' : (Fin n→ℕ)→Fin j→ℕ := fun z=>topVector (reconstruct h z) j
  let g : (Fin n→ℕ)→Fin j→ℕ := fun x=>f' (fun i=>obs h (x i))
  let G := {x : Fin n→ℕ | j≤geCount h x}
  have hag : ∀ x∈G,f x=g x := fun x hx=>top_obs x hx
  have E : Gᶜ={x | geCount h x<j} := by ext x; simp [G,not_le]
  have Bp := tv_if_agree (iid p n) f g G hag
  have Bq := tv_if_agree (iid q n) f g G hag
  have Hg := obs_bridge p q h b n d H f'
  have H := tv_trans (tv_trans Bp (show TVClose (push (iid p n) g) (push (iid q n) g) _ from Hg)) (tv_symm Bq)
  rw [E] at H
  exact H

theorem ge_prob_lt_one (p : DLaw ℕ) (h : ℕ) (hh : 0<h) (h0 : p 0≠0) : p.prob {k|h≤k}<1 := by
  have H : ({0}:Set ℕ)⊆({k|h≤k}:Set ℕ)ᶜ := by
    intro k hk; simp only [Set.mem_singleton_iff] at hk; subst k; simpa using hh.ne'
  have E := prob_le p H
  rw [prob_single] at E
  have Hpos : 0<p.prob ({k|h≤k}:Set ℕ)ᶜ := (pos_iff_ne_zero.mpr h0).trans_le E
  have C := prob_compl p {k|h≤k}
  by_contra! Hnot
  have e : p.prob {k|h≤k}=1 := le_antisymm (prob_le_one _ _) Hnot
  rw [e] at C
  have H' := ENNReal.toReal_mono ENNReal.one_ne_top C.le
  rw [ENNReal.toReal_add ENNReal.one_ne_top (prob_ne_top _ _),ENNReal.toReal_one] at H'
  have E' := ENNReal.toReal_pos Hpos.ne' (prob_ne_top p _)
  linarith

theorem tailGT_zero_pos (p : DLaw ℕ) (h : ∃ k:ℕ,0<k∧p k≠0) : 0<tailGT p 0 := by
  obtain ⟨k,hk,hpk⟩ := h
  have H := prob_le p (show ({k}:Set ℕ)⊆{z|0<z} by intro x hx; simpa [Set.mem_singleton_iff.mp hx] using hk)
  rw [prob_single] at H
  exact (pos_iff_ne_zero.mpr hpk).trans_le H

theorem obs_independent_limit (p : DLaw ℕ) (Q : ℕ→DLaw ℕ)
    (h0 : p 0≠0) (hQ0 : ∀ n,Q n 0≠0) (hpos : ∃ k:ℕ,0<k∧p k≠0)
    (b : ℕ→ℕ) (e : ℕ→ℝ≥0∞) (he : Tendsto e atTop (𝓝 0))
    (hr : ∀ᶠ n in atTop,RelativeClose p (Q n) (b n) (e n))
    (hpTail : Tendsto (fun n : ℕ=>(n:ℝ≥0∞)*p.prob (tailSet (b n))) atTop (𝓝 0))
    (hqTail : Tendsto (fun n : ℕ=>(n:ℝ≥0∞)*(Q n).prob (tailSet (b n))) atTop (𝓝 0))
    (j : ℕ) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n in atTop,TVClose (topLaw p n j) (topLaw (Q n) n j) (ENNReal.ofReal ε) := by
  let d := ε/3
  have hd : 0<d := by dsimp [d]; positivity
  let K := 8*(2:ℝ)^j/d
  have hK : 0<K := by dsimp [K]; positivity
  have HK : (2:ℝ)^j/(1+K/8)≤d := by
    apply (div_le_iff₀ (by positivity)).mpr
    have H : K*d=8*(2:ℝ)^j := by dsimp [K]; field_simp
    nlinarith
  choose h htail hge using fun n=>quantile p (ae K n) (ae_pos hK n) (ae_lt_one hK n)
  have hge' (n : ℕ) : ae K n≤p.prob {k|h n≤k} := by rw [tailGE_split]; exact hge n
  have hpos' : ∀ᶠ n in atTop,0<h n := by
    have Hlim : Tendsto (ae K) atTop (𝓝 0) := by unfold ae; simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto (0:ℝ)).comp (ar_zero hK)
    filter_upwards [Hlim.eventually (gt_mem_nhds (tailGT_zero_pos p hpos))] with n hn
    by_contra! hz
    have Hz : h n=0 := by omega
    exact (not_le_of_gt hn) (Hz ▸ htail n)
  have hereal : Tendsto (fun n=>(e n).toReal) atTop (𝓝 0) := by simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp he
  have hptreal : Tendsto (fun n : ℕ=>(n:ℝ)*(p.prob (tailSet (b n))).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def,ENNReal.toReal_mul,ENNReal.toReal_natCast] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hpTail
  have hobs_lim : Tendsto (fun n : ℕ=>e n*((n:ℝ≥0∞)*p.prob (upperSet (h n)))+
      (n:ℝ≥0∞)*p.prob (tailSet (b n))+(n:ℝ≥0∞)*(Q n).prob (tailSet (b n))) atTop (𝓝 0) := by
    have Hb (n : ℕ) : (n:ℝ≥0∞)*p.prob (upperSet (h n))≤ENNReal.ofReal K := by
      have H := mul_le_mul_right (htail n) (n:ℝ≥0∞)
      apply H.trans
      rw [ae,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (nar_bound hK n)
    have Hlim : Tendsto (fun n=>e n*ENNReal.ofReal K) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const he (Or.inr (ENNReal.ofReal_ne_top (r:=K)))
    have Hmid : Tendsto (fun n : ℕ=>e n*((n:ℝ≥0∞)*p.prob (upperSet (h n)))) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds Hlim (fun n=>bot_le)
        (fun n=>mul_le_mul_right (Hb n) (e n))
    simpa using (Hmid.add hpTail).add hqTail
  filter_upwards [hr,hpos',(nar_lim hK).eventually (lt_mem_nhds (half_lt_self hK)),
    he.eventually (gt_mem_nhds (by norm_num : (0:ℝ≥0∞)<1)),hereal.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)),
    hptreal.eventually (gt_mem_nhds (by linarith : 0<K/8)),hobs_lim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hd))] with n hn hh har hefin her hpt hobs
  let A := {k : ℕ | h n≤k}
  have Hpa : ar K n≤(p.prob A).toReal := by
    have H := ENNReal.toReal_mono (prob_ne_top p A) (hge' n)
    rw [ae_real hK] at H
    exact H
  have H1 : K/2≤(n:ℝ)*(p.prob A).toReal := har.le.trans (mul_le_mul_of_nonneg_left Hpa (by positivity))
  have Hrel := (relative_event p (Q n) A A (subset_rfl) (b n) (e n) hn).1
  have Ef : e n≠⊤ := ne_top_of_lt hefin
  have Hfin : (Q n).prob A+e n*p.prob A+p.prob (tailSet (b n))≠⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨prob_ne_top _ _,ENNReal.mul_ne_top Ef (prob_ne_top _ _)⟩,prob_ne_top _ _⟩
  have E := ENNReal.toReal_mono Hfin Hrel
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨prob_ne_top _ _,ENNReal.mul_ne_top Ef (prob_ne_top _ _)⟩) (prob_ne_top _ _),
      ENNReal.toReal_add (prob_ne_top _ _) (ENNReal.mul_ne_top Ef (prob_ne_top _ _)),ENNReal.toReal_mul] at E
  have H2 : K/4≤(n:ℝ)*((Q n).prob A).toReal := by
    have H := mul_le_mul_of_nonneg_left E (show 0≤(n:ℝ) by positivity)
    have Hd := mul_le_mul_of_nonneg_right her.le (show 0≤(n:ℝ)*(p.prob A).toReal by positivity)
    nlinarith
  have Hpbad := geCount_low p (h n) n j (ge_prob_lt_one p _ hh h0)
  have Hqbad := geCount_low (Q n) (h n) n j (ge_prob_lt_one (Q n) _ hh (hQ0 n))
  have Hpbad' : (iid p n).prob {x|geCount (h n) x<j}≤ENNReal.ofReal d := by
    apply (ENNReal.toReal_le_toReal (prob_ne_top _ _) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal hd.le]
    exact Hpbad.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)).trans HK)
  have Hqbad' : (iid (Q n) n).prob {x|geCount (h n) x<j}≤ENNReal.ofReal d := by
    apply (ENNReal.toReal_le_toReal (prob_ne_top _ _) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal hd.le]
    exact Hqbad.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)).trans HK)
  apply tv_mono (finite_obs_top p (Q n) (h n) (b n) n j (e n) hn)
  calc
    _ ≤ ENNReal.ofReal d+ENNReal.ofReal d+ENNReal.ofReal d := add_le_add (add_le_add Hpbad' hobs.le) Hqbad'
    _ = _ := by
      rw [← ENNReal.ofReal_add hd.le hd.le,← ENNReal.ofReal_add (add_nonneg hd.le hd.le) hd.le]
      congr 1; dsimp [d]; ring

end
end Janson

