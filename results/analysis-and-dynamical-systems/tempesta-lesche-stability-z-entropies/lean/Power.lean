import Base
namespace ZE
open Set Finset Filter
open scoped BigOperators Topology

/-- Concave power Jensen, derived by applying the existing convex-power
    sum inequality to the reciprocal exponent, then raising to α. -/
lemma sum_rpow_low {W:ℕ} (hW:0<W) {α:ℝ} (ha:0<α) (ha1:α≤1)
    (f:Fin W→ℝ) (hf:∀ i,0≤f i) :
    (∑ i,f i^α)≤(W:ℝ)^(1-α)*(∑ i,f i)^α:=by
  have hn:0<(W:ℝ):=by positivity
  have hia:1≤1/α:=(le_div_iff₀ ha).mpr (by simpa using ha1)
  have H:=Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
    (s:=Finset.univ) (f:=fun i=>f i^α) hia (fun i _=>Real.rpow_nonneg (hf i) _)
  have E:∀ i,(f i^α)^(1/α)=f i:=by
    intro i
    rw [←Real.rpow_mul (hf i),show α*(1/α)=1 by field_simp,Real.rpow_one]
  simp_rw [E,Finset.card_univ,Fintype.card_fin] at H
  have hsum:0≤∑ i,f i^α:=Finset.sum_nonneg (fun i _=>Real.rpow_nonneg (hf i) _)
  have H':=(Real.rpow_le_rpow (Real.rpow_nonneg hsum _) H ha.le)
  rw [←Real.rpow_mul hsum,
      show (1/α)*α=1 by field_simp,Real.rpow_one,
      Real.mul_rpow (by positivity : 0≤(W:ℝ)^(1/α-1)) (Finset.sum_nonneg fun i _=>hf i),
      ←Real.rpow_mul hn.le,
      show (1/α-1)*α=1-α by field_simp <;> ring] at H'
  exact H'

lemma power_pos {W:ℕ} {α:ℝ} (ha:0<α) (p:Prob W) : 0<power α p:=by
  have h:∃ i,0<p i:=by
    by_contra! h
    have H:∑ i:Fin W,p i≤0:=Finset.sum_nonpos (fun i _=>h i)
    rw [p.sum_one] at H
    norm_num at H
  obtain ⟨i,hi⟩:=h
  exact (Real.rpow_pos_of_pos hi α).trans_le (Finset.single_le_sum
    (fun j _=>Real.rpow_nonneg (p.nonneg j) α) (Finset.mem_univ i))

lemma low_range {W:ℕ} (hW:0<W) {α:ℝ} (ha:0<α) (ha1:α<1) (p:Prob W) :
    1≤power α p ∧ power α p≤uniformPower α W:=by
  constructor
  · rw [←p.sum_one]
    exact Finset.sum_le_sum (fun i _=>Real.self_le_rpow_of_le_one (p.nonneg i) (coord_le_one p i) ha1.le)
  · have H:=sum_rpow_low hW ha ha1.le p p.nonneg
    rw [p.sum_one,Real.one_rpow,mul_one] at H
    exact H

lemma high_range {W:ℕ} (hW:0<W) {α:ℝ} (ha:1<α) (p:Prob W) :
    uniformPower α W≤power α p ∧ power α p≤1:=by
  constructor
  · have hn:0<(W:ℝ):=by positivity
    have H:=Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
      (s:=Finset.univ) (f:=fun i=>p i) ha.le (fun i _=>p.nonneg i)
    rw [p.sum_one,Real.one_rpow,Finset.card_univ,Fintype.card_fin] at H
    unfold uniformPower
    rw [show 1-α= -(α-1) by ring,Real.rpow_neg hn.le]
    apply (inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hn _)).mpr
    simpa [power,mul_comm] using H
  · rw [←p.sum_one]
    exact Finset.sum_le_sum (fun i _=>Real.rpow_le_self_of_le_one (p.nonneg i) (coord_le_one p i) ha.le)

lemma uniformPower_low {W:ℕ} (hW:2≤W) {α:ℝ} (ha1:α<1) :
    1<uniformPower α W:=by
  unfold uniformPower
  exact Real.one_lt_rpow (by exact_mod_cast (show 1<W by omega)) (by linarith)

lemma uniformPower_high {W:ℕ} (hW:2≤W) {α:ℝ} (ha:1<α) :
    0<uniformPower α W ∧ uniformPower α W<1:=by
  have hn:0<(W:ℝ):=by positivity
  refine ⟨Real.rpow_pos_of_pos hn _,?_⟩
  unfold uniformPower
  rw [show 1-α= -(α-1) by ring, Real.rpow_neg hn.le]
  exact (inv_lt_one₀ (Real.rpow_pos_of_pos hn _)).mpr
    (Real.one_lt_rpow (by exact_mod_cast (show 1<W by omega)) (by linarith))

lemma Zmax_pos (G:GroupLog) {W:ℕ} (hW:2≤W) {α:ℝ} (ha:α≠1) : 0<Zmax G α W:=by
  unfold Zmax
  rcases lt_or_gt_of_ne ha with h|h
  · exact div_pos (L_pos (uniformPower_low hW h)) (by linarith)
  · obtain ⟨h0,h1⟩:=uniformPower_high hW h
    exact div_pos_of_neg_of_neg (L_neg h0 h1) (by linarith)

lemma chg_nonneg {W:ℕ} (G:GroupLog) (α:ℝ) (p q:Prob W) : 0≤chg G α p q:=by
  unfold chg; positivity

lemma chg_le_one (G:GroupLog) {W:ℕ} (hW:2≤W) {α:ℝ} (ha0:0<α) (ha:α≠1)
    (p q:Prob W) : chg G α p q≤1:=by
  have hW0:0<W:=by omega
  unfold chg
  rcases lt_or_gt_of_ne ha with h|h
  · have H:=uniformPower_low hW h
    have hP:=low_range hW0 ha0 h p
    have hQ:=low_range hW0 ha0 h q
    have hPL:0≤G.L (power α p):=L_nonneg hP.1
    have hQL:0≤G.L (power α q):=L_nonneg hQ.1
    have hPU:G.L (power α p)≤G.L (uniformPower α W):=
      G.strictMono_pos.monotoneOn (show 0<power α p by linarith [hP.1]) (show 0<uniformPower α W by linarith) hP.2
    have hQU:G.L (power α q)≤G.L (uniformPower α W):=
      G.strictMono_pos.monotoneOn (show 0<power α q by linarith [hQ.1]) (show 0<uniformPower α W by linarith) hQ.2
    rw [abs_of_pos (L_pos H)]
    apply (div_le_one (L_pos H)).mpr
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · have H:=uniformPower_high hW h
    have hP:=high_range hW0 h p
    have hQ:=high_range hW0 h q
    have hPL:G.L (uniformPower α W)≤G.L (power α p):=
      G.strictMono_pos.monotoneOn H.1 (power_pos ha0 p) hP.1
    have hQL:G.L (uniformPower α W)≤G.L (power α q):=
      G.strictMono_pos.monotoneOn H.1 (power_pos ha0 q) hQ.1
    have hPU:=L_nonpos (G:=G) (power_pos ha0 p) hP.2
    have hQU:=L_nonpos (G:=G) (power_pos ha0 q) hQ.2
    rw [abs_of_neg (L_neg H.1 H.2)]
    apply (div_le_one (by linarith [L_neg (G:=G) H.1 H.2])).mpr
    exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma Z_bounds (G:GroupLog) {W:ℕ} (hW:2≤W) {α:ℝ} (ha0:0<α) (ha:α≠1)
    (p:Prob W) : 0≤Z G α p ∧ Z G α p≤Zmax G α W:=by
  have hW0:0<W:=by omega
  unfold Z Zmax
  rcases lt_or_gt_of_ne ha with h|h
  · obtain ⟨hp0,hp1⟩:=low_range hW0 ha0 h p
    exact ⟨div_nonneg (L_nonneg hp0) (by linarith),div_le_div_of_nonneg_right
      (G.strictMono_pos.monotoneOn (show 0<power α p by linarith) (show 0<uniformPower α W by linarith [uniformPower_low hW h]) hp1) (by linarith)⟩
  · obtain ⟨hp0,hp1⟩:=high_range hW0 h p
    have H:=uniformPower_high hW h
    have hpL:=L_nonpos (G:=G) (power_pos ha0 p) hp1
    have huL:=G.strictMono_pos.monotoneOn H.1 (power_pos ha0 p) hp0
    rw [←neg_div_neg_eq (G.L (power α p)) (1-α),←neg_div_neg_eq (G.L (uniformPower α W)) (1-α)]
    exact ⟨div_nonneg (by linarith) (by linarith),div_le_div_of_nonneg_right (by linarith) (by linarith)⟩

lemma values_nonempty (G:GroupLog) (α:ℝ) {t:ℝ} (ht:0≤t) : (values G α t).Nonempty:=by
  let p:=uniform 2 (by omega)
  exact ⟨chg G α p p,2,le_rfl,p,p,by simpa [tv_self] using ht,rfl⟩
lemma values_bdd (G:GroupLog) {α:ℝ} (ha0:0<α) (ha:α≠1) (t:ℝ) : BddAbove (values G α t):=by
  refine ⟨1,?_⟩
  rintro r ⟨W,hW,p,q,ht,rfl⟩
  exact chg_le_one G hW ha0 ha p q

lemma omega_le (G:GroupLog) {α t B:ℝ} (ht:0≤t)
    (h:∀ W:ℕ,2≤W→∀ p q:Prob W,tv p q≤t→chg G α p q≤B) :
    omega G α t≤B:=by
  apply csSup_le (values_nonempty G α ht)
  rintro r ⟨W,hW,p,q,ht,rfl⟩
  exact h W hW p q ht

lemma chg_le_omega (G:GroupLog) {α t:ℝ} (ha0:0<α) (ha:α≠1) {W:ℕ} (hW:2≤W)
    (p q:Prob W) (ht:tv p q≤t) : chg G α p q≤omega G α t:=
  le_csSup (values_bdd G ha0 ha t) ⟨W,hW,p,q,ht,rfl⟩

lemma omega_le_one (G:GroupLog) {α t:ℝ} (ha0:0<α) (ha:α≠1) (ht:0≤t) :
    omega G α t≤1:=omega_le G ht (fun W hW p q _=>chg_le_one G hW ha0 ha p q)

lemma full_not_stable (G:GroupLog) {α:ℝ} (F:FullRange G α) : ¬Stable G α:=by
  intro H
  obtain ⟨δ,hδ,HH⟩:=H (1/2) (by norm_num)
  let t:=min δ 1
  have ht:0<t:=lt_min hδ zero_lt_one
  have h:=omega_le G ht.le (B:=1/2) (fun W hW p q hq=>(HH W hW p q (hq.trans (min_le_left _ _))).le)
  rw [F t ht (min_le_right _ _)] at h
  norm_num at h
end ZE
