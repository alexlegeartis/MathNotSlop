module
public import Race
@[expose] public section
namespace DH

noncomputable def c₁ (lam : ℝ) (b : Band) := 1+b.β-b.α/lam
noncomputable def c₂ (lam : ℝ) (b : Band) := (b.α+b.β)/lam-1

theorem single_coeff {lam : ℝ} (hlam : 1≤lam) (b : Band) (hs : b.single=true) :
    (b.mem lam ↔ c₁ lam b=0 ∧ c₂ lam b=0) ∧
    (¬b.mem lam → c₁ lam b<0 ∨ c₂ lam b<0) := by
  have hb := b.beta_zero.mp hs
  have hpos : 0<lam := by linarith
  have h1 : c₁ lam b = (lam-b.α)/lam := by
    unfold c₁
    rw [hb,add_zero,sub_div,div_self (ne_of_gt hpos)]
  have h2 : c₂ lam b = (b.α-lam)/lam := by
    unfold c₂
    rw [hb,add_zero,sub_div,div_self (ne_of_gt hpos)]
  rw [h1,h2]
  simp only [Band.mem,hs,if_true]
  constructor
  · constructor
    · intro he
      simp [he]
    · rintro ⟨he,_⟩
      rcases div_eq_zero_iff.mp he with hz|hz
      · linarith
      · exact False.elim ((ne_of_gt hpos) hz)
  · intro hn
    rcases lt_or_gt_of_ne hn with hl|hh
    · exact Or.inl (div_neg_of_neg_of_pos (sub_neg.mpr hl) hpos)
    · exact Or.inr (div_neg_of_neg_of_pos (sub_neg.mpr hh) hpos)

theorem interval_coeff {lam : ℝ} (hlam : 1≤lam) (b : Band) (hs : b.single=false) :
    b.mem lam ↔ 0<c₁ lam b ∧ 0<c₂ lam b := by
  have hl : 0<lam := by linarith
  have hb : 0<1+b.β := by linarith [b.beta_nonneg]
  simp only [Band.mem,hs,Bool.false_eq_true,if_false,c₁,c₂,sub_pos]
  rw [div_lt_iff₀ hb,div_lt_iff₀ hl,lt_div_iff₀ hl,one_mul,mul_comm lam (1+b.β)]

/-- Eventual two-way preservation for a main of type 1, side of type 2,
for exactly parameters in its band. -/
theorem late_forward_keep {lam : ℝ} (hlam : 1≤lam) (b : Band) (hb : b.mem lam) :
    ∃ η>0, ∀ δ u v w, 0<δ → δ<η → Approx lam b δ false true u v w →
      v<u+w ∧ u<v+w/lam := by
  have hl : 0<lam := by linarith
  cases hs : b.single with
  | false =>
    have hh := (interval_coeff hlam b hs).mp hb
    obtain ⟨a,ha,h₁⟩ := leading_positive (a:=c₁ lam b) (k:=b.σ) hh.1
    obtain ⟨c,hc,h₂⟩ := leading_positive (a:=c₂ lam b) (k:=b.σ/lam) hh.2
    refine ⟨min a c,lt_min ha hc,?_⟩
    intro δ u v w hd he h
    obtain ⟨e₁,e₂⟩ := approx_forward hlam h
    exact ⟨sub_pos.mp (h₁ δ hd (he.trans_le (min_le_left _ _)) _ e₁),
      sub_pos.mp (h₂ δ hd (he.trans_le (min_le_right _ _)) _ e₂)⟩
  | true =>
    have hh := (single_coeff hlam b hs).1.mp hb
    obtain ⟨a,ha,h₁⟩ := correction_positive (k:=b.σ) (by simp [Band.σ,hs])
    obtain ⟨c,hc,h₂⟩ := correction_positive (k:=b.σ/lam) (by simp [Band.σ,hs,hl])
    refine ⟨min a c,lt_min ha hc,?_⟩
    intro δ u v w hd he h
    obtain ⟨e₁,e₂⟩ := approx_forward hlam h
    change |(u+w-v)-(c₁ lam b+b.σ*δ)|≤6*δ^2 at e₁
    change |(v+w/lam-u)-(c₂ lam b+b.σ/lam*δ)|≤6*δ^2 at e₂
    rw [hh.1] at e₁
    rw [hh.2] at e₂
    exact ⟨sub_pos.mp (h₁ δ hd (he.trans_le (min_le_left _ _)) _ e₁),
      sub_pos.mp (h₂ δ hd (he.trans_le (min_le_right _ _)) _ e₂)⟩

theorem late_forward_lose {lam : ℝ} (hlam : 1≤lam) (b : Band) (hb : ¬b.mem lam) :
    ∃ η>0, ∀ δ u v w, 0<δ → δ<η → Approx lam b δ false true u v w →
      u+w<v ∨ v+w/lam<u := by
  have hl : 0<lam := by linarith
  have hbad : c₁ lam b<0 ∨ c₂ lam b<0 ∨
      (b.single=false ∧ (c₁ lam b=0 ∨ c₂ lam b=0)) := by
    cases hs:b.single with
    | true =>
      rcases (single_coeff hlam b hs).2 hb with h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    | false =>
      by_contra! h
      apply hb
      exact (interval_coeff hlam b hs).mpr ⟨lt_of_le_of_ne h.1 (Ne.symm (fun e=>(h.2.2 rfl).1 e)),
        lt_of_le_of_ne h.2.1 (Ne.symm (fun e=>(h.2.2 rfl).2 e))⟩
  rcases hbad with h|h|⟨hs,hz|hz⟩
  · obtain ⟨η,hη,hf⟩ := leading_negative (a:=c₁ lam b) (k:=b.σ) h
    exact ⟨η,hη,fun δ u v w hd he h=>Or.inl (sub_neg.mp (hf δ hd he _ (approx_forward hlam h).1))⟩
  · obtain ⟨η,hη,hf⟩ := leading_negative (a:=c₂ lam b) (k:=b.σ/lam) h
    exact ⟨η,hη,fun δ u v w hd he h=>Or.inr (sub_neg.mp (hf δ hd he _ (approx_forward hlam h).2))⟩
  · obtain ⟨η,hη,hf⟩ := correction_negative (k:=b.σ) (by simp [Band.σ,hs])
    refine ⟨η,hη,?_⟩
    intro δ u v w hd he h
    have hh := (approx_forward hlam h).1
    change |u+w-v-(c₁ lam b+b.σ*δ)|≤6*δ^2 at hh
    rw [hz] at hh
    exact Or.inl (sub_neg.mp (hf δ hd he _ hh))
  · obtain ⟨η,hη,hf⟩ := correction_negative (k:=b.σ/lam) (by simp only [Band.σ,hs,Bool.false_eq_true,if_false]; exact div_neg_of_neg_of_pos (by norm_num) hl)
    refine ⟨η,hη,?_⟩
    intro δ u v w hd he h
    have hh := (approx_forward hlam h).2
    change |v+w/lam-u-(c₂ lam b+b.σ/lam*δ)|≤6*δ^2 at hh
    rw [hz] at hh
    exact Or.inr (sub_neg.mp (hf δ hd he _ hh))

theorem alpha_strict_of_not_mem_one (b : Band) (h : ¬b.mem 1) : 1<b.α := by
  by_contra! hn
  have hb := b.beta_nonneg
  have ha := b.alpha_lower
  have hz : b.β=0 := by linarith
  have hs := b.beta_zero.mpr hz
  have he : b.α=1 := by linarith
  exact h (by simp [Band.mem,hs,he])

/-- Once α≥1, type-2 main is the earlier direct arrival uniformly in all
bands if lam>1; for lam=1 outside the band, the imposed strict gap suffices. -/
theorem fast_main_uniform {lam : ℝ} (hlam : 1<lam) :
    ∃ η>0,∀ (b : Band) δ u v w,0<δ → δ<η → Approx lam b δ true false u v w → u<v := by
  have hh : 0<1-1/lam := sub_pos.mpr ((div_lt_iff₀ (by linarith : 0<lam)).mpr (by linarith))
  let η := min 1 ((1-1/lam)/5)
  refine ⟨η,lt_min (by norm_num) (by positivity),?_⟩
  intro b δ u v w hd he h
  have h1 := he.trans_le (min_le_left 1 ((1-1/lam)/5))
  have h2 := he.trans_le (min_le_right 1 ((1-1/lam)/5))
  have hu := (abs_le.mp h.uerr).2
  have hv := (abs_le.mp h.verr).1
  simp [rate] at hu hv
  rw [one_div] at h2
  nlinarith [b.alpha_lower,b.beta_nonneg,mul_nonneg hd.le (sub_nonneg.mpr h1.le)]
theorem fast_main_one {b : Band} {δ u v w : ℝ} (hgap : 10*δ^2<b.α-1)
    (h : Approx 1 b δ true false u v w) : u<v := by
  have hu := (abs_le.mp h.uerr).2
  have hv := (abs_le.mp h.verr).1
  simp [rate] at hu hv
  nlinarith [sq_nonneg δ]

/-- At every excluded parameter, a sufficiently late test of any fixed
type-1 side is won across the bridge by the type-2 main. -/
theorem late_reverse_lose {lam : ℝ} (hlam : 1≤lam) (b : Band) (hb : ¬b.mem lam) :
    ∃ η>0,∀ δ u v w,0<δ → δ<η → Approx lam b δ true false u v w → u+w/lam<v := by
  have hl : 0<lam := by linarith
  have ha := b.alpha_lower
  have hp : 0<1+b.β := by linarith [b.beta_nonneg]
  let a := b.α-(1+b.β)/lam
  have hn : 0≤a := by
    have hdiv : (1+b.β)/lam≤1+b.β := (div_le_iff₀ hl).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hlam) hp.le])
    linarith
  rcases lt_or_eq_of_le hn with hpos|hzero
  · obtain ⟨η,hη,hf⟩ := leading_positive (a:=a) (k:=-b.σ/lam) hpos
    refine ⟨η,hη,?_⟩
    intro δ u v w hd he h
    apply sub_pos.mp (hf δ hd he _ ?_)
    have hh := approx_reverse hlam h
    convert hh using 1 <;> unfold a <;> ring_nf
  · have hlamone : lam=1 := by
      by_contra hne
      have hlt : 1<lam := lt_of_le_of_ne hlam (Ne.symm hne)
      have hd : (1+b.β)/lam<1+b.β := (div_lt_iff₀ hl).mpr (by nlinarith [mul_pos (sub_pos.mpr hlt) hp])
      have hz : a=0 := hzero.symm
      dsimp [a] at hz
      linarith
    have hs : b.single=false := by
      cases he:b.single with
      | false => rfl
      | true =>
        have hz := b.beta_zero.mp he
        have h0 : a=0 := hzero.symm
        dsimp [a] at h0
        rw [hlamone,hz] at h0
        have hh : b.α=1 := by norm_num at h0; linarith
        exact False.elim (hb (by simp [Band.mem,he,hlamone,hh]))
    obtain ⟨η,hη,hf⟩ := correction_positive (k:=-b.σ/lam) (by simp [Band.σ,hs,hl])
    refine ⟨η,hη,?_⟩
    intro δ u v w hd he h
    apply sub_pos.mp (hf δ hd he _ ?_)
    have hh := approx_reverse hlam h
    change |v-(u+w/lam)-(a-b.σ/lam*δ)|≤6*δ^2 at hh
    rw [←hzero] at hh
    convert hh using 1 <;> ring_nf

#print axioms DH.late_forward_keep
#print axioms DH.late_forward_lose
#print axioms DH.fast_main_uniform
#print axioms DH.late_reverse_lose
end DH
