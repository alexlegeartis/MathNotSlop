import Basic

open Set
noncomputable section
namespace Soifer

def simplex : Set Pt := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

theorem simplex_compact : IsCompact simplex := by
  have hc : IsClosed simplex := by
    apply IsClosed.inter (isClosed_le continuous_const continuous_fst)
    exact (isClosed_le continuous_const continuous_snd).inter
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const)
  apply (isCompact_Icc (a := ((0,0) : Pt)) (b := (1,1))).of_isClosed_subset hc
  rintro ⟨x,y⟩ ⟨hx,hy,hs⟩
  exact ⟨⟨hx,hy⟩,⟨by dsimp at *; linarith,by dsimp at *; linarith⟩⟩

def tri (a b c : Pt) : Set Pt := place a (b-a) (c-a) '' simplex
theorem compact_tri (a b c : Pt) : IsCompact (tri a b c) :=
  simplex_compact.image (cont_place _ _ _)

theorem tri_mem {a b c p : Pt} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hsum : s + t ≤ 1) (e : place a (b-a) (c-a) (s,t) = p) : p ∈ tri a b c :=
  ⟨(s,t), ⟨hs,ht,hsum⟩, e⟩

theorem convex_three {K : Set Pt} (cv : Convex ℝ K) {a b c : Pt}
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hsum : s+t ≤ 1) :
    place a (b-a) (c-a) (s,t) ∈ K := by
  rcases hs.eq_or_lt with heq|hpos
  · subst s
    simpa [place] using cv.add_smul_sub_mem ha hc (t := t) ⟨ht,by linarith⟩
  have hp := add_pos_of_pos_of_nonneg hpos ht
  have hq := cv hb hc (div_nonneg hs hp.le) (div_nonneg ht hp.le)
    (by rw [← add_div, div_self hp.ne'])
  have H := cv.add_smul_sub_mem ha hq (t := s+t) ⟨hp.le,hsum⟩
  convert H using 1
  ext <;> simp [place] <;> field_simp <;> ring

theorem tri_sub {K : Set Pt} (cv : Convex ℝ K) {a b c : Pt}
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) : tri a b c ⊆ K := by
  rintro _ ⟨⟨s,t⟩,⟨hs,ht,hsum⟩,rfl⟩
  exact convex_three cv ha hb hc hs ht hsum
end Soifer
