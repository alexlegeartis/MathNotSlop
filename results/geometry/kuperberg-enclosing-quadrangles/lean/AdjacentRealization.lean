import AdjacentAction
import Choice
namespace OSP.Kuperberg
open MeasureTheory Set

theorem adjacent_branch_quad {K : Set XY} {p q a c α β : ℝ}
    (hp : 0≤p) (hp₂ : p≤2/3) (hq : 0≤q) (hq₂ : q≤2/3)
    (ha : 0≤a) (ha₂ : a≤1/50) (hc : 0≤c) (hc₂ : c≤1/50)
    (hα : |α-1/2|≤δ) (hβ : |β-1/2|≤δ)
    (hh : ∀ s : ℝ, s=1 ∨ s= -1 → ∀ u ∈ K,
      0≤u.1 ∧ 0≤u.2 ∧ u.1+(s*p)*u.2≤1+s*p*α+a ∧
      u.2+(-s*q)*u.1≤1-s*q*β+c) :
    ∃ a₁ a₂ a₃ a₄ : XY, K⊆convexHull ℝ ({a₁,a₂,a₃,a₄} : Set XY) ∧
      volume (convexHull ℝ ({a₁,a₂,a₃,a₄} : Set XY))≤
        ENNReal.ofReal (1-(p*q/(1+p*q))*(1/2-δ)^2+(a+c)+(a+c)^2/4) := by
  let A (s : ℝ) := 1+s*p*α+a
  let B (s : ℝ) := 1-s*q*β+c
  let C (s : ℝ) := cornerArea s p q (A s) (B s)
  let X (s : ℝ) := (A s-s*p*B s)/(1+p*q)
  let Y (s : ℝ) := (B s+s*q*A s)/(1+p*q)
  have hden : 0<1+p*q := by positivity
  obtain ⟨al,au⟩ := abs_le.mp hα
  obtain ⟨bl,bu⟩ := abs_le.mp hβ
  have a0 : 0≤α := by norm_num [δ] at al; linarith
  have b0 : 0≤β := by norm_num [δ] at bl; linarith
  have a1 : α≤1/2+δ := by linarith
  have b1 : β≤1/2+δ := by linarith
  have ej : 0≤1/2+δ := by norm_num [δ]
  have aa := mul_le_mul hp₂ a1 a0 (by norm_num : (0:ℝ)≤2/3)
  have bb := mul_le_mul hq₂ b1 b0 (by norm_num : (0:ℝ)≤2/3)
  have hAr : ∀ s : ℝ, s=1 ∨ s= -1 → 0<A s := by
    rintro s (rfl|rfl) <;> dsimp [A] <;> norm_num [δ] at aa ⊢
    · positivity
    · nlinarith only [aa,ha]
  have hBr : ∀ s : ℝ, s=1 ∨ s= -1 → 0<B s := by
    rintro s (rfl|rfl) <;> dsimp [B] <;> norm_num [δ] at bb ⊢
    · nlinarith only [bb,hc]
    · have hqβ := mul_nonneg hq b0
      linarith
  have ha3 : 1-α+c≤1/2+δ+1/50 := by linarith
  have hb3 : 1-β+a≤1/2+δ+1/50 := by linarith
  have aaa : p*(1-α+c)≤(2/3)*(1/2+δ+1/50) :=
    (mul_le_mul_of_nonneg_left ha3 hp).trans
      (mul_le_mul_of_nonneg_right hp₂ (by positivity))
  have bbb : q*(1-β+a)≤(2/3)*(1/2+δ+1/50) :=
    (mul_le_mul_of_nonneg_left hb3 hq).trans
      (mul_le_mul_of_nonneg_right hq₂ (by positivity))
  have hxpos : ∀ s : ℝ, s=1 ∨ s= -1 → 0<X s := by
    rintro s (rfl|rfl) <;> apply div_pos _ hden
    · change 0<A 1-1*p*B 1
      have e : A 1-1*p*B 1=1-p*(1-α+c)+p*q*β+a := by dsimp [A,B]; ring
      rw [e]
      norm_num [δ] at aaa
      nlinarith only [aaa,ha,mul_nonneg (mul_nonneg hp hq) b0]
    · change 0<A (-1)-(-1)*p*B (-1)
      have e : A (-1)-(-1)*p*B (-1)=A (-1)+p*B (-1) := by ring
      rw [e]
      exact add_pos_of_pos_of_nonneg (hAr (-1) (Or.inr rfl)) (mul_nonneg hp (hBr (-1) (Or.inr rfl)).le)
  have hypos : ∀ s : ℝ, s=1 ∨ s= -1 → 0<Y s := by
    rintro s (rfl|rfl) <;> apply div_pos _ hden
    · change 0<B 1+1*q*A 1
      rw [one_mul]
      exact add_pos_of_pos_of_nonneg (hBr 1 (Or.inl rfl)) (mul_nonneg hq (hAr 1 (Or.inl rfl)).le)
    · change 0<B (-1)+(-1)*q*A (-1)
      have e : B (-1)+(-1)*q*A (-1)=1-q*(1-β+a)+p*q*α+c := by dsimp [A,B]; ring
      rw [e]
      norm_num [δ] at bbb
      nlinarith only [bbb,hc,mul_nonneg (mul_nonneg hp hq) a0]
  have realize (s : ℝ) (hs : s=1 ∨ s= -1) :
      K⊆corner (A s) (B s) (X s) (Y s) ∧
      volume (corner (A s) (B s) (X s) (Y s)) = ENNReal.ofReal (C s) := by
    have e : s^2=1 := by rcases hs with rfl|rfl <;> norm_num
    have ex : X s+(s*p)*Y s=A s := by
      dsimp [X,Y]
      field_simp [hden.ne']
      linear_combination (p*q*A s)*e
    have ey : Y s+(-s*q)*X s=B s := by
      dsimp [X,Y]
      field_simp [hden.ne']
      linear_combination (p*q*B s)*e
    exact corner_realizes_area e hp hq (hAr s hs) (hBr s hs) (hxpos s hs) (hypos s hs)
      ex ey (hh s hs)
  let F := 1-(p*q/(1+p*q))*(1/2-δ)^2+(a+c)+a*c
  have H : (C 1+C (-1))/2≤F := by
    dsimp [C,A,B,F]
    skip
    simpa only [one_mul, neg_one_mul, neg_mul, sub_eq_add_neg, neg_neg, ← add_assoc] using
      adjacent_upper hp hq ha hc a1 b1
  have hchoose : ∃ s : ℝ, (s=1 ∨ s= -1) ∧ C s≤F := by
    by_cases h : C 1≤F
    · exact ⟨1,Or.inl rfl,h⟩
    · exact ⟨-1,Or.inr rfl,by linarith only [H,lt_of_not_ge h]⟩
  obtain ⟨s,hs,hle⟩ := hchoose
  obtain ⟨hsub,hvol⟩ := realize s hs
  refine ⟨(0,0),(0,B s),(X s,Y s),(A s,0),hsub,?_⟩
  change volume (corner (A s) (B s) (X s) (Y s))≤_
  rw [hvol]
  apply ENNReal.ofReal_le_ofReal
  dsimp [F] at hle
  nlinarith only [hle,sq_nonneg (a-c)]

#print axioms adjacent_branch_quad
end OSP.Kuperberg
