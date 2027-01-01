import Shape
import Optima

noncomputable section
open Filter Set Finset
open scoped BigOperators Topology
namespace PairSampling

def Supported (p:Dist) (n:ℕ) : Prop := ∀ i:ℕ,n < i → p.p i=0
def AtShape (p:Dist) (n:ℕ) (r:ℝ) : Prop := ∃ i:ℕ,i≤n ∧ ∀ j:ℕ,
  p.p j=if j=i then r/(r+n) else if j≤n then 1/(r+n) else 0
lemma square_supports {p:Dist} {n:ℕ} (h:Supported p n) : Supported (squareDist p) n := by
  intro i hi; change p.p i^2/sqTotal p=0; simp [h i hi]
lemma finite_group_setup {w y:Dist} {n:ℕ} (hn:0<n) (hsupp:Supported w n) (spec:RaceSpec w y)
    (hd:0<discrepancy w y) :
    ∃ i:ℕ, i≤n ∧ i∈positiveGroup w y ∧ 0<mask w.p (positiveGroup w y) i ∧
      (∀ j∉(Finset.range (n+1)).erase i,mask w.p (positiveGroup w y)ᶜ j=0) ∧
      ((Finset.range (n+1)).erase i).card=n := by
  let B:=positiveGroup w y
  obtain ⟨hb,hb1⟩:=pos_group_mass_bounds spec hd
  obtain ⟨i,hi⟩:=sum_exists_pos (mask_nonneg w.nonneg B) hb
  have hiB:i∈B:=by by_contra h; simp [mask,h] at hi
  have hin:i≤n:=by by_contra! h; simp [mask,hiB,hsupp i h] at hi
  refine ⟨i,hin,hiB,hi,?_,?_⟩
  · intro j hj
    by_cases h:j=i
    · subst j; change mask w.p Bᶜ i=0; simp [mask,hiB]
    · have hnot:n<j:=by
        have H':j∉Finset.range (n+1):=fun hmem=>hj (mem_erase.mpr ⟨h,hmem⟩)
        simpa [not_lt] using H'
      simp [mask,hsupp j hnot]
  · rw [card_erase_of_mem (by simpa using show i<n+1 by omega),card_range]; omega
lemma square_shape_inverse {p:Dist} {n:ℕ} (hn:0<n) (hsupp:Supported p n) {i:ℕ} (hi:i≤n)
    {a b:ℝ} (ha:0<a) (hb:0<b) (hiw:(squareDist p).p i=b)
    (hother:∀ j, j≤n → j≠i → (squareDist p).p j=a/n) :
    AtShape p n (Real.sqrt b/Real.sqrt (a/n)) := by
  let w:=squareDist p
  let s:=Real.sqrt (a/n)
  let c:=Real.sqrt b
  have hs:0<s:=Real.sqrt_pos.mpr (by positivity)
  have hc:0<c:=Real.sqrt_pos.mpr hb
  have hroot : rootTotal w=c+(n:ℝ)*s := by
    unfold rootTotal
    rw [tsum_eq_sum (s:=Finset.range (n+1)) (fun j hj=>by
      have H':n < j:=by simpa [not_lt] using hj
      rw [show w.p j=0 from square_supports hsupp j H',Real.sqrt_zero])]
    rw [←sum_erase_add _ _ (by simpa using show i<n+1 by omega)]
    have he : ∑ j∈(Finset.range (n+1)).erase i,Real.sqrt (w.p j) = (n:ℝ)*s := by
      calc
        _=∑ _j∈(Finset.range (n+1)).erase i,s:=by
          apply sum_congr rfl; intro j hj; obtain ⟨hne,hj'⟩:=mem_erase.mp hj
          exact congrArg Real.sqrt (hother j (by have:=Finset.mem_range.mp hj'; omega) hne)
        _=_:=by
          have hcard : ((Finset.range (n+1)).erase i).card=n:=by rw [card_erase_of_mem (mem_range.mpr (by omega)),card_range]; omega
          simp only [sum_const,nsmul_eq_mul,hcard]
    rw [he,hiw]; ring
  refine ⟨i,hi,?_⟩
  intro j
  have Hp := unsquare_square p j
  change Real.sqrt (w.p j)/rootTotal w=p.p j at Hp
  rw [←Hp,hroot]; change _=if j=i then (c/s)/(c/s+n) else if j≤n then 1/(c/s+n) else 0
  by_cases hji:j=i
  · subst j; simp only [if_pos rfl]; rw [hiw]; change c/(c+n*s)=(c/s)/(c/s+n); field_simp [hs.ne',show c+n*s≠0 by positivity,show c/s+(n:ℝ)≠0 by positivity]
  · rw [if_neg hji]; by_cases hjn:j≤n
    · rw [if_pos hjn,hother j hjn hji]; change s/(c+n*s)=1/(c/s+n); field_simp [hs.ne',show c+n*s≠0 by positivity,show c/s+(n:ℝ)≠0 by positivity]
    · rw [if_neg hjn,square_supports hsupp j (lt_of_not_ge hjn),Real.sqrt_zero,zero_div]

-- Full finite-alphabet theorem, all n≥1, including zero-probability colors.
theorem finite_maximum (gamma:GammaPrior) (poisson:PoissonRacePrior) (n:ℕ) (hn:0<n) :
    ∃ (r:ℝ) (hr:1<r),
      (∃ y:Dist,RaceSpec (squareDist (shapeDist n r (by linarith))) y ∧ discrepancy (squareDist (shapeDist n r (by linarith))) y=finiteRaw n r) ∧
      ∀ p y:Dist,Supported p n → RaceSpec (squareDist p) y →
        discrepancy (squareDist p) y≤finiteRaw n r ∧
          (discrepancy (squareDist p) y=finiteRaw n r → AtShape p n r) := by
  obtain ⟨r,hr,hmax,huniq,_,_⟩:=finite_unique n hn
  let P:=shapeDist n r (by linarith)
  obtain ⟨Y,hY⟩:=poisson (squareDist P) (square_valid P)
  refine ⟨r,hr,⟨Y,hY,shape_discrepancy gamma n hn hr hY⟩,?_⟩
  intro p y hsupp spec
  let w:=squareDist p
  let B:=positiveGroup w y
  let b:=mass w.p B
  let a:=mass w.p Bᶜ
  have hmaxpos:=finiteRaw_pos n hn hr
  by_cases HD0:discrepancy w y=0
  · exact ⟨by linarith,fun H=>False.elim (by linarith)⟩
  have HD:0<discrepancy w y:=lt_of_le_of_ne (discrepancy_nonneg w y) (Ne.symm HD0)
  obtain ⟨i,hi,hiB,hiPos,hs,hsCard⟩:=finite_group_setup hn (square_supports hsupp) spec HD
  obtain ⟨hb,hb1⟩:=pos_group_mass_bounds spec HD
  have ha:0<a:=positive_compl_mass w B hb1
  let r':=Real.sqrt b/Real.sqrt (a/n)
  have hr'0:0<r':=by dsimp [r']; positivity
  have H := finite_compare gamma spec B hb hb1 ((Finset.range (n+1)).erase i) hn hsCard.le hs
  change discrepancy w y≤finiteRaw n r' ∧ (_ → discrepancy w y<finiteRaw n r') at H
  have hr'1:1<r':=by by_contra! h; linarith [finiteRaw_nonpos n hn hr'0 h,H.1]
  refine ⟨H.1.trans (hmax _ hr'1),?_⟩
  intro HE
  have HrEq:finiteRaw n r'=finiteRaw n r := le_antisymm (hmax _ hr'1) (HE ▸ H.1)
  have hrEq:r'=r:=huniq _ hr'1 HrEq
  have hno : ¬((∃ k,0<mask w.p B k ∧ mask w.p B k<b) ∨ ((Finset.range (n+1)).erase i).card<n ∨
    ∃ j∈(Finset.range (n+1)).erase i,mask w.p Bᶜ j≠a/n) := by
    intro Hbad; have Hlt := H.2 Hbad; linarith
  have hiEq:mask w.p B i=b:=by
    apply le_antisymm (masked_le_mass w B i); by_contra! h
    exact hno (Or.inl ⟨i,hiPos,h⟩)
  have hiEq':w.p i=b:=by rw [mask,Set.indicator_of_mem hiB] at hiEq; exact hiEq
  have hother (j:ℕ) (hjn:j≤n) (hne:j≠i) : w.p j=a/n := by
    have hj:j∈(Finset.range (n+1)).erase i:=mem_erase.mpr ⟨hne,mem_range.mpr (by omega)⟩
    have HJ:mask w.p Bᶜ j=a/n:=by by_contra h; exact hno (Or.inr (Or.inr ⟨j,hj,h⟩))
    have hjB:j∉B:=by
      intro H; simp [mask,H] at HJ
      have Hpos:0<a/(n:ℝ):=by positivity
      linarith
    simpa [mask,hjB] using HJ
  have Hshape:=square_shape_inverse hn hsupp hi ha hb hiEq' hother
  change AtShape p n r' at Hshape; rwa [hrEq] at Hshape
end PairSampling
