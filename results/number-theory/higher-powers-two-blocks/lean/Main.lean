import Pole
import Rigidity

noncomputable section
open Set Filter Topology
namespace HB
/- All named premises below are explicit classical inputs, or specializations
   of the truncated Vojta inequality already assumed by the pinned theorem.
   No theorem-specific rigidity or growth assertion is supplied as a premise. -/
theorem conditional_growth (vg : VojtaGrid) (sp : SiegelParam)
    (wh : WeilHeight) (vc : VojtaCurve) (rh : RHtheorem) (ip : IntegralPoleLaw)
    (pl : PullbackLaw) (divlaw : DivisorLaw) (der : DerivativeLaw) (ev : EvalLaw)
    {k l : ℕ} (hk : 3≤k) (hl : 3≤l) : Growth k l := by
  apply growth_of_no_bad hk hl
  constructor
  intro s
  obtain ⟨q,hq,hqev⟩ := escape_grid vg hk hl s
  obtain ⟨p⟩ := sp s.U s.V (bad_escapes hk hl s) q hq hqev
  have sat := param_saturation wh vc rh hk hl p
  obtain ⟨⟨z,hz⟩,hp,hdeg⟩ := param_poles wh ip rh hk hl p sat
  have hs := scale_eq_sign pl divlaw sat.posX sat.posY (rh _ sat.posX) (rh _ sat.posY)
    sat.equalDeg sat.markEq hp hdeg sat.unramX sat.unramY
  have hsy : sphereVal p.y z=none := by
    change z∈poles p.y
    rwa [←hp]
  have hr := product_or_ratio der ev sat.posX sat.posY hz hsy hs
  let i := p.sel 0
  have hreg := param_regular (by omega : 0<k) (by omega : 0<l) p 0
  have hvx := max_val_eq hreg.1
  have hvy := max_val_eq hreg.2
  rw [p.vx 0] at hvx
  rw [p.vy 0] at hvy
  push_cast at hvx hvy
  have hg := s.good i
  have eq := product_ratio_refute ev (hk.trans hg.1) (hl.trans hg.2.1) hvx hvy hr
  change s.U i=s.V i at eq
  rcases hg.2.2 with h|h <;> omega

theorem higher_powers_two_blocks (vg : VojtaGrid) (sp : SiegelParam)
    (wh : WeilHeight) (vc : VojtaCurve) (rh : RHtheorem) (ip : IntegralPoleLaw)
    (pl : PullbackLaw) (divlaw : DivisorLaw) (der : DerivativeLaw) (ev : EvalLaw)
    {k l : ℕ} (hk : 3≤k) (hl : 3≤l) :
    GrowthStart k l ∧
    {u : ℕ×ℕ | GoodStart k l u.1 u.2 ∧ Tower (Pstart k l u.1 u.2)}.Finite ∧
    {u : ℕ×ℕ | GoodStart k l u.1 u.2 ∧ ∃ z e : ℕ,1<z ∧ 3≤e ∧ Pstart k l u.1 u.2=z^e}.Finite := by
  have h := conditional_growth vg sp wh vc rh ip pl divlaw der ev hk hl
  exact ⟨growth_start hk hl h,finite_tower hk hl h,finite_powers hk hl h⟩
#print axioms higher_powers_two_blocks
#print axioms conditional_growth
#print axioms growth_start
#print axioms finite_tower
#print axioms finite_powers
#print axioms mark_card_lb
#print axioms mark_saturates
#print axioms param_saturation
#print axioms equal_pole_deg
#print axioms checked_baseData
#print axioms scale_eq_sign
#print axioms rd_R
#print axioms product_or_ratio
#print axioms product_ratio_refute
end HB
