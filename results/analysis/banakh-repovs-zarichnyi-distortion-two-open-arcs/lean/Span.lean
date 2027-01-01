import Core
open Set Filter Topology
namespace BRZ
noncomputable section

/-- Two steps in an open interval of admissible translations force width
at least twice the upper endpoint. No description of the entire set is needed. -/
theorem span_ge_two (K:Set ℝ) (hK:IsCompact K) (hne:K.Nonempty)
    {u v:ℝ} (hu:0≤u) (huv:u<v)
    (step:∀ t∈K,∀ s∈Ioo u v,t-s∈K ∨ t+s∈K) :
    2*v≤sSup K-sInf K := by
  let m:=sInf K
  let M:=sSup K
  have hm:m∈K:=hK.sInf_mem hne
  have hM:M∈K:=hK.sSup_mem hne
  have hmin : ∀ t∈K,m≤t := fun t ht=>csInf_le hK.bddBelow ht
  have hmax : ∀ t∈K,t≤M := fun t ht=>le_csSup hK.bddAbove ht
  by_contra! hbad
  change M-m<2*v at hbad
  have hbound : max u ((M-m)/2)<v := max_lt_iff.mpr ⟨huv,by linarith⟩
  obtain ⟨s₁,hs₁,hs₁v⟩:=exists_between hbound
  obtain ⟨s₂,hs₁₂,hs₂v⟩:=exists_between hs₁v
  have hs₁u : u<s₁ := (le_max_left _ _).trans_lt hs₁
  have hs₂u : u<s₂ := hs₁u.trans hs₁₂
  have hs₁p : 0<s₁ := hu.trans_lt hs₁u
  have hw : (M-m)/2<s₁ := (le_max_right _ _).trans_lt hs₁
  have ht:m+s₁∈K := by
    rcases step m hm s₁ ⟨hs₁u,hs₁v⟩ with hl|hr
    · have H:=hmin _ hl
      linarith
    · exact hr
  rcases step (m+s₁) ht s₂ ⟨hs₂u,hs₂v⟩ with hl|hr
  · have H:=hmin _ hl
    linarith
  · have H:=hmax _ hr
    linarith

end
end BRZ
