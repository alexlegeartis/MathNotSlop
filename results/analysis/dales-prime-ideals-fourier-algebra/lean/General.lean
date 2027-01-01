import CountableResult
import CountSub
open Set Filter Topology
namespace Dales
noncomputable section
open scoped Classical
universe u
variable {Γ : Type u} [AddCommGroup Γ]
variable (K : FourierKit Γ)
include K
theorem all_finite [Finite Γ] : ∀ P : Set (Γ→ℂ), PrimeOn (actualA Γ) P →
    AbsolutelyConvex (actualA Γ) P := by
  rw [← K.R.A_rep]
  exact fun P h => finite_divide K.D h.1
theorem arbitrary_infinite [Infinite Γ]
    (hSub : SubgroupInputs Γ)
    (hK : ∀ H : AddSubgroup Γ, FourierInput H)
    (hWP : ∀ (H : AddSubgroup Γ) (KH : FourierKit H), WPInput KH)
    (hF : ∀ H : AddSubgroup Γ, FolnerInput H) :
    ∃ P : Set (Γ→ℂ), PrimeOn (actualA Γ) P ∧ ¬AbsolutelyConvex (actualA Γ) P := by
  obtain ⟨H,hCount,hInf⟩ := count_sub Γ
  letI : Countable H := hCount
  letI : Infinite H := hInf
  obtain ⟨KH⟩ := hK H
  obtain ⟨a,b,ha,hb,hc,hnd⟩ := countable_pair KH (hWP H KH) (hF H) (η:=1) one_pos
  have haH : KH.D.ev a∈actualA H := KH.R.A_rep ▸ ⟨a,ha,rfl⟩
  have hbH : KH.D.ev b∈actualA H := KH.R.A_rep ▸ ⟨b,hb,rfl⟩
  have haΓ := hSub.extendA H _ haH
  have hbΓ := hSub.extendA H _ hbH
  rw [← K.R.A_rep] at haΓ hbΓ
  obtain ⟨A,hA,hAe⟩ := haΓ
  obtain ⟨B,hB,hBe⟩ := hbΓ
  have hAeval (γ : H) : K.D.ev A γ.val = KH.D.ev a γ := by
    have H := congrFun hAe γ.val
    simpa only [dif_pos γ.property] using H
  have hBeval (γ : H) : K.D.ev B γ.val = KH.D.ev b γ := by
    have H := congrFun hBe γ.val
    simpa only [dif_pos γ.property] using H
  have hNd (k : ℕ) (x : K.B) : B^(k+1) ≠ A*x := by
    intro he
    have hx : K.D.ev x∈actualB Γ := realization_B K.R ▸ ⟨x,rfl⟩
    have hr := hSub.restrictB H _ hx
    rw [← realization_B KH.R] at hr
    obtain ⟨y,hy⟩ := hr
    apply hnd k y
    apply KH.D.inj
    funext γ
    have E := congrFun (congrArg K.D.ev he) γ.val
    simp only [ev_pow,ev_mul,hAeval,hBeval] at E
    simpa only [ev_pow,ev_mul,congrFun hy γ] using E
  obtain ⟨P,hP,hAP,hBP⟩ := prime_separate hNd
  refine ⟨coeffIdeal K.D P,K.R.A_rep ▸ coeff_prime K.D hP hB hBP,?_⟩
  intro absC
  apply hBP
  apply ((coeffIdeal_mem K.D P B).1 ?_).2
  apply absC (K.D.ev A) (K.D.ev B) ((coeffIdeal_mem K.D P A).2 ⟨hA,hAP⟩)
    (K.R.A_rep ▸ ⟨B,hB,rfl⟩)
  intro γ
  by_cases h : γ∈H
  · have E1 := hAeval ⟨γ,h⟩
    have E2 := hBeval ⟨γ,h⟩
    change K.D.ev A γ=KH.D.ev a ⟨γ,h⟩ at E1
    change K.D.ev B γ=KH.D.ev b ⟨γ,h⟩ at E2
    rw [E1,E2]
    exact pointwise_dominated hc ⟨γ,h⟩
  · have E1 := congrFun hAe γ
    have E2 := congrFun hBe γ
    simp only [dif_neg h] at E1 E2
    rw [E1,E2]

theorem classification
    (hSub : SubgroupInputs Γ)
    (hK : ∀ H : AddSubgroup Γ, FourierInput H)
    (hWP : ∀ (H : AddSubgroup Γ) (KH : FourierKit H), WPInput KH)
    (hF : ∀ H : AddSubgroup Γ, FolnerInput H) :
    (∀ P : Set (Γ→ℂ), PrimeOn (actualA Γ) P → AbsolutelyConvex (actualA Γ) P) ↔ Finite Γ := by
  constructor
  · intro h
    rcases finite_or_infinite Γ with hf|hi
    · exact hf
    letI : Infinite Γ := hi
    obtain ⟨P,hP,hn⟩ := arbitrary_infinite K hSub hK hWP hF
    exact False.elim (hn (h P hP))
  · intro h
    letI : Finite Γ := h
    exact all_finite K
end
end Dales
