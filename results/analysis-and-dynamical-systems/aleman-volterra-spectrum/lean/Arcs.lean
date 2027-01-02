import Local
import Whole
import Boundary

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Classical
namespace AV

def IsArc (S : Set ℝ) : Prop :=
  (∃ a b : ℝ, -Real.pi≤a ∧ a<b ∧ b≤Real.pi ∧ S=Icc a b) ∨
  (∃ a b : ℝ, -Real.pi≤b ∧ b<a ∧ a≤Real.pi ∧ a-b<2*Real.pi ∧
    S=Icc (-Real.pi) b ∪ Icc a Real.pi)

def len (S : Set ℝ) : ℝ := volume.real S

theorem arc_sub {S : Set ℝ} (h : IsArc S) : S⊆arc := by
  rcases h with ⟨a,b,ha,hab,hb,rfl⟩|⟨a,b,hb,hba,ha,_,rfl⟩
  · intro t ht; exact ⟨ha.trans ht.1,ht.2.trans hb⟩
  · rintro t (ht|ht)
    · exact ⟨ht.1,ht.2.trans (hba.le.trans ha)⟩
    · exact ⟨hb.trans (hba.le.trans ht.1),ht.2⟩

theorem arc_meas {S : Set ℝ} (h : IsArc S) : MeasurableSet S := by
  rcases h with ⟨a,b,ha,hab,hb,rfl⟩|⟨a,b,hb,hba,ha,hs,rfl⟩
  · exact measurableSet_Icc
  · exact measurableSet_Icc.union measurableSet_Icc

theorem arc_finite {S : Set ℝ} (h : IsArc S) : volume S≠∞ :=
  ne_top_of_le_ne_top (by unfold arc; rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono (arc_sub h))

theorem len_Icc {a b : ℝ} (h : a≤b) : len (Icc a b)=b-a :=
  Real.volume_real_Icc_of_le h

theorem wrap_disjoint {a b : ℝ} (h : b<a) : Disjoint (Icc (-Real.pi) b) (Icc a Real.pi) := by
  rw [Set.disjoint_left]
  intro t ht hs; linarith [ht.2,hs.1]

theorem len_wrap {a b : ℝ} (hb : -Real.pi≤b) (ha : a≤Real.pi) (h : b<a) :
    len (Icc (-Real.pi) b∪Icc a Real.pi)=(b+Real.pi)+(Real.pi-a) := by
  unfold len
  rw [measureReal_union (wrap_disjoint h) measurableSet_Icc
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top),Real.volume_real_Icc_of_le hb,Real.volume_real_Icc_of_le ha]
  ring

theorem len_pos {S : Set ℝ} (h : IsArc S) : 0<len S := by
  rcases h with ⟨a,b,ha,hab,hb,rfl⟩|⟨a,b,hb,hba,ha,hs,rfl⟩
  · rw [len_Icc hab.le]; linarith
  · rw [len_wrap hb ha hba]; linarith

theorem global_exp_closed {a b β : ℝ} (hab : a≤b) (hβ : 0<β) (h1 : β<1)
    (out : ∀ j, ¬ Icc a b ⊆ E j) :
    IntegrableOn (fun t => Real.exp (β*H t)) (Icc a b) volume ∧
      (∫ t in Icc a b, Real.exp (β*H t)) ≤ (1+7/(1-β))*(b-a) := by
  rcases hab.lt_or_eq with h|h
  · exact global_exp h hβ h1 out
  · subst b
    rw [Icc_self,integral_singleton]
    exact ⟨integrableOn_singleton (hx:=by rw [measure_singleton]; exact ENNReal.zero_lt_top),by simp [measureReal_def]⟩

def centerC (β : ℝ) := max (localC β) (1+7/(1-β))

theorem centerC_pos {β : ℝ} (hβ : β<1) : 0<centerC β := by
  unfold centerC; have h : 0<1+7/(1-β) := by positivity
  exact h.trans_le (le_max_right _ _)

theorem centered_exp {S : Set ℝ} (hS : IsArc S) {β : ℝ} (hβ : 0<β) (h1 : β<1) :
    ∃ l : ℝ, 0≤l ∧ (∀ t∈S,l≤H t) ∧ IntegrableOn (fun t => Real.exp (β*(H t-l))) S volume ∧
      (∫ t in S, Real.exp (β*(H t-l)))≤centerC β*len S := by
  rcases hS with ⟨a,b,ha,hab,hb,rfl⟩|⟨a,b,hb,hba,ha,hs,rfl⟩
  · by_cases h : ∃ j,Icc a b⊆E j
    · obtain ⟨j,hj'⟩ := h
      obtain ⟨l,hl,hl',hi,hint⟩ := local_exp (θ:=θ j) hab (δ_pos j) (ε_pos j) hβ h1
      have heq : EqOn (fun t=>Real.exp (β*(H t-l)))
          (fun t=>Real.exp (β*(Real.log (base (δ j) (ε j) (t-θ j))-l))) (Icc a b) := by
        intro t ht; dsimp; rw [H_at (hj' ht)]; rfl
      refine ⟨l,hl,fun t ht=>?_,hi.congr_fun heq.symm measurableSet_Icc,?_⟩
      · rw [H_at (hj' ht)]; exact hl' t ht
      · rw [setIntegral_congr_fun measurableSet_Icc heq,len_Icc hab.le]
        exact hint.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr hab.le))
    · obtain ⟨hi,hint⟩ := global_exp hab hβ h1 (by simpa only [not_exists] using h)
      refine ⟨0,le_rfl,fun t _=>H_nonneg t,by simpa only [sub_zero] using hi,?_⟩
      rw [len_Icc hab.le]
      simp only [sub_zero]
      exact hint.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr hab.le))
  · have houtL (j : ℕ) : ¬ Icc (-Real.pi) b⊆E j := by
      intro h; exact (lt_irrefl (-Real.pi)) ((E_in_principal j (h ⟨le_rfl,hb⟩)).1)
    have houtR (j : ℕ) : ¬ Icc a Real.pi⊆E j := by
      intro h; exact (lt_irrefl Real.pi) ((E_in_principal j (h ⟨ha,le_rfl⟩)).2)
    obtain ⟨hiL,hL⟩ := global_exp_closed hb hβ h1 houtL
    obtain ⟨hiR,hR⟩ := global_exp_closed ha hβ h1 houtR
    refine ⟨0,le_rfl,fun t _=>H_nonneg t,?_,?_⟩
    · simpa only [sub_zero,integrableOn_union] using And.intro hiL hiR
    · simp only [sub_zero]
      rw [setIntegral_union (wrap_disjoint hba) measurableSet_Icc hiL hiR,len_wrap hb ha hba]
      calc _ ≤ (1+7/(1-β)) * ((b+Real.pi)+(Real.pi-a)) := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)

theorem core_arc (j : ℕ) : IsArc (Icc (θ j-δ j) (θ j+δ j)) := by
  left
  refine ⟨_,_,?_,by linarith [δ_pos j],?_,rfl⟩
  · have h := δ_small j
    unfold D at h
    linarith [Real.pi_pos,θ_pos j]
  · have h := δ_small j
    unfold D at h
    linarith [Real.pi_gt_three,θ_le j]
end AV
