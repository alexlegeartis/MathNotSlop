import Trace
import EndTest
namespace StringIP
open Matrix Finset
noncomputable section
variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {n:ℕ}
def TraceEq (r:Fin n→G) (I J:Finset (Fin n)) : Prop :=
  Matrix.trace (P (gen r I)*P (gen r J))*Matrix.trace (P (gen r (I∩J))) =
    Matrix.trace (P (gen r I))*Matrix.trace (P (gen r J))
lemma all_trace_iff (r:Fin n→G) : IP r ↔ ∀ I J, TraceEq r I J :=
  ⟨fun h I J=>(trace_test r I J).mp (h I J),fun h I J=>(trace_test r I J).mpr (h I J)⟩
lemma K_interval {K:Finset (Fin n)} {a b:Fin n} (hk:Consecutive K) (h:Ends K a b) :
    K=Finset.Icc a b := by
  ext i
  simp only [Finset.mem_Icc]
  constructor
  · exact h.2.2.2 i
  · rintro ⟨ha,hb⟩; exact hk a h.1 b h.2.1 i ha hb
lemma erase_left_interval (a b:Fin n) : (Finset.Icc a b).erase a=Finset.Ioc a b := by
  ext i; simp only [Finset.mem_erase,Finset.mem_Icc,Finset.mem_Ioc]; omega
lemma erase_right_interval (a b:Fin n) : (Finset.Icc a b).erase b=Finset.Ico a b := by
  ext i; simp only [Finset.mem_erase,Finset.mem_Icc,Finset.mem_Ico]; omega
lemma interval_middle (a b:Fin n) : Finset.Ioc a b ∩ Finset.Ico a b=Finset.Ioo a b := by
  ext i; simp only [Finset.mem_inter,Finset.mem_Ioc,Finset.mem_Ico,Finset.mem_Ioo]; omega
theorem interval_trace_iff (e:EndInput G) (r:Fin n→G) (hv:Inv r) (hs:IsString r) :
    IP r ↔ ∀ a b:Fin n, a<b → TraceEq r (Finset.Ioc a b) (Finset.Ico a b) := by
  constructor
  · intro h a b hab; exact (trace_test r _ _).mp (h _ _)
  · intro h
    apply end_test e r hv hs
    intro K hk a b hab
    rw [K_interval hk hab,erase_left_interval,erase_right_interval]
    exact (trace_test r _ _).mpr (h a b hab.2.2.1)
lemma interval_literal (r:Fin n→G) (a b:Fin n) :
    TraceEq r (Finset.Ioc a b) (Finset.Ico a b) ↔
      Matrix.trace (P (gen r (Finset.Ioc a b))*P (gen r (Finset.Ico a b)))*
        Matrix.trace (P (gen r (Finset.Ioo a b))) =
        Matrix.trace (P (gen r (Finset.Ioc a b)))*Matrix.trace (P (gen r (Finset.Ico a b))) := by
  unfold TraceEq; rw [interval_middle]
end
end StringIP
