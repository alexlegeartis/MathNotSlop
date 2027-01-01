import Metric
open Set Filter
open scoped Topology
namespace ISMean
noncomputable section

def avgDigit (a b : Fin 3) : Fin 3 :=
  ⟨(2*(a.val+b.val))%3,Nat.mod_lt _ (by decide)⟩
lemma avgDigit_comm : ∀ a b, avgDigit a b=avgDigit b a := by decide
lemma avgDigit_self : ∀ a, avgDigit a a=a := by decide
lemma avgDigit_surj : ∀ b c, ∃ a, avgDigit a b=c := by decide
def avg (a b : Addr) : Addr := fun i=>avgDigit (a i) (b i)
lemma avg_comm (a b : Addr) : avg a b=avg b a := funext (fun i=>avgDigit_comm _ _)
lemma avg_self (a : Addr) : avg a a=a := funext (fun i=>avgDigit_self _)
def rawMean (x y : Raw) : Raw := (avg x.1 y.1,min x.2 y.2)
@[simp] lemma ht_rawMean (x y : Raw) : ht (rawMean x y)=min (ht x) (ht y) := rfl
lemma rawMean_comm (x y : Raw) : rawMean x y=rawMean y x := by simp [rawMean,avg_comm,min_comm]
lemma rawMean_self (x : Raw) : rawMean x x=x := by simp [rawMean,avg_self]

lemma meet_mean (x x' y y' : Raw) :
    min (meet x x') (meet y y') ≤ meet (rawMean x y) (rawMean x' y') := by
  change min (meet x x') (meet y y') ≤ min (min (ht (rawMean x y)) (ht (rawMean x' y'))) (shared (rawMean x y).1 (rawMean x' y').1)
  rw [ht_rawMean,ht_rawMean]
  apply le_min
  · exact le_min (le_min ((min_le_left _ _).trans (meet_left _ _))
        ((min_le_right _ _).trans (meet_left _ _)))
      (le_min ((min_le_left _ _).trans (meet_right _ _))
        ((min_le_right _ _).trans (meet_right _ _)))
  · apply (shared_iff ((min_le_left _ _).trans ((meet_left x x').trans (ht_le_one x)))).mpr
    intro i hi
    have H₁ := (shared_iff (shared_le_one x.1 x'.1)).mp le_rfl i
      (hi.trans_le ((min_le_left (meet x x') (meet y y')).trans (meet_shared x x')))
    have H₂ := (shared_iff (shared_le_one y.1 y'.1)).mp le_rfl i
      (hi.trans_le ((min_le_right (meet x x') (meet y y')).trans (meet_shared y y')))
    change avgDigit (x.1 i) (y.1 i)=avgDigit (x'.1 i) (y'.1 i)
    rw [H₁,H₂]

lemma rawMean_lip (x x' y y' : Raw) :
    rawDist (rawMean x y) (rawMean x' y')≤max (rawDist x x') (rawDist y y') := by
  have H := meet_mean x x' y y'
  have A := min_le_left (ht x) (ht y)
  have B := min_le_left (ht x') (ht y')
  have C := min_le_right (ht x) (ht y)
  have E := min_le_right (ht x') (ht y')
  rcases le_total (meet x x') (meet y y') with h|h
  · rw [min_eq_left h] at H
    apply le_trans _ (le_max_left _ _)
    rw [rawDist,ht_rawMean,ht_rawMean,rawDist]
    linarith
  · rw [min_eq_right h] at H
    apply le_trans _ (le_max_right _ _)
    rw [rawDist,ht_rawMean,ht_rawMean,rawDist]
    linarith

def mean (x y : D) : D :=
  Quotient.liftOn₂ x y (fun a b=>qr (rawMean a b)) (by
    intro a c b d hab hcd
    apply qr_eq.mpr
    have H := rawMean_lip a b c d
    change rawDist a b=0 at hab
    change rawDist c d=0 at hcd
    rw [hab,hcd,max_self] at H
    exact le_antisymm H (rawDist_nonneg _ _))
@[simp] lemma mean_qr (x y : Raw) : mean (qr x) (qr y)=qr (rawMean x y) := rfl
@[simp] lemma mean_q (a b : Addr) (s t : Ht) :
    mean (q a s) (q b t)=q (avg a b) (min s t) := rfl
lemma mean_comm (x y : D) : mean x y=mean y x := by
  obtain ⟨a,rfl⟩ := qr_surj x; obtain ⟨b,rfl⟩ := qr_surj y
  simp [rawMean_comm]
lemma mean_self (x : D) : mean x x=x := by
  obtain ⟨a,rfl⟩ := qr_surj x
  simp [rawMean_self]
def meanPair (z : D×D) : D := mean z.1 z.2
lemma mean_lipschitz : LipschitzWith 1 meanPair := by
  apply LipschitzWith.of_dist_le_mul
  rintro ⟨x,y⟩ ⟨x',y'⟩
  obtain ⟨a,rfl⟩ := qr_surj x; obtain ⟨b,rfl⟩ := qr_surj x'
  obtain ⟨c,rfl⟩ := qr_surj y; obtain ⟨d,rfl⟩ := qr_surj y'
  simp only [meanPair,mean_qr,Prod.dist_eq,dist_qr,NNReal.coe_one,one_mul]
  exact rawMean_lip _ _ _ _
lemma mean_cont : Continuous meanPair := mean_lipschitz.continuous

#print axioms mean
#print axioms mean_lipschitz
#print axioms mean_comm
#print axioms mean_self
end
end ISMean
