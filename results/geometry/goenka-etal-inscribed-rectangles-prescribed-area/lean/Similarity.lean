import ApproxBodies
import Fold
open Set Function MeasureTheory MeasureTheory.Measure
open scoped Pointwise
namespace PrescribedRectangle
noncomputable section

def sim (t c s : ℝ) (b : Plane) (x : Plane) : Plane := t • rot c s x+b

def simInv (t c s : ℝ) (b : Plane) (x : Plane) : Plane := rot c (-s) (t⁻¹ • (x-b))

theorem sim_left_inv {t c s : ℝ} (ht : 0<t) (hc : c^2+s^2=1) (b x : Plane) :
    simInv t c s b (sim t c s b x)=x := by
  unfold simInv sim
  rw [add_sub_cancel_right,inv_smul_smul₀ ht.ne',rot_inv hc]

theorem sim_right_inv {t c s : ℝ} (ht : 0<t) (hc : c^2+s^2=1) (b x : Plane) :
    sim t c s b (simInv t c s b x)=x := by
  unfold sim simInv
  have hc' : c^2+(-s)^2=1 := by nlinarith
  have hr := rot_inv hc' (t⁻¹ • (x-b))
  rw [neg_neg] at hr
  rw [hr,smul_inv_smul₀ ht.ne',sub_add_cancel]

def simHomeo {t c s : ℝ} (ht : 0<t) (hc : c^2+s^2=1) (b : Plane) : Plane ≃ₜ Plane where
  toFun := sim t c s b
  invFun := simInv t c s b
  left_inv := sim_left_inv ht hc b
  right_inv := sim_right_inv ht hc b
  continuous_toFun := by unfold sim rot; fun_prop
  continuous_invFun := by unfold simInv rot; fun_prop

theorem scale_body {K : Set Plane} (hK : ConvexBody K) {t : ℝ} (ht : 0<t) :
    ConvexBody (t • K) := by
  refine ⟨hK.1.image (continuous_const_smul t),hK.2.1.smul t,?_⟩
  rw [interior_smul₀ ht.ne']
  obtain ⟨p,hp⟩ := hK.2.2
  exact ⟨t • p,⟨p,hp,rfl⟩⟩

theorem sim_preimage {t c s : ℝ} (ht : 0<t) (b : Plane) (K : Set Plane) :
    sim t c s b ⁻¹' K=rot c s ⁻¹' (t⁻¹ • translate K b) := by
  ext x
  change (t • rot c s x+b∈K)↔ rot c s x∈t⁻¹ • translate K b
  constructor
  · intro hx
    exact ⟨t • rot c s x,hx,inv_smul_smul₀ ht.ne' _⟩
  · rintro ⟨y,hy,he⟩
    change y+b∈K at hy
    rw [←he,smul_inv_smul₀ ht.ne']
    exact hy

theorem sim_body {K : Set Plane} (hK : ConvexBody K) {t c s : ℝ}
    (ht : 0<t) (hc : c^2+s^2=1) (b : Plane) :
    ConvexBody (sim t c s b ⁻¹' K) := by
  rw [sim_preimage ht]
  exact rot_body_preimage hc (scale_body (translate_body hK b) (inv_pos.mpr ht))

theorem sim_area {t c s : ℝ} (ht : 0<t) (hc : c^2+s^2=1) (b : Plane) (K : Set Plane) :
    area (sim t c s b ⁻¹' K)=(t⁻¹)^2*area K := by
  rw [sim_preimage ht,rot_area hc,area_smul _ (inv_nonneg.mpr ht.le),translate_area]

theorem sim_frontier {t c s : ℝ} (ht : 0<t) (hc : c^2+s^2=1) (b : Plane) (K : Set Plane)
    (x : Plane) : x∈frontier (sim t c s b ⁻¹' K) ↔ sim t c s b x∈frontier K := by
  let e := simHomeo ht hc b
  change x∈frontier (e ⁻¹' K)↔e x∈frontier K
  rw [←e.preimage_frontier]
  rfl

-- Actual oriented halfspace cap and Euclidean line reflection.
def exteriorCap (K : Set Plane) (p n : Plane) : Set Plane := {x∈K | 0≤dot (x-p) n}
def reflectAt (p n x : Plane) : Plane := x-(2*dot (x-p) n/sqLen n) • n
def FoldingAtLeast (K : Set Plane) (a : ℝ) : Prop :=
  ∃ p n : Plane,n≠0 ∧ a*area K/2≤area (exteriorCap K p n) ∧
    ∀ x∈exteriorCap K p n,reflectAt p n x∈K

theorem sim_dot_vertical {t c s : ℝ} (hc : c^2+s^2=1) (b : Plane) (d : ℝ) (x : Plane) :
    dot (sim t c s b x - sim t c s b (0,d)) (rot c s (0,1))=t*(x.2-d) := by
  unfold sim dot rot
  simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  nlinarith [congrArg (fun z=>t*(x.2-d)*z) hc]

theorem sim_reflect_vertical {t c s : ℝ} (hc : c^2+s^2=1) (b : Plane) (d : ℝ) (x : Plane) :
    reflectAt (sim t c s b (0,d)) (rot c s (0,1)) (sim t c s b x)=sim t c s b (x.1,2*d-x.2) := by
  unfold reflectAt
  rw [sim_dot_vertical hc]
  have hn : sqLen (rot c s (0,1))=1 := by unfold sqLen rot; simp; nlinarith
  rw [hn,div_one]
  apply Prod.ext <;> simp [sim,rot] <;> ring

theorem sim_cap_preimage {t c s : ℝ} (ht : 0<t) (hc : c^2+s^2=1) (b : Plane)
    (d : ℝ) (K : Set Plane) :
    sim t c s b ⁻¹' exteriorCap K (sim t c s b (0,d)) (rot c s (0,1)) =
      topCap (sim t c s b ⁻¹' K) d := by
  ext x
  change (sim t c s b x∈K ∧ 0≤dot (sim t c s b x-sim t c s b (0,d)) (rot c s (0,1))) ↔
    (sim t c s b x∈K ∧ d≤x.2)
  rw [sim_dot_vertical hc, mul_nonneg_iff_of_pos_left ht,sub_nonneg]

theorem transport_horizontal_fold {t c s : ℝ} (ht : 0<t) (hc : c^2+s^2=1)
    (b : Plane) (K : Set Plane) (a d : ℝ)
    (harea : a * area (sim t c s b ⁻¹' K)/2≤area (topCap (sim t c s b ⁻¹' K) d))
    (hf : ∀ x∈topCap (sim t c s b ⁻¹' K) d,(x.1,2*d-x.2)∈sim t c s b ⁻¹' K) :
    FoldingAtLeast K a := by
  let p := sim t c s b (0,d)
  let n := rot c s (0,1)
  have hn : n≠0 := by
    intro he
    have hh := rot_len hc (0,1)
    rw [show rot c s (0,1)=0 from he,len_zero,len_vertical (by norm_num : (0:ℝ)≤1)] at hh
    norm_num at hh
  have he : sim t c s b ⁻¹' exteriorCap K p n=topCap (sim t c s b ⁻¹' K) d :=
    sim_cap_preimage ht hc b d K
  have ha := sim_area ht hc b (exteriorCap K p n)
  rw [he] at ha
  rw [sim_area ht hc b K,ha] at harea
  refine ⟨p,n,hn,?_,?_⟩
  · have hpos : 0<(t⁻¹)^2 := pow_pos (inv_pos.mpr ht) _
    have hh : (t⁻¹)^2*(a*area K/2)≤(t⁻¹)^2*area (exteriorCap K p n) := by
      calc
        _ = a*((t⁻¹)^2*area K)/2 := by ring
        _ ≤ _ := harea
    exact le_of_mul_le_mul_left hh hpos
  · intro y hy
    let x := simInv t c s b y
    have hx : sim t c s b x=y := sim_right_inv ht hc b y
    have hh : x∈topCap (sim t c s b ⁻¹' K) d := by
      rw [←he]
      change sim t c s b x∈exteriorCap K p n
      rwa [hx]
    have h := hf x hh
    change sim t c s b (x.1,2*d-x.2)∈K at h
    rw [←sim_reflect_vertical hc b d x,hx] at h
    exact h

theorem scale_folding_back {t : ℝ} (ht : 0<t) {K : Set Plane} {a : ℝ}
    (hf : FoldingAtLeast (t • K) a) : FoldingAtLeast K a := by
  obtain ⟨p,n,hn,ha,hf'⟩ := hf
  let p' := t⁻¹ • p
  have hpp : t • p'=p := smul_inv_smul₀ ht.ne' p
  have hdot (x : Plane) : dot (t • x - p) n=t*dot (x-p') n := by
    rw [←hpp,←smul_sub]
    unfold dot
    simp [mul_add,mul_assoc,mul_left_comm,mul_comm]
  have hcap : exteriorCap (t • K) p n=t • exteriorCap K p' n := by
    ext x
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,hp⟩
      rw [hdot,mul_nonneg_iff_of_pos_left ht] at hp
      exact ⟨y,⟨hy,hp⟩,rfl⟩
    · rintro ⟨y,⟨hy,hp⟩,rfl⟩
      exact ⟨⟨y,hy,rfl⟩,by rw [hdot]; exact mul_nonneg ht.le hp⟩
  have hreflect (x : Plane) : reflectAt p n (t • x)=t • reflectAt p' n x := by
    unfold reflectAt
    rw [hdot,smul_sub,smul_smul]
    congr 1
    ring
  refine ⟨p',n,hn,?_,?_⟩
  · rw [area_smul t ht.le,hcap,area_smul t ht.le] at ha
    have hh : t^2*(a*area K/2)≤t^2*area (exteriorCap K p' n) := by
      calc
        _ = a*(t^2*area K)/2 := by ring
        _ ≤ _ := ha
    exact le_of_mul_le_mul_left hh (pow_pos ht 2)
  · intro x hx
    have hmem : t • x∈exteriorCap (t • K) p n := by rw [hcap]; exact ⟨x,hx,rfl⟩
    have hy := hf' _ hmem
    rw [hreflect] at hy
    obtain ⟨z,hz,he⟩ := hy
    have hh := congrArg (fun w : Plane=>t⁻¹ • w) he
    rw [inv_smul_smul₀ ht.ne',inv_smul_smul₀ ht.ne'] at hh
    rwa [←hh]

#print axioms transport_horizontal_fold
#print axioms scale_folding_back
end
end PrescribedRectangle
