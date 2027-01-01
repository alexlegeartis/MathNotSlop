import Params
open scoped BigOperators
namespace MS
noncomputable section
open Finset

variable {S H : Type} [Fintype S] [NormedAddCommGroup H] [NormedSpace ℝ H]
variable (F : Frame S H) (G : MultiGraph) (K : ℕ→Bilin H) (B : Finset ℕ)
def innerV (z : ℕ) := if G.src z∈B then G.src z else G.dst z
def outerSide (z : ℕ) : Bool := if G.src z∈B then true else false
lemma innerV_mem {z : ℕ} (h : z∈G.cut B) : innerV G B z∈B := by
  obtain ⟨_,hs⟩ := mem_filter.mp h
  rcases hs with ⟨h1,h2⟩|⟨h1,h2⟩ <;> simp [innerV,h1,h2]
def cutMap (z : ℕ) : H→ₗ[ℝ] H→ₗ[ℝ] ℝ := if G.src z∈B then (K z).map.flip else (K z).map

def intProd : Fun S ℕ := fun a=>∏ z∈innerEdges G B, (K z).map (F.u (a (G.src z))) (F.u (a (G.dst z)))
def raw (e f : ℕ) (p q : H) : Fun S ℕ := fun a=>
    cutMap G K B e p (F.u (a (innerV G B e))) * cutMap G K B f q (F.u (a (innerV G B f))) * intProd F G K B a

def integralKernel (e f : ℕ) (a₀ : ℕ→S) (p q : H) : ℝ := integrate F.w B.toList (raw F G K B e f p q) a₀
lemma intProd_depends : Depends B.toList (intProd F G K B) := by
  intro a c h
  unfold intProd
  apply prod_congr rfl; intro z hz
  obtain ⟨_,hs,hd⟩ := mem_filter.mp hz
  rw [h _ (mem_toList.mpr hs),h _ (mem_toList.mpr hd)]
lemma raw_depends {e f : ℕ} (he : e∈G.cut B) (hf : f∈G.cut B) (p q : H) :
    Depends B.toList (raw F G K B e f p q) := by
  intro a c h
  unfold raw
  rw [h _ (mem_toList.mpr (innerV_mem G B he)),h _ (mem_toList.mpr (innerV_mem G B hf)),intProd_depends F G K B a c h]
lemma kernel_indep {e f : ℕ} (he : e∈G.cut B) (hf : f∈G.cut B) (a c : ℕ→S) (p q : H) :
    integralKernel F G K B e f a p q=integralKernel F G K B e f c p q :=
  int_depends F.w (raw_depends F G K B he hf p q) a c
lemma kernel_add_left (e f : ℕ) (a₀ : ℕ→S) (p p' q : H) :
    integralKernel F G K B e f a₀ (p+p') q=integralKernel F G K B e f a₀ p q+integralKernel F G K B e f a₀ p' q := by
  unfold integralKernel
  have h : raw F G K B e f (p+p') q=raw F G K B e f p q+raw F G K B e f p' q := by
    funext a; simp [raw,map_add,add_mul] <;> ring
  rw [h,int_add]; rfl
lemma kernel_smul_left (e f : ℕ) (a₀ : ℕ→S) (c : ℝ) (p q : H) :
    integralKernel F G K B e f a₀ (c•p) q=c*integralKernel F G K B e f a₀ p q := by
  unfold integralKernel
  have h : raw F G K B e f (c•p) q=fun a=>c*raw F G K B e f p q a := by
    funext a; simp [raw,map_smul,smul_eq_mul]; ring
  rw [h,int_mul_const]
lemma kernel_add_right (e f : ℕ) (a₀ : ℕ→S) (p q q' : H) :
    integralKernel F G K B e f a₀ p (q+q')=integralKernel F G K B e f a₀ p q+integralKernel F G K B e f a₀ p q' := by
  unfold integralKernel
  have h : raw F G K B e f p (q+q')=raw F G K B e f p q+raw F G K B e f p q' := by
    funext a; simp [raw,map_add,mul_add,add_mul] <;> ring
  rw [h,int_add]; rfl
lemma kernel_smul_right (e f : ℕ) (a₀ : ℕ→S) (c : ℝ) (p q : H) :
    integralKernel F G K B e f a₀ p (c•q)=c*integralKernel F G K B e f a₀ p q := by
  unfold integralKernel
  have h : raw F G K B e f p (c•q)=fun a=>c*raw F G K B e f p q a := by
    funext a; simp [raw,map_smul,smul_eq_mul]; ring
  rw [h,int_mul_const]

def kernelMap (e f : ℕ) (a₀ : ℕ→S) : H→ₗ[ℝ] H→ₗ[ℝ] ℝ where
  toFun p := {
    toFun := integralKernel F G K B e f a₀ p
    map_add' := kernel_add_right F G K B e f a₀ p
    map_smul' := fun c q=>kernel_smul_right F G K B e f a₀ c p q }
  map_add' p p' := by ext q; exact kernel_add_left F G K B e f a₀ p p' q
  map_smul' c p := by ext q; exact kernel_smul_left F G K B e f a₀ c p q

lemma kernelMap_apply (e f : ℕ) (a₀ : ℕ→S) (p q : H) :
    kernelMap F G K B e f a₀ p q=integralKernel F G K B e f a₀ p q := rfl

-- The inner graph anchor carries the two independent cut-end arguments.
def inAnchor (e f : ℕ) (p q : H) (z : ℕ) (_s : Bool) : H := if z=e then p else if z=f then q else 0
lemma inAnchor_bound (e f : ℕ) {p q : H} (hp : ‖p‖≤1) (hq : ‖q‖≤1) (z : ℕ) (s : Bool) :
    ‖inAnchor e f p q z s‖≤1 := by unfold inAnchor; split; exact hp; split; exact hq; simp
lemma inside_ef_inner {r z e f : ℕ} (hr : r∉B) (hz : z∈innerEdges G B) (p q : H) (a : ℕ→S) :
    ef F (insideG G B r) K r (inAnchor e f p q) z a = (K z).map (F.u (a (G.src z))) (F.u (a (G.dst z))) := by
  obtain ⟨_,hs,hd⟩ := mem_filter.mp hz
  have hsr : G.src z≠r := fun h=>hr (h ▸ hs)
  have hdr : G.dst z≠r := fun h=>hr (h ▸ hd)
  change (K z).map (pt F r (inAnchor e f p q) (inV B r (G.src z)) z false a) (pt F r (inAnchor e f p q) (inV B r (G.dst z)) z true a)=_
  simp [inV,hs,hd,pt,hsr,hdr]
lemma inside_ef_cut {r z e f : ℕ} (hr : r∉B) (hz : z∈G.cut B) (p q : H) (a : ℕ→S) :
    ef F (insideG G B r) K r (inAnchor e f p q) z a =
      cutMap G K B z (inAnchor e f p q z false) (F.u (a (innerV G B z))) := by
  obtain ⟨_,hcut⟩ := mem_filter.mp hz
  change (K z).map (pt F r (inAnchor e f p q) (inV B r (G.src z)) z false a) (pt F r (inAnchor e f p q) (inV B r (G.dst z)) z true a)=_
  rcases hcut with ⟨hs,hd⟩|⟨hs,hd⟩
  · have hh : G.src z≠r := fun h=>hr (h ▸ hs)
    simp [inV,hs,hd,pt,hh,cutMap,innerV,inAnchor]
  · have hh : G.dst z≠r := fun h=>hr (h ▸ hd)
    simp [inV,hs,hd,pt,hh,cutMap,innerV,inAnchor]
lemma inside_prod_eq {r e f : ℕ} (hr : r∉B) (hEF : G.cut B={e,f}) (hne : e≠f) (p q : H) :
    prod F (insideG G B r) K r (inAnchor e f p q) (insideG G B r).edges = raw F G K B e f p q := by
  have he : e∈G.cut B := by simp [hEF]
  have hf : f∈G.cut B := by simp [hEF]
  funext a
  change prod F (insideG G B r) K r (inAnchor e f p q) (touch G B) a = _
  rw [←touch_cut_split G B,prod_union F (insideG G B r) K r (inAnchor e f p q) (inner_cut_disj G B)]
  have hI : prod F (insideG G B r) K r (inAnchor e f p q) (innerEdges G B) a=intProd F G K B a := by
    unfold prod intProd; apply prod_congr rfl; intro z hz; exact inside_ef_inner F G K B hr hz p q a
  rw [hI,hEF]
  unfold prod raw
  rw [prod_pair hne,inside_ef_cut F G K B hr he,inside_ef_cut F G K B hr hf]
  simp [inAnchor,hne.symm]
  ring

lemma bound_from_ball (L : H→ₗ[ℝ] H→ₗ[ℝ] ℝ) (h : ∀ p q,‖p‖≤1 → ‖q‖≤1 → |L p q|≤1) (p q : H) :
    |L p q|≤‖p‖*‖q‖ := by
  by_cases hp : p=0
  · simp [hp]
  by_cases hq : q=0
  · simp [hq]
  have hp0 := norm_pos_iff.mpr hp
  have hq0 := norm_pos_iff.mpr hq
  let p' := ‖p‖⁻¹•p
  let q' := ‖q‖⁻¹•q
  have hp' : ‖p'‖≤1 := by unfold p'; rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp0.le),inv_mul_cancel₀ hp0.ne']
  have hq' : ‖q'‖≤1 := by unfold q'; rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hq0.le),inv_mul_cancel₀ hq0.ne']
  have H := h p' q' hp' hq'
  have ep : ‖p‖•p'=p := by unfold p'; rw [smul_smul,mul_inv_cancel₀ hp0.ne',one_smul]
  have eq : ‖q‖•q'=q := by unfold q'; rw [smul_smul,mul_inv_cancel₀ hq0.ne',one_smul]
  calc
    |L p q| = |L (‖p‖•p') (‖q‖•q')| := by rw [ep,eq]
    _ = ‖p‖*‖q‖*|L p' q'| := by simp [map_smul,smul_eq_mul,abs_mul,abs_of_nonneg,hp0.le,hq0.le,mul_assoc] <;> ring
    _ ≤ ‖p‖*‖q‖ := mul_le_of_le_one_right (by positivity) H

end
end MS
