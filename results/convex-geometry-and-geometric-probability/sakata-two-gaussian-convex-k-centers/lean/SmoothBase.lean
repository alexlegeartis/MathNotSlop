import Wedge
import SoftLine
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FinCases
namespace Sakata
open Set Filter Real Topology
noncomputable section

abbrev Facet (n:ℕ) := Fin 6 ⊕ (Fin n × Bool)
def ell {n:ℕ} (w e:ℝ) (i:Facet n) (x:X n) : ℝ :=
  match i with
  | .inl j => ![-x.1,x.1-1,x.2.1-w*x.1,-x.2.1-w*x.1,x.2.2.1-e*f x.1,-x.2.2.1-e*f x.1] j
  | .inr j => (if j.2 then x.2.2.2 j.1 else -x.2.2.2 j.1)-e

def center (n:ℕ) : X n := axis n (1/2)
def smoothFn {n:ℕ} (w e m:ℝ) (x:X n) : ℝ := (∑ i:Facet n,exp (m*ell w e i x)) + sq (x-center n)/m
def smoothBody (n:ℕ) (w e m:ℝ) : Set (X n) := {x | smoothFn w e m x≤1}

lemma ell_line {n:ℕ} (w e:ℝ) (i:Facet n) (x v:X n) (t:ℝ) :
  ell w e i (x+t•v)=ell w e i x+t*(ell w e i v-ell w e i 0) := by
  rcases i with j|⟨j,b⟩
  · fin_cases j <;> simp [ell,f] <;> ring
  · cases b <;> simp [ell] <;> ring
lemma ell_mix {n:ℕ} (w e:ℝ) (i:Facet n) (x y:X n) {a b:ℝ} (hab:a+b=1) :
  ell w e i (a•x+b•y)=a*ell w e i x+b*ell w e i y := by
  rcases i with j|⟨j,z⟩
  · fin_cases j <;> simp [ell,f] <;> ring_nf at * <;> nlinarith [congrArg (fun t:ℝ=>e*t) hab]
  · cases z <;> simp [ell] <;> nlinarith [congrArg (fun t:ℝ=>e*t) hab]
lemma ell_contDiff {n:ℕ} (w e:ℝ) (i:Facet n) : ContDiff ℝ ((⊤:ENat):WithTop ENat) (ell w e i) := by
  unfold ell
  rcases i with j|⟨j,b⟩
  · fin_cases j <;> simp [ell,f] <;> fun_prop
  · cases b <;> simp [ell] <;> fun_prop
lemma sq_contDiff {n:ℕ} : ContDiff ℝ ((⊤:ENat):WithTop ENat) (sq (n:=n)) := by unfold sq; fun_prop
lemma smoothFn_diff {n:ℕ} (w e m:ℝ) : ContDiff ℝ ((⊤:ENat):WithTop ENat) (smoothFn (n:=n) w e m) := by
  unfold smoothFn
  apply ContDiff.add
  · apply ContDiff.sum
    intro i hi
    exact (contDiff_const.mul (ell_contDiff w e i)).exp
  · exact (sq_contDiff.comp (contDiff_id.sub contDiff_const)).div_const _
lemma smoothFn_cont {n:ℕ} (w e m:ℝ) : Continuous (smoothFn (n:=n) w e m) :=
  (smoothFn_diff w e m).continuous
lemma wedge_iff_ell {n:ℕ} (w e:ℝ) (x:X n) : x∈wedge n w e ↔ ∀ i:Facet n,ell w e i x≤0 := by
  constructor
  · intro hx i
    rcases i with j|⟨j,b⟩
    · have h1:=hx.1.1; have h2:=hx.1.2
      have hy:=abs_le.mp hx.2.1; have hz:=abs_le.mp hx.2.2.1
      fin_cases j <;> simp [ell] <;> linarith [hy.1,hy.2,hz.1,hz.2]
    · have H:=abs_le.mp (hx.2.2.2 j)
      cases b <;> simp [ell] <;> linarith [H.1,H.2]
  · intro H
    have H0:=H (.inl 0); have H1:=H (.inl 1); have H2:=H (.inl 2)
    have H3:=H (.inl 3); have H4:=H (.inl 4); have H5:=H (.inl 5)
    simp [ell] at H0 H1 H2 H3 H4 H5
    refine ⟨⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
    intro j
    have hf:=H (.inr (j,false)); have ht:=H (.inr (j,true))
    simp [ell] at hf ht
    exact abs_le.mpr ⟨by linarith,by linarith⟩
lemma ell_center_neg {n:ℕ} {w e:ℝ} (hw:0<w) (he:0<e) (i:Facet n) : ell w e i (center n)<0 := by
  rcases i with j|⟨j,b⟩
  · fin_cases j <;> simp [ell,center,axis,f] <;> nlinarith
  · cases b <;> simp [ell,center,axis,he]
lemma smooth_sub {n:ℕ} {w e m:ℝ} (hm:0<m) : smoothBody n w e m⊆wedge n w e := by
  intro x hx
  rw [wedge_iff_ell]
  intro i
  have hsum : exp (m*ell w e i x) ≤ ∑ j:Facet n, exp (m*ell w e j x) :=
    Finset.single_le_sum (f := fun j : Facet n => exp (m*ell w e j x)) (fun j hj=>(exp_pos _).le) (Finset.mem_univ i)
  have hs : 0≤sq (x-center n)/m := div_nonneg (sq_nonneg _) hm.le
  have hh : exp (m*ell w e i x)≤1 := by
    change (∑ j:Facet n,exp (m*ell w e j x))+sq (x-center n)/m≤1 at hx
    linarith
  exact nonpos_of_mul_nonpos_right (exp_le_one_iff.mp hh) hm
lemma smooth_closed (n:ℕ) (w e m:ℝ) : IsClosed (smoothBody n w e m) := isClosed_le (smoothFn_cont w e m) continuous_const
lemma smooth_compact (n:ℕ) {w e m:ℝ} (hw:0<w) (he:0<e) (hm:0<m) : IsCompact (smoothBody n w e m) :=
  (wedge_compact n hw.le he.le).of_isClosed_subset (smooth_closed n w e m) (smooth_sub hm)
lemma smooth_sym (n:ℕ) (w e m:ℝ) : Sym (smoothBody n w e m) := by
  intro x
  have hcenter : flip (center n)=center n := by ext <;> simp [center,axis,flip]
  have hs : sq (flip x-center n)=sq (x-center n) := by calc
    sq (flip x-center n)=sq (flip (x-center n)) := by rw [flip_sub,hcenter]
    _=sq (x-center n) := sq_flip _
  have hsum : (∑ i:Facet n,exp (m*ell w e i (flip x))) = ∑ i:Facet n,exp (m*ell w e i x) := by
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
    simp [ell,flip,Fin.sum_univ_succ,Fintype.sum_bool,add_comm,add_left_comm,add_assoc]
  change (∑ i:Facet n,exp (m*ell w e i (flip x)))+sq (flip x-center n)/m≤1 ↔
    (∑ i:Facet n,exp (m*ell w e i x))+sq (x-center n)/m≤1
  rw [hs,hsum]
lemma smooth_slab (n:ℕ) {w e m:ℝ} (hm:0<m) : Slab (smoothBody n w e m) :=
  fun x hx=>wedge_slab n w e x (smooth_sub hm hx)

lemma sq_pos {n:ℕ} {v:X n} (hv:v≠0) : 0<sq v := by
  apply lt_of_le_of_ne (sq_nonneg _)
  intro h; apply hv
  have H := h.symm
  unfold sq at H
  have hsum : 0≤∑ i, (v.2.2.2 i)^2 := Finset.sum_nonneg fun i hi=>by positivity
  have h1 : v.1=0 := by nlinarith [mul_self_nonneg v.1,mul_self_nonneg v.2.1,mul_self_nonneg v.2.2.1]
  have h2 : v.2.1=0 := by nlinarith [mul_self_nonneg v.1,mul_self_nonneg v.2.1,mul_self_nonneg v.2.2.1]
  have h3 : v.2.2.1=0 := by nlinarith [mul_self_nonneg v.1,mul_self_nonneg v.2.1,mul_self_nonneg v.2.2.1]
  have h4 : ∑ i, (v.2.2.2 i)^2=0 := by simp [h1,h2,h3] at H; exact H
  have h5 (i:Fin n) : v.2.2.2 i=0 := by
    have H := Finset.single_le_sum (fun j hj=>show 0≤(v.2.2.2 j)^2 by positivity) (Finset.mem_univ i)
    rw [h4] at H; nlinarith
  exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 (funext h5)))

lemma sq_line {n:ℕ} (x v:X n) (t:ℝ) : sq (x+t•v)=sq x+t*(sq (x+v)-sq x-sq v)+t^2*sq v := by
  unfold sq
  simp only [Prod.fst_add,Prod.snd_add,Prod.fst_smul,Prod.snd_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have H: ∑ i:Fin n,(x.2.2.2 i+t*v.2.2.2 i)^2 = (∑ i,(x.2.2.2 i)^2)+t*((∑ i,(x.2.2.2 i+v.2.2.2 i)^2)-(∑ i,(x.2.2.2 i)^2)-(∑ i,(v.2.2.2 i)^2))+t^2*(∑ i,(v.2.2.2 i)^2) := by
    have k (a b : ℝ) : (a+t*b)^2 = a^2+t*((a+b)^2-a^2-b^2)+t^2*b^2 := by ring
    simp only [k, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  change (x.1+t*v.1)^2+(x.2.1+t*v.2.1)^2+(x.2.2.1+t*v.2.2.1)^2+
    (∑ i:Fin n,(x.2.2.2 i+t*v.2.2.2 i)^2) = _
  rw [H]
  ring
lemma smooth_line {n:ℕ} (w e m:ℝ) (x v:X n) (t:ℝ) :
    smoothFn w e m (x+t•v) = softLine (fun i:Facet n=>m*ell w e i x)
      (fun i=>m*(ell w e i v-ell w e i 0))
      (sq (x-center n)/m) ((sq (x-center n+v)-sq (x-center n)-sq v)/m) (sq v/m) t := by
  unfold smoothFn softLine
  have he : (∑ i:Facet n,exp (m*ell w e i (x+t•v))) = ∑ i:Facet n,exp (m*ell w e i x+t*(m*(ell w e i v-ell w e i 0))) := by
    apply Finset.sum_congr rfl; intro i hi; rw [ell_line]; congr 1; ring
  rw [he,show x+t•v-center n=x-center n+t•v by abel,sq_line]
  ring
end
end Sakata
