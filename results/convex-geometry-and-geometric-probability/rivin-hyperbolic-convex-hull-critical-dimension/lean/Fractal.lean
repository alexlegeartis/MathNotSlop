import Geometry
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.Order.Archimedean.Basic

namespace RH
open MeasureTheory Set
open scoped ENNReal BigOperators

/-- Dimension is characterized by the exact Hausdorff measures above and
    below the critical exponent. This uses actual mathlib Hausdorff measure. -/
def HasDim {X:Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (S:Set X) (d:ℝ) : Prop :=
  (∀ s:ℝ,0<s→s<d→Measure.hausdorffMeasure s S=⊤) ∧
  (∀ s:ℝ,d<s→Measure.hausdorffMeasure s S=0)

noncomputable def dyad (k:ℕ) : ℝ := (1/2)^k
lemma dyad_pos (k:ℕ) : 0<dyad k:=by unfold dyad; positivity
lemma dyad_add (j k:ℕ) : dyad (j+k)=dyad j*dyad k:=by simp [dyad,pow_add]
lemma dyad_mul (j k:ℕ) : dyad (j*k)=dyad j^k:=by simp [dyad,pow_mul]
lemma dyad_antitone : Antitone dyad := by
  intro j k hjk
  unfold dyad
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hjk
lemma dyad_le_one (k:ℕ) : dyad k≤1:=by simpa [dyad] using dyad_antitone (Nat.zero_le k)
lemma dyad_lt_one {k:ℕ} (hk:0<k) : dyad k<1:=by
  unfold dyad
  exact pow_lt_one₀ (by norm_num) (by norm_num) hk.ne'
lemma dyad_inv (j:ℕ) : dyad j*(2:ℝ)^j=1:=by
  unfold dyad
  rw [←mul_pow]
  norm_num
lemma dyad_one : dyad 1=1/2:=by norm_num [dyad]

def unitCell {m:ℕ} (a:ℝ) : Set (V m) := Set.Icc 0 (fun _=>a)
abbrev Digit (m L:ℕ) := Fin m → Fin (2^(L-1))
abbrev Word (m L j:ℕ) := Fin j → Digit m L
noncomputable def phi {m L:ℕ} (a:ℝ) (d:Digit m L) (x:V m) : V m :=
  fun i=>2*dyad L*a*(d i).val+dyad L*x i
noncomputable def dimVal (m L:ℕ) : ℝ := (m:ℝ)*((L:ℝ)-1)/(L:ℝ)

/-- Specialized uniform-ratio form of Hutchinson 1981 §3.1(3), §5.3(1):
    a finite set of similarities of ratio 2^-L, disjoint images of the
    compact coordinate cube, number (= cardinal Digit) 2^{m(L-1)}.
    Existence, invariance, and similarity dimension log N/log(1/r).
    This is a general prior for the stated arbitrary similarities; it
    does not assume any thin union or hyperbolic-hull estimate. -/
def HutchinsonInput : Prop :=
  ∀ (m L:ℕ) (a:ℝ) (maps:Digit m L→V m→V m),
    0<m→2≤L→0<a→
    (∀ d,∃ v:V m,∀ x,maps d x=v+(dyad L) • x) →
    (∀ d x y,dist (maps d x) (maps d y)=dyad L*dist x y) →
    (∀ d,MapsTo (maps d) (unitCell a) (unitCell a)) →
    (∀ d d',d≠d'→Disjoint (maps d '' unitCell a) (maps d' '' unitCell a)) →
    ∃ K:Set (V m), IsCompact K ∧ K.Nonempty ∧ K⊆unitCell a ∧
      K=(⋃ d,maps d '' K) ∧ HasDim K (dimVal m L)

lemma phi_dist {m L:ℕ} (a:ℝ) (d:Digit m L) (x y:V m) :
    dist (phi a d x) (phi a d y)=dyad L*dist x y := by
  rw [dist_eq_norm,dist_eq_norm]
  have H:phi a d x-phi a d y=(dyad L) • (x-y):=by
    funext i; simp [phi]; ring
  rw [H,norm_smul,Real.norm_of_nonneg (dyad_pos L).le]

lemma digit_upper {m L:ℕ} (d:Digit m L) (i:Fin m) :
    ((d i).val:ℝ)+1 ≤ (2:ℝ)^(L-1) := by exact_mod_cast (d i).isLt

lemma digit_bound {L:ℕ} (hL:2≤L) :
    2*dyad L*(2:ℝ)^(L-1)=1 := by
  have E:L=L-1+1:=by omega
  calc
    _=dyad L*((2:ℝ)^(L-1)*2):=by ring
    _=dyad L*(2:ℝ)^L:=by rw [←pow_succ,←E]
    _=1:=dyad_inv L

lemma phi_maps {m L:ℕ} (hL:2≤L) {a:ℝ} (ha:0<a) (d:Digit m L) :
    MapsTo (phi a d) (unitCell a) (unitCell a) := by
  intro x hx
  have hd:=dyad_pos L
  refine ⟨?_,?_⟩
  · intro i
    change 0≤2*dyad L*a*((d i).val:ℝ)+dyad L*x i
    exact add_nonneg (by positivity) (mul_nonneg (dyad_pos L).le (hx.1 i))
  · intro i
    change 2*dyad L*a*((d i).val:ℝ)+dyad L*x i≤a
    have H:=mul_le_mul_of_nonneg_left (digit_upper d i) (by positivity : 0≤2*dyad L*a)
    have Hx:=mul_le_mul_of_nonneg_left (hx.2 i) (dyad_pos L).le
    change dyad L*x i≤dyad L*a at Hx
    have Hc:2*dyad L*a*(2:ℝ)^(L-1)=a:=by
      calc
        _=(2*dyad L*(2:ℝ)^(L-1))*a:=by ring
        _=a:=by rw [digit_bound hL,one_mul]
    rw [Hc] at H
    nlinarith [mul_nonneg (dyad_pos L).le ha.le]

lemma phi_disjoint {m L:ℕ} {a:ℝ} (ha:0<a) {d d':Digit m L} (h:d≠d') :
    Disjoint (phi a d '' unitCell a) (phi a d' '' unitCell a) := by
  classical
  rw [Set.disjoint_left]
  rintro z ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  obtain ⟨i,hi⟩:∃ i,d i≠d' i:=by by_contra! h'; exact h (funext h')
  have H:=congrFun he i
  simp only [phi] at H
  have hp:0<dyad L*a:=mul_pos (dyad_pos L) ha
  have hd:=dyad_pos L
  have hxi:=hx.1 i
  have hxa:=hx.2 i
  have hyi:=hy.1 i
  have hya:=hy.2 i
  change 0≤x i at hxi
  change x i≤a at hxa
  change 0≤y i at hyi
  change y i≤a at hya
  have hx1:=mul_nonneg (dyad_pos L).le hxi
  have hx2:=mul_le_mul_of_nonneg_left hxa (dyad_pos L).le
  have hy1:=mul_nonneg (dyad_pos L).le hyi
  have hy2:=mul_le_mul_of_nonneg_left hya (dyad_pos L).le
  have hvalues:(d i).val≠(d' i).val:=fun H=>hi (Fin.ext H)
  rcases lt_or_gt_of_ne hvalues with hlt|hlt
  · have hh:((d i).val:ℝ)+1≤(d' i).val:=by exact_mod_cast hlt
    have HH:=mul_le_mul_of_nonneg_left hh (by positivity : 0≤2*dyad L*a)
    nlinarith
  · have hh:((d' i).val:ℝ)+1≤(d i).val:=by exact_mod_cast hlt
    have HH:=mul_le_mul_of_nonneg_left hh (by positivity : 0≤2*dyad L*a)
    nlinarith

theorem fractal_exists (I:HutchinsonInput) (m L:ℕ) (a:ℝ) (hm:0<m) (hL:2≤L) (ha:0<a) :
    ∃ K:Set (V m), IsCompact K ∧ K.Nonempty ∧ K⊆unitCell a ∧
      K=(⋃ d:Digit m L,phi a d '' K) ∧ HasDim K (dimVal m L) :=
  I m L a (phi a) hm hL ha
    (by intro d; refine ⟨fun i=>2*dyad L*a*(d i).val,?_⟩; intro x; rfl)
    (phi_dist a) (phi_maps hL ha) (fun _ _=>phi_disjoint ha)

noncomputable def ctr {m L:ℕ} (a:ℝ) : (j:ℕ)→Word m L j→V m
  | 0,_=>0
  | j+1,w=>phi a (w 0) (ctr a j (fun i=>w i.succ))

lemma digit_card (m L:ℕ) : Fintype.card (Digit m L)=2^((L-1)*m) := by
  simp [Digit,←pow_mul]

lemma word_card (m L j:ℕ) : Fintype.card (Word m L j)=2^((L-1)*m*j) := by
  simp [Word,Digit,←pow_mul]

/-- Iteration of the exact IFS invariance gives its finite covering, with
    no dimension-to-Minkowski inference. -/
theorem word_cover {m L:ℕ} {a:ℝ} (_ha:0≤a) {K:Set (V m)}
    (hb:K⊆unitCell a) (he:K=(⋃ d:Digit m L,phi a d '' K)) :
    ∀ j:ℕ,∀ x∈K,∃ w:Word m L j,∀ i,|x i-ctr a j w i|≤a*(dyad L)^j := by
  intro j
  induction j with
  | zero=>
    intro x hx
    refine ⟨Fin.elim0,?_⟩
    intro i
    have h:=hb hx
    have hh:0≤x i:=h.1 i
    have hh':x i≤a:=h.2 i
    simp [ctr,abs_of_nonneg hh,hh']
  | succ j ih=>
    intro x hx
    rw [he] at hx
    obtain ⟨d,hd⟩:=Set.mem_iUnion.mp hx
    obtain ⟨y,hy,rfl⟩:=hd
    obtain ⟨w,hw⟩:=ih y hy
    refine ⟨Fin.cons d w,?_⟩
    intro i
    have E:ctr a (j+1) (Fin.cons d w)=phi a d (ctr a j w):=by
      simp only [ctr,Fin.cons_zero,Fin.cons_succ]
    rw [E]
    have HH:phi a d y i-phi a d (ctr a j w) i=dyad L*(y i-ctr a j w i):=by unfold phi; ring
    rw [HH,abs_mul,abs_of_nonneg (dyad_pos L).le]
    calc
      _≤dyad L*(a*(dyad L)^j):=mul_le_mul_of_nonneg_left (hw i) (dyad_pos L).le
      _=a*(dyad L)^(j+1):=by rw [pow_succ]; ring

end RH
