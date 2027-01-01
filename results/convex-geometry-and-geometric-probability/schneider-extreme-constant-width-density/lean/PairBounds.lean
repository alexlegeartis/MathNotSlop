import TrackEst
import Signs
open Set
open scoped InnerProductSpace
namespace CW
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def signedDir (A : Arc E) (b : Bool) (t : ℝ) : U E :=
  if b then A.dir t else opp (A.dir t)
noncomputable def signedBase (f : U E→E) (A : Arc E) (b : Bool) (t : ℝ) : E :=
  f (signedDir A b t)
noncomputable def signedTrack (f : U E→E) (A : Arc E) (b : Bool) (s t : ℝ) : E :=
  signedBase f A b t+(s*gap A.u (signedBase f A true) t)•(signedDir A b t).val
theorem signedBase_smooth {f : U E→E} (hf : Selector f) {A : Arc E}
    (hx : ContDiff ℝ 2 (fun t => f (A.dir t))) (b : Bool) :
    ContDiff ℝ 2 (signedBase f A b) := by
  cases b
  · have H : signedBase f A false = (fun t => f (A.dir t))-A.u := by
      funext t
      change f (opp (A.dir t))=f (A.dir t)-A.u t
      change f (opp (A.dir t))=f (A.dir t)-(A.dir t).val
      rw [←hf.1 (A.dir t)]; abel
    rw [H]; exact hx.sub A.smooth
  · exact hx
theorem signed_gap_flip {f : U E→E} (hf : Selector f) (A : Arc E)
    (hx : ContDiff ℝ 2 (signedBase f A true)) :
    gap A.flip.u (signedBase f A false) = gap A.u (signedBase f A true) :=
  gap_flip hf A hx
theorem local_signs {f : U E→E} (hf : Selector f) (A : Arc E)
    (hx : ContDiff ℝ 2 (signedBase f A true))
    (hgap : ∀ t, 0<gap A.u (signedBase f A true) t) :
    ∃ δ>0, ∀ b t, t∈Icc 0 A.L → ∀ h s, 0<h → h≤δ → 0<s → s≤δ →
      (h=3*Real.sqrt s/2 → 1<‖signedTrack f A b s t-signedTrack f A (!b) s (t+h)‖) ∧
      (5*Real.sqrt s/2≤h → ‖signedTrack f A b s t-signedTrack f A (!b) s (t+h)‖<1) := by
  let G := gap A.u (signedBase f A true)
  have hc := gap_continuous A.smooth hx
  obtain ⟨t₀,ht₀,hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr A.length_pos.le) hc.continuousOn
  let ε := G t₀/4
  have he : 0<ε := by dsimp [ε,G]; linarith [hgap t₀]
  have Hy := signedBase_smooth hf hx false
  have J1 := uniform_offset hx Hy A.smooth A.L A.length_pos he A.unit
    (fun t => hf.1 (A.dir t)) (cross_origin hf A hx)
  have Hflip : gap A.flip.u (signedBase f A false)=G := signed_gap_flip hf A hx
  have F1 : (fun t => f (A.flip.dir t))=signedBase f A false := rfl
  have F2 : (fun t => f (opp (A.flip.dir t)))=signedBase f A true := by
    funext t
    change f (opp (opp (A.dir t)))=f (A.dir t)
    rw [opp_opp]
  have ori := cross_origin hf A.flip Hy
  dsimp only at ori
  rw [F1,F2] at ori
  have pair2 (t : ℝ) : signedBase f A false t-signedBase f A true t=A.flip.u t := by
    have H := hf.1 (opp (A.dir t))
    rw [opp_opp] at H
    exact H
  have J2 := uniform_offset Hy hx A.flip.smooth A.L A.length_pos he A.flip.unit pair2 ori
  obtain ⟨d1,hd1,H1⟩ := J1
  obtain ⟨d2,hd2,H2⟩ := J2
  refine ⟨min d1 d2,lt_min hd1 hd2,?_⟩
  intro b t ht h s hh hh' hs hs'
  have heG : ε≤G t/4 := div_le_div_of_nonneg_right (hmin ht) (by norm_num)
  have hG : 0<G t := hgap t
  have E : |‖signedTrack f A b s t-signedTrack f A (!b) s (t+h)‖^2 -
      (1+G t*(4*s-h^2))|≤ε*(h^2+s) := by
    cases b
    · have H := H2 t ht h s hh (hh'.trans (min_le_right _ _)) hs (hs'.trans (min_le_right _ _))
      unfold offsetD outward at H
      rw [Hflip] at H
      change |‖signedBase f A false t+(s*G t)•(-A.u t)-
             (signedBase f A true (t+h)+(s*G (t+h))•A.u (t+h))‖^2-
             (1+G t*(4*s-h^2))|≤ε*(h^2+s)
      simpa only [Arc.flip,smul_neg,sub_neg_eq_add] using H
    · have H := H1 t ht h s hh (hh'.trans (min_le_left _ _)) hs (hs'.trans (min_le_left _ _))
      unfold offsetD outward at H
      change |‖signedBase f A true t+(s*G t)•A.u t-
             (signedBase f A false (t+h)+(s*G (t+h))•(-A.u (t+h)))‖^2-
             (1+G t*(4*s-h^2))|≤ε*(h^2+s)
      simpa only [smul_neg,sub_eq_add_neg] using H
  have K := mesh_signs hs hG heG E
  constructor
  · intro H
    have H' := K.1 H
    nlinarith [norm_nonneg (signedTrack f A b s t-signedTrack f A (!b) s (t+h))]
  · intro H
    have H' := K.2 H
    nlinarith [norm_nonneg (signedTrack f A b s t-signedTrack f A (!b) s (t+h))]
theorem base_strict {f : U E→E} (hf : Selector f) (hinj : Function.Injective f) (A : Arc E)
    {b c : Bool} {t v : ℝ} (h : b=c ∨ t≠v) :
    ‖signedBase f A b t-signedBase f A c v‖<1 := by
  apply cross_unit hf hinj
  intro he
  have H := congrArg Subtype.val he
  cases b <;> cases c
  · change -A.u v = -(-A.u t) at H
    exact A.not_opp t v (by simpa using H.symm)
  · change A.u v = -(-A.u t) at H
    exact h.elim (by decide) (fun n => n (A.injective (by simpa using H.symm)))
  · change -A.u v = -A.u t at H
    exact h.elim (by decide) (fun n => n (A.injective (neg_inj.mp H).symm))
  · change A.u v = -A.u t at H
    exact A.not_opp v t H
theorem uniform_safe {f : U E→E} (hf : Selector f) (hinj : Function.Injective f) (A : Arc E)
    (hx : ContDiff ℝ 2 (signedBase f A true)) {d : ℝ} (hd : 0<d) :
    ∃ η>0, ∀ b c t v, t∈Icc 0 A.L → v∈Icc 0 A.L → (b=c ∨ d≤|t-v|) →
      ∀ s, 0≤s → s≤η → ‖signedTrack f A b s t-signedTrack f A c s v‖<1 := by
  let G := gap A.u (signedBase f A true)
  have hgc := gap_continuous A.smooth hx
  have hpair (b c : Bool) :
      ∃ η>0, ∀ t v, t∈Icc 0 A.L → v∈Icc 0 A.L → (b=c ∨ d≤|t-v|) →
      ∀ s, 0≤s → s≤η → ‖signedTrack f A b s t-signedTrack f A c s v‖<1 := by
    let K : Set (ℝ×ℝ) := (Icc 0 A.L ×ˢ Icc 0 A.L) ∩ {z | b=c ∨ d≤|z.1-z.2|}
    have hcK : IsClosed {z : ℝ×ℝ | b=c ∨ d≤|z.1-z.2|} := by
      by_cases h : b=c
      · simp [h]
      · simp only [h,false_or]; exact isClosed_le continuous_const ((continuous_fst.sub continuous_snd).abs)
    have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right hcK
    by_cases hne : K.Nonempty
    · have Hcont : Continuous (fun z : ℝ×ℝ => ‖signedBase f A b z.1-signedBase f A c z.2‖) :=
        (((signedBase_smooth hf hx b).continuous.comp continuous_fst).sub
        ((signedBase_smooth hf hx c).continuous.comp continuous_snd)).norm
      obtain ⟨z,hz,hmax⟩ := hK.exists_isMaxOn hne Hcont.continuousOn
      let m := ‖signedBase f A b z.1-signedBase f A c z.2‖
      have hm : m<1 := by
        apply base_strict hf hinj A
        exact hz.2.imp_right (fun h => by intro he; simp [he] at h; linarith)
      obtain ⟨t₀,ht₀,hM⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr A.length_pos.le) hgc.norm.continuousOn
      let M := |G t₀|+1
      have hM' : 0<M := by positivity
      refine ⟨(1-m)/(4*M),by positivity,?_⟩
      intro t v ht hv hbc s hs hs'
      have H1 : ‖signedBase f A b t-signedBase f A c v‖≤m := hmax (show (t,v)∈K from ⟨⟨ht,hv⟩,hbc⟩)
      have H2 : |G t|≤M := by have H : ‖G t‖≤‖G t₀‖ := hM ht; rw [Real.norm_eq_abs,Real.norm_eq_abs] at H; dsimp [M]; linarith
      have H3 : |G v|≤M := by have H : ‖G v‖≤‖G t₀‖ := hM hv; rw [Real.norm_eq_abs,Real.norm_eq_abs] at H; dsimp [M]; linarith
      have Ha : ‖(s*G t)•(signedDir A b t).val‖≤s*M := by
        rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg hs,(signedDir A b t).property,mul_one]
        exact mul_le_mul_of_nonneg_left H2 hs
      have Hb : ‖(s*G v)•(signedDir A c v).val‖≤s*M := by
        rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg hs,(signedDir A c v).property,mul_one]
        exact mul_le_mul_of_nonneg_left H3 hs
      have Hdiff : signedTrack f A b s t-signedTrack f A c s v =
        (signedBase f A b t-signedBase f A c v)+
        ((s*G t)•(signedDir A b t).val-(s*G v)•(signedDir A c v).val) := by
        unfold signedTrack G; abel
      rw [Hdiff]
      have J := norm_add_le (signedBase f A b t-signedBase f A c v)
        ((s*G t)•(signedDir A b t).val-(s*G v)•(signedDir A c v).val)
      have J' := norm_sub_le ((s*G t)•(signedDir A b t).val) ((s*G v)•(signedDir A c v).val)
      have hsm := (le_div_iff₀ (show 0<4*M by positivity)).mp hs'
      linarith
    · refine ⟨1,by norm_num,?_⟩
      intro t v ht hv H
      exact False.elim (hne ⟨(t,v),⟨⟨ht,hv⟩,H⟩⟩)
  obtain ⟨w,hw,Hw⟩ := hpair false false
  obtain ⟨x,hx',Hx⟩ := hpair false true
  obtain ⟨y,hy,Hy⟩ := hpair true false
  obtain ⟨z,hz,Hz⟩ := hpair true true
  refine ⟨min (min w x) (min y z),lt_min (lt_min hw hx') (lt_min hy hz),?_⟩
  intro b c t v ht hv H s hs hs'
  cases b <;> cases c
  · exact Hw _ _ ht hv H s hs (hs'.trans ((min_le_left _ _).trans (min_le_left _ _)))
  · exact Hx _ _ ht hv H s hs (hs'.trans ((min_le_left _ _).trans (min_le_right _ _)))
  · exact Hy _ _ ht hv H s hs (hs'.trans ((min_le_right _ _).trans (min_le_left _ _)))
  · exact Hz _ _ ht hv H s hs (hs'.trans ((min_le_right _ _).trans (min_le_right _ _)))
end CW
