import Base
import Local
import Mathlib.Tactic.LinearCombination
namespace Hoehner
open scoped InnerProductSpace RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma midpoint_dot (u v : U E) (m : E) (hm : m=(1/2:ℝ) • ((u:E)+(v:E))) :
    ⟪m,(u:E)⟫_ℝ=⟪m,m⟫_ℝ ∧ ⟪m,(v:E)⟫_ℝ=⟪m,m⟫_ℝ ∧
      ⟪m,m⟫_ℝ=1-‖(u:E)-(v:E)‖^2/4 := by
  have hu : ⟪(u:E),(u:E)⟫_ℝ=1 := by rw [real_inner_self_eq_norm_sq,unit_norm]; norm_num
  have hv : ⟪(v:E),(v:E)⟫_ℝ=1 := by rw [real_inner_self_eq_norm_sq,unit_norm]; norm_num
  have hd := norm_sub_sq_real (u:E) (v:E)
  rw [unit_norm,unit_norm] at hd
  have hc : ⟪(v:E),(u:E)⟫_ℝ=⟪(u:E),(v:E)⟫_ℝ := real_inner_comm _ _
  rw [hm]
  simp only [real_inner_smul_left,real_inner_smul_right,inner_add_left,inner_add_right,hu,hv,hc]
  constructor
  · ring
  constructor
  · ring
  · linarith

lemma common_chord {X : U E → E} {u v wp wm : U E} {δ M s : ℝ} {m e : E}
    (hmU : ⟪m,(u:E)⟫_ℝ=M) (hmV : ⟪m,(v:E)⟫_ℝ=M)
    (hmP : ⟪m,(wp:E)⟫_ℝ=δ) (hmN : ⟪m,(wm:E)⟫_ℝ=δ)
    (heU : ⟪e,(u:E)⟫_ℝ=0) (heV : ⟪e,(v:E)⟫_ℝ=0)
    (heP : ⟪e,(wp:E)⟫_ℝ=s) (heN : ⟪e,(wm:E)⟫_ℝ=-s)
    (hM : δ<M) (hs : 0<s)
    (hup : chord X u wp) (hvp : chord X v wp) (hun : chord X u wm) (hvn : chord X v wm) :
    chord X u v := by
  obtain ⟨a,ha⟩ := hup
  obtain ⟨b,hb⟩ := hvp
  obtain ⟨c,hc⟩ := hun
  obtain ⟨d,hd⟩ := hvn
  have hp : X u-X v=a • ((u:E)-(wp:E))-b • ((v:E)-(wp:E)) := by rw [← ha,← hb]; abel
  have hn : X u-X v=c • ((u:E)-(wm:E))-d • ((v:E)-(wm:E)) := by rw [← hc,← hd]; abel
  have hdotM := congrArg (fun z : E => ⟪m,z⟫_ℝ) (hp.symm.trans hn)
  simp only [inner_sub_right,real_inner_smul_right,hmU,hmV,hmP,hmN] at hdotM
  have hdotE := congrArg (fun z : E => ⟪e,z⟫_ℝ) (hp.symm.trans hn)
  simp only [inner_sub_right,real_inner_smul_right,heU,heV,heP,heN] at hdotE
  have h1 : (M-δ)*(a-b-(c-d))=0 := by linear_combination hdotM
  have h2 : s*(a-b+(c-d))=0 := by linear_combination -hdotE
  have h1' := (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hM.ne')
  have h2' := (mul_eq_zero.mp h2).resolve_left hs.ne'
  have hab : a=b := by linarith
  refine ⟨a,?_⟩
  rw [hp,← hab,← smul_sub]
  congr 1
  abel

lemma dot_plus (x m e:E) (a s:ℝ) : ⟪x,a • m+s • e⟫_ℝ = a*⟪x,m⟫_ℝ+s*⟪x,e⟫_ℝ := by
  simp only [inner_add_right,real_inner_smul_right]
lemma dot_minus (x m e:E) (a s:ℝ) : ⟪x,a • m-s • e⟫_ℝ = a*⟪x,m⟫_ℝ-s*⟪x,e⟫_ℝ := by
  simp only [inner_sub_right,real_inner_smul_right]

lemma near_chord {δ : ℝ} (hd0 : -1<δ) (hd1 : δ<1) (X : U E → E)
    (h : ∀ u v : U E, ⟪(u:E),(v:E)⟫_ℝ=δ → chord X u v)
    (orth : ∀ u v : U E, ∃ e : U E, ⟪(e:E),(u:E)⟫_ℝ=0 ∧ ⟪(e:E),(v:E)⟫_ℝ=0) :
    ∃ ε : ℝ, 0<ε ∧ ∀ u v : U E, dist u v<ε → chord X u v := by
  have hsq : δ^2<1 := by nlinarith
  let ε := min 1 (min (1-δ) (1-δ^2))
  have he : 0<ε := lt_min (by norm_num) (lt_min (sub_pos.mpr hd1) (sub_pos.mpr hsq))
  refine ⟨ε,he,?_⟩
  intro u v huv
  by_cases heq : u=v
  · subst v; exact chord_refl X u
  let m := (1/2:ℝ) • ((u:E)+(v:E))
  let M := ⟪m,m⟫_ℝ
  obtain ⟨hmu,hmv,hm⟩ := midpoint_dot u v m rfl
  have hdist : ‖(u:E)-(v:E)‖<ε := by
    change dist (u:E) (v:E)<ε at huv
    rwa [dist_eq_norm] at huv
  have hε1 : ε≤1 := min_le_left _ _
  have hεδ : ε≤1-δ := (min_le_right _ _).trans (min_le_left _ _)
  have hεsq : ε≤1-δ^2 := (min_le_right _ _).trans (min_le_right _ _)
  have hdsmall : ‖(u:E)-(v:E)‖^2/4 < ε := by
    have H := norm_nonneg ((u:E)-(v:E))
    have h1 := mul_nonneg H (sub_nonneg.mpr (hdist.le.trans hε1))
    nlinarith
  have hMδ : δ<M := by dsimp [M]; linarith
  have hMsq : δ^2<M := by dsimp [M]; linarith
  have hMpos : 0<M := (sq_nonneg δ).trans_lt hMsq
  obtain ⟨e,heu,hev⟩ := orth u v
  have hem : ⟪(e:E),m⟫_ℝ=0 := by simp [m,inner_add_right,real_inner_smul_right,heu,hev]
  have hme : ⟪m,(e:E)⟫_ℝ=0 := by rwa [real_inner_comm]
  have hee : ⟪(e:E),(e:E)⟫_ℝ=1 := by rw [real_inner_self_eq_norm_sq,unit_norm]; norm_num
  let a := δ/M
  let s := Real.sqrt (1-δ^2/M)
  have hsz : 0<1-δ^2/M := sub_pos.mpr ((div_lt_one hMpos).mpr hMsq)
  have hs : 0<s := Real.sqrt_pos.2 hsz
  have hss : s^2=1-δ^2/M := Real.sq_sqrt hsz.le
  have ha : a*M=δ := div_mul_cancel₀ _ hMpos.ne'
  have ha2 : a^2*M=δ^2/M := by dsimp [a]; field_simp
  let p := a • m+s • (e:E)
  let n := a • m-s • (e:E)
  have hp : ‖p‖=1 := by
    have HP : ⟪p,p⟫_ℝ=1 := by
      dsimp [p]; simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,hem,hme,hee]
      change a*(a*M)+a*(s*0)+(s*(a*0)+s*(s*1))=1
      linarith only [show a*(a*M)=a^2*M by ring,ha2,hss]
    rw [real_inner_self_eq_norm_sq] at HP
    nlinarith [norm_nonneg p]
  have hn : ‖n‖=1 := by
    have HN : ⟪n,n⟫_ℝ=1 := by
      dsimp [n]; simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,hem,hme,hee]
      change a*(a*M)-a*(s*0)-(s*(a*0)-s*(s*1))=1
      linarith only [show a*(a*M)=a^2*M by ring,ha2,hss]
    rw [real_inner_self_eq_norm_sq] at HN
    nlinarith [norm_nonneg n]
  let wp := asUnit p hp
  let wm := asUnit n hn
  have hpu : ⟪(u:E),(wp:E)⟫_ℝ=δ := by
    change ⟪(u:E),a • m+s • (e:E)⟫_ℝ=δ
    rw [dot_plus,← real_inner_comm (u:E) m,← real_inner_comm (u:E) (e:E),hmu,heu,ha]
    ring
  have hpv : ⟪(v:E),(wp:E)⟫_ℝ=δ := by
    change ⟪(v:E),a • m+s • (e:E)⟫_ℝ=δ
    rw [dot_plus,← real_inner_comm (v:E) m,← real_inner_comm (v:E) (e:E),hmv,hev,ha]
    ring
  have hnu : ⟪(u:E),(wm:E)⟫_ℝ=δ := by
    change ⟪(u:E),a • m-s • (e:E)⟫_ℝ=δ
    rw [dot_minus,← real_inner_comm (u:E) m,← real_inner_comm (u:E) (e:E),hmu,heu,ha]
    ring
  have hnv : ⟪(v:E),(wm:E)⟫_ℝ=δ := by
    change ⟪(v:E),a • m-s • (e:E)⟫_ℝ=δ
    rw [dot_minus,← real_inner_comm (v:E) m,← real_inner_comm (v:E) (e:E),hmv,hev,ha]
    ring
  have hmP : ⟪m,(wp:E)⟫_ℝ=δ := by
    change ⟪m,a • m+s • (e:E)⟫_ℝ=δ
    rw [dot_plus,hme]
    change a*M+s*0=δ
    linarith
  have hmN : ⟪m,(wm:E)⟫_ℝ=δ := by
    change ⟪m,a • m-s • (e:E)⟫_ℝ=δ
    rw [dot_minus,hme]
    change a*M-s*0=δ
    linarith
  have heP : ⟪(e:E),(wp:E)⟫_ℝ=s := by
    change ⟪(e:E),a • m+s • (e:E)⟫_ℝ=s
    rw [dot_plus,hem,hee]; ring
  have heN : ⟪(e:E),(wm:E)⟫_ℝ=-s := by
    change ⟪(e:E),a • m-s • (e:E)⟫_ℝ=-s
    rw [dot_minus,hem,hee]; ring
  exact common_chord hmu hmv hmP hmN heu hev heP heN hMδ hs (h u wp hpu) (h v wp hpv) (h u wm hnu) (h v wm hnv)

end
end Hoehner
