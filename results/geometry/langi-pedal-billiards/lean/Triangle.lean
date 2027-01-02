import Projection
namespace Langi
open Filter Set Topology
namespace Data
variable (D : Data)
lemma indep {u v : V} (hu : D.F u=1) (hv : v≠0) (h : dot (D.g u) v=0) :
    det u v≠0 := by
  intro H
  obtain ⟨r,hr⟩ := det_repr (D.unit_ne hu) H
  rw [hr,dot_smul,D.self,hu,mul_one] at h
  exact hv (by simp [hr,h])
lemma par_pos {x d : V} (hd : d≠0) (h : 0<dot (D.g x) d) : 0<D.par x d := by
  have H := D.par_res hd x
  by_contra! hp
  rcases hp.eq_or_lt with he|hl
  · rw [he,zero_smul,sub_zero] at H
    linarith
  · have hm := D.dot_mono x (x-D.par x d • d)
    rw [show x-D.par x d • d - x = -(D.par x d • d) by abel, dot_neg,dot_smul,dot_neg,dot_smul,H,mul_zero,neg_zero] at hm
    nlinarith [mul_neg_of_neg_of_pos hl h]
noncomputable def ba (b c : V) : ℝ := D.par (-b) (c-b)
noncomputable def bc (b c : V) : ℝ := D.par b c
noncomputable def cb (b c : V) : ℝ := D.par c b
noncomputable def ha (b c : V) : V := b + D.ba b c • (c-b)
noncomputable def hb (b c : V) : V := D.bc b c • c
noncomputable def hc (b c : V) : V := D.cb b c • b
lemma ha_orth {b c : V} (h : c-b≠0) : dot (D.g (D.ha b c)) (c-b)=0 := by
  have H := D.par_res h (-b)
  have he : -b - D.par (-b) (c-b) • (c-b) = - D.ha b c := by unfold ha ba; abel
  rw [he,D.g_neg,neg_dot,neg_eq_zero] at H
  exact H
lemma ha_interior {b c : V} (h : c-b≠0)
    (hb : dot (D.g b) (c-b)<0) (hc : 0<dot (D.g c) (c-b)) :
    D.ba b c ∈ Ioo (0:ℝ) 1 := by
  have hz := D.ha_orth h
  constructor
  · by_contra! hle
    rcases hle.eq_or_lt with he|hl
    · simp [ha,he] at hz
      simp only [dot_sub] at hb hc
      linarith
    · have H := D.dot_mono (D.ha b c) b
      have he : b-D.ha b c = (-D.ba b c) • (c-b) := by unfold ha; rw [neg_smul]; abel
      rw [he,dot_smul,dot_smul,hz,mul_zero] at H
      nlinarith [mul_neg_of_pos_of_neg (neg_pos.mpr hl) hb]
  · by_contra! hle
    rcases hle.eq_or_lt with he|hl
    · simp [ha,←he] at hz
      simp only [dot_sub] at hb hc
      linarith
    · have H := D.dot_mono c (D.ha b c)
      have he : D.ha b c-c=(D.ba b c-1) • (c-b) := by unfold ha; rw [sub_smul,one_smul]; abel
      rw [he,dot_smul,dot_smul,hz,mul_zero] at H
      nlinarith [mul_pos (sub_pos.mpr hl) hc]
def Good (b c : V) : Prop :=
  det b c ≠ 0 ∧ D.ba b c ∈ Ioo (0:ℝ) 1 ∧ D.bc b c ∈ Ioo (0:ℝ) 1 ∧ D.cb b c ∈ Ioo (0:ℝ) 1
def Billiard : Prop := ∀ b c, D.Good b c →
    dot (D.g (D.hb b c-D.ha b c)) (c-b) + dot (D.g (D.hc b c-D.ha b c)) (c-b) = 0 ∧
    dot (D.g (D.ha b c-D.hb b c)) c + dot (D.g (D.hc b c-D.hb b c)) c = 0 ∧
    dot (D.g (D.ha b c-D.hc b c)) b + dot (D.g (D.hb b c-D.hc b c)) b = 0
lemma ba_tendsto {b c : V} (h : c-b≠0) {b' c' : ℕ→V}
    (hb : Tendsto b' atTop (𝓝 b)) (hc : Tendsto c' atTop (𝓝 c)) :
    Tendsto (fun n => D.ba (b' n) (c' n)) atTop (𝓝 (D.ba b c)) :=
  (D.par_cont_at h).tendsto.comp (hb.neg.prodMk_nhds (hc.sub hb))
lemma ha_tendsto {b c : V} (h : c-b≠0) {b' c' : ℕ→V}
    (hb : Tendsto b' atTop (𝓝 b)) (hc : Tendsto c' atTop (𝓝 c)) :
    Tendsto (fun n => D.ha (b' n) (c' n)) atTop (𝓝 (D.ha b c)) :=
  hb.add ((D.ba_tendsto h hb hc).smul (hc.sub hb))
lemma par_tendsto {x d : V} (hd : d≠0) {x' d' : ℕ→V}
    (hx : Tendsto x' atTop (𝓝 x)) (h : Tendsto d' atTop (𝓝 d)) :
    Tendsto (fun n => D.par (x' n) (d' n)) atTop (𝓝 (D.par x d)) :=
  (D.par_cont_at hd).tendsto.comp (hx.prodMk_nhds h)
lemma hb_tendsto {b c : V} (hc : c≠0) {b' c' : ℕ→V}
    (hb : Tendsto b' atTop (𝓝 b)) (h : Tendsto c' atTop (𝓝 c)) :
    Tendsto (fun n => D.hb (b' n) (c' n)) atTop (𝓝 (D.hb b c)) :=
  (D.par_tendsto hc hb h).smul h
lemma hc_tendsto {b c : V} (hb : b≠0) {b' c' : ℕ→V}
    (h : Tendsto b' atTop (𝓝 b)) (hc : Tendsto c' atTop (𝓝 c)) :
    Tendsto (fun n => D.hc (b' n) (c' n)) atTop (𝓝 (D.hc b c)) :=
  (D.par_tendsto hb hc h).smul h
end Data
end Langi
