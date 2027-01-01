import Hoffman
import Atom
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
open Set Filter Topology Complex InnerProductSpace
open scoped ComplexConjugate
noncomputable section
namespace Stroethoff
abbrev Symbol := HInf×HInf
def symD (s:Symbol) (z:ℂ) : ℂ := hfExt s.1 z+conj (hfExt s.2 z)
def symM (s:Symbol) (m:M) : ℂ := m s.1+conj (m s.2)
lemma sym_ev (s:Symbol) (z:Disk) : symD s z.val=symM s (ev z) := by
  simp [symD,symM]
lemma sym_cont (s:Symbol) : Continuous (symM s) := by
  exact (char_cont s.1).add (continuous_conj.comp (char_cont s.2))
lemma sym_harmonic (s:Symbol) : HarmonicOnNhd (symD s) D := by
  intro z hz
  exact (hf_analytic s.1 z hz).harmonicAt.add (hf_analytic s.2 z hz).harmonicAt_conj
lemma sym_bound (s:Symbol) : ∃ C:ℝ,∀ z∈D, ‖symD s z‖≤C := by
  obtain ⟨B,hB⟩ := hf_bounded s.1
  obtain ⟨C,hC⟩ := hf_bounded s.2
  refine ⟨B+C,fun z hz=>?_⟩
  have E := (norm_add_le (hfExt s.1 z) (conj (hfExt s.2 z)))
  rw [Complex.norm_conj] at E
  exact E.trans (add_le_add (by simpa [hfExt,extendF,hz,hv] using hB ⟨z,hz⟩)
    (by simpa [hfExt,extendF,hz,hv] using hC ⟨z,hz⟩))
def fSym (a b c:HInf) : Symbol := (a+c,b+c)
def gSym (a b c:HInf) : Symbol := (a^2+c,b^2+c)
lemma fSym_val (a b c:HInf) (m:M) :
    symM (fSym a b c) m=m a+conj (m b)+m c+conj (m c) := by
  simp [symM,fSym,map_add]; ring
lemma gSym_val (a b c:HInf) (m:M) :
    symM (gSym a b c) m=(m a)^2+conj ((m b)^2)+m c+conj (m c) := by
  simp [symM,gSym,map_add,map_pow]; ring
def IsAnalytic (F:ℂ→ℂ) := AnalyticOnNhd ℂ F D
def IsCoanalytic (F:ℂ→ℂ) := AnalyticOnNhd ℂ (fun z=>conj (F z)) D
def IsConstant (F:ℂ→ℂ) := ∃ k:ℂ,∀ z∈D, F z=k
def Mode1 (F G:ℂ→ℂ) := IsAnalytic F ∧ IsAnalytic G
def Mode2 (F G:ℂ→ℂ) := IsCoanalytic F ∧ IsCoanalytic G
def Mode3 (F G:ℂ→ℂ) := ∃ a b k:ℂ, (a≠0∨b≠0) ∧ ∀ z∈D,a*F z+b*G z=k
def Mode (F G:ℂ→ℂ) := Mode1 F G ∨ Mode2 F G ∨ Mode3 F G
def pairPull (P:HoffmanInput) (m:M) (s:Symbol) : ℂ→ℂ := pull P.L m (symM s)
lemma analytic_congr {F G:ℂ→ℂ} (e:EqOn F G D) : IsAnalytic F↔IsAnalytic G := analyticOnNhd_congr D_open e
lemma coanalytic_congr {F G:ℂ→ℂ} (e:EqOn F G D) : IsCoanalytic F↔IsCoanalytic G :=
  analyticOnNhd_congr D_open (fun z hz=>congrArg (starRingEnd ℂ) (e hz))
lemma constant_congr {F G:ℂ→ℂ} (e:EqOn F G D) : IsConstant F↔IsConstant G := by
  constructor
  · rintro ⟨k,h⟩; exact ⟨k,fun z hz=>(e hz).symm.trans (h z hz)⟩
  · rintro ⟨k,h⟩; exact ⟨k,fun z hz=>(e hz).trans (h z hz)⟩
lemma mode1_congr {F G F' G':ℂ→ℂ} (e:EqOn F F' D) (f:EqOn G G' D) :
    Mode1 F G↔Mode1 F' G' := and_congr (analytic_congr e) (analytic_congr f)
lemma mode2_congr {F G F' G':ℂ→ℂ} (e:EqOn F F' D) (f:EqOn G G' D) :
    Mode2 F G↔Mode2 F' G' := and_congr (coanalytic_congr e) (coanalytic_congr f)
lemma mode3_congr {F G F' G':ℂ→ℂ} (e:EqOn F F' D) (f:EqOn G G' D) :
    Mode3 F G↔Mode3 F' G' := by
  constructor
  · rintro ⟨a,b,k,h,hh⟩; exact ⟨a,b,k,h,fun z hz=>by rw [←e hz,←f hz,hh z hz]⟩
  · rintro ⟨a,b,k,h,hh⟩; exact ⟨a,b,k,h,fun z hz=>by rw [e hz,f hz,hh z hz]⟩
end Stroethoff
