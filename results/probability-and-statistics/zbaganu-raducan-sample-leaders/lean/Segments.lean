import Mathlib.Tactic
open Set
namespace LeadersScalar
def A (r : ℝ) : ℝ × ℝ := (1-r,1-r)
def B (r : ℝ) : ℝ × ℝ := (r,r)
def C (r : ℝ) : ℝ × ℝ := (1-r,r)
def sample (U V W : Set ℝ) := A '' U ∪ B '' V ∪ C '' W
theorem segment_extrema {U V W : Set ℝ} {a b c : ℝ}
    (ha : IsLeast U a) (hb : IsLeast V b) (hc : IsLeast W c)
    (hu : ∀ x ∈ U, x ≤ 1/4) (hv : ∀ x ∈ V, x ≤ 1/4) (hw : ∀ x ∈ W, x ≤ 1/4) :
    ((∃ p, IsGreatest (sample U V W) p) ↔ a ≤ c) ∧
    ((∃ p, IsLeast (sample U V W) p) ↔ b ≤ c) := by
  have ma : A a ∈ sample U V W := Or.inl (Or.inl ⟨a,ha.1,rfl⟩)
  have mb : B b ∈ sample U V W := Or.inl (Or.inr ⟨b,hb.1,rfl⟩)
  have mc : C c ∈ sample U V W := Or.inr ⟨c,hc.1,rfl⟩
  have la := hu a ha.1
  have lb := hv b hb.1
  constructor
  · constructor
    · rintro ⟨p,hp,h⟩
      have i := (h ma).2
      have j := (h mc).1
      rcases hp with ((⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)|⟨x,hx,rfl⟩)
      · change 1-c ≤ 1-x at j
        linarith [ha.2 hx]
      · change 1-a ≤ x at i
        linarith [hv x hx]
      · change 1-a ≤ x at i
        linarith [hw x hx]
    · intro h
      refine ⟨A a,ma,?_⟩
      rintro _ ((⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)|⟨x,hx,rfl⟩)
      · constructor <;> dsimp [A] <;> linarith [ha.2 hx]
      · constructor <;> dsimp [A,B] <;> linarith [hv x hx]
      · constructor <;> dsimp [A,C] <;> linarith [hc.2 hx,hw x hx]
  · constructor
    · rintro ⟨p,hp,h⟩
      have i := (h mb).1
      have j := (h mc).2
      rcases hp with ((⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)|⟨x,hx,rfl⟩)
      · change 1-x ≤ b at i
        linarith [hu x hx]
      · change x ≤ c at j
        linarith [hb.2 hx]
      · change 1-x ≤ b at i
        linarith [hw x hx]
    · intro h
      refine ⟨B b,mb,?_⟩
      rintro _ ((⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)|⟨x,hx,rfl⟩)
      · constructor <;> dsimp [A,B] <;> linarith [hu x hx]
      · exact ⟨hb.2 hx,hb.2 hx⟩
      · constructor <;> dsimp [B,C] <;> linarith [hc.2 hx,hw x hx]
end LeadersScalar
