module

public import KPZ.Response.ShellPerturb

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

open KPZ.Response.Trials

namespace Shell

open Calibration Fields Comparison.Endpoint Comparison.Shape Annulus Geometry
open Band

structure Controls (S : Set ℝ) (y : Input) (r : ℝ≥0) (B A C ε δ : ℝ) : Prop where
  compact : Compact S y r B A C
  brief : Brief S y r B C ε δ
  perturb : Perturb S y r B C ε δ

variable {d : ComparisonData} {g : Descent} {r : ℝ≥0} {S : Set ℝ} {y : Input}
    {B A C P ε δ K τ u v : ℝ}

theorem controls (he : d.ε = g.ε) (hB : 1 ≤ B) :
    ∃ A C : ℝ, B+1 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/64 ∧ ∀ᶠ r : ℝ≥0 in atTop,
        ∀ {T y}, Test d (Band.cuts T) y r → Controls (Band.cuts T) y r B A C ε δ := by
  have h := show d.ε ≤ 1/2 by linarith only [he,g.step.small]
  obtain ⟨A,C,hA,hC,hc⟩ := compact h hB
  refine ⟨A,C,by linarith only [hA,hC],?_⟩
  intro ε hε hε'
  obtain ⟨u,hu,hu'⟩ := brief h hB hA hC hε hε'
  obtain ⟨v,hv,hv'⟩ := perturb he (by linarith only [hB,hA,hC] : 0 < C) B A hε hε'
  let δ := min (1/64) (min u v)
  have h₁ : δ ≤ u := (min_le_right _ _).trans (min_le_left _ _)
  have h₂ : δ ≤ v := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ,by unfold δ; positivity,min_le_left _ _,?_⟩
  filter_upwards [hc,hu',hv'] with r h₃ h₄ h₅ T y hy
  have hb := h₄ hy (h₃ hy)
  have hp := h₅ hy (h₃ hy)
  have h₆ := mul_le_mul_of_nonneg_right h₁ r.coe_nonneg
  have h₇ := mul_le_mul_of_nonneg_right h₂ r.coe_nonneg
  have h₈ := mul_le_mul_of_nonneg_right h₂ (spatialWidth_pos hy.positive).le
  exact ⟨h₃ hy,⟨fun _ _ ha ht => hb.short ha (ht.trans h₆),
    fun _ _ ha ht => hb.motion ha (ht.trans h₆),
    fun _ ha ht ht' => hb.loop ha ht (ht'.trans h₆)⟩,
    fun _ _ _ _ ha hb ht hu hv _ _ _ _ hi hj hx hz hi' hj' =>
      hp ha hb ht (hu.trans h₇) (hv.trans h₇) hi hj hx hz (hi'.trans h₈) (hj'.trans h₈)⟩

def precision (k : ℕ) : ℝ := 1/((k:ℝ)+1)

theorem precision_pos (k : ℕ) : 0 < precision k := by unfold precision; positivity

theorem precision_one (k : ℕ) : precision k ≤ 1 :=
  div_le_self zero_le_one (le_add_of_nonneg_left (by positivity))

theorem precision_le (he : 0 < ε) : precision ⌈1/ε⌉₊ ≤ ε :=
  (one_div_le (by positivity) he).mpr ((Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one))

structure Table (d : ComparisonData) (P : ℝ) where
  A : ℕ → ℝ
  C : ℕ → ℝ
  δ : ℕ → ℕ → ℝ
  large : ∀ j : ℕ, j+P+1 ≤ C j
  positive : ∀ j k, 0 < δ j k
  small : ∀ j k, δ j k ≤ 1/64
  valid : ∀ j k : ℕ, ∀ᶠ r : ℝ≥0 in atTop, ∀ {T y}, Test d (Band.cuts T) y r →
    Controls (Band.cuts T) y r (j+P) (A j) (C j) (precision k) (δ j k)

theorem table (he : d.ε = g.ε) (hP : 1 ≤ P) : Nonempty (Table d P) := by
  choose A C hC h using fun j : ℕ => controls he (show 1 ≤ (j:ℝ)+P from
    hP.trans (le_add_of_nonneg_left (by positivity)))
  choose δ hδ hs hv using fun j k => h j (precision k) (precision_pos k) (precision_one k)
  exact ⟨A,C,δ,hC,hδ,hs,hv⟩

def Table.modulus (f : Table d P) (hP : 1 ≤ P) : Modulus where
  C B := f.C ⌈B⌉₊
  δ B ε := f.δ ⌈B⌉₊ ⌈1/ε⌉₊
  large := by
    intro B _
    linarith only [f.large ⌈B⌉₊,Nat.le_ceil B,hP]
  positive := fun _ _ _ _ _ => f.positive _ _
  small := fun _ _ _ _ _ => f.small _ _

end Shell

end Coordinates

end Response

end
end KPZ
