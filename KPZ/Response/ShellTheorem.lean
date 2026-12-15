module

public import KPZ.Response.ShellSum
public import KPZ.Superlinear.Theorem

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

structure Tested (d : ComparisonData) (S : Set ℝ) (y : Input) (D l : ℕ) : Prop
    extends Sampled S y where
  rationals : ∀ q : ℚ, (q:ℝ) ∈ S
  controls : Controlled S d.ε d.C d.p d.Z D l y

variable {d : ComparisonData} {S : Set ℝ} {y : Input} {D l k : ℕ} {a b B H : ℝ}

theorem Tested.estimate (h : Tested d S y D l)
    (hk : k < D) (hB : 0 ≤ B) (hH : 1 ≤ H)
    (ha : a ∈ S) (hb : b ∈ S) (hl : -(dyad k:ℝ) ≤ a) (hab : a < b) (hr : b ≤ dyad k)
    (ht : b-a ≤ H) : EstimateOn y d.ε (dyad k) B a b (d.error k l B H) :=
  d.estimate h.toSampled h.rationals h.controls hk hB hH ha hb hl hab hr ht

def TestedPair (d : ComparisonData) (S : Set ℝ) (p : Points) (D l : ℕ) :=
  Tested d S p.1.2 D l ∧ Tested d S p.2.2 D l

theorem comparisons {ε K : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (hK : 0 < K) :
    ∃ d : ComparisonData, d.ε = ε ∧
      ∀ {D M : ℕ} (g : Grid D M) (N : ℝ≥0) (S : Set ℝ), S.Countable →
      (∀ q : ℚ, (q:ℝ) ∈ S) →
      ∃ E : Fin D → Fin M → Set Points, Events g E ∧ Tail N g E K ∧
        ∀ i, ∀ q ∈ all E i, Sampled S q.1.2 → Sampled S q.2.2 → TestedPair d S q D (g.level i) := by
  obtain ⟨C,p,Z,hC,hp,hZ,h⟩ := shell_controls hε hε' hK
  obtain ⟨c,η,hc,hη,hβ⟩ := beta_growth
  let d : ComparisonData :=
    ⟨ε,C,p,Z,c,η/4,hε,hε',hC,hp,hZ,hc,by positivity,fun s t hs ht => by
      rw [mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
      exact hβ s t hs ht⟩
  refine ⟨d,rfl,?_⟩
  intro D M g N S hS hr
  obtain ⟨E,hE,ht,hu⟩ := h g N S hS
  exact ⟨E,hE,ht,fun i q hq h₁ h₂ =>
    ⟨⟨h₁,hr,(hu i q hq).1⟩,⟨h₂,hr,(hu i q hq).2⟩⟩⟩

end Shell

end Coordinates

end Response

end
end KPZ
