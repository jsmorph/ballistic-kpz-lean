module

public import KPZ.ReferenceShape.Loss

@[expose] public section

namespace KPZ.ReferenceShape

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability
open Reference Set Comparison.Endpoint
open Response (walk)

variable {m : ℕ} {i j k : ℤ} {x y z r s d t u v : ℝ} {a b c : Rate}
open ReferenceSpatial ReferenceCompact

variable {l : ℤ} {D R : ℝ} {w : State}
open Profiles KPZDirectedLandscape Intrinsic Drift Geodesics

variable {τ : Time} {Q : FieldLaw} {γ : ProbabilityMeasure Realization} {n : ℕ}
open Calibration (cellParameter cellParameter_ge)

variable {ε C : ℝ} {F : Passage}

def allowance (ε : ℝ) := 10000000000 + 10000000000^2/(4*ε)

theorem absorb (hε : 0 < ε) (hx : 1 ≤ x) (y : ℝ) (hc : allowance ε ≤ C) :
    10000000000*(x^2 + |y|) ≤ ε*y^2 + C*x^2 := by
  have hu : 10000000000*|y| - ε*y^2 ≤ 10000000000^2/(4*ε) := by
    rw [le_div_iff₀ (by positivity)]
    have hh := sq_nonneg (2*ε*|y| - 10000000000)
    nlinarith only [hh,show ε^2*|y|^2 = ε^2*y^2 by rw [sq_abs]]
  have hv := mul_le_mul_of_nonneg_right hc (sq_nonneg x)
  unfold allowance at hv
  linarith only [hu,hv,mul_le_mul_of_nonneg_left (one_le_pow₀ hx (n := 2))
    (show 0 ≤ 10000000000^2/(4*ε) by positivity)]

theorem OnGrid.shape (h : OnGrid τ z r F) (hr : 1 ≤ r) (hε : 0 < ε)
    (hc : allowance ε ≤ C) :
    ShapeAt canonicalHeight canonicalWidth squareCost ε C 2 τ z r F := by
  intro x y u hu
  obtain ⟨i,hx,hi⟩ := grid_decompose τ x z
  obtain ⟨j,hy,hj⟩ := grid_decompose τ y z
  have hh := h i j x hx y hy
  rw [grid_cost] at hh
  have hw := canonicalWidth_pos τ
  have ha := canonicalHeight_pos τ
  let d := (y-z)/canonicalWidth τ - (x-z)/canonicalWidth τ
  let p := r + log (2 + |(u-z)/canonicalWidth τ|)
  have hp : 1 ≤ p := hr.trans (le_add_of_nonneg_right
    (log_nonneg (by linarith [abs_nonneg ((u-z)/canonicalWidth τ)])))
  have hl := loss hi hj (z := (u-z)/canonicalWidth τ)
    (hu.imp (fun h => by rw [h]) (fun h => by rw [h])) hr
  have hm := mul_le_mul_of_nonneg_right (hl.trans (absorb hε hp d hc)) ha.le
  have hu' : |u-z|/canonicalWidth τ = |(u-z)/canonicalWidth τ| := by rw [abs_div,abs_of_pos hw]
  rw [normalized_cost τ x y z,Real.rpow_two,hu']
  change |fieldAt F 0 τ.val τ.property x y + d^2*canonicalHeight τ| ≤
    ε*(d^2*canonicalHeight τ) + C*p^2*canonicalHeight τ
  have ht := abs_le.mp (show |(d^2-((j:ℝ)-i)^2)*canonicalHeight τ| ≤
    |d^2-((j:ℝ)-i)^2| * canonicalHeight τ by rw [abs_mul,abs_of_pos ha])
  dsimp only [d,p] at hm ht ⊢
  rw [abs_le]
  constructor <;> linarith only [ht.1,ht.2,hm,(abs_le.mp hh).1,(abs_le.mp hh).2]

theorem shape (ha : Approximation Q) (hQ : Laws.Invariants Q)
    (hm : ∀ᵐ F ∂(Q : Measure Passage), Monge F) : QuadraticShape Q := by
  intro ε hε
  let C := max mass (allowance ε)
  have he : 1 ≤ allowance ε := by
    unfold allowance
    linarith only [show 0 ≤ 10000000000^2/(4*ε) by positivity]
  refine ⟨C,2,he.trans (le_max_right _ _),by norm_num,fun τ z r hr => ?_⟩
  have hh := grid_bound ha hQ hm τ z hr
  exact (hh.mono (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)).imp
    fun _ h => h.shape hr hε (le_max_right _ _)

end
end KPZ.ReferenceShape
