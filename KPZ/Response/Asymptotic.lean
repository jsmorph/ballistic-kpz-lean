module

public import KPZ.Response.ContinuumCovariance
public import KPZ.Response.WidthLimit

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open ProbabilityTheory

/-- The joint convergence used in (sr-asym).  The first coordinate is the
time-one kernel into zero and the second the independent Brownian input,
both evaluated at rational sites.  The kernel can depend on the subsequence. -/
def JointLimits (V D : ℝ≥0) : Prop :=
  ∀ f : ℕ → ℕ, Tendsto f atTop atTop → ∃ g : ℕ → ℕ, Tendsto g atTop atTop ∧
    ∃ P : ProbabilityMeasure (Line × Line),
      Brownian (P : Measure (Line × Line)) Prod.snd D ∧
      IndepFun Prod.fst Prod.snd (P : Measure (Line × Line)) ∧
      DriftLaw (P : Measure (Line × Line)) (Prod.fst + Prod.snd) ∧
      ∀ k : ℕ, 1 ≤ k → TendstoInDistribution (fun i => jointSample k (f (g i))) atTop
        (fun x => (continuumCurrent (Prod.fst + Prod.snd) x,continuumGap k x.2))
        (fun i => sampleLaw V (f (g i))) (P : Measure (Line × Line))

variable {V D : ℝ≥0}

theorem JointLimits.width_limit (h : JointLimits V D) :
    Tendsto (fun n : ℕ => (V:ℝ) * fixedRadius 1 n / beta n^2) atTop (𝓝 (D:ℝ)) := by
  apply tendsto_of_subseq_tendsto
  intro f hf
  obtain ⟨g,_,P,hB,_,_,hj⟩ := h f hf
  have he : HasLaw (continuumGap 1 ∘ Prod.snd) (gaussianReal 0 (2*D))
      (P : Measure (Line × Line)) := by simpa using (hB.gap_law 1).hasLaw
  exact ⟨g,width_limit_of_joint (f := f ∘ g) (hj 1 le_rfl) he⟩

theorem JointLimits.width_upper (h : JointLimits V D) (hV : 0 < V) : WidthUpper :=
  widthUpper_of_limit hV h.width_limit

theorem JointLimits.limit_covariance (h : JointLimits V D) (hV : 0 < V) (hD : 0 < D)
    (hl : Localized (walkLaw V)) :
    Tendsto (fun n : ℕ => limitCov V n / beta n^3) atTop (𝓝 ((D:ℝ)^2/2)) := by
  apply tendsto_of_subseq_tendsto
  intro f hf
  obtain ⟨g,hg,_,hB,hi,hm,hj⟩ := h f hf
  exact ⟨g,hl.limit_of_windows (h.width_upper hV) (hf.comp hg) hj
    (hB.continuum_covariance hD measurable_fst hi hm)⟩

/-- Equation (sr-asym) from the joint scaling limit, drift parabola, and localization. -/
theorem JointLimits.response_asymptotic (h : JointLimits V D) (hV : 0 < V)
    (hD : (D:ℝ) = 4 * √3) (hl : Localized (walkLaw V)) :
    Tendsto (fun n : ℕ => response V n / beta n^3) atTop (𝓝 (24 / (V:ℝ)^2)) := by
  have hd : 0 < D := NNReal.coe_pos.mp (by rw [hD]; positivity)
  have hu := (h.limit_covariance hV hd hl).div_const ((V:ℝ)^2)
  rw [hD,mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 3),show (4:ℝ)^2*3/2 = 24 by norm_num] at hu
  exact hu.congr' (Eventually.of_forall fun n => div_right_comm _ _ _)

end Response

end
end KPZ
