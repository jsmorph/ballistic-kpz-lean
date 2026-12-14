module

public import KPZ.Response.MarkSites
public import KPZ.Response.Change

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Marks

namespace Experiment

namespace Bulk

open Trials

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {e f : Experiment} {N : ℝ≥0} {δ : ℝ}

def H (a : Bulk μ e N δ) (b : Bulk ν f N δ) (q : Ω × Ω') :=
  a.X q.1 * b.Y q.2 - a.Y q.1 * b.X q.2

def W (a : Bulk μ e N δ) (b : Bulk ν f N δ) (q : Ω × Ω') :=
  (a.X q.1 + a.Y q.1) * (b.X q.2 + b.Y q.2)

variable (a : Bulk μ e N δ) (b : Bulk ν f N δ)

theorem H_integrable (he : e.Separated) (hf : f.Separated) :
    Integrable (a.H b) (μ.prod ν) :=
  ((a.x_integrable he).mul_prod (b.y_integrable hf)).sub
    ((a.y_integrable he).mul_prod (b.x_integrable hf))

theorem W_measurable : Measurable (a.W b) :=
  ((a.measurable_X.add a.measurable_Y).comp measurable_fst).mul
    ((b.measurable_X.add b.measurable_Y).comp measurable_snd)

theorem W_integrable (he : e.Separated) (hf : f.Separated) :
    Integrable (a.W b) (μ.prod ν) :=
  ((a.x_integrable he).add (a.y_integrable he)).mul_prod
    ((b.x_integrable hf).add (b.y_integrable hf))

theorem H_le (q : Ω × Ω') : |a.H b q| ≤ a.W b q := by
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (mul_nonneg (a.X_nonneg _) (b.Y_nonneg _)),
    abs_of_nonneg (mul_nonneg (a.Y_nonneg _) (b.X_nonneg _))]
  unfold W
  linarith only [mul_nonneg (a.X_nonneg q.1) (b.X_nonneg q.2),
    mul_nonneg (a.Y_nonneg q.1) (b.Y_nonneg q.2)]

theorem H_integral (he : e.Separated) (hf : f.Separated) :
    ∫ q, a.H b q ∂μ.prod ν = a.x * b.y - a.y * b.x := by
  have := a.law.sigmaFinite
  have := b.law.sigmaFinite
  unfold H
  rw [integral_sub ((a.x_integrable he).mul_prod (b.y_integrable hf))
    ((a.y_integrable he).mul_prod (b.x_integrable hf)), integral_prod_mul,integral_prod_mul]
  rfl

theorem W_mass (he : e.Separated) (hf : f.Separated) :
    (weighted (μ.prod ν) (a.W b)).real Set.univ = (a.x + a.y) * (b.x + b.y) := by
  have := a.law.sigmaFinite
  have := b.law.sigmaFinite
  have h₀ : 0 ≤ᵐ[μ.prod ν] a.W b :=
    ae_of_all _ fun q => (abs_nonneg _).trans (a.H_le b q)
  rw [weighted_real (a.W_integrable b he hf) h₀ MeasurableSet.univ,setIntegral_univ]
  refine (integral_prod_mul (μ := μ) (ν := ν) (a.X + a.Y) (b.X + b.Y)).trans ?_
  exact congrArg₂ (· * ·) (integral_add (a.x_integrable he) (a.y_integrable he))
    (integral_add (b.x_integrable hf) (b.y_integrable hf))

private theorem cross_loss (he : e.Separated) (hf : f.Separated) :
    |(e.response N * f.merger N - e.merger N * f.response N) -
      (a.x * b.y - a.y * b.x)| ≤ 2*δ * ((1+e.response N)*(1+f.response N)) := by
  obtain ⟨ha,ha',hda⟩ := a.lost_mass he
  obtain ⟨hb,hb',hdb⟩ := b.lost_mass hf
  have hδ := (add_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr ha')).trans hda
  have hx := a.x_nonneg.trans ha
  have hy := a.y_nonneg.trans ha'
  have hx' := b.x_nonneg.trans hb
  have hy' := b.y_nonneg.trans hb'
  have h₁ : a.x + a.y ≤ (1+e.response N)*(1+f.response N) := by
    refine (add_le_add ha (ha'.trans (e.merger_one N))).trans ?_
    rw [add_comm (e.response N)]
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  have h₂ : f.response N + f.merger N ≤ (1+e.response N)*(1+f.response N) := by
    refine (add_le_add le_rfl (f.merger_one N)).trans ?_
    rw [add_comm (f.response N)]
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  have h₃ := mul_le_mul hda h₂ (add_nonneg hx' hy') hδ
  have h₄ := mul_le_mul hdb h₁ (add_nonneg a.x_nonneg a.y_nonneg) hδ
  have hxx := mul_le_mul ha hb b.x_nonneg hx
  have hxy := mul_le_mul ha hb' b.y_nonneg hx
  have hyx := mul_le_mul ha' hb b.x_nonneg hy
  have hyy := mul_le_mul ha' hb' b.y_nonneg hy
  apply abs_le.mpr
  constructor <;> linarith only [h₃,h₄,hxx,hxy,hyx,hyy]

/-- Relative form of (plex-exchange).  The factor determined by each
response will be bounded using singleton experiments. -/
theorem comparison {n B k : ℕ} {C p : ℝ}
    (he : e.Separated) (hf : f.Separated)
    (t : Tests (μ.prod ν) (a.H b) (a.W b) n B C p)
    (hC : 0 ≤ C) (hp : 0 < p) (hB : 0 < B) (hn : 3*k ≤ n)
    (hu : (weighted (μ.prod ν) (a.W b)).real t.safeᶜ ≤ δ) :
    |e.response N * f.merger N - e.merger N * f.response N| ≤
      (4*δ + (((C/p)/(1+C/p))^k + exp (-(k:ℝ)/4))) * ((1+e.response N)*(1+f.response N)) := by
  have h := t.bound hC hp hB hn (a.H_integrable b he hf) (a.W_measurable b)
    (a.W_integrable b he hf) (ae_of_all _ (a.H_le b))
  rw [a.H_integral b he hf,a.W_mass b he hf] at h
  have hm {E : Experiment} {X : Type} [MeasurableSpace X] {η : Measure X}
      (w : Bulk η E N δ) (hw : E.Separated) : w.x + w.y ≤ 1+E.response N := by
    obtain ⟨h₁,h₂,_⟩ := w.lost_mass hw
    rw [add_comm]
    exact add_le_add (h₂.trans (E.merger_one N)) h₁
  have hx := response_nonneg he N
  have hy := response_nonneg hf N
  have hW := mul_le_mul (hm a he) (hm b hf) (add_nonneg b.x_nonneg b.y_nonneg) (by positivity)
  have h₀ : 1 ≤ (1+e.response N)*(1+f.response N) :=
    one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have hu' := hu.trans (le_mul_of_one_le_right (measureReal_nonneg.trans hu) h₀)
  have he' := mul_le_mul_of_nonneg_left hW
    (by positivity : 0 ≤ ((C/p)/(1+C/p))^k + exp (-(k:ℝ)/4))
  have hcross := a.cross_loss b he hf
  have htri := abs_sub_abs_le_abs_sub
    (e.response N * f.merger N - e.merger N * f.response N) (a.x * b.y - a.y * b.x)
  linarith only [h,hcross,hu',he',htri]

end Bulk

open Trials

/-- The truncated bulk comparison at one pair of experiments.
The last argument bounds from below one third of the number of blocks. -/
def HasTrials (e f : Experiment) (N : ℝ≥0) (δ C p m : ℝ) : Prop :=
  ∃ (Ω Ω' : Type) (_ : MeasurableSpace Ω) (_ : MeasurableSpace Ω')
      (μ : Measure Ω) (ν : Measure Ω') (a : Bulk μ e N δ) (b : Bulk ν f N δ)
      (n B k : ℕ) (t : Tests (μ.prod ν) (a.H b) (a.W b) n B C p),
    0 < B ∧ 3*k ≤ n ∧ m ≤ k ∧ (weighted (μ.prod ν) (a.W b)).real t.safeᶜ ≤ δ

end Experiment

end Response

end
end KPZ
