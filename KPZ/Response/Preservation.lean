module

public import KPZ.Response.Gain
public import KPZ.Equilibrium.Theorem

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section

namespace Response

open Equilibrium

def pinned (i : ℤ) (y : Profile) := (pin y i : ℝ)

@[simp] theorem pinned_zero (y : Profile) : pinned 0 y = 0 := by simp [pinned]

@[fun_prop] theorem measurable_pinned (i : ℤ) : Measurable (pinned i) :=
  ((continuous_coordinate i).comp continuous_pin).measurable

theorem stationary_gain {ω : Slice} (hω : Regular ω) (t : ℝ≥0) (i : ℤ) (y : Profile) :
    gain pinned t i (y,ω) = rise i y ω - speed*t := by
  simp only [gain,output,pinned,evolution_cast _ hω,rise,Int.cast_sub]
  ring

theorem stationary_anchor {ω : Slice} (hω : Regular ω) (t : ℝ≥0) (i : ℤ) (y : Profile) :
    anchor (output pinned t) i (y,ω) = pinned i (advance y ω) := by
  simp only [anchor,output,pinned,evolution_cast _ hω,advance,pin_gradient,Int.cast_sub]
  ring

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} {F F' : ℤ → Ω → ℝ} {G : ℤ → Ω' → ℝ}
  {R r : ℕ} {ε δ : ℝ} {π : ProbabilityMeasure Profile}

theorem PriceComparison.congr_left (h : PriceComparison μ F ν G R ε)
    (he : ∀ᵐ ω ∂μ, ∀ i, F i ω = F' i ω) : PriceComparison μ F' ν G R ε := by
  refine ⟨fun i => (h.left i).congr (he.mono fun _ hω => hω i),h.right,?_⟩
  intro I hi hI p
  have he' : pricedMax F I hI p =ᵐ[μ] pricedMax F' I hI p := by
    filter_upwards [he] with ω hω
    simp only [pricedMax,hω]
  rw [← integral_congr_ae he']
  exact h.close I hi hI p

theorem PriceComparison.stationary (h : PriceComparison (π : Measure Profile) pinned μ F R ε)
    (hπ : StationarySlopes π) (t : ℝ≥0) :
    PriceComparison ((π : Measure Profile).prod (clocks t))
      (Response.anchor (output pinned t)) μ F R ε := by
  apply (h.comp_left (hπ.stationary t)).congr_left
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (regular_ae t)] with p hp
  exact fun i => (stationary_anchor hp t i p.1).symm

theorem output_integrable (hF : ∀ i, Integrable (F i) μ) {t : ℝ≥0} {i : ℤ}
    (hg : Integrable (gain F t i) (μ.prod (clocks t))) :
    Integrable (output F t i) (μ.prod (clocks t)) := by
  have he : output F t i = gain F t i + F i ∘ Prod.fst := by
    funext p
    simp only [Pi.add_apply,gain,Function.comp_apply,sub_add_cancel]
  rw [he]
  exact hg.add ((hF i).comp_fst _)

theorem stationary_gain_integrable (hπ : StationarySlopes π) (t : ℝ≥0) (i : ℤ) :
    Integrable (gain pinned t i) ((π : Measure Profile).prod (clocks t)) := by
  apply ((hπ.growth_integrable i t).sub (integrable_const (speed*t))).congr
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (regular_ae t)] with p hp
  exact (stationary_gain hp t i p.1).symm

/-- The expected absolute error incurred by restricting the initial sites to distance `D`. -/
def InitialError (μ : Measure Ω) (F : ℤ → Ω → ℝ) (t : ℝ≥0) (r D : ℕ) (δ : ℝ) : Prop :=
  ∀ i ∈ window 0 r,
    (∫ p, |output F t i p - initialOutput F t D i p| ∂μ.prod (clocks t)) ≤ δ

variable [IsProbabilityMeasure μ]

/-- Equation (sr-inv) at a fixed time.  The comparison on the input window and the
initial-site errors control every priced maximum of the anchored output. -/
theorem PriceComparison.preserve (h : PriceComparison (π : Measure Profile) pinned μ F R ε)
    (hπ : StationarySlopes π) {t : ℝ≥0} {D : ℕ} (hR : r+D ≤ R)
    (hg : ∀ i, Integrable (gain F t i) (μ.prod (clocks t)))
    (he : InitialError μ F t r D δ)
    (he' : InitialError (π : Measure Profile) pinned t r D δ) :
    PriceComparison (μ.prod (clocks t)) (Response.anchor (output F t)) μ F r
      (3*ε + 4*(window 0 r).card*δ) := by
  have h₁ := priceComparison_of_error (fun i => output_integrable h.right (hg i))
    (initialOutput_integrable h.right t D) he
  have h₂ := priceComparison_of_error
    (fun i => output_integrable h.left (stationary_gain_integrable hπ t i))
    (initialOutput_integrable h.left t D) he'
  have ht := (h₁.trans ((h.initialOutput t hR).symm.trans h₂.symm)).anchor
  have hs := (h.stationary hπ t).mono (by omega : r ≤ R) le_rfl
  exact (ht.trans hs).mono le_rfl (by linarith)

end Response

end
end KPZ
