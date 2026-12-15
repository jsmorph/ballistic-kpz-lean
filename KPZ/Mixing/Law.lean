module

public import KPZ.Mixing.MeanTest
public import KPZ.Mixing.Rates
public import KPZ.Profiles.Increment
public import KPZ.Profiles.Width
public import KPZ.Profiles.Supremum

@[expose] public section

namespace KPZ.Mixing

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Equilibrium Profiles Real
open KPZDirectedLandscape KPZDirectedLandscape.FieldProbability
open scoped Intrinsic

def gap (a b : ℝ) (f : Line) := f b - f a

@[fun_prop] theorem continuous_gap (a b : ℝ) : Continuous (gap a b) :=
  (continuous_eval_const _).sub (continuous_eval_const _)

@[fun_prop] theorem measurable_gap (a b : ℝ) : Measurable (gap a b) :=
  (continuous_gap a b).measurable

def size (σ : LineLaw) (t : ℝ) := ∫ f, |f t| ∂(σ : Measure Line)

def second (σ : LineLaw) (t : ℝ) := ∫ f, f t ^ 2 ∂(σ : Measure Line)

structure RegularLaw (σ : LineLaw) : Prop where
  pin : ∀ᵐ f ∂(σ : Measure Line), f 0 = 0
  shift : ∀ a, MeasurePreserving (recenter a) (σ : Measure Line) σ
  mean : ∀ t, (∫ f, f t ∂(σ : Measure Line)) = 0
  moment : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t →
    0 < size σ t ∧ Response.NormBound (σ : Measure Line) (fun f => f t) 8 (C*size σ t)

variable {ρ : ProbabilityMeasure Profile} {κ : ℕ → ℕ} {A W : Curve} {σ : LineLaw} {ν : FieldLaw}
  {t a b : ℝ}

theorem regular (hρ : StationarySlopes ρ) (hl : Converges ρ κ A W σ ν) :
    RegularLaw σ := by
  obtain ⟨c,hc,hc₀⟩ := lower_limit hρ Fields.beta_upper_growth
  obtain ⟨B,hB,h⟩ := upper hρ (by norm_num : (1:ℝ≥0∞) ≤ 8) (by norm_num)
  refine ⟨pinned hρ hl,increments hρ hl,fun t => (centered hρ hl t).2,
    B/c,by positivity,fun t ht => ?_⟩
  obtain ⟨τ,rfl⟩ := hl.width_surj ht
  have ha := hl.height_pos τ
  have hb : c*A τ ≤ size σ (W τ) := hc₀ hl τ
  refine ⟨(mul_pos hc ha).trans_le hb,?_⟩
  have he : B*A τ ≤ B/c * size σ (W τ) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hc]
    linarith only [mul_le_mul_of_nonneg_left hb hB.le]
  apply ((h hl τ).mono he).mono_ae (continuous_eval_const _).aestronglyMeasurable
  exact ae_of_all _ fun f => (le_maximum f (le_of_eq (abs_of_pos ht))).trans (le_abs_self _)

namespace RegularLaw

variable (h : RegularLaw σ)
include h

theorem positive (ht : 0 < t) : 0 < size σ t := h.moment.choose_spec.2 t ht |>.1

theorem gap_law (a b : ℝ) {g : ℝ → ℝ} (hg : Measurable g) :
    (∫ f, g (gap a b f) ∂(σ : Measure Line)) = ∫ f, g (f (b-a)) ∂(σ : Measure Line) := by
  rw [← integral_preserving (h.shift a) (f := fun f => g (f (b-a)))
    (hg.comp (continuous_eval_const (b-a)).measurable)]
  simp [recenter,gap]

theorem moments :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, a < b →
      Response.NormBound (σ : Measure Line) (gap a b) 8 (C*size σ (b-a)) := by
  obtain ⟨C,hC,hc⟩ := h.moment
  refine ⟨C,hC,fun a b hab => ?_⟩
  apply ((hc _ (sub_pos.mpr hab)).2.comp (h.shift a)).congr
  exact ae_of_all _ fun f => by simp [recenter,gap]

theorem mem_gap (a b : ℝ) : MemLp (gap a b) 8 (σ : Measure Line) := by
  obtain ⟨_,_,hm⟩ := h.moments
  rcases lt_trichotomy a b with hab|rfl|hab
  · exact (hm _ _ hab).finite
  · simp [show gap a a = 0 by ext; simp [gap]]
  have he : gap a b = -gap b a := by ext; simp [gap]
  rw [he]
  exact (hm _ _ hab).finite.neg

theorem mem (t : ℝ) : MemLp (fun f => f t) 8 (σ : Measure Line) := by
  apply (h.mem_gap 0 t).ae_eq
  exact h.pin.mono fun f hf => by simp [gap,hf]

theorem gap_sq (a b : ℝ) : Integrable (fun f => gap a b f ^ 2) (σ : Measure Line) :=
  ((h.mem_gap a b).mono_exponent (by norm_num : (2:ℝ≥0∞) ≤ 8)).integrable_sq

theorem gap_second (a b : ℝ) :
    (∫ f, gap a b f ^ 2 ∂(σ : Measure Line)) = second σ (b-a) :=
  h.gap_law a b (g := fun x => x^2) (by fun_prop)

theorem mean_gap (a b : ℝ) : (∫ f, gap a b f ∂(σ : Measure Line)) = 0 :=
  (h.gap_law a b measurable_id).trans (h.mean _)


theorem size_sq (t : ℝ) : size σ t ^ 2 ≤ second σ t := by
  have h₁ := ((h.mem t).mono_exponent (by norm_num : (2:ℝ≥0∞) ≤ 8)).abs
  have h₃ := (ProbabilityTheory.variance_nonneg _ _).trans_eq
    (ProbabilityTheory.variance_eq_sub h₁)
  simp only [Pi.pow_apply,Pi.abs_apply,sq_abs] at h₃
  exact sub_nonneg.mp h₃

theorem second_pos (ht : 0 < t) : 0 < second σ t :=
  (sq_pos_of_pos (h.positive ht)).trans_le (h.size_sq t)

theorem second_zero : second σ 0 = 0 :=
  (integral_congr_ae (g := fun _ => (0:ℝ))
    (h.pin.mono fun f hf => by simp [hf])).trans (by simp)

theorem second_neg (t : ℝ) : second σ (-t) = second σ t := by
  have hh := h.gap_second t 0
  rw [zero_sub] at hh
  rw [← hh,← sub_zero t,← h.gap_second 0 t]
  simp only [sub_zero,gap,sub_sq]
  exact integral_congr_ae (ae_of_all _ fun f => by ring)

end RegularLaw

end
end KPZ.Mixing
