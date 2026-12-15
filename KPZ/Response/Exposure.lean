module

public import KPZ.Response.Observed

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Marks Harris
open scoped ENNReal

namespace Exposure

variable {x : ℤ} {w : List Move} {a : Move} {D F : History → ℝ≥0∞}

private def Comparison (B : Box) (x : ℤ) (w : List Move) : Prop :=
  ∀ (t : ℝ≥0) ⦃D F : History → ℝ≥0∞⦄, Observed x w D → (∀ r, F r ≤ 1) → Increasing F →
    (∫⁻ r, remainder x w D F r ∂historyLaw B t) ≤
      (∫⁻ r, F r ∂historyLaw B t) * (∫⁻ r, D r ∂historyLaw B t)

private theorem at_split {B : Box} (ih : Comparison B (a.dest x) w)
    (h : Observed x (a::w) D) (hF : ∀ r, F r ≤ 1) (hf : Increasing F) (s t : ℝ≥0) :
    (∫⁻ p, ∫⁻ q, firstWeight x (remainder x (a::w) D F) (p,q) ∂historyLaw B t
      ∂historyLaw B s) ≤ (∫⁻ r, F r ∂historyLaw B (s+t)) *
        ∫⁻ p, ∫⁻ q, firstWeight x D (p,q) ∂historyLaw B t ∂historyLaw B s := by
  let f := fun p : History => ∫⁻ q, F (p++q) ∂historyLaw B t
  let g := fun p : History => ∫⁻ q, firstWeight x D (p,q) ∂historyLaw B t
  have hi : Increasing f := fun _ _ hp => lintegral_mono fun _ => hf (hp.append_right _)
  have hj : Decreasing g := fun _ _ hp => lintegral_mono fun q => h.prefix q hp
  have h₁ : ∀ p, f p ≤ 1 := fun p => lintegral_le_const (ae_of_all _ (fun _ => hF _))
  have h₂ : ∀ p, g p ≤ 1 := fun p => lintegral_le_const (ae_of_all _ (h.first_bound p))
  rw [← integral_append B s t]
  refine le_trans ?_ (negative_lintegral B s h₁ h₂ hi hj)
  apply lintegral_mono
  intro p
  dsimp only [f,g]
  simp_rw [first_remainder]
  by_cases hx : x ∈ p
  · simp [firstWeight,hx]
  simp only [firstWeight,hx,ite_false]
  exact ih t (h.next hx) (F := fun q => F (p++q)) (fun _ => hF _)
    (fun _ _ hp => hf (hp.append_left p))

private theorem comparison (B : Box) (x : ℤ) (w : List Move) : Comparison B x w := by
  induction w generalizing x with
  | nil =>
    intro t D F h hF hf
    simp only [remainder,unobserved]
    exact negative_lintegral B t hF h.bounded hf h.no_move
  | cons a w ih =>
    intro t D F h hF hf
    have h₀ (r : History) (hr : x ∉ r) : remainder x (a::w) D F r = 0 := by
      rw [remainder,h.zero r hr,mul_zero]
    by_cases hx : x ∈ B
    swap
    · rw [no_ring hx _ h₀]
      exact bot_le
    have h₁ : (∫⁻ r, F r ∂historyLaw B t) ≤ 1 := lintegral_le_const (ae_of_all _ hF)
    rw [first_ring hx t h₀,first_ring hx t h.zero,← lintegral_const_mul' _ _
      (h₁.trans_lt ENNReal.one_lt_top).ne]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have he : s.toNNReal + ((t:ℝ)-s).toNNReal = t := by
      rw [← Real.toNNReal_add hs.1.le (sub_nonneg.mpr hs.2),add_sub_cancel,Real.toNNReal_coe]
    have hh := at_split (ih (a.dest x)) h hF hf s.toNNReal ((t:ℝ)-s).toNNReal
    rwa [he] at hh

/-- The rings missed by an exposed path are stochastically dominated by
ordinary clocks, in the integrated form of Lemma (coalescence-expose). -/
theorem expose (B : Box) (t : ℝ≥0) (h : Observed x w D)
    (hF : ∀ r, F r ≤ 1) (hf : Increasing F) :
    (∫⁻ r, F (unobserved x w r) * D r ∂historyLaw B t) ≤
      (∫⁻ r, F r ∂historyLaw B t) * (∫⁻ r, D r ∂historyLaw B t) :=
  comparison B x w t h hF hf

end Exposure

end Response

end
end KPZ
