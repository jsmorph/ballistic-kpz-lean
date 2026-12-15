module

public import KPZ.Baseline.Middle
public import KPZ.Response.ShortGradients

@[expose] public section

namespace KPZ.Baseline

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Intervals Fields Comparison.Shape Comparison.Endpoint Comparison.Motion Avoidance

variable {t : ℝ≥0} {u A C D : ℝ} {x : ℤ} {k : ℕ}

theorem Anchor.bound (h : Anchor t x k) : (k:ℝ) ≤ 9*t+1 := by
  cases k with
  | zero => simp; positivity
  | succ l =>
    have h₁ := (shape_lower_y x (Nat.cast_nonneg (α:=ℝ) l)).trans
      (sub_nonneg.mp (mean_shape x l).1)
    have h₂ := (div_le_iff₀ speed_pos).mp (h₁.trans (h.2 _ (Nat.lt_succ_self l)).le)
    rw [Nat.cast_succ]
    linarith only [h₂,mul_le_mul_of_nonneg_left speed_le_nine t.coe_nonneg]

theorem large (h : Anchor t x k) (ht : 1 ≤ (t:ℝ)) (hu : 1 ≤ u)
    (hL : (t:ℝ) ≤ A*(u*√(t:ℝ))) :
    Except (clocks t) (6*residual u) (Close t x k (9*A+1) u) := by
  have he : Except (clocks t) (exp (-u)) fun ω => Response.flatLevel 0 ω ≤ branching 1*t+u := by
    simp only [Comparison.Endpoint.Except,not_le]
    exact Response.short_seed_tail t 0 u
  have hr : exp (-u) ≤ 6*residual u := by
    have hg : exp (-u) ≤ residual u := exp_monotone (by linarith : -u ≤ -u/24)
    linarith [residual_pos u]
  apply (he.mono hr).eventually
  filter_upwards [finite_depth t] with ω hω hw
  have hw' := (score0_le_seed (hω 0) x).trans hw
  have hb : branching 1 ≤ 9 := by unfold branching;linarith only [exp_one_lt_three]
  have hl := le_mul_of_one_le_right (zero_le_one.trans hu) (one_le_sqrt.mpr ht)
  exact abs_le.mpr ⟨by linarith only [score0_nonneg 0 x ω,h.bound,hu,hl,hL],
    by linarith only [hw',mul_le_mul_of_nonneg_right hb t.coe_nonneg,hl,hL,Nat.cast_nonneg (α:=ℝ) k]⟩

theorem Close.mono {ω : Slice} (h : Close t x k C u ω) (hu : 1 ≤ u) (hle : C ≤ D) :
    Close t x k D u ω :=
  h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle
    (zero_le_one.trans hu)) (sqrt_nonneg _))

theorem middle (hC : 0 ≤ C) (h₀ : 300 ≤ (t:ℝ)^(1/200:ℝ))
    (hs : Except (clocks t) (6*residual ((t:ℝ)^(1/200:ℝ)))
      (Close t x k C ((t:ℝ)^(1/200:ℝ))))
    (hb : ∀ u : ℝ, (t:ℝ)^(1/200:ℝ) ≤ u → u ≤ √(t:ℝ) →
      Except (clocks t) (6*residual u) fun ω => |score0 0 x ω - location t x| ≤ u*√(t:ℝ))
    (hu : (t:ℝ)^(1/200:ℝ) ≤ u) (hu' : u ≤ √(t:ℝ)) :
    Except (clocks t) (6*residual u) (Close t x k (C+2) u) := by
  obtain ⟨ω,hω,hω'⟩ := intersection hs (hb _ le_rfl (hu.trans hu')) h₀
  have h₁ := mul_le_mul_of_nonneg_right hu (sqrt_nonneg (t:ℝ))
  have h₂ := mul_le_mul_of_nonneg_left h₁ hC
  apply (hb _ hu hu').imp
  intro ξ hξ
  obtain ⟨ha,hb'⟩ := abs_le.mp hω
  obtain ⟨hc,hd⟩ := abs_le.mp hω'
  obtain ⟨he,hf⟩ := abs_le.mp hξ
  exact abs_le.mpr ⟨by linarith only [ha,hd,he,h₁,h₂],by linarith only [hb',hc,hf,h₁,h₂]⟩

end
end KPZ.Baseline
