module

public import KPZ.EnvelopeMarks.Select
public import KPZ.SlabGraph.Moments

@[expose] public section

namespace KPZ.EnvelopeMarks

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Barrier Centered
noncomputable section

variable {t s : ℝ≥0} {x y : ℤ} {n : ℕ} {ξ q p δ L u a : ℝ}

open Fields.Contact Comparison.Endpoint

variable {α b C H K : ℝ}

def Mean (α : ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℝ≥0, 1 ≤ t → ∀ x : ℤ, |(x:ℝ)| ≤ t →
    B t x ≤ C*(realScale α t + t*loss ((x:ℝ)/t))

def Moments (α ξ b q : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ≥0, 1 ≤ t → ∀ x : ℤ, |(x:ℝ)| ≤ b*t → ∀ p : ℝ, 2 ≤ p →
    Response.NormBound (clocks t) (fun ω => Q0 t 0 x ω-B t x)
      (ENNReal.ofReal p) (K*p^q*realScale α t*(1+B t x/realScale α t)^ξ)

/-- The same mark works for all pairs from the translated bin. -/
def Marks (α ξ b q : ℝ) : Prop :=
  ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ t : ℝ≥0, 1 ≤ t → ∀ z : ℤ,
    ∃ Y : Slice → ℝ, Measurable Y ∧ (∀ ω, 1 ≤ Y ω) ∧
      (∀ v : ℝ, (clocks t).real {ω | v < Y ω} ≤ C*exp (-c*v)) ∧
      ∀ ω, ∀ x y : ℤ, |(x:ℝ)-z| ≤ (⌈realSpan α t⌉₊:ℝ) → |(y:ℝ)-x| ≤ b*t →
        c*B t (y-x)-realScale α t*Y ω ≤ Q0 t x y ω ∧
        |Q0 t x y ω-B t (y-x)| ≤
          C*realScale α t*(1+B t (y-x)/realScale α t)^ξ*
            (Y ω+log (2+B t (y-x)/realScale α t))^q

theorem Rates.mean (h : Rates α ξ) : Mean α := by
  obtain ⟨R⟩ := regime_exists
  obtain ⟨C,hC,hc⟩ := R.mean_shape
  obtain ⟨T,hT⟩ := eventually_atTop.mp hc
  let K := max (2*C) (speed*T)
  have hK : 1 ≤ K := le_trans (by linarith : 1 ≤ 2*C) (le_max_left _ _)
  refine ⟨K,hK,?_⟩
  intro t ht x hx
  have ha := h.allowed ht
  have hl : 0 ≤ t*loss ((x:ℝ)/t) :=
    mul_nonneg t.coe_nonneg (loss_nonneg (by rwa [abs_div,abs_of_pos ha.time,div_le_one ha.time]))
  have hv : 1 ≤ realScale α t+t*loss ((x:ℝ)/t) := le_add_of_le_of_nonneg ha.one hl
  rcases le_total T t with he|he
  · apply (hT t he t le_rfl (by linarith [t.coe_nonneg]) _ hx).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (show 2*C ≤ K from le_max_left _ _)
      (zero_le_one.trans hv))
    linarith only [mul_le_mul_of_nonneg_left ha.lower (zero_le_one.trans hC),
      mul_nonneg (zero_le_one.trans hC) hl]
  exact (B_upper t x).trans ((mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr he) speed_pos.le).trans
    ((le_max_right _ _).trans (le_mul_of_one_le_right (zero_le_one.trans hK) hv)))

theorem moments (h : Rates α ξ) (hK : 1 ≤ K) (hp : 1 ≤ p) (hH : 1 ≤ H)
    (hw : ∀ t : ℝ≥0, 1 ≤ t → ∀ u : ℝ, 1 ≤ u → ∀ z : ℤ,
      Except (clocks t) (H*exp (-u)) (Witness α ξ b t C K p u z))
    (hp' : p ≤ q) : Moments α ξ b q := by
  have h₀ := zero_lt_one.trans_le hH
  have hm := SlabGraph.momentFactor_pos hp h₀
  refine ⟨SlabGraph.momentFactor p H*K,by positivity,?_⟩
  intro t ht x hx m hm'
  have hv := zero_lt_one.trans_le (scale_le h ht x)
  have hf : Measurable (fun ω => Q0 t 0 x ω-B t x) := (measurable_Q0 _ _ _).sub_const _
  have hu (u : ℝ) (hu : 1 ≤ u) :
      (clocks t).real {ω | K*weight α ξ t x*u^p < |Q0 t 0 x ω-B t x|} ≤ H*exp (-u) := by
    have he := (hw t ht u hu x).imp fun _ he => he.2 hx
    simpa only [Comparison.Endpoint.Except,not_le,mul_right_comm K] using he
  have hm₁ : 1 ≤ m := by linarith
  have he := SlabGraph.norm_tail h₀ hp (by positivity) hf hu
    (ENNReal.one_le_ofReal.mpr hm₁) ENNReal.ofReal_ne_top
  apply he.mono
  rw [ENNReal.toReal_ofReal (zero_le_one.trans hm₁)]
  apply le_trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hm₁ hp') (by positivity))
  exact le_of_eq (by unfold weight relative;ring)

end
end KPZ.EnvelopeMarks
