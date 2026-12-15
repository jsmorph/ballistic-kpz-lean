module

public import KPZ.Response.LateTheorem
public import KPZ.Intrinsic.Meeting

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals Calibration Fields Diameter

namespace Late

open Exposure Meeting

open Experiment

/-- The second estimate of (enc-late) via the rightmost free optimizer. -/
theorem merger_mass {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ b d C : ℝ, 0 < b ∧ 0 < d ∧ 0 < C ∧
      ∀ᶠ n : ℝ≥0 in atTop, ∀ a ≤ b, ∀ (e : Experiment) (g : ℝ), 0 < g →
        e.Admissible ⌊(n:ℝ)^a*spatialWidth n⌋₊ g →
        |(weightMass (n^(1+ζ)) e.Y).toReal - 1| ≤ C*(n:ℝ)^(-d) := by
  obtain ⟨b,d,C,hb,hd,hC,h⟩ := common_endpoints hζ
  refine ⟨b,d,C,hb,hd,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with n hn hn₁ a ha e g hg he
  have ht : 1 ≤ (n:ℝ) := by exact_mod_cast hn₁
  have hr := Nat.floor_mono (mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le ht ha)
    (spatialWidth_pos (zero_lt_one.trans_le hn₁)).le)
  have hs : window 0 ⌊(n:ℝ)^a*spatialWidth n⌋₊ ⊆ window 0 ⌊(n:ℝ)^b*spatialWidth n⌋₊ :=
    fun _ hi => mem_window.mpr ((mem_window.mp hi).trans hr)
  let N := n^(1+ζ)
  have he' : e.Admissible ⌊(n:ℝ)^b*spatialWidth n⌋₊ g :=
    ⟨hs he.1,fun i hi => ⟨hs (he.2 i hi).1,(he.2 i hi).2⟩⟩
  have hm : 0 ≤ e.merger N := measureReal_nonneg
  rw [merger_sum (he.separated hg),ENNReal.toReal_ofReal hm,abs_of_nonpos
    (sub_nonpos.mpr (e.merger_one N))]
  linarith only [merger_lower he' hn]

end Late

end Response

end
end KPZ
