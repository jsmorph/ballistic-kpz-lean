module

public import KPZ.Intrinsic.Tightness
public import KPZ.Intrinsic.Fixed

@[expose] public section

namespace KPZ.Intrinsic

open MeasureTheory Filter Set Topology Interpolation Intervals Fields Calibration
open KPZDirectedLandscape KPZDirectedLandscape.FieldProbability
open scoped ENNReal NNReal
noncomputable section

variable {W A : ℕ → ℝ} {p α C : ℝ} {K : Set R4up} {n : ℕ}

/-- Uniform compact suprema for every positive moment order, including the
finite initial segment on which the scales can be arbitrary. -/
theorem Scaled.supremum (hu : Scaled W A) (hc : Fields.CenteredTail) (hs : SuperlinearLoss)
    (hk : IsCompact K) (hp : 0 < p) :
    ∃ L : ℝ≥0∞, L ≠ ∞ ∧ ∀ n,
      (∫⁻ f, supPower K p f ∂(law n (W n) (A n) : Measure Passage)) ≤ L := by
  rcases K.eq_empty_or_nonempty with rfl|hne
  · exact ⟨0,ENNReal.zero_ne_top,by simp [supPower]⟩
  obtain ⟨α,ha,ha',h⟩ := hu.moments hc hs
  let q := max p (1 + 4/α)
  have hq : 1 ≤ q := le_max_of_le_right (le_add_of_nonneg_right (by positivity))
  have hq' : 4 < α*q := by
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (le_max_right p _) ha.le)
    rw [mul_add,mul_one,mul_div_cancel₀ _ ha.ne']
    linarith
  obtain ⟨B,hB,hb⟩ := (h q hq).sup_moment hq ha ha' hq' hk hne
  obtain ⟨N,hN⟩ := eventually_atTop.mp hb
  let m (n : ℕ) := ∫⁻ f, supPower K p f ∂(law n (W n) (A n) : Measure Passage)
  have hm : ∀ n, m n ≠ ∞ := fun n => supPower_finite _ _ _ hk hp
  refine ⟨(1+B) + ∑ j ∈ Finset.range N, m j, ENNReal.add_ne_top.mpr
    ⟨by finiteness, ENNReal.sum_ne_top.mpr (fun j _ => hm j)⟩,?_⟩
  intro n
  rcases lt_or_ge n N with hn|hn
  · exact le_add_left (Finset.single_le_sum (f := m) (fun _ _ => bot_le) (Finset.mem_range.mpr hn))
  exact le_add_right (supPower_moment_le hp (le_max_left p _) _ (hN n hn))

theorem Scaled.limit_supremum (hu : Scaled W A) (hc : Fields.CenteredTail)
    (hs : SuperlinearLoss) (hk : IsCompact K) (hp : 0 < p)
    {k : ℕ → ℕ} {ν : FieldLaw}
    (hν : Tendsto (fun j => law (k j) (W (k j)) (A (k j))) atTop (𝓝 ν)) :
    (∫⁻ f, supPower K p f ∂(ν : Measure Passage)) ≠ ∞ := by
  obtain ⟨L,hL,h⟩ := hu.supremum hc hs hk hp
  exact ne_top_of_le_ne_top hL (supPower_limit hk hp hν (.of_forall fun i => h (k i)))

end
end KPZ.Intrinsic
