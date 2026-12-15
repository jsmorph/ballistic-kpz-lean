module

public import KPZ.SelectedPaths.Arms.Columns

@[expose] public section

namespace KPZ.SelectedPaths.Arms

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Penalty Road Local Junction Hull Lower Sharp

noncomputable section

open Panels

open Tests

variable {g : Grid} {C : ℕ → Setup} {n : ℕ → ℕ} {w : ℕ → ℝ} {ζ : ℝ}

theorem passable_mul (h : Abrupt g C n w) {i m : ℕ} (hm : 0 < m) {c : Setup}
    (hfr : c.f = (C i).f.mul m) : Passable g c := by
  have hs : slope g c = slope g (C i) := by
    simp only [slope,hfr,Frame.mul,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
    have := (C i).layers
    field_simp
  rw [Passable,hs]
  exact passable (by simpa using h.interior i (δ := 0) le_rfl (by norm_num))

theorem indexed (h : Abrupt g C n w) (he : Estimates g C)
    (hζ : 0 < ζ) (M₀ K A : ℝ) :
    ∃ k d : ℕ, M₀ < (2:ℝ)^k ∧
      ∀ᶠ m : ℕ in atTop, ∀ᶠ i : ℕ in atTop, ∀ c : Setup,
        c.f = (C i).f.mul m → c.Λ = (C i).Λ → (C i).β ≤ A*c.β →
        ∀ {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]
          (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : ι → Ω → ℝ),
          (∀ l, Integrable (Y l) μ) → (∑ l, (∫ ω, |Y l ω| ∂μ) ≤ K) →
          ∃ j < d, let a := (2:ℝ)^(k+j)
                   (∀ b r : ℤ, (∫ ξ, max (-a) (min (crossing c b r ξ) a) ∂law g c.Λ) ≤ ζ) ∧
                   a * ∑ l, μ.real {ω | a < Y l ω} ≤ ζ := by
  obtain ⟨k,d,hk,hd⟩ := clip h he hζ M₀ K A
  refine ⟨k,d,hk,?_⟩
  filter_upwards [hd,eventually_gt_atTop 0] with m hm hm'
  filter_upwards [hm,h.second_frame] with i hi hf c hfr hΛ hb ι _ Ω _ μ _ Y hy hK
  obtain ⟨j,hj,h₁,h₂⟩ := hi c hfr hΛ hb μ Y hy hK
  refine ⟨j,hj,fun b r => ?_,h₂⟩
  exact (clip_integral (hf m hm' c hΛ hfr) (passable_mul h hm' hfr) b r
    (by positivity : 0 ≤ (2:ℝ)^(k+j))).2.le.trans h₁

end
end KPZ.SelectedPaths.Arms
