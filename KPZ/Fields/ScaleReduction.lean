module

public import KPZ.ShapeSeparation
public import KPZ.Fields.PriceGrowth
public import KPZ.RoadUpper.Theorem
public import KPZ.Turns.Theorem

@[expose] public section

namespace KPZ.Fields

open Filter Calibration Separation Contact
noncomputable section

/-- The remaining road inequality in the proof of scale growth. -/
theorem scales_of_lower
    (hl : ∀ a : PriceScales, ∀ α : ℝ, 0 < α → α < 1/2 → Contact.RoadLower a α) :
    BetaGrowth ∧ AngularContraction ∧
      ∃ α K : ℝ, 0 < α ∧ α < 1/2 ∧ 1 ≤ K ∧
        ∀ᶠ i : ℕ in atTop, amplitude α i ≤ K*beta (2^i) := by
  obtain ⟨g,hi⟩ := Sharp.improvement
  exact from_roads g.params hi (Recovery.two_periods g.params)
    (fun _ h h' => PressureBlocks.mean_bound quarter_loss h (by linarith))
    (fun _ h h' => KPZ.Turns.turns quarter_loss h h'.le)
    (KPZ.RoadUpper.road_upper g.params quarter_loss) (fun a _ _ => hl a)

end
end KPZ.Fields
