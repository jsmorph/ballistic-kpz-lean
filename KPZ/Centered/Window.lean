module

public import KPZ.Centered.Initial
public import KPZ.Fields.Scales

@[expose] public section

namespace KPZ.Centered

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields PressureBlocks.Dyad

theorem regime_exists : Nonempty Regime := by
  obtain ⟨α,K,hα,hα',hK,h⟩ := envelope_bound
  obtain ⟨A⟩ := setup quarter_loss hα hα'.le
  exact ⟨⟨α,A,K,hK,h,angular_contraction⟩⟩

theorem window_tail : WindowTail := by
  obtain ⟨R⟩ := regime_exists
  exact R.central_window beta_growth

end
end KPZ.Centered
