module

public import KPZ.Superlinear.Connections
public import KPZ.Fields.Scales

@[expose] public section

namespace KPZ

open Fields Fields.Contact PressureBlocks.Dyad
noncomputable section

namespace Superlinear

theorem setup_gaps : ∃ α : ℝ, Nonempty (Setup α) ∧ BoundedGaps (Touch α) := by
  obtain ⟨a,K,ha,ha',_,h⟩ := Fields.envelope_bound
  refine ⟨a/2,setup quarter_loss (half_pos ha) (by linarith),gaps (K := K) (half_pos ha) ?_⟩
  rwa [add_halves]

end Superlinear

/-- Lower bound in (cr-growth), §18.  The tilt allows the endpoint
to be chosen in the vertical strip where the saving occurs. -/
theorem Fields.superlinear_loss : SuperlinearLoss := by
  by_contra hf
  obtain ⟨α,⟨A⟩,hs⟩ := Superlinear.setup_gaps
  obtain ⟨F⟩ := Superlinear.linear_of_failure A hs
    (fun x hx hx' => loss_pos hx.ne' (by rwa [abs_of_pos hx])) hf
  exact F.impossible

end
end KPZ
