module

public import KPZ.Response.Radius
public import KPZ.Response.WindowSup

@[expose] public section

namespace KPZ.ResponseTilt

open Response Equilibrium MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

variable {V t : ℝ≥0} {ω : Slice} {u p : ℝ} {x : Heights} {i : ℤ} {R : ℕ}

def reach (ω : Slice) := ⨆ B, depth (reverse ω B) 0

@[fun_prop] theorem measurable_reach : Measurable reach :=
  Measurable.iSup fun B => (show Measurable (fun r => depth r 0) from
    .of_discrete).comp ((measurable_pi_apply B).comp (reverse_clocks 0).measurable)

private theorem bounded (h : Regular ω) :
    BddAbove (Set.range fun B => depth (reverse ω B) 0) := by
  obtain ⟨n,hn⟩ := h.2 0
  exact ⟨n,by rintro _ ⟨B,rfl⟩; exact hn B⟩

theorem le_reach (h : Regular ω) (B : Box) : depth (reverse ω B) 0 ≤ reach ω :=
  le_ciSup (bounded h) B

theorem reach_exp (t : ℝ≥0) (hu : 0 ≤ u) :
    Integrable (fun ω => exp (u * reach ω)) (clocks t) := by
  refine ⟨(by fun_prop : Measurable _).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp only [norm_of_nonneg (exp_pos _).le]
  apply lt_of_le_of_lt _ ((depthExp_bound t 0 hu).trans_lt ENNReal.ofReal_lt_top)
  rw [← (reverse_clocks t).lintegral_comp (depthExp_measurable 0 u)]
  apply lintegral_mono_ae
  filter_upwards [regular_ae t] with ω h
  obtain ⟨B,hB⟩ := Nat.sSup_mem (Set.range_nonempty _) (bounded h)
  change depth (reverse ω B) 0 = reach ω at hB
  rw [← hB]
  exact le_iSup (fun A => ENNReal.ofReal (exp (u * depth (reverse ω A) 0))) B

end
end KPZ.ResponseTilt
