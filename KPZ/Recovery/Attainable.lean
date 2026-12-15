module

public import KPZ.Recovery.Optimizer
public import KPZ.Recovery.Separation
public import KPZ.Later.Intervals

@[expose] public section

namespace KPZ.Recovery

open MeasureTheory Set Filter Topology Penalty Road Local Junction Hull Panels
open scoped Classical
noncomputable section

variable {U : Ultrafilter ℕ} {C : ℕ → Setup} {J P T : ℕ}
  {κ K D h L ε η u : ℝ} {c : Setup} {ω : Inputs}

variable {v : ℕ → ℝ}

theorem optimal_price (hs : Spacing J P) (hκ : 0 < κ)
    (hK : Supports (U:Filter ℕ) C P κ K) (h₀ : (0,0) ∈ attainable (U:Filter ℕ) C P)
    (hd : ∀ᶠ n in (U:Filter ℕ), Feasible C v D n) (hu : Tendsto v (U:Filter ℕ) (𝓝 u))
    (hi : Realize.Interior (U:Filter ℕ) C P u) :
    (u,D) ∈ attainable (U:Filter ℕ) C P := by
  apply from_supports hi
  intro a b hab
  apply le_of_forall_pos_le_add
  intro ε hε
  apply le_of_tendsto (((tendsto_const_nhds (x := a)).mul hu).sub_const D)
  filter_upwards [support_at hs hκ hK h₀ hd hab (show 0 < ε/3 by positivity)] with n hn
  exact hn.trans_eq (by ring)

theorem periods_price {B : ℕ → Setup} (hp : Later.Periods (U:Filter ℕ) C B)
    (hs : Spacing J P) (hκ : 0 < κ) (hK : Supports (U:Filter ℕ) C P κ K)
    (hd : ∀ᶠ n in (U:Filter ℕ), Feasible C v D n) (hu : Tendsto v (U:Filter ℕ) (𝓝 u))
    (hi : Realize.Interior (U:Filter ℕ) C P u) :
    (u,D) ∈ attainable (U:Filter ℕ) C P :=
  optimal_price hs hκ hK (hp.trace hs hκ hK).2 hd hu hi

end
end KPZ.Recovery
