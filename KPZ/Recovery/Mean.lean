module

public import KPZ.Recovery.Boundary

@[expose] public section

namespace KPZ.Recovery

open MeasureTheory Set Filter Penalty Road Local Junction Tests Realize
open scoped Classical
noncomputable section

open Sharp.Output

namespace Link.Fits

variable {c : Setup} {l : Link c} {f : Frame} {ω η : Inputs} {t i k x : ℤ}
  (h : l.Fits f)

include h

theorem debit (ω : Inputs) :
    h.rule.chargeAt c.Λ l.cut f.layers ω / c.β +
      h.boundary (Road.shift f.period ω)-h.boundary ω ≤ l.cost ω := by
  have hx := (matched_cost (l.path_walk ω) (l.matches_path ω)).2
  have hh := h.area_identity ω
  have ho : overhead c.Λ (c.node l.P (finish l.T l.j) ω) =
      overhead c.Λ (c.node l.P 0 (Road.shift f.period ω)) := by
    rw [h.node_shift,Sharp.shift_overhead]
  have he : c.nodeValue l.P (finish l.T l.j) ω =
      c.nodeValue l.P 0 (Road.shift f.period ω) := by
    rw [h.period,origin,block_one,← c.nodeValue_translate,zero_add]
  apply le_trans _ (l.cheap ω).2
  change _ ≤ c.cost (c.junction l.P 0 ω) (c.junction l.P (finish l.T l.j) ω)
    (walkPay c.Λ ω.1 (c.node l.P 0 ω) (l.path ω))
  rw [ho] at hx
  simp only [boundary,Setup.cost,Setup.corrected,Setup.junction,he]
  rw [← mul_le_mul_iff_left₀ c.positive]
  simp only [add_mul,sub_mul,div_mul_cancel₀ _ c.positive.ne']
  linarith only [hx,hh]

theorem mean_le : h.rule.mean c.Λ ≤ c.β*(∫ ω, l.cost ω ∂inputs c.Λ) := by
  have hb := h.boundary_regular
  have hs := shift_law c.Λ f.period
  have hi := (h.rule.charge_regular c.Λ l.cut f.layers).2.div_const c.β
  have hj : Integrable (fun ω => h.boundary (Road.shift f.period ω)) (inputs c.Λ) :=
    hs.integrable_comp_of_integrable hb.int
  have hu := integral_mono ((hi.add hj).sub' hb.int) l.regular.int (h.debit)
  rw [integral_sub (hi.add hj) hb.int,integral_add' hi hj,integral_div,
    h.rule.integral_period,integral_preserving hs hb.meas,add_sub_cancel_right] at hu
  exact (div_le_iff₀' c.positive).mp hu

end Link.Fits

end
end KPZ.Recovery
