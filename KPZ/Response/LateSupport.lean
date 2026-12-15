module

public import KPZ.Response.LatePrefix

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals Calibration Fields Diameter

namespace Late

open Exposure Meeting

open Coordinates Annulus Band Comparison.Endpoint

def dates (n N : ℝ≥0) (a : ℝ) : Set ℝ :=
  {0,(n:ℝ),(N:ℝ)/3,(pivot N:ℝ),(N:ℝ)/2,a,(N:ℝ)}

theorem dates_countable (n N : ℝ≥0) (a : ℝ) : (dates n N a).Countable := by
  unfold dates
  exact (Set.countable_singleton _).insert _ |>.insert _ |>.insert _ |>.insert _ |>.insert _ |>.insert _

/-- The countable set of cuts may include a prescribed readout time.
The exceptional event in the bound below is independent of that time. -/
def Quiet (n N : ℝ≥0) (R : ℕ) (L : ℝ) (y : Input) :=
  ∀ a ∈ Set.Ioc ((N:ℝ)/2) N, Sampled (cuts (dates n N a)) y →
    ∀ ⦃e : Experiment⦄ ⦃g : ℝ⦄, e.Admissible R g → ∀ x, ¬e.Near x (split N a y) L

variable {n N : ℝ≥0} {R : ℕ} {H E L D A p q r : ℝ}

def fixed (n N : ℝ≥0) : Set ℝ := {0,(n:ℝ),(N:ℝ)}

theorem quiet (hn : 1 ≤ n) (ht : (n:ℝ) ≤ N/3) (hH : (R:ℝ) + D*spatialWidth n ≤ H)
    (hD : 0 ≤ D) (hl : L ≤ beta n) (hA : 4*E+L ≤ A)
    (hb : process.real {ξ | ¬Both N A ξ} ≤ p) (hw : (clocks n).real {ω | ¬Window n H E ω} ≤ q)
    (hm : Except law r (Global (cuts (fixed n N)) N R D)) :
    Except law (p+q+r) (Quiet n N R L) := by
  have hN : n ≤ N := NNReal.coe_le_coe.mp (by linarith [N.coe_nonneg])
  have h₁ := (timeline_law.measureReal_preimage (both_measurable N A).compl.nullMeasurableSet).trans_le hb
  have h₂ := read_law 0 n
  rw [show Intervals.duration 0 n = n by rw [← NNReal.coe_inj,Comparison.Endpoint.span n.coe_nonneg,
    sub_zero]] at h₂
  have hw' := (h₂.measureReal_preimage (window_measurable n H E).compl.nullMeasurableSet).trans_le hw
  refine measureReal_mono ?_ |>.trans ((measureReal_union_le _ _).trans (add_le_add
    ((measureReal_union_le _ _).trans (add_le_add h₁ hw')) hm))
  intro y hy
  by_contra h
  simp only [Set.mem_union,Set.mem_preimage,Set.mem_compl_iff,Set.mem_ofPred_eq,not_or,not_not] at h
  apply hy
  intro a ha hs e g he x
  have hh : dates n N a ⊆ cuts (dates n N a) := subset_cuts _
  have hh' : fixed n N ⊆ cuts (fixed n N) := subset_cuts _
  have hE := entry hs (hh (by simp [dates])) (hh (by simp [dates])) (hh (by simp [dates]))
    hn hN hH hD h.1.2 h.2 (hh' (by simp [fixed])) (hh' (by simp [fixed]))
  exact hE.no_late (hh (by simp [dates])) (hh (by simp [dates])) (hh (by simp [dates]))
    (hh (by simp [dates])) ht ha.1.le ha.2 hl hA h.1.1 he

end Late

end Response

end
end KPZ
