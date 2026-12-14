module

public import KPZ.Equilibrium.Feller

@[expose] public section

namespace KPZ.Equilibrium

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

abbrev Test := BoundedContinuousFunction Profile ℝ

def LocalOn (B : Box) (F : Test) := ∀ y z : Profile, (∀ i ∈ B, y i = z i) → F y = F z

def affected (B : Box) := ⋃ i ∈ B, rings i ∪ rings (i-1)

theorem measurable_affected (B : Box) : MeasurableSet (affected B) :=
  MeasurableSet.biUnion B.countable_toSet fun _ _ => (measurable_rings _).union (measurable_rings _)

theorem affected_prob (B : Box) (t : ℝ≥0) :
    (clocks t).real (affected B) ≤ B.card * (2 * (t : ℝ)) := by
  apply (measureReal_biUnion_finset_le _ _).trans
  calc
    _ ≤ ∑ _ ∈ B, 2 * (t : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [two_mul]
      exact (measureReal_union_le _ _).trans (add_le_add (ring_prob t i) (ring_prob t (i-1)))
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

theorem advance_outside {ω : Slice} (hc : Consistent ω) (hω : Regular ω) {B : Box}
    (h : ω ∉ affected B) (y : Profile) (i : ℤ) (hi : i ∈ B) : advance y ω i = y i := by
  have hm : ω ∉ rings i ∪ rings (i-1) :=
    fun he => h (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hi,he⟩⟩)
  rw [advance,gradient,flow_miss hc hω (show ω ∉ rings i from fun he => hm (Or.inl he)),
    flow_miss hc hω (show ω ∉ rings (i-1) from fun he => hm (Or.inr he))]
  exact congrFun (gradient_pin y) i

def observe (F : Test) (s : ℝ≥0) := ∫ y, F y ∂flatLaw s

theorem observe_bound (F : Test) (s : ℝ≥0) : ‖observe F s‖ ≤ ‖F‖ := by
  simpa [observe,probReal_univ] using
    (norm_integral_le_of_norm_le_const (μ := flatLaw s) (f := F)
      (Eventually.of_forall F.norm_coe_le_norm))

theorem observe_diff (F : Test) (s t : ℝ≥0) : ‖observe F s - observe F t‖ ≤ 2 * ‖F‖ := by
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (observe_bound F s) (observe_bound F t))

theorem LocalOn.integral_change {B : Box} {F : Test} (h : LocalOn B F)
    (μ : Measure Profile) [IsProbabilityMeasure μ] (t : ℝ≥0) :
    ‖∫ p, F (advance p.1 p.2) - F p.1 ∂μ.prod (clocks t)‖ ≤
      2 * ‖F‖ * (B.card * (2 * (t : ℝ))) := by
  let E : Set (Profile × Slice) := Prod.snd ⁻¹' affected B
  have hE : MeasurableSet E := (measurable_affected _).preimage measurable_snd
  have he : (μ.prod (clocks t)).real E = (clocks t).real (affected B) :=
    (measurePreserving_snd (μ := μ) (ν := clocks t)).measureReal_preimage
      (measurable_affected B).nullMeasurableSet
  have hc : 0 ≤ 2 * ‖F‖ := by positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left (he.le.trans (affected_prob B t)) hc)
  rw [mul_comm (2 * ‖F‖),← smul_eq_mul,← setIntegral_const,← integral_indicator hE]
  apply norm_integral_le_of_norm_le ((integrable_const _).indicator hE)
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (regular_ae t),
    Measure.quasiMeasurePreserving_snd.ae (clocks_consistent t)] with p hω home
  by_cases hm : p ∈ E
  · rw [Set.indicator_of_mem hm,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (F.norm_coe_le_norm _) (F.norm_coe_le_norm _))
  have heq := h (advance p.1 p.2) p.1 (advance_outside home hω (B := B) hm p.1)
  rw [Set.indicator_of_notMem hm,heq,sub_self,norm_zero]

theorem LocalOn.observe_change {B : Box} {F : Test} (h : LocalOn B F) (s t : ℝ≥0) :
    ‖observe F (s+t) - observe F s‖ ≤ 2 * ‖F‖ * (B.card * (2 * (t : ℝ))) := by
  have hi : Integrable (fun p => F (advance p.1 p.2)) ((flatLaw s).prod (clocks t)) :=
    (flat_advance s t).integrable_comp_of_integrable (F.integrable _)
  have hj : Integrable (fun p => F p.1) ((flatLaw s).prod (clocks t)) :=
    (F.integrable (flatLaw s)).comp_fst (clocks t)
  have hu := h.integral_change (flatLaw s) t
  rw [integral_sub hi hj,integral_fun_fst F,probReal_univ,one_smul] at hu
  have he := integral_preserving (flat_advance s t) F.continuous.measurable
  rw [he] at hu
  exact hu

def readings (F : Test) (n : ℕ) (t : ℝ≥0) :=
  (∑ k ∈ Finset.range (gridCount n), observe F (gridTime n k + t)) / gridCount n

theorem readings_zero (F : Test) (n : ℕ) : readings F n 0 = ∫ y, F y ∂average n := by
  rw [average_integral _ (fun _ => F.integrable _)]
  simp only [readings,observe,add_zero]

theorem rounded_boundary (F : Test) (n : ℕ) (t : ℝ≥0) :
    ‖readings F n (rounded n t) - readings F n 0‖ ≤
      2 * ‖F‖ * ((gridCeil n t : ℝ) / gridCount n) := by
  let N := gridCount n
  let m := gridCeil n t
  let f (k : ℕ) := observe F (gridTime n k)
  have he (k : ℕ) : observe F (gridTime n k + rounded n t) = f (m+k) := by
    rw [show f (m+k) = observe F (gridTime n (m+k)) from rfl,gridTime_add,add_comm]
    rfl
  simp only [readings,he,add_zero,← sub_div,norm_div,Real.norm_of_nonneg (Nat.cast_nonneg _ :
    (0 : ℝ) ≤ gridCount n)]
  rw [← mul_div_assoc,mul_comm (2 * ‖F‖)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  change ‖(∑ k ∈ Finset.range N, f (m+k)) - ∑ k ∈ Finset.range N, f k‖ ≤ (m : ℝ) * (2 * ‖F‖)
  rw [← Finset.sum_sub_distrib,sum_shift]
  apply (norm_sum_le _ _).trans
  simpa [Finset.sum_const,nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.range m) (fun j _ =>
      observe_diff F (gridTime n (N+j)) (gridTime n j)))

theorem LocalOn.readings_change {B : Box} {F : Test} (h : LocalOn B F) (n : ℕ) (t : ℝ≥0) :
    ‖readings F n t - readings F n (rounded n t)‖ ≤ 2 * ‖F‖ * (B.card * (2 * (1 / (gridSize n : ℝ)))) := by
  let m := rounded n t - t
  have hb : (m : ℝ) ≤ 1 / (gridSize n : ℝ) := by
    rw [show (m : ℝ) = (rounded n t : ℝ) - t from NNReal.coe_sub (le_rounded n t)]
    linarith [rounded_le n t]
  rw [norm_sub_rev,readings,readings,← sub_div,norm_div,Real.norm_of_nonneg (Nat.cast_nonneg _)]
  rw [← Finset.sum_sub_distrib,div_le_iff₀ (Nat.cast_pos.mpr (gridCount_pos n))]
  apply (norm_sum_le _ _).trans
  rw [mul_comm _ (gridCount n : ℝ),← nsmul_eq_mul,← Finset.card_range (gridCount n),← Finset.sum_const,Finset.card_range]
  apply Finset.sum_le_sum
  intro k _
  rw [show gridTime n k + rounded n t = gridTime n k + t + m by
    rw [add_assoc,add_tsub_cancel_of_le (le_rounded n t)]]
  apply (h.observe_change (gridTime n k+t) m).trans
  gcongr

end
end KPZ.Equilibrium
