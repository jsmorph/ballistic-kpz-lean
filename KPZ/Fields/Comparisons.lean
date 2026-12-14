module

public import KPZ.Fields.Excursion

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Equilibrium Intervals

variable {π : ProbabilityMeasure Profile} {t : ℝ≥0} {D : ℝ} {Y : Slice → ℝ} {B : Set Slice}
  {ω : Slice}

/-- The centered vertical increment. -/
def Z (t : ℝ≥0) (p : Profile × Slice) : ℝ := rise 0 p.1 p.2 - speed*t

def base (t : ℝ≥0) := cell (cellSize t) 0

theorem zero_mem_base (ht : 0 < t) : 0 ∈ base t := by
  simp [base,cell,cellSize_pos ht]

theorem Z_eq (t : ℝ≥0) (y : Profile) (ω : Slice) :
    Z t (y,ω) = (flow (pin y) ω 0 : ℝ) - speed*t := by
  simp [Z,rise]

theorem Z_centered (hπ : StationarySlopes π) (t : ℝ≥0) :
    Integrable (Z t) ((π : Measure Profile).prod (clocks t)) ∧
      (∫ p, Z t p ∂(π : Measure Profile).prod (clocks t)) = 0 := by
  have hi := hπ.growth_integrable 0 t
  refine ⟨hi.sub (integrable_const _),?_⟩
  unfold Z
  rw [integral_sub hi (integrable_const _),hπ.growth,integral_const,probReal_univ,
    one_smul,sub_self]

private theorem good_comparison (ht : 0 < t) (hω : Regular ω) (y : Profile)
    (h : Cheap t (Y ω) (reverse ω)) :
    peak (base t) 1 y ≤ Z t (y,ω) + Y ω ∧
      peak (base t) (-1) (advance y ω) ≤ Z t (y,ω) + Y ω := by
  have h0 := zero_mem_base ht
  rw [Z_eq]
  constructor
  · apply peak_le
    intro x hx
    rw [Finset.insert_eq_of_mem h0] at hx
    obtain ⟨k,hk,he⟩ := h 0 h0 x hx
    have hu : (pin y x : ℝ) + k ≤ (flow (pin y) ω 0 : ℝ) := by
      exact_mod_cast offer_le_flow hω (pin y) hk
    linarith
  · apply peak_le
    intro x hx
    rw [Finset.insert_eq_of_mem h0] at hx
    obtain ⟨k,hk,he⟩ := h x hx 0 h0
    have hu : (pin y 0 : ℝ) + k ≤ (flow (pin y) ω x : ℝ) := by
      exact_mod_cast offer_le_flow hω (pin y) hk
    rw [pin_zero,Int.cast_zero] at hu
    rw [advance,pin_gradient,Int.cast_sub]
    linarith

private theorem bad_comparison (hω : Regular ω) (y : Profile)
    (h : speed*t ≤ Y ω) :
    0 ≤ Z t (y,ω) + Y ω ∧
      peak (base t) (-1) (advance y ω) ≤ Z t (y,ω) + Y ω + peak (base t) (-1) y := by
  constructor
  · unfold Z
    linarith [rise_nonneg hω 0 y]
  apply peak_le
  intro x hx
  rw [Z_eq,advance,pin_gradient,Int.cast_sub]
  have hx' : -1*(pin y x : ℝ) ≤ peak (base t) (-1) y := by
    rcases Finset.mem_insert.mp hx with rfl|hx
    · simpa using peak_nonneg (base t) (-1) y
    · exact le_peak hx _ _
  have hu : (pin y x : ℝ) ≤ flow (pin y) ω x := by
    exact_mod_cast flow_nondec hω (pin y) x
  linarith

theorem CellCost.comparison (h : CellCost t D Y B) (ht : 0 < t) (hω : Regular ω) (y : Profile) :
    0 ≤ Z t (y,ω) + Y ω ∧
      peak (base t) 1 y ≤ Z t (y,ω) + Y ω + peak (base t) 1 y * B.indicator 1 ω ∧
      peak (base t) (-1) (advance y ω) ≤ Z t (y,ω) + Y ω +
        peak (base t) (-1) y * B.indicator 1 ω := by
  by_cases hb : ω ∈ B
  · obtain ⟨h1,h2⟩ := bad_comparison (Y := Y) hω y (h.bad _ hb)
    simp only [Set.indicator_of_mem hb,Pi.one_apply,mul_one]
    exact ⟨h1,le_add_of_nonneg_left h1,h2⟩
  · obtain ⟨h1,h2⟩ := good_comparison (Y := Y) ht hω y (h.good _ hb)
    simp only [Set.indicator_of_notMem hb,mul_zero,add_zero]
    exact ⟨(peak_nonneg _ _ _).trans h1,h1,h2⟩


private theorem absorb (hπ : StationarySlopes π) (h : CellCost t D Y B)
    {F : Profile → ℝ} (hf : Measurable F) (hn : ∀ y, 0 ≤ F y)
    (hi : Integrable F (π : Measure Profile)) {G : Profile × Slice → Profile}
    (hg : MeasurePreserving G ((π : Measure Profile).prod (clocks t)) (π : Measure Profile))
    (hc : ∀ (y : Profile) (ω : Slice), Regular ω →
      F (G (y,ω)) ≤ Z t (y,ω) + Y ω + F y * B.indicator 1 ω) :
    (∫ y, F y ∂(π : Measure Profile)) ≤ 2 * (D * beta t) := by
  have hiB : Integrable (B.indicator (1 : Slice → ℝ)) (clocks t) :=
    (integrable_const 1).indicator h.measurable
  obtain ⟨hiZ,hZ⟩ := Z_centered hπ t
  have hiY := h.integrable.comp_snd (π : Measure Profile)
  have hiF := hi.mul_prod hiB
  have he : (∫ y, F y ∂(π : Measure Profile)) ≤
      ∫ p, Z t p + Y p.2 + F p.1 * B.indicator 1 p.2 ∂(π : Measure Profile).prod (clocks t) := by
    rw [← integral_preserving hg hf]
    apply integral_mono_ae (hg.integrable_comp_of_integrable hi) ((hiZ.add hiY).add hiF)
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (regular_ae t)] with p hp
    exact hc _ _ hp
  rw [integral_add (f := fun p => Z t p + Y p.2) (hiZ.add hiY) hiF,
    integral_add hiZ hiY,hZ,zero_add,integral_fun_snd Y,probReal_univ,one_smul,
    integral_prod_mul F (B.indicator 1),integral_indicator_one h.measurable] at he
  have h0 := integral_nonneg (μ := (π : Measure Profile)) (f := F) hn
  linarith [mul_le_mul_of_nonneg_left h.rare h0,h.mean]

theorem CellCost.peak_mean (h : CellCost t D Y B) (hπ : StationarySlopes π) (ht : 0 < t) :
    (∫ y, peak (base t) 1 y ∂(π : Measure Profile)) ≤ 2 * (D*beta t) ∧
    (∫ y, peak (base t) (-1) y ∂(π : Measure Profile)) ≤ 2 * (D*beta t) :=
  ⟨absorb hπ h (peak_continuous _ _).measurable (peak_nonneg _ _)
    (peak_integrable hπ _ _) measurePreserving_fst
    (fun y _ hω => (h.comparison ht hω y).2.1),
   absorb hπ h (peak_continuous _ _).measurable (peak_nonneg _ _)
    (peak_integrable hπ _ _) (hπ.stationary t)
    (fun y _ hω => (h.comparison ht hω y).2.2)⟩

theorem CellCost.excursion_mean (h : CellCost t D Y B) (hπ : StationarySlopes π) (ht : 0 < t) :
    (∫ y, excursion (base t) y ∂(π : Measure Profile)) ≤ 4 * (D*beta t) := by
  have h1 := peak_integrable hπ (base t) 1
  have h2 := peak_integrable hπ (base t) (-1)
  calc
    _ ≤ ∫ y, peak (base t) 1 y + peak (base t) (-1) y ∂(π : Measure Profile) := by
      apply integral_mono (excursion_integrable hπ _) (h1.add h2)
      exact fun y => max_le (le_add_of_nonneg_right (peak_nonneg _ _ _))
        (le_add_of_nonneg_left (peak_nonneg _ _ _))
    _ ≤ _ := by
      rw [integral_add h1 h2]
      obtain ⟨h1,h2⟩ := h.peak_mean hπ ht
      linarith

theorem CellCost.vertical_mean (h : CellCost t D Y B) (hπ : StationarySlopes π) (ht : 0 < t) :
    (∫ p, |Z t p| ∂(π : Measure Profile).prod (clocks t)) ≤ 2 * (D*beta t) := by
  obtain ⟨hiZ,hZ⟩ := Z_centered hπ t
  have hiY := (h.integrable.const_mul 2).comp_snd (π : Measure Profile)
  calc
    _ ≤ ∫ p, Z t p + 2*Y p.2 ∂(π : Measure Profile).prod (clocks t) := by
      apply integral_mono_ae hiZ.abs (hiZ.add hiY)
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (regular_ae t)] with p hp
      change |Z t p| ≤ Z t p + 2 * Y p.2
      have hc : 0 ≤ Z t p + Y p.2 := (h.comparison ht hp p.1).1
      have hY := h.nonneg p.2
      rw [abs_le]
      constructor <;> linarith
    _ ≤ _ := by
      rw [integral_add hiZ hiY,hZ,zero_add,integral_const_mul,
        integral_fun_snd Y,probReal_univ,one_smul]
      exact mul_le_mul_of_nonneg_left h.mean (by norm_num)

end
end KPZ.Fields
