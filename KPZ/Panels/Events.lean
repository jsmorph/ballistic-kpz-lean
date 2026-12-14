module

public import KPZ.Panels.Basic

@[expose] public section

namespace KPZ.Panels

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

/-- Measurable sufficient events for conclusions with unrestricted path quantifiers. -/
def OnEvents {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Q : ℕ → Ω → Prop) :=
  ∃ E : ℕ → Set Ω, (∀ n, MeasurableSet (E n)) ∧ (∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∈ E n) ∧
    ∀ n ω, ω ∈ E n → Q n ω

namespace OnEvents
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P Q : ℕ → Ω → Prop}

theorem of_ae (hm : ∀ n, MeasurableSet {ω | P n ω})
    (h : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, P n ω) : OnEvents μ P :=
  ⟨_,hm,h,fun _ _ h => h⟩

theorem ae (h : OnEvents μ P) : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, P n ω := by
  obtain ⟨E,_,he,h⟩ := h
  filter_upwards [he] with ω hω
  filter_upwards [hω] with n hn using h n ω hn

theorem tail (h : OnEvents μ P) : OnEvents μ (fun n ω => ∀ l ≥ n, P l ω) := by
  obtain ⟨E,hm,he,h⟩ := h
  refine ⟨fun n => ⋂ l ≥ n, E l,fun n =>
    MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ => hm l,?_,?_⟩
  · filter_upwards [he] with ω hω
    obtain ⟨n,hn⟩ := eventually_atTop.mp hω
    filter_upwards [eventually_ge_atTop n] with l hl
    exact Set.mem_iInter₂.mpr fun i hi => hn i (hl.trans hi)
  · exact fun n ω hω l hl => h l ω (Set.mem_iInter₂.mp hω l hl)

theorem mono (h : OnEvents μ P) (hq : ∀ n ω, P n ω → Q n ω) : OnEvents μ Q := by
  obtain ⟨E,hm,he,h⟩ := h
  exact ⟨E,hm,he,fun n ω hω => hq n ω (h n ω hω)⟩

theorem eventual_mono (h : OnEvents μ P) (hq : ∀ᶠ n in atTop, ∀ ω, P n ω → Q n ω) :
    OnEvents μ Q := by
  obtain ⟨E,hm,he,h⟩ := h
  obtain ⟨i,hi⟩ := eventually_atTop.mp hq
  refine ⟨fun n => if i ≤ n then E n else ∅,fun n => by
    dsimp only
    split <;> first | exact hm _ | exact MeasurableSet.empty,?_,?_⟩
  · filter_upwards [he] with ω hω
    filter_upwards [eventually_ge_atTop i,hω] with n hn hv
    rwa [ite_eq_left hn]
  · intro n ω hω
    dsimp only at hω
    split at hω
    · exact hi n (by assumption) ω (h n ω hω)
    · contradiction

theorem and (h : OnEvents μ P) (h' : OnEvents μ Q) :
    OnEvents μ (fun n ω => P n ω ∧ Q n ω) := by
  obtain ⟨E,hm,he,h⟩ := h
  obtain ⟨E',hm',he',h'⟩ := h'
  refine ⟨fun n => E n ∩ E' n,fun n => (hm n).inter (hm' n),?_,
    fun n ω hω => ⟨h n ω hω.1,h' n ω hω.2⟩⟩
  filter_upwards [he,he'] with ω hω hω' using hω.and hω'

theorem measure [IsFiniteMeasure μ] (h : OnEvents μ P) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, μ.real {ω | ¬ P n ω} ≤ η := by
  obtain ⟨E,hm,he,h⟩ := h
  let B (n : ℕ) := ⋃ l ≥ n, (E l)ᶜ
  have hb : ∀ n, MeasurableSet (B n) := fun _ =>
    MeasurableSet.iUnion fun l => MeasurableSet.iUnion fun _ => (hm l).compl
  have ha : Antitone B := by
    intro n m hnm ω hω
    obtain ⟨l,hl,he⟩ := Set.mem_iUnion₂.mp hω
    exact Set.mem_iUnion₂.mpr ⟨l,hnm.trans hl,he⟩
  have h₀ : μ (⋂ n, B n) = 0 := by
    rw [ae_iff] at he
    apply measure_mono_null _ he
    intro ω hω h'
    obtain ⟨n,hn⟩ := eventually_atTop.mp h'
    obtain ⟨l,hl,he'⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hω n)
    exact he' (hn l hl)
  have ht := tendsto_measure_iInter_atTop (μ := μ)
    (fun n => (hb n).nullMeasurableSet) ha ⟨0,measure_ne_top _ _⟩
  rw [h₀] at ht
  have hu := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  rw [ENNReal.toReal_zero] at hu
  filter_upwards [hu.eventually (gt_mem_nhds hη)] with n hn
  refine (measureReal_mono ?_ (measure_ne_top μ (B n))).trans hn.le
  exact fun ω hω => Set.mem_iUnion₂.mpr ⟨n,le_rfl,fun hw => hω (h n ω hw)⟩

end OnEvents

end
end KPZ.Panels
