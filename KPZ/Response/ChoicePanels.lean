module

public import KPZ.Response.Itinerary

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Marks Harris
open scoped ENNReal

namespace Exposure

variable {n : ℕ} {x : ℤ} {pay : ℤ → ℝ} {w u : Itinerary n} {r s : Sequence n}

def choice (pay : ℤ → ℝ) (x : ℤ) (w : Itinerary n) : Set (Sequence n) :=
  {r | Follows x w r ∧ Selected pay x (joined w) (joined r)}

theorem choice_exists (pay : ℤ → ℝ) (x : ℤ) (r : Sequence n) :
    ∃ w, r ∈ choice pay x w := by
  obtain ⟨a,ha⟩ := selected_exists pay x (joined r)
  obtain ⟨w,hw,rfl⟩ := path_follows ha.1
  exact ⟨w,hw,ha⟩

theorem choice_unique (h : r ∈ choice pay x w) (g : r ∈ choice pay x u) : w = u :=
  h.1.unique g.1 (h.2.unique g.2)

theorem choice_delete (h : s ∈ choice pay x w)
    (hr : ∀ i, Retained (site x w i) (w i) (r i) (s i)) : r ∈ choice pay x w :=
  ⟨fun i => (hr i).paths.1,h.2.delete (retained_joined hr)⟩

theorem choice_recorded (pay : ℤ → ℝ) (x : ℤ) (w : Itinerary n) :
    Recorded (site x w) w ((choice pay x w).indicator 1) := by
  intro r i
  constructor
  · intro p
    exact Set.indicator_le (g := 1) (fun _ _ => le_rfl) _
  · intro p hp
    by_cases he : Function.update r i p ∈ choice pay x w
    · simpa only [Function.update_self] using he.1 i
    · simp [he] at hp
  · intro p q hpq
    by_cases hq : Function.update r i q ∈ choice pay x w
    · have hp : Function.update r i p ∈ choice pay x w := by
        apply choice_delete hq
        intro j
        by_cases hj : j = i
        · subst j
          simpa using hpq
        · simpa [Function.update_of_ne hj] using Retained.refl (hq.1 j)
      simp [hp,hq]
    · simp [hq]

theorem choice_total (B : Box) (t : Fin n → ℝ≥0) (pay : ℤ → ℝ) (x : ℤ) :
    ∑' w, panelLaw B t (choice pay x w) = 1 := by
  have hd : Pairwise (Function.onFun Disjoint (choice (n := n) pay x)) :=
    fun _ _ h => Set.disjoint_left.mpr fun _ h₁ h₂ => h (choice_unique h₁ h₂)
  have hu : (⋃ w, choice (n := n) pay x w) = Set.univ :=
    Set.eq_univ_of_forall fun r => Set.mem_iUnion.mpr (choice_exists pay x r)
  rw [← measure_iUnion hd (fun _ => (Set.to_countable _).measurableSet),hu,measure_univ]

theorem choice_bound (B : Box) (t : Fin n → ℝ≥0) (pay : ℤ → ℝ) (x : ℤ) (w : Itinerary n)
    {F : Sequence n → ℝ≥0∞} (hf : Growing F) :
    panelLaw B t {r | r ∈ choice pay x w ∧ 1 ≤ F (missed (site x w) w r)} ≤
      (∫⁻ r, F r ∂panelLaw B t) * panelLaw B t (choice pay x w) := by
  have H := panels B t (choice_recorded pay x w) hf
  rw [lintegral_indicator_one (Set.to_countable _).measurableSet] at H
  refine le_trans ?_ H
  rw [← lintegral_indicator_one (Set.to_countable _).measurableSet]
  apply lintegral_mono
  apply Set.indicator_le
  rintro r ⟨hr,hR⟩
  simpa [hr] using hR

/-- The test of the unobserved panels may depend on every move of the
chosen optimizer.  A uniform fresh expectation bounds the probability. -/
theorem chosen (B : Box) (t : Fin n → ℝ≥0) (pay : ℤ → ℝ) (x : ℤ)
    (F : Itinerary n → Sequence n → ℝ≥0∞) (hf : ∀ w, Growing (F w))
    {C : ℝ≥0∞} (hC : ∀ w, (∫⁻ r, F w r ∂panelLaw B t) ≤ C) :
    panelLaw B t {r | ∃ w, r ∈ choice pay x w ∧ 1 ≤ F w (missed (site x w) w r)} ≤ C := by
  rw [Set.ofPred_exists]
  refine (measure_iUnion_le _).trans ((tsum_le_tsum fun w =>
    (choice_bound B t pay x w (hf w)).trans (mul_le_mul_left (hC w) _)).trans ?_)
  rw [ENNReal.tsum_mul_left,choice_total,mul_one]

end Exposure

end Response

end
end KPZ
