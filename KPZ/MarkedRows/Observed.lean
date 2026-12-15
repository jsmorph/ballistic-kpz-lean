module

public import KPZ.MarkedRows.Deviation

@[expose] public section

namespace KPZ.MarkedRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Barrier Fields Centered Gain Real

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {n : ℕ} {s : ℝ≥0} {a b u v p A C D E K L U δ ε : ℝ}

namespace Coupling

variable {Y : Slice → ℝ} {W : Coupling μ s n} {T : W.Route D}

def Paid (s : ℝ≥0) (n : ℕ) (Y : Slice → ℝ) (p L : ℝ) :=
  ∃ Z : Sample n → ℝ, Integrable Z (grid s n) ∧ (∫ ω, Z ω ∂grid s n) ≤ L*n ∧
    ∀ᵐ ω ∂grid s n, ∀ z : ℕ → ℤ, z 0 = 0 →
      (∑ i : Fin n, Y (shifted s (z i.val) (ω i))^p) ≤ Z ω + variation n z

theorem paid (hA : 1 ≤ A) (hp : 1 ≤ p) :
    ∃ L : ℝ, 0 < L ∧ ∀ s : ℝ≥0, ∀ n : ℕ, ∀ Y : Slice → ℝ, Measurable Y →
      (∀ ω, 0 ≤ Y ω) →
      (∀ u : ℝ, 1 ≤ u → (clocks s).real {ω | u < Y ω} ≤ A*exp (-u)) →
      Paid s n Y p L := by
  obtain ⟨L,hL,h⟩ := marks_bound hA hp zero_lt_one
  refine ⟨L,hL,fun s n Y hm hh ht => ?_⟩
  have h₁ (z : ℤ) := hm.comp (shifted_law s z).measurable
  have h₂ (z) (u : ℝ) (hu : 1 ≤ u) :
      (clocks s).real {ω | u < Y (shifted s z ω)} ≤ A*exp (-u) :=
    ((shifted_law s z).measureReal_preimage
      (measurableSet_lt measurable_const hm).nullMeasurableSet).trans_le (ht u hu)
  obtain ⟨Z,hi,he,hz⟩ := h s n (fun z => Y ∘ shifted s z) h₁ (fun _ _ => hh _) h₂
  exact ⟨Z,hi,he,hz.mono fun ω hw z h₀ => by simpa only [one_mul,Function.comp_apply] using hw z h₀⟩

theorem Paid.observations (h : Paid s n Y p L) (hs : 2 ≤ spatialWidth s)
    (T : W.Route D) {F : Ω → Sample n} (hF : MeasurePreserving F μ (grid s n)) :
    ∃ H : Ω → ℝ, Integrable H μ ∧ (∫ ω, H ω ∂μ) ≤ L*n ∧
      ∀ᵐ ω ∂μ, (∑ i, observed T Y F i ω ^ p) ≤ H ω + 3*∑ i, T.R i ω := by
  obtain ⟨Z,hi,he,hz⟩ := h
  refine ⟨Z ∘ F,hF.integrable_comp_of_integrable hi,?_,?_⟩
  · have hh : AEStronglyMeasurable Z (μ.map F) := hF.map_eq.symm ▸ hi.aestronglyMeasurable
    have hg := integral_map hF.measurable.aemeasurable hh
    rw [hF.map_eq] at hg
    exact hg.symm.trans_le he
  filter_upwards [T.path,hF.quasiMeasurePreserving.ae hz] with ω hx hω
  exact (hω (fun j => T.x ω j/size s) (by simp [hx.start])).trans
    (add_le_add le_rfl (hx.variation hs))

end Coupling

end
end KPZ.MarkedRows
