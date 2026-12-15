module

public import KPZ.RoadLower.Hits

@[expose] public section

namespace KPZ.RoadLower

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad
open scoped Witness

variable {α a b c p q s t u : ℝ} {i j k m n r N R Λ : ℕ}
  {x y z w : ℤ} {D : Box}

open Penalty Road Barrier

variable {h l : ℤ} {Z : Environment} {X : ℤ → ℤ} {B : Block n}

variable {θ C : ℝ} {d e l₀ : ℤ}
open scoped Classical

open ProbabilityTheory
variable {ω η : Inputs}

theorem integral_envelope {F : Inputs → ℝ≥0∞} (hF : Measurable F)
    (h : (∫⁻ ω, F ω ∂inputs Λ) ≤ factor u) :
    ∃ Y : Inputs → ℝ, Integrable Y (inputs Λ) ∧ (∫ ω, Y ω ∂inputs Λ) ≤ 1 ∧
      (∀ ω, 0 ≤ Y ω) ∧ ∀ᵐ ω ∂inputs Λ, F ω ≠ ∞ ∧ Y ω = (factor (-u)*F ω).toReal := by
  let g := fun ω => factor (-u)*F ω
  have hg : Measurable g := hF.const_mul _
  have he : (∫⁻ ω, g ω ∂inputs Λ) ≤ 1 := by
    unfold g
    rw [lintegral_const_mul _ hF]
    apply (mul_le_mul_right h _).trans
    rw [← factor_add,neg_add_cancel,factor_zero]
  have hi := ne_top_of_le_ne_top ENNReal.one_ne_top he
  refine ⟨fun ω => (g ω).toReal,integrable_toReal_of_lintegral_ne_top hg.aemeasurable hi,
    ?_,fun _ => ENNReal.toReal_nonneg,?_⟩
  · rw [integral_toReal hg.aemeasurable (ae_lt_top hg hi)]
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top he
  filter_upwards [ae_lt_top hF (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)] with ω hω
  exact ⟨hω.ne,rfl⟩

def chargeRate (C c t : ℝ) :=
  3*(t+1+(2*C+PressureBlocks.mass (c/3)+PressureBlocks.mass 1)+1)+1

theorem PanelBound.charge (H : PanelBound Λ m r w θ c C)
    (hΛ : 0 < Λ) (hv : 0 ≤ Penalty.v Λ) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hk : 1 ≤ k) (ht : 0 ≤ t) (hb : 0 ≤ b) (hb' : b*k ≤ θ*((Λ:ℝ)/2))
    (hs : (↑(k*m+r:ℕ):ℝ)*D.card*density Λ ≤ (Λ:ℝ)/4) (h : ℤ) :
    ∃ Y : Inputs → ℝ, Integrable Y (inputs Λ) ∧
      (∫ ω, Y ω ∂inputs Λ) ≤ chargeRate C c t*k ∧
      ∀ᵐ ω ∂inputs Λ, ∀ X : ℤ → ℤ, (∀ i, |X (i+1)-X i| ≤ 1) →
      (∀ i, h ≤ i → i < h+↑(k*m+r:ℕ) → X i ∈ D) → |(X h:ℝ)| ≤ t*k*w →
      debit Λ θ c b w ω.1 X h m k ≤ θ*travel Λ ω.1 X h (k*m+r) + Y ω := by
  let u := C+k*(C+PressureBlocks.mass (c/3))+PressureBlocks.mass 1
  obtain ⟨Y,hY,h₁,hy,hy'⟩ := integral_envelope (partition_measurable _ _ _ _ _ _ _ _ _)
    (H.partition D k h)
  obtain ⟨Z,hZ,h₂,hz⟩ := hit_allowance hΛ hs h
  let E := fun ω => 3*(t*k+1+u+Y ω)+Z ω
  have hE : Integrable E (inputs Λ) :=
    (((integrable_const _).add hY).const_mul 3).add hZ
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hC := H.cost
  have hm := mass_nonneg (c/3)
  have hr := mass_nonneg 1
  refine ⟨E,hE,?_,?_⟩
  · unfold E chargeRate
    have hi : Integrable (fun ω => t*k+1+u+Y ω) (inputs Λ) := (integrable_const _).add hY
    rw [integral_add (hi.const_mul 3) hZ,integral_const_mul,
      integral_add (integrable_const (t*k+1+u)) hY,integral_const,probReal_univ,one_smul]
    unfold u
    linarith only [h₁,h₂,le_mul_of_one_le_right (zero_le_one.trans hC) hk',
      le_mul_of_one_le_right hr hk',hk']
  filter_upwards [hy'] with ω hω
  intro X hu hx hX
  have hz' := hz ω
  by_cases hp : Paid D ω.1 X h (k*m+r)
  · have hh := debit_bound hp H.step H.decay hX hω.1 b u
    unfold E
    rw [hω.2]
    exact hh.trans (by linarith only [hz'.1])
  have hu' : 0 ≤ u := by unfold u; positivity
  have ht' : 0 ≤ t*k := by positivity
  have ha := unpaid hv hx hu hp
  have hh : (Λ:ℝ)/2 ≤ travel Λ ω.1 X h (k*m+r)+Z ω := by linarith only [ha,hz'.2]
  apply (debit_upper Λ θ c hb _ _ _ _ _ _).trans
  apply (hb'.trans (mul_le_mul_of_nonneg_left hh hθ)).trans
  unfold E
  linarith only [hu',ht',hy ω,mul_le_of_le_one_left hz'.1 hθ']

end
end KPZ.RoadLower
