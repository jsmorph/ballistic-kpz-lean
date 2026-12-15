module

public import KPZ.Unpinned.Spatial

@[expose] public section

namespace KPZ.Unpinned

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift
noncomputable section

variable {σ : LineLaw} {ν : FieldLaw} {τ : Time}
  {w : Pair} {f g : Line} {F : Passage}

open Comparison.Endpoint Set Spatial

variable {ι : Type} [Fintype ι] {a b : ι → ℝ} {C c p M R : ℝ} {A : ℝ≥0}

private theorem cutoff (hC : 1 ≤ C) (hp : 1 ≤ p) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℝ, 1 ≤ R → c * R^c ≤ (R/C)^p⁻¹ := by
  have hp₀ := zero_lt_one.trans_le hp
  let c := min p⁻¹ (C^p⁻¹)⁻¹
  refine ⟨c,by unfold c;positivity,fun R hR => ?_⟩
  rw [Real.div_rpow (by positivity) (by positivity),div_eq_mul_inv,mul_comm (R^p⁻¹)]
  exact mul_le_mul (min_le_right _ _) (Real.rpow_le_rpow_of_exponent_le hR (min_le_left _ _))
    (by positivity) (by positivity)

private theorem small_radius (hC : 1 ≤ C) (hc : c * R^c ≤ 1) (hM : 1 ≤ M) :
    Coupled σ ν Profiles.evolve offer sSup A τ R a b
      (C * exp 1 * Fintype.card ι * (M+1) * exp (-c*R^c)) := by
  let μ : Measure (Family ι) := (ν : Measure Passage).prod (Measure.pi fun _ => (ν : Measure Passage))
  let P : ProbabilityMeasure (Family ι) := ⟨μ,by unfold μ;infer_instance⟩
  refine ⟨P,measurePreserving_fst,measurePreserving_snd,?_⟩
  rcases isEmpty_or_nonempty ι with h|h
  · apply Except.mono _ (by positivity : 0 ≤ C * exp 1 * Fintype.card ι * (M+1) * exp (-c*R^c))
    exact Except.of_ae (ae_of_all _ fun _ _ _ i => isEmptyElim i)
  have hi : 1 ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  refine measureReal_le_one.trans ?_
  rw [show C * exp 1 * Fintype.card ι * (M+1) * exp (-c*R^c) =
    C * Fintype.card ι * (M+1) * (exp 1*exp (-c*R^c)) by ring,← exp_add]
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC hi) (by linarith))
    (one_le_exp_iff.mpr (by linarith))

theorem forward_local (hs : OutputBound σ ν) : Local σ ν Profiles.evolve offer sSup := by
  intro A T
  obtain ⟨C,p,hC,hp,hb⟩ := hs A T
  obtain ⟨c,hc,hh⟩ := cutoff hC hp
  refine ⟨C*exp 1,c,by positivity,hc,fun τ ht M R hM hR ι _ a b hab hm hsep => ?_⟩
  have hp₀ := zero_lt_one.trans_le hp
  have hC₀ := zero_lt_one.trans_le hC
  have hv := hh R hR
  rcases le_total R C with hr|hr
  · have hi : (R/C)^p⁻¹ ≤ 1 :=
      Real.rpow_le_one (by positivity) ((div_le_one hC₀).mpr hr) (by positivity)
    exact small_radius hC (hv.trans hi) hM
  have hu : 1 ≤ (R/C)^p⁻¹ :=
    Real.one_le_rpow ((one_le_div hC₀).mpr hr) (by positivity)
  have hd : C*((R/C)^p⁻¹)^p ≤ R := by
    rw [Real.rpow_inv_rpow (by positivity) hp₀.ne',mul_div_cancel₀ R hC₀.ne']
  obtain ⟨P,h₁,h₂,he⟩ := hb τ ht _ M R hu hM hd ι a b hab hm hsep
  refine ⟨P,h₁,h₂,he.mono ?_⟩
  have h₃ : C ≤ C * exp 1 := le_mul_of_one_le_right hC₀.le (one_le_exp_iff.mpr zero_le_one)
  exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₃
    (by positivity)) (by positivity)) (exp_le_exp.mpr (by linarith)) (by positivity) (by positivity)

theorem reverse_local (h : Normalized σ ν) (hs : OutputBound σ ν) :
    Local σ ν reverse reverseOffer sInf := by
  intro A T
  obtain ⟨C,c,hC,hc,hb⟩ := forward_local hs A T
  exact ⟨C,c,hC,hc,fun τ ht M R hM hR ι _ a b hab hm hsep =>
    (hb τ ht M R hM hR ι a b hab hm hsep).reversed h hR⟩

end
end KPZ.Unpinned
