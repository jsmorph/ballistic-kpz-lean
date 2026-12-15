module

public import KPZ.Jump.Average.Compare

@[expose] public section

namespace KPZ.Jump

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint Set
open ProbabilityTheory Spatial

variable {F : Passage} {ν : FieldLaw} {σ : LineLaw} {τ : Time} {w : Pair} {f g : Line}
  {a b c d e l p q r s t u v x y z α β δ ε η : ℝ}
  {B C D H K L M N Q R U X Y Z : ℝ} {A T V : ℝ≥0} {i j n m k : ℕ}
open Response (NormBound)

variable {P Q₀ : FieldLaw}

theorem Average.from_time (hU : 1 ≤ U) (hτ : τ.val ≤ 1/U^120) :
    ∃ u : ℝ, U ≤ u ∧ AtScale (u^4) τ := by
  have ht : 0 < τ.val := τ.property
  let u := (1/τ.val)^(1/120:ℝ)
  have hu : 0 < u := by unfold u;positivity
  have he : u^120 = 1/τ.val := by
    unfold u
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  refine ⟨u,?_,?_⟩
  · apply (pow_le_pow_iff_left₀ (zero_le_one.trans hU) hu.le (by decide : 120 ≠ 0)).mp
    rw [he]
    simpa only [one_div_one_div] using one_div_le_one_div_of_le ht hτ
  rw [AtScale,← pow_mul,show 4*30 = (120:ℕ) by decide,he,one_div_one_div]

/-- The balanced character comparison is uniform over past and future
durations in compact subintervals of the positive times. -/
theorem averaged_many (hp : Normalized σ P) (hq : Normalized σ Q₀)
    (hs : Spatial.OutputBound σ P) (hs' : Spatial.OutputBound σ Q₀)
    (had : Flat.Adjoint σ Q₀) : AveragedMany σ P Q₀ := by
  intro n m α x β z hl ρ hρ a b ha ε hε
  obtain ⟨C,_,hr⟩ := Average.rate hp hq hs hs' had hρ α x β z hl ha b
  obtain ⟨R,hR⟩ := eventually_atTop.1 hr
  let U := max 1 (max R (C/ε))
  have hU : 1 ≤ U := le_max_left _ _
  have hU' := zero_lt_one.trans_le hU
  refine ⟨1/U^120,by positivity,?_⟩
  intro τ s t hτ h₁ h₂
  obtain ⟨u,hu,hg⟩ := Average.from_time hU hτ
  have hv := hU.trans hu
  have hp' := hU'.trans_le hu
  have hi := le_trans (le_max_right _ _) hu
  refine (hR u ((le_max_left _ _).trans hi) τ s t hg h₁ h₂).trans ?_
  have he := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hi)
  have hc := he.trans (mul_le_mul_of_nonneg_right
    (le_self_pow₀ hv (by decide : 14 ≠ 0)) hε.le)
  rw [hg.short_time]
  field_simp
  linarith only [hc]

theorem pairing_one (σ : LineLaw) (νstep νpast νfuture : FieldLaw)
    (ρ : ProbabilityMeasure ℝ) (τ s t : Time) (l : ℝ) (β z : Fin m → ℝ) :
    pairingMany σ νstep νpast νfuture ρ τ s t (fun _ : Fin 1 => l) (fun _ => 0) β z =
      pairing σ νstep νpast νfuture ρ τ s t l β z := by
  simp [pairingMany,vectorIntegrand,vectorCharacter,pairing,integrand,character]

theorem averaged (hp : Normalized σ P) (hq : Normalized σ Q₀)
    (hs : Spatial.OutputBound σ P) (hs' : Spatial.OutputBound σ Q₀)
    (had : Flat.Adjoint σ Q₀) : Averaged σ P Q₀ := by
  intro m l β z hl
  simpa only [pairing_one] using averaged_many hp hq hs hs' had
    (fun _ : Fin 1 => l) (fun _ => 0) β z (by simpa using hl)

end
end KPZ.Jump
