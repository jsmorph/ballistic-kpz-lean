module

public import KPZ.FlatProfile.Dilation

@[expose] public section

namespace KPZ.FlatProfile

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
open Profiles Calibration Fields Interpolation Intrinsic Intervals Geodesics KPZDirectedLandscape
noncomputable section

variable {n m : ℕ} {w α R δ : ℝ} {η : Timeline} {P : FieldLaw}
  {W A : ℕ → ℝ} {k : ℕ → ℕ}

variable {Q : FieldLaw} {b c : ℝ}

theorem ratios (hb : 0 < b) (hc : 0 < c)
    (hh : Tendsto (fun t : ℝ≥0 => cubeScale 12 * beta t / cubeScale t) atTop (𝓝 c))
    (hw : Tendsto (fun t : ℝ≥0 => (12:ℝ)^(1/6:ℝ)*spatialWidth t / (t:ℝ)^(2/3:ℝ))
      atTop (𝓝 b)) :
    Tendsto (fun n : ℕ => amplitude n / (c * cubeScale n)) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => b*(n:ℝ)^(2/3:ℝ) / width n) atTop (𝓝 1) := by
  constructor
  · have h := (hh.comp (tendsto_natCast_atTop_atTop (R := ℝ≥0))).div_const c
    rw [div_self hc.ne'] at h
    exact h.congr fun n => by
      simp only [Function.comp_apply,amplitude,div_eq_mul_inv,mul_inv_rev,mul_assoc]
  have h := ((hw.comp (tendsto_natCast_atTop_atTop (R := ℝ≥0))).inv₀ hb.ne').const_mul b
  rw [mul_inv_cancel₀ hb.ne'] at h
  exact h.congr fun n => by
    simp only [Function.comp_apply,width,inv_div,NNReal.coe_natCast]
    rw [mul_div_assoc]

theorem joint_fixed (hk : Tendsto k atTop atTop)
    (hp : Tendsto (fun j => PointSource.deposition (k j)) atTop (𝓝 P))
    (ha : Tendsto (fun n => amplitude n / A n) atTop (𝓝 1))
    (hw : Tendsto (fun n => W n / width n) atTop (𝓝 1)) :
    TendstoInDistribution (fun j => joint (k j) (W (k j)) (A (k j))) atTop limit
      (fun _ => process) (P : Measure Passage) := by
  obtain ⟨B,hs,_⟩ := scales
  exact joint_limit (compare_scales hs ha hw) hk
    (layers hs hk hp ha hw) (localized_intrinsic hk hp)

theorem fixed_flat (hQ : Laws.Limit Q) (h : Reference.Approximation Q)
    (ha : Tendsto (fun n => amplitude n / A n) atTop (𝓝 1))
    (hw : Tendsto (fun n => W n / width n) atTop (𝓝 1)) :
    TendstoInDistribution (fun n => profile n (W n) (A n)) atTop
      (Transition.output unitTime 0) (fun n => clocks n) (Q : Measure Passage) := by
  refine ⟨fun _ => (measurable_profile _ _ _).aemeasurable,
    (Transition.measurable_output _ _).aemeasurable,?_⟩
  change Tendsto (fun n => profileLaw n (W n) (A n)) atTop
    (𝓝 (Q.map (Transition.output unitTime 0)))
  obtain ⟨B,hB,_⟩ := scales
  apply tendsto_of_subseq_tendsto
  intro k hk
  obtain ⟨φ,σ,P,hφ,ht,hp,hq,hs,he⟩ := Transition.subsequence hQ h hk
  have hv := hk.comp hφ.tendsto_atTop
  have hl := profile_limit (compare_scales hB ha hw) hv
    (layers hB hv ht ha hw) (localized_intrinsic hv ht)
  have hm : P.map (Transition.output unitTime 0) = Q.map (Transition.output unitTime 0) :=
    ProbabilityMeasure.toMeasure_injective ((he unitTime).flat hp hq hs).map_eq
  rw [hm] at hl
  exact ⟨φ,hl⟩

open Response (walk stationaryLaw)

theorem fixed :
    ∃ (V : ℝ≥0) (κ a b c : ℝ) (Q : FieldLaw), 0 < V ∧ 0 < κ ∧ 0 < a ∧
      0 < b ∧ 0 < c ∧ c^3 = κ*(V:ℝ)^2/2 ∧ b = 2*c^2/V ∧ a = c / cubeScale 4 ∧
      (∀ ρ, StationarySlopes ρ →
        Tendsto (fun m : ℕ => variance (walk m) (stationaryLaw ρ) / m) atTop (𝓝 (V:ℝ))) ∧
      Tendsto (fun n : ℕ => deriv (deriv (ResponseTilt.expectedGain V n)) 0 / n)
        atTop (𝓝 κ) ∧ FlatLimit cubeScale a GOE.tracyWidom ∧
      IsDLLaw Q ∧ Laws.Limit Q ∧ Reference.Approximation Q ∧
      TendstoInDistribution (fun n => profile n (b*(n:ℝ)^(2/3:ℝ)) (c*cubeScale n))
        atTop (Transition.output unitTime 0) (fun n => clocks n) (Q : Measure Passage) ∧
      ∀ (k : ℕ → ℕ) (P : FieldLaw), Tendsto k atTop atTop →
        Tendsto (fun j => PointSource.deposition (k j)) atTop (𝓝 P) →
        TendstoInDistribution
          (fun j => joint (k j) (b*(k j:ℝ)^(2/3:ℝ)) (c*cubeScale (k j)))
          atTop limit (fun _ => process) (P : Measure Passage) := by
  obtain ⟨V,κ,a,b,c,hV,hκ,ha,hb,hc,h₀,h₁,h₂,hv,hk,hh,hw,hl,_⟩ := fixed_units
  obtain ⟨Q,h,hQ,_,hA⟩ := ReferenceCompact.exists_directed_landscape
  obtain ⟨ht,hs⟩ := ratios hb hc hh hw
  let W' (n : ℕ) := b*(n:ℝ)^(2/3:ℝ)
  let A' (n : ℕ) := c*cubeScale n
  refine ⟨V,κ,a,b,c,Q,hV,hκ,ha,hb,hc,h₀,h₁,h₂,hv,hk,hl,h,hQ,hA,?_,?_⟩
  · exact fixed_flat (W := W') (A := A') hQ hA ht hs
  intro k P hk hp
  exact joint_fixed (W := W') (A := A') hk hp ht hs

end

end KPZ.FlatProfile
