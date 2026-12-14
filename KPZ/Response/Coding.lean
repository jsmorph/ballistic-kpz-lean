module

public import KPZ.Response.CrossedScores
public import KPZ.Response.AngularContraction
public import KPZ.Response.GradientMoment
public import KPZ.Response.TailMoments

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Calibration Fields

private theorem extend_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {n A B C p r : ℝ} {m : ℕ}
    (hn : 0 ≤ n) (hA : 1 ≤ A) (hB : 0 < B) (hC : 0 < C)
    (hp : 1 ≤ p) (hm : 2*p+2 ≤ m) (hr : 0 < r)
    (h : NormBound P X 2 (n*C*r))
    (ht : ∀ u : ℝ, 1 ≤ u → A*u^p ≤ n →
      P.real {s | 4*A*u^p*r < |X s|} ≤ B/u^(m+2)) :
    ∀ u : ℝ, 1 ≤ u → P.real {s | u^(m:ℝ)*(4*A*r) < |X s|} ≤
      (B+(A*C)^2)/u^(m+2) := by
  intro u hu
  have hu' := zero_lt_one.trans_le hu
  have ha := zero_lt_one.trans_le hA
  rw [add_div]
  rcases le_or_gt (A*u^p) n with hs|hs
  · apply le_trans _ (le_add_of_nonneg_right (by positivity))
    apply le_trans _ (ht u hu hs)
    apply measureReal_mono _ (measure_ne_top _ _)
    intro s hh
    exact lt_of_le_of_lt (show 4*A*u^p*r ≤ u^(m:ℝ)*(4*A*r) from
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_exponent_le hu (by linarith : p ≤ m)) (by positivity)) hr.le).trans_eq
        (by ring)) hh
  apply le_trans _ (le_add_of_nonneg_left (by positivity))
  have h₀ : NormBound P X (↑(2:ℕ)) (n*C*r) := by simpa using h
  apply le_trans _ ((h₀.tail (by decide) hr (show 0 < u^m by positivity)).trans ?_)
  · apply measureReal_mono _ (measure_ne_top _ _)
    intro s hh
    have h' : r ≤ 4*A*r := le_mul_of_one_le_left hr.le (by linarith)
    rw [rpow_natCast] at hh
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h' (by positivity)) hh
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have he : (u^p)^2 * u^(m+2) ≤ (u^m)^2 := by
    rw [← rpow_mul_natCast hu'.le,← rpow_natCast u (m+2),← rpow_add hu',
      ← pow_mul,← rpow_natCast]
    apply rpow_le_rpow_of_exponent_le hu
    push_cast
    linarith
  calc
    _ ≤ (A*u^p*C)^2 * u^(m+2) := by gcongr
    _ = (A*C)^2 * ((u^p)^2 * u^(m+2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (sq_nonneg _)

/-- The coupling bound (intrinsic-coding) at integer times. -/
def IntrinsicCoding (P : Measure Heights) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ i : ℤ,
    NormBound (P.prod (clocks n)) (gradientGap i) 1 (C*beta n/spatialWidth n)

variable {P : Measure Heights} [IsProbabilityMeasure P] {c : ℝ}

theorem Diffusive.coding (hd : Diffusive P) (ht : ∀ i, MeasurePreserving (translate i) P P)
    (hg : BetaGrowth) (hw : WidthUpper) (hc : 0 < c) (hc' : c ≤ 1) (hP : PathCostTails c)
    (hk : LocalKernel 0.99) (ha : AngularContraction) (hl : Localized P)
    (hf : Localized (walkLaw 0)) : IntrinsicCoding P := by
  obtain ⟨A,p,hA,hp,hs⟩ := hd.variation_tails ht hw hc hc' hP hk ha
  obtain ⟨m,hm⟩ := exists_nat_ge (max 24 (2*p+2))
  obtain ⟨hm',hp'⟩ := max_le_iff.mp hm
  have hm₀ : 24 ≤ m := by exact_mod_cast hm'
  obtain ⟨B,hB,hb⟩ := hs (m+2) (by omega)
  obtain ⟨C,hC,hh⟩ := hd.variation_two hl hf ht
  let D := 1 + 2^m*(B+(A*C)^2)*shellSum
  have hD : 0 < D := by have := shellSum_pos; unfold D; positivity
  have hA' := zero_lt_one.trans_le hA
  have hW := (spatialWidth_tendsto hg).comp (tendsto_natCast_atTop_atTop (R := ℝ≥0))
  refine ⟨8*A*D,by positivity,?_⟩
  filter_upwards [hb,hh,hW.eventually_ge_atTop 1] with n hb hh hw i
  change 1 ≤ spatialWidth n at hw
  let ℓ := ⌊spatialWidth n⌋₊
  have hℓ : 1 ≤ ℓ := Nat.le_floor (by simpa using hw)
  have hℓ' : (ℓ:ℝ) ≤ spatialWidth n := Nat.floor_le (by linarith)
  have hℓ₀ : (1:ℝ) ≤ ℓ := by exact_mod_cast hℓ
  obtain ⟨h₂,he⟩ := hh.2 ℓ hℓ'
  have hx := extend_tail (Nat.cast_nonneg n) hA hB hC hp hp' (beta_pos _)
    h₂ (hb _ hℓ hℓ')
  have hn := norm_of_tail (p := 1) le_rfl (by norm_num) (show 0 < m by omega)
    (r := m) (by simp) (by have := beta_pos (n:ℝ≥0); positivity : 0 < 4*A*beta n)
    (by positivity) (measurable_gradientTotal ℓ) hx
  have hle := (le_abs_self _).trans (hn.mean le_rfl)
  rw [he,ENNReal.toReal_one,inv_one,rpow_one] at hle
  have h₀ := memLp_one_iff_integrable.mpr (hh.1 i)
  refine ⟨h₀,?_⟩
  rw [lpNorm_one_eq_integral_norm h₀.aestronglyMeasurable]
  simp only [Real.norm_eq_abs,gradientGap_mean ht]
  let e := ∫ s, |gradientGap 0 s| ∂P.prod (clocks n)
  have he₀ : 0 ≤ e := integral_nonneg (fun _ => abs_nonneg _)
  have hℓ₂ : spatialWidth n ≤ 2*ℓ := by
    have h : spatialWidth n < (ℓ:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  rw [le_div_iff₀ (zero_lt_one.trans_le hw),mul_comm]
  apply (mul_le_mul_of_nonneg_right hℓ₂ he₀).trans
  change (ℓ:ℝ)*e ≤ D*(4*A*beta n) at hle
  linarith

end Response

end
end KPZ
