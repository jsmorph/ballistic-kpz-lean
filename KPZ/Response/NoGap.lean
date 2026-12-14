module

public import KPZ.Response.MixedTransfer
public import KPZ.Response.Replacement

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Equilibrium

variable {ρ : ProbabilityMeasure Profile} {N : ℝ≥0} {R : ℕ}
    {I : Finset ℤ} {j t : ℤ} {A B g ε : ℝ} {z : ℤ → ℤ}

private theorem normalize_prices (hρ : StationarySlopes ρ) (hI : I.Nonempty)
    (z : ℤ → ℤ) (f : ℤ → ℝ) (j t : ℤ) (h : NormBound (stationaryLaw ρ) (windowSup walk R) 2 A)
    (hj : j ∈ window 0 R) (ht : t ∈ window 0 R) (hz : ∀ i ∈ I, z i ∈ window 0 R) :
    ∃ p : ℤ → ℝ, I.sup' hI p = 0 ∧
      (∫ x, priceGap walk j I hI z f x * increment j t x ∂stationaryLaw ρ) =
        ∫ x, priceGap walk j I hI z p x * increment j t x ∂stationaryLaw ρ := by
  let a := I.sup' hI f
  let p := fun i => f i - a
  have hp : I.sup' hI p = 0 := by
    simp only [p,sub_eq_add_neg,← Finset.sup'_add,a,add_neg_cancel]
  refine ⟨p,hp,?_⟩
  have hx := (priceGap_norm measurable_walk h hj hI hz hp).finite
  have hy : MemLp (increment j t) 2 (stationaryLaw ρ) :=
    (window_increment measurable_walk h hj ht).finite
  have hi := (hx.integrable_mul hy)
  have he (x) : priceGap walk j I hI z f x * increment j t x =
      (priceGap walk j I hI z p * increment j t) x + a * increment j t x := by
    simp only [priceGap,p,Pi.sub_apply,Pi.mul_apply,pricedMax_sub]
    ring
  have hc : (∫ x, increment j t x ∂stationaryLaw ρ) = 0 := by
    change (∫ x, walk t x - walk j x ∂stationaryLaw ρ) = 0
    rw [integral_sub (stationaryLaw_integrable hρ _) (stationaryLaw_integrable hρ _),
      stationaryLaw_centered hρ,stationaryLaw_centered hρ,sub_self]
  simp_rw [he]
  rw [integral_add hi ((hy.integrable (by norm_num)).const_mul a),
    integral_const_mul,hc,mul_zero,add_zero]
  rfl

private theorem gap_bound (h : WindowTransfer ρ N R A B) (hρ : StationarySlopes ρ)
    (hε : 0 ≤ ε) (hstep : StepVariation N R g ε)
    (hj : j ∈ window 0 R) (ht : t ∈ window 0 R) (hjt : j ≤ t)
    (hI : I.Nonempty) (hz : ∀ i ∈ I, z i ∈ window 0 R ∧ z i ≤ j)
    {p : ℤ → ℝ} (hp : I.sup' hI p = 0) :
    ∃ s : ℤ, s ∈ window 0 R ∧ (s-j).natAbs ≤ ⌈g⌉₊ ∧
      |∫ x, priceGap walk j I hI z p x * increment s t x ∂stationaryLaw ρ| ≤
        2*R*ε + 8*A*B := by
  let s := min t (j + ⌈g⌉₊)
  have hst : s ≤ t := min_le_left _ _
  have hjs : j ≤ s := le_min hjt (by omega)
  have hs : s ∈ window 0 R := by
    rw [mem_window] at hj ht ⊢
    omega
  refine ⟨s,hs,by unfold s; omega,?_⟩
  have h₁ := h.mixed hρ hj hs ht hI (fun i hi => (hz i hi).1) hp
  have h₂ :
      |∫ ω, priceGap flatLevel j I hI z p ω * (flatLevel t ω - flatLevel s ω) ∂clocks N| ≤
        2*R*ε := by
    rcases hst.eq_or_lt with he|he
    · simp [he]
      positivity
    · have hs' : s = j + ⌈g⌉₊ := (min_choice _ _).resolve_left he.ne
      have hg : g ≤ (s:ℝ) - j := by
        rw [hs',Int.cast_add,Int.cast_natCast,add_sub_cancel_left]
        exact Nat.le_ceil _
      apply (hstep.mixed hj hs ht hst hg hI hz p).trans
      apply mul_le_mul_of_nonneg_right _ hε
      rw [← Int.cast_sub]
      rw [mem_window] at hs ht
      exact_mod_cast (show t-s ≤ 2*(R:ℤ) by omega)
  have h₃ := abs_sub_le (∫ x, priceGap walk j I hI z p x * increment s t x ∂stationaryLaw ρ)
    (∫ ω, priceGap flatLevel j I hI z p ω * (flatLevel t ω - flatLevel s ω) ∂clocks N) 0
  simp only [sub_zero] at h₃
  linarith only [h₁,h₂,h₃]

theorem WindowTransfer.no_gap (h : WindowTransfer ρ N R A B) (hρ : StationarySlopes ρ)
    {D : ℝ} (hd : ∀ j s : ℤ, (s-j).natAbs ≤ ⌈g⌉₊ →
      NormBound (stationaryLaw ρ) (increment j s) 2 D)
    (hε : 0 ≤ ε) (hstep : StepVariation N R g ε) :
    MixedAt (stationaryLaw ρ) R (2*R*ε + 8*A*B + 2*A*D) := by
  intro j t hj ht hjt I hI z hz f
  have hz' := fun i hi => (hz i hi).1
  obtain ⟨p,hp,he⟩ := normalize_prices hρ hI z f j t h.slope hj ht hz'
  obtain ⟨s,hs,hjs,hh⟩ := gap_bound h hρ hε hstep hj ht hjt hI hz hp
  have hx := priceGap_norm measurable_walk h.slope hj hI hz' hp
  have hy := hd j s hjs
  have hz₀ := (window_increment measurable_walk h.slope hs ht).finite
  have hi := hx.finite.integrable_mul hz₀
  have hi' := hx.finite.integrable_mul hy.finite
  change |∫ x, priceGap walk j I hI z f x * increment j t x ∂stationaryLaw ρ| ≤ _
  rw [he]
  have h₀ (x) : priceGap walk j I hI z p x * increment j t x =
      (priceGap walk j I hI z p * (walk t - walk s)) x +
      (priceGap walk j I hI z p * increment j s) x := by
    simp only [Pi.mul_apply,increment,Pi.sub_apply]
    ring
  simp_rw [h₀]
  rw [integral_add hi hi']
  exact (abs_add_le _ _).trans (add_le_add hh ((hx.mul hy).mean le_rfl))

end Response

end
end KPZ
