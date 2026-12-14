module

public import KPZ.Junction.Embedding

@[expose] public section

namespace KPZ.Junction

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Comparison ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Point → Ω → ℝ} {p u K : ℝ}

theorem miss_bound (hp : 0 ≤ p) (hp' : p ≤ 1) (n : ℕ) (h : 1/2 ≤ (1-p)^n) :
    n*p ≤ 1 := by
  have hx := one_add_mul_le_pow (by linarith : -2 ≤ p) n
  have hy : (1+p)^n * (1-p)^n ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (by positivity) (by linarith)) (by nlinarith [sq_nonneg p])
  have hz := (mul_le_mul hx h (by norm_num) (by positivity)).trans hy
  linarith

theorem miss_probability (hi : iIndepFun F μ)
    (hp : ∀ z, μ.real {ω | u ≤ F z ω} = p) (hm : ∀ z, Measurable (F z)) (s : Finset Point) :
    μ.real (⋂ z ∈ s, F z ⁻¹' Set.Iio u) = (1-p)^s.card := by
  have he := iIndepFun_iff_measure_inter_preimage_eq_mul.mp hi s (sets := fun _ => Set.Iio u)
    (fun _ _ => measurableSet_Iio)
  rw [measureReal_def,he,ENNReal.toReal_prod,← Finset.prod_const]
  refine Finset.prod_congr rfl fun z _ => ?_
  have hx : F z ⁻¹' Set.Iio u = {ω | u ≤ F z ω}ᶜ := by ext; simp
  rw [← measureReal_def,hx,probReal_compl_eq_one_sub (measurableSet_le measurable_const (hm z)),hp]

theorem singleton_le_upRight {n : ℕ} {x : Point}
    (hx : x ∈ Finset.Icc (0,0) ((n:ℤ),(n:ℤ))) (f : Point → ℝ) :
    f x ≤ upRight n f := by
  have h : Chain n [x] := by simp [Chain,Finset.mem_Icc.mp hx]
  simpa using h.le_upRight f

theorem markov_square (hi : iIndepFun F μ) (hm : ∀ z, Measurable (F z))
    (hf : ∀ z, Integrable (F z) μ) (hp : ∀ z, μ.real {ω | u ≤ F z ω} = p)
    (n : ℕ) (h : (∫ ω, upRight n (fun z => F z ω) ∂μ) ≤ u/2) (hu : 0 < u) :
    ((n:ℝ)+1)^2*p ≤ 1 := by
  let S := Finset.Icc ((0,0):Point) ((n:ℤ),(n:ℤ))
  let G := fun ω => upRight n (fun z => F z ω)
  have he : μ.real {ω | u ≤ G ω} ≤ 1/2 := by
    have hx := (mul_meas_ge_le_integral_of_nonneg (f := G)
      (ae_of_all _ fun _ => upRight_nonneg _ _) (integrable_upRight hm hf n) u).trans h
    apply le_of_mul_le_mul_left _ hu
    linarith
  have hs : {ω | u ≤ G ω}ᶜ ⊆ ⋂ z ∈ S, F z ⁻¹' Set.Iio u := by
    intro ω hw
    exact Set.mem_iInter₂.mpr fun z hz =>
      (singleton_le_upRight hz (fun x => F x ω)).trans_lt (lt_of_not_ge hw)
  have hq := measureReal_mono (μ := μ) hs
  rw [probReal_compl_eq_one_sub (measurableSet_le measurable_const (measurable_upRight hm n)),
    miss_probability hi hp hm] at hq
  have h₀ : 0 ≤ p := (hp 0) ▸ measureReal_nonneg
  have h₁ : p ≤ 1 := (hp 0) ▸ measureReal_le_one
  have hx := miss_bound h₀ h₁ S.card (by linarith)
  have hc : S.card = (n+1)^2 := by
    unfold S
    rw [Finset.card_Icc_prod]
    simp [Int.card_Icc,sq]
  rwa [hc,Nat.cast_pow,Nat.cast_add,Nat.cast_one] at hx

theorem square_tail (hi : iIndepFun F μ) (hm : ∀ z, Measurable (F z))
    (hf : ∀ z, Integrable (F z) μ) (hp : ∀ z, μ.real {ω | u ≤ F z ω} = p)
    (hK : 0 < K) (h : ∀ n, (∫ ω, upRight n (fun z => F z ω) ∂μ) ≤ K*(n+1))
    (hu : 0 < u) : p ≤ (4*K)^2 / u^2 := by
  have h₀ : 0 ≤ p := (hp 0) ▸ measureReal_nonneg
  have h₁ : p ≤ 1 := (hp 0) ▸ measureReal_le_one
  rw [le_div_iff₀ (by positivity),mul_comm]
  rcases lt_or_ge u (2*K) with hu'|hu'
  · exact (mul_le_of_le_one_right (by positivity) h₁).trans
      (pow_le_pow_left₀ hu.le (by linarith) 2)
  let n := ⌊u/(2*K)⌋₊-1
  have hx : 0 < ⌊u/(2*K)⌋₊ := Nat.floor_pos.mpr ((one_le_div (by positivity)).mpr hu')
  have he : n+1 = ⌊u/(2*K)⌋₊ := by unfold n; omega
  have hh := Nat.floor_le (by positivity : 0 ≤ u/(2*K))
  have hJ := Nat.lt_floor_add_one (u/(2*K))
  rw [← he,Nat.cast_add,Nat.cast_one,le_div_iff₀ (by positivity)] at hh
  rw [← he,Nat.cast_add,Nat.cast_one,div_lt_iff₀ (by positivity)] at hJ
  have ht := markov_square hi hm hf hp n ((h n).trans (by linarith)) hu
  have hv : u ≤ 4*K*(n+1) := by
    linarith [mul_nonneg hK.le (Nat.cast_nonneg (α := ℝ) n)]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.le hv 2) h₀).trans
  rw [mul_pow,mul_assoc]
  exact mul_le_of_le_one_right (by positivity) ht

end
end KPZ.Junction
