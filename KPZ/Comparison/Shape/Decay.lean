module

public import KPZ.Comparison.Shape.Coherence

@[expose] public section

namespace KPZ.Comparison.Shape

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals Endpoint

variable {q r z x y p v w b α ε η δ D M A H C R K L U E : ℝ} {t h T : ℝ≥0}
  {i j k : ℤ} {ω : Slice} {ρ : Timeline}
  {N l m : ℕ} {n : ℝ≥0} {a d e u : ℝ}
  {S : Set ℝ} {f g : ℝ} {o : ℤ}

theorem weight_decay (hn : 0 < n) (ht : 0 < t) (h : t ≤ T) (hr : 1 ≤ r) (hδ : 0 < δ)
    (x : ℝ) : weight n t x r ≤
      (1+δ⁻¹)*weight n T x r*((T:ℝ)/t)^δ := by
  have ht' : 0 < (t:ℝ) := ht
  have hT : 0 < (T:ℝ) := ht.trans_le h
  let R := (T:ℝ)/t
  have hR : 1 ≤ R := (one_le_div ht').mpr h
  have hR' := zero_lt_one.trans_le hR
  have hv := weight_transfer hn ht (show (T:ℝ) ≤ R*t by unfold R; rw [div_mul_cancel₀ _ ht'.ne'])
    (ht.trans_le h) hR x r
  have hw := hr.trans (weight_ge hn T x r)
  have hl : log R ≤ δ⁻¹*(R^δ) := by
    have hu := log_le_sub_one_of_pos (show 0 < R^δ by positivity)
    rw [log_rpow hR'] at hu
    rw [← div_eq_inv_mul,le_div_iff₀ hδ]
    linarith
  have hz := one_le_rpow hR hδ.le
  have h₁ := le_mul_of_one_le_right (show 0 ≤ weight n T x r by linarith) hz
  have h₂ := le_mul_of_one_le_left (show 0 ≤ δ⁻¹*R^δ by positivity) hw
  change weight n t x r ≤ (1+δ⁻¹)*weight n T x r*R^δ
  linarith only [h₁,h₂,hv,hl]

def errorScale (n t : ℝ≥0) (x r p : ℝ) := weight n t x r^p*beta t

theorem error_one (hn : 0 < n) (hr : 1 ≤ r) (hp : 0 ≤ p) (t : ℝ≥0) (x : ℝ) :
    1 ≤ errorScale n t x r p :=
  one_le_mul_of_one_le_of_one_le (one_le_rpow (hr.trans (weight_ge hn _ _ _)) hp) (beta_one_le _)

theorem error_decay (hg : BetaGrowth) (hp : 0 < p) :
    ∃ c η : ℝ, 0 < c ∧ 0 < η ∧ ∀ n t T : ℝ≥0, 0 < n → 1 ≤ t → t ≤ T →
      ∀ x r : ℝ, 1 ≤ r → errorScale n t x r p ≤
        c*errorScale n T x r p*((T:ℝ)/t) ^ (-η) := by
  obtain ⟨c,η,hc,hη,hg⟩ := hg
  let δ := (η/2)/p
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨(1+δ⁻¹)^p / c,η/2,by positivity,by positivity,?_⟩
  intro n t T hn ht h x r hr
  have ht' := zero_lt_one.trans_le ht
  have hT := ht'.trans_le h
  have ht₀ : 0 < (t:ℝ) := ht'
  have hT₀ : 0 < (T:ℝ) := hT
  have hm := zero_lt_one.trans_le (hr.trans (weight_ge hn t x r))
  have hw := zero_lt_one.trans_le (hr.trans (weight_ge hn T x r))
  let R := (T:ℝ)/t
  have hR : 0 < R := by unfold R; positivity
  have ha : beta t ≤ beta T / (c*R^η) :=
    (le_div_iff₀ (by positivity)).mpr (by
      rw [mul_comm]
      exact (le_div_iff₀ (beta_pos t)).mp (hg t T ht h))
  have h₁ := Real.rpow_le_rpow hm.le (weight_decay hn ht' h hr hδ x) hp.le
  change weight n t x r^p ≤ ((1+δ⁻¹)*weight n T x r*R^δ)^p at h₁
  rw [mul_rpow (by positivity) (by positivity),mul_rpow (by positivity) hw.le,
    ← Real.rpow_mul hR.le,div_mul_cancel₀ _ hp.ne'] at h₁
  refine (mul_le_mul h₁ ha (beta_pos _).le (by positivity)).trans_eq ?_
  change _ = (1+δ⁻¹)^p/c * (weight n T x r^p*beta T)*R^(-(η/2))
  have h₂ : R^η = R^(η/2)*R^(η/2) :=
    by rw [← Real.rpow_add hR,add_halves]
  rw [h₂,Real.rpow_neg hR.le]
  have := Real.rpow_pos_of_pos hR (η/2)
  field_simp

theorem error_dyadic (hg : BetaGrowth) (hp : 0 < p) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℝ≥0, 0 < n → ∀ x r : ℝ, 1 ≤ r → ∀ l : ℕ,
      ∑ k ∈ Finset.range l, errorScale n (tick k) x r p ≤ D*errorScale n (tick l) x r p := by
  obtain ⟨c,η,hc,hη,h⟩ := error_decay hg hp
  let b := (2:ℝ)^(-η)
  have hb : 0 < b := by unfold b; positivity
  have hb' : b < 1 := by
    unfold b
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hη)
  have hs := summable_geometric_of_lt_one hb.le hb'
  have hw : 0 < ∑' i : ℕ, b^i :=
    zero_lt_one.trans_le (by simpa using hs.le_tsum 0 (fun _ _ => by positivity))
  refine ⟨c*(∑' i : ℕ, b^i),by positivity,?_⟩
  intro n hn x r hr l
  let E := errorScale n (tick l) x r p
  have he : 0 < E := zero_lt_one.trans_le (error_one hn hr hp.le _ _)
  have h₁ (i : ℕ) (hi : i ∈ Finset.range l) :
      errorScale n (tick (l-1-i)) x r p ≤ c*E*b^i := by
    have hi' := Finset.mem_range.mp hi
    have hv := h n (tick (l-1-i)) (tick l) hn (tick_one _)
      (tick_mono.monotone (by omega)) x r hr
    apply hv.trans
    have h₂ : (tick l:ℝ)/tick (l-1-i) = (2:ℝ)^(i+1) := by
      rw [div_eq_iff (NNReal.coe_pos.mpr (tick_pos _)).ne',tick_real,tick_real,← pow_add,
        show i+1+(l-1-i) = l by omega]
    rw [h₂,← Real.rpow_pow_comm (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hb.le hb'.le (Nat.le_succ i))
      (mul_pos hc he).le
  rw [← Finset.sum_range_reflect]
  apply (Finset.sum_le_sum h₁).trans
  rw [← Finset.mul_sum, mul_right_comm c _ E]
  exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun _ _ => by positivity)) (mul_pos hc he).le

end
end KPZ.Comparison.Shape
