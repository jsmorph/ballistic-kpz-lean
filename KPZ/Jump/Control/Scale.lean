module

public import KPZ.Jump.Control.Oscillation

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

def fluct (u : ℝ) := 1/u^35

def gapSize (u : ℝ) := buffer (u^4)

theorem fluct_pos (hu : 0 < u) : 0 < fluct u := by unfold fluct;positivity

theorem gapSize_eq (u : ℝ) : gapSize u = 1/u^72 := by
  rw [gapSize,buffer,← pow_mul]

theorem gapSize_pos (hu : 0 < u) : 0 < gapSize u := buffer_pos (pow_pos hu _)

theorem AtScale.short_time (h : AtScale (u^4) τ) : τ.val = 1/u^120 := by
  rw [h,← pow_mul]

theorem AtScale.short_width (h : AtScale (u^4) τ) (hu : 0 < u) :
    canonicalWidth τ = 1/u^80 := by rw [h.width (pow_pos hu _),← pow_mul]

theorem AtScale.short_height (h : AtScale (u^4) τ) (hu : 0 < u) :
    canonicalHeight τ = 1/u^40 := by rw [h.height (pow_pos hu _),← pow_mul]

theorem gap_sqrt (hu : 0 < u) : √(gapSize u) = 1/u^36 := by
  rw [gapSize_eq,show 1/u^72=(1/u^36)^2 by ring,sqrt_sq (by positivity)]

theorem count_rate (hu : 8 ≤ u) (hM : 0 ≤ M) (hM' : M ≤ u+2) (k : ℕ) :
    (count M (1/u^k):ℝ) ≤ u^(k+2) := by
  have hu' : 1 ≤ u := by linarith
  have h := Nat.ceil_lt_add_one (show 0 ≤ 2*M/(1/u^k) by positivity)
  unfold count
  simp only [one_div,div_inv_eq_mul] at h ⊢
  push_cast
  rw [pow_add]
  have hi : 2*M+2 ≤ u^2 := by nlinarith
  have hv := mul_le_mul_of_nonneg_left hi (show 0 ≤ u^k by positivity)
  linarith only [h,hv,one_le_pow₀ hu' (n := k)]

theorem count_gap (hu : 8 ≤ u) (hM : 1 ≤ M) (hM' : M ≤ u) :
    (count M (gapSize u):ℝ) ≤ u^74 := by
  rw [gapSize_eq]
  exact count_rate hu (zero_le_one.trans hM) (by linarith) 72

theorem union_rate (p : ℝ) (hC : 1 ≤ C) (k N : ℕ) :
    ∀ᶠ u : ℝ in atTop, ∃ v : ℝ, 1 ≤ v ∧ C*v^p ≤ u ∧
      ∀ M : ℝ, 0 ≤ M → M ≤ u+2 →
        (count M (1/u^k):ℝ)*(C*exp (-v)) ≤ 1/u^N := by
  filter_upwards [parameter p (zero_lt_one.trans_le hC) ((k+2)+N),
    eventually_ge_atTop (8:ℝ)] with u hv hu
  obtain ⟨v,hv,hw,he⟩ := hv
  refine ⟨v,hv,hw,fun M hM hM' => ?_⟩
  have hu' : 0 < u := by linarith
  have hb := (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (show -v ≤ -v/2 by linarith))
    (zero_le_one.trans hC)).trans he
  exact (mul_le_mul (count_rate hu hM hM' k) hb
    (mul_nonneg (zero_le_one.trans hC) (exp_pos _).le) (by positivity)).trans_eq
    (by rw [pow_add u (k+2) N];field_simp)

theorem Osc.mono (h : Osc M d δ f) (he : δ ≤ ε) : Osc M d ε f :=
  fun _ _ hx hy hh => (h _ _ hx hy hh).trans he

theorem brownian_control (h : Brownian.Law σ 2) (N : ℕ) :
    ∀ᶠ u : ℝ in atTop, ∀ M : ℝ, 0 ≤ M → M ≤ u+2 →
      Except (σ : Measure Line) (1/u^N) (Osc M (gapSize u) (fluct u)) := by
  have hc : 10 ≤ 4*exp 1 := by
    have he := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 1 by norm_num) 3
    norm_num [Finset.sum_range_succ,Nat.factorial] at he
    linarith
  filter_upwards [union_rate 1 (show 1 ≤ 4*exp 1 by linarith) 72 N,eventually_gt_atTop (0:ℝ)]
    with u hw hu M hM hM'
  obtain ⟨v,hv,hw,he⟩ := hw
  rw [rpow_one] at hw
  rw [← gapSize_eq] at he
  apply ((global_oscillation h M v (gapSize_pos hu)).mono (he M hM hM')).imp
  intro f hf
  apply hf.mono
  rw [Real.sqrt_mul (by norm_num),gap_sqrt hu,fluct]
  field_simp
  have hs : √21 ≤ 5 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 21)]
  nlinarith

end
end KPZ.Jump
