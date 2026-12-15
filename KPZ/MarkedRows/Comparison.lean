module

public import KPZ.MarkedRows.Observed

@[expose] public section

namespace KPZ.MarkedRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Barrier Fields Centered Gain Real

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {n : ℕ} {s : ℝ≥0} {a b u v p A C D E K L U δ ε : ℝ}

namespace Coupling

variable {Y : Slice → ℝ} {G : Set Slice} {W : Coupling μ s n} {T : W.Route D}

def indicator (W : Coupling μ s n) (u : ℝ) (i : Fin n) : Ω → ℝ :=
  {ω | u < W.increase i ω}.indicator 1

def effort (T : W.Route D) (ε : ℝ) (H J : Ω → ℝ) (F : Fin n → Ω → ℝ) (ω : Ω) :=
  2*ε*(8*(∑ i, T.R i ω)+H ω+J ω) + ∑ i, F i ω

theorem compare_all {B : Set Ω} {F : Fin n → Ω → ℝ} {H J : Ω → ℝ}
    (hs : 2 ≤ spatialWidth s) (hε : 0 < ε) (hC : 0 < C) (hY : ∀ ω, 0 ≤ Y ω)
    (h : Accurate s ε U C p Y G) (hG : ∀ ω ∉ B, Covered T U G ω)
    (hF : ∀ i ω, 0 ≤ F i ω) (hf : ∀ i ω, ω ∈ B → W.increase i ω ^ 2 ≤ F i ω)
    (hH : ∀ᵐ ω ∂μ, (∑ i, observed T Y W.old i ω ^ p) ≤ H ω + 3*∑ i, T.R i ω)
    (hJ : ∀ᵐ ω ∂μ, (∑ i, observed T Y W.new i ω ^ p) ≤ J ω + 3*∑ i, T.R i ω)
    (u : ℝ) :
    ∀ᵐ ω ∂μ, (∑ i, W.increase i ω ^ 2) ≤
      n*u^2 + 4*C*(∑ i, W.indicator u i ω) + effort T ε H J F ω := by
  filter_upwards [W.regular,T.path,hH,hJ] with ω ⟨ho,hr⟩ hx h₁ h₂
  let M (i : Fin n) := 2*T.R i ω + observed T Y W.old i ω ^ p + observed T Y W.new i ω ^ p
  have hm (i) : 0 ≤ 2*ε*M i :=
    mul_nonneg (by positivity) (add_nonneg (add_nonneg (by linarith [T.one i ω])
      (rpow_nonneg (hY _) _)) (rpow_nonneg (hY _) _))
  have hi (i : Fin n) : W.increase i ω ^ 2 ≤
      u^2 + 4*C*W.indicator u i ω + (2*ε*M i + F i ω) := by
    have ht : 0 ≤ 4*C*W.indicator u i ω := mul_nonneg (by positivity)
      (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    by_cases hb : ω ∈ B
    · exact (hf i ω hb).trans (le_add_of_nonneg_of_le
        (add_nonneg (sq_nonneg _) ht) (le_add_of_nonneg_left (hm i)))
    rcases le_or_gt (W.increase i ω) u with hu|hu
    · exact (pow_le_pow_left₀ (W.increase_nonneg _ _) hu 2).trans
        (le_add_of_le_of_nonneg (le_add_of_nonneg_right ht) (add_nonneg (hm i) (hF _ _)))
    have he : W.indicator u i ω = 1 := Set.indicator_of_mem hu _
    have hh : W.increase i ω^2 ≤ 2*ε*M i+4*C :=
      local_bound hs h (hG ω hb) ho hx i (hr i)
    rw [he,mul_one]
    linarith only [hh,sq_nonneg u,hF i ω]
  apply (Finset.sum_le_sum (fun i _ => hi i)).trans
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,← Finset.mul_sum]
  refine add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl)
  unfold M
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  linarith only [h₁,h₂]

theorem effort_mean {F : Fin n → Ω → ℝ} {H J : Ω → ℝ} (T : W.Route D) (hε : 0 < ε)
    (hi : Integrable H μ) (hi' : (∫ ω, H ω ∂μ) ≤ L*n)
    (hj : Integrable J μ) (hj' : (∫ ω, J ω ∂μ) ≤ L*n)
    (hf : ∀ i, Integrable (F i) μ) (hf' : ∀ i, (∫ ω, F i ω ∂μ) ≤ b) :
    Integrable (effort T ε H J F) μ ∧
    (∫ ω, effort T ε H J F ω ∂μ) ≤ (2*ε*(8*D+2*L)+b)*n := by
  let V (ω : Ω) := 8*(∑ i, T.R i ω)+H ω
  have h₁ : Integrable V μ := (T.cost.const_mul 8).add hi
  have h₂ : Integrable (fun ω => 2*ε*(V ω+J ω)) μ := (h₁.add hj).const_mul _
  have h₃ := integrable_finsetSum Finset.univ (fun i _ => hf i)
  refine ⟨h₂.add h₃,?_⟩
  change (∫ ω, 2*ε*(V ω+J ω) + ∑ i, F i ω ∂μ) ≤ _
  rw [integral_add h₂ h₃,integral_const_mul,integral_add h₁ hj,integral_finsetSum _ (fun i _ => hf i)]
  unfold V
  rw [integral_add (T.cost.const_mul 8) hi,integral_const_mul]
  have h₄ : (∑ i, ∫ ω, F i ω ∂μ) ≤ (n:ℝ)*b :=
    (Finset.sum_le_sum (fun i _ => hf' i)).trans_eq (by simp)
  linarith only [h₄,mul_le_mul_of_nonneg_left T.mean hε.le,
    mul_le_mul_of_nonneg_left hi' hε.le,mul_le_mul_of_nonneg_left hj' hε.le]

end Coupling

end
end KPZ.MarkedRows
