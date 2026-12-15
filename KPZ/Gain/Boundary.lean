module

public import KPZ.Gain.Frequency

@[expose] public section

namespace KPZ.Gain

open MeasureTheory ProbabilityTheory Filter Real
open Response Response.Coordinates
open scoped ENNReal NNReal
noncomputable section

variable {n N M : ℕ} {K : Type} {s : ℝ≥0}

open Range Fields Calibration Barrier
open CurvatureVariance.Infra.Entropy

variable {L T : ℕ} {P : Partition s K} {u δ α : ℝ}
open MarkedRows
open scoped BigOperators
variable {C : ℝ} {i : Fin n} {k : K}

namespace Selection

variable (q : Selection s n C)

theorem miss_probability [Fintype K] [NeZero M] (hs : 0 < s) (hn : 1 ≤ n)
    (hL : 0 < L) (hP : P.Fits L M (n*L)) :
    (∑ i, 𝔼 m : Fin M, (grid s n).real (q.missed P i m)) ≤ 48*C/L*n := by
  classical
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hh (i : Fin n) :
      (𝔼 m : Fin M, (grid s n).real (q.missed P i m)) ≤
        24*((∫ ω, q.R i ω ∂grid s n)/L+(∫ ω, q.length ω ∂grid s n)/(n*L)) := by
    have hp := spatialWidth_pos hs
    have hM := NeZero.pos M
    have hu := count_bound (μ:=grid s n) (fun m : Fin M => q.missed P i m)
      (fun _ => q.missed_measurable _ _ _) ((((q.ir i).div_const (L:ℝ)).add
        (q.length_integrable.div_const ((n:ℝ)*L))).const_mul ((M:ℝ)*24)) (by
        filter_upwards [q.distance hs] with ω hω
        apply le_trans _ ((hP.misses (q.x ω i) (q.R i ω) (q.one i ω)).trans ?_)
        · apply le_of_eq
          congr 2
          apply Finset.filter_congr
          intro m _
          rfl
        simp only [Pi.add_apply,Nat.cast_mul]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply add_le_add le_rfl
        rw [← mul_div_mul_right (q.length ω) ((n:ℝ)*L) hp.ne']
        gcongr
        exact hω i)
    simp only [Pi.add_apply, integral_const_mul, integral_add ((q.ir i).div_const _)
      (q.length_integrable.div_const _), integral_div] at hu
    rw [Finset.expect_eq_sum_div_card,Finset.card_univ,Fintype.card_fin]
    apply (div_le_iff₀ (by positivity : 0 < (M:ℝ))).mpr
    exact hu.trans_eq (by ring)
  apply (Finset.sum_le_sum fun i _ => hh i).trans
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  apply le_trans (b:=24*(C*n/L+n*(C*n/(n*L))))
  · gcongr
    · exact q.total
    · exact q.length_mean
  exact le_of_eq (by field_simp; ring)

end Selection

end
end KPZ.Gain
