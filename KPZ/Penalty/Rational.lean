module

public import KPZ.Penalty.Shape

@[expose] public section

namespace KPZ.Penalty

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

variable {Λ n : ℕ} {x : ℤ}

theorem attainable_iff (hΛ : 0 < Λ) (hn : 0 < n) :
    |(x:ℝ)/(n*(tau Λ:ℝ))| ≤ (Λ:ℝ)^10 ↔ x.natAbs ≤ n := by
  rw [← velocity_iff hΛ,scaled_velocity hΛ,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)),
    div_le_iff₀ (by positivity),one_mul,abs_cast_iff]

theorem rational_velocity (hΛ : 0 < Λ) (q : ℚ) (hq : |(q:ℝ)| ≤ (Λ:ℝ)^10) :
    ∃ (n : ℕ) (x : ℤ), 0 < n ∧ x.natAbs ≤ n ∧ (q:ℝ) = (x:ℝ)/(n*(tau Λ:ℝ)) := by
  have hn : 0 < q.den * Λ^10 := Nat.mul_pos q.den_pos (pow_pos hΛ _)
  have he : (q:ℝ) = (q.num:ℝ) / ((↑(q.den * Λ^10):ℝ)*(tau Λ:ℝ)) := by
    rw [Nat.cast_mul,Nat.cast_pow,mul_assoc,mul_comm _ (tau Λ:ℝ),tau_mul hΛ,
      mul_one,Rat.cast_def]
  exact ⟨_,_,hn,(attainable_iff hΛ hn).mp (he ▸ hq),he⟩

theorem shape_sup (hΛ : 0 < Λ) (hn : 0 < n) (hx : x.natAbs ≤ n) :
    sSup {r | ∃ k : ℕ, 0 < k ∧ r = mean Λ (k*n) (k*x) / ((↑(k*n):ℝ)*(tau Λ:ℝ))} =
      shape Λ ((x:ℝ)/(n*(tau Λ:ℝ))) := by
  refine IsLUB.csSup_eq ⟨?_,?_⟩ ⟨_,1,by decide,rfl⟩
  · rintro _ ⟨k,hk,rfl⟩
    have hkn := Nat.mul_pos hk hn
    have hkn' := mul_pos (Nat.cast_pos.mpr hkn) (tau_real_pos hΛ)
    have hx' : ((k:ℤ)*x).natAbs ≤ k*n := by
      rw [Int.natAbs_mul,Int.natAbs_natCast]
      exact Nat.mul_le_mul_left _ hx
    have he : (((k:ℤ)*x:ℤ):ℝ)/((↑(k*n):ℝ)*(tau Λ:ℝ)) = (x:ℝ)/(n*(tau Λ:ℝ)) := by
      rw [Int.cast_mul,Int.cast_natCast,Nat.cast_mul,mul_assoc,mul_div_mul_left _ _ (by positivity)]
    rw [div_le_iff₀ hkn',← he]
    exact mean_le_shape hΛ hkn hx'
  · intro r hr
    apply le_of_tendsto (shape_limit hΛ hn hx)
    filter_upwards [eventually_gt_atTop 0] with k hk using hr ⟨k,hk,rfl⟩

end
end KPZ.Penalty
