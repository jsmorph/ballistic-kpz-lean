module

public import KPZ.Penalty.Basic

@[expose] public section

namespace KPZ.Road

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

structure Parameters (s : ℝ) (M : ℕ) : Prop where
  positive : 0 < s
  small : s < 1/10
  mesh : 0 < M
  period : ∃ k : ℕ, (k:ℝ) = s*M

structure Admissible (M n : ℕ) (w : ℝ) : Prop where
  length : 0 < n
  positive : 0 < w
  upper : w ≤ 199/200
  time : M ∣ n
  space : ∃ x : ℕ, M ∣ x ∧ (x:ℝ) = n*w

variable {s w u : ℝ} {M n k : ℕ}

theorem Parameters.divisible (h : Parameters s M) (hk : M ∣ k) :
    ∃ i : ℕ, (i:ℝ) = s*k := by
  obtain ⟨t,rfl⟩ := hk
  obtain ⟨r,hr⟩ := h.period
  exact ⟨r*t,by rw [Nat.cast_mul,Nat.cast_mul,hr,mul_assoc]⟩

theorem Admissible.mul (h : Admissible M n w) (hk : 0 < k) : Admissible M (k*n) w := by
  obtain ⟨x,hx,he⟩ := h.space
  exact ⟨Nat.mul_pos hk h.length,h.positive,h.upper,dvd_mul_of_dvd_right h.time k,
    k*x,dvd_mul_of_dvd_right hx k,by rw [Nat.cast_mul,Nat.cast_mul,he,mul_assoc]⟩

theorem Admissible.mesh_lower (h : Admissible M n w) : (M:ℝ) ≤ n*w := by
  obtain ⟨x,hx,he⟩ := h.space
  have hp := mul_pos (Nat.cast_pos.mpr h.length) h.positive
  rw [← he] at hp ⊢
  exact Nat.cast_le.mpr (Nat.le_of_dvd (Nat.cast_pos.mp hp) hx)

theorem Admissible.round_down (hm : 0 < M) (hn : 0 < n) (ht : M ∣ n)
    (h : (M:ℝ) ≤ n*u) (hu : u ≤ 199/200) :
    ∃ w, Admissible M n w ∧ w ≤ u ∧ n*u-M < n*w := by
  let k := ⌊(n:ℝ)*u/M⌋₊
  have hm' : 0 < (M:ℝ) := by positivity
  have hn' : 0 < (n:ℝ) := by positivity
  have hk : 1 ≤ k := (Nat.le_floor_iff (by exact div_nonneg (hm'.le.trans h) hm'.le)).mpr (by
    rw [Nat.cast_one,le_div_iff₀ hm',one_mul]
    exact h)
  have hL : (↑(k*M):ℝ) ≤ n*u := by
    rw [Nat.cast_mul,← le_div_iff₀ hm']
    exact Nat.floor_le (div_nonneg (hm'.le.trans h) hm'.le)
  have hU : (n:ℝ)*u < ((k:ℝ)+1)*M :=
    (div_lt_iff₀ hm').mp (Nat.lt_floor_add_one _)
  have hw : (↑(k*M):ℝ)/n ≤ u := by rwa [div_le_iff₀ hn',mul_comm u]
  have he : (n:ℝ)*((↑(k*M):ℝ)/n) = (↑(k*M):ℝ) := mul_div_cancel₀ _ hn'.ne'
  refine ⟨_,⟨hn,by positivity,hw.trans hu,ht,k*M,dvd_mul_left _ _,he.symm⟩,hw,?_⟩
  rw [he,Nat.cast_mul]
  linarith

end
end KPZ.Road
