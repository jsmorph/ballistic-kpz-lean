module

public import KPZ.ShapeLimit
public import KPZ.ShapeError
public import KPZ.Horizontal
public import KPZ.FreeTail

@[expose] public section

namespace KPZ

open Filter Topology Real
noncomputable section

theorem shape_even (x : ℝ) {y : ℝ} (hy : 0 ≤ y) : shape (-x) y = shape x y := by
  have hx : Tendsto (fun n : ℕ => (↑(-⌊n*x⌋) : ℝ) / n) atTop (𝓝 (-x)) := by
    simpa [neg_div] using (roundX x).neg
  exact tendsto_nhds_unique (shape_along hy hx (roundY hy))
    ((shape_limit x hy).congr fun _ => by rw [mu_even]; rfl)

theorem shape_mono (x : ℝ) : MonotoneOn (shape x) (Set.Ici 0) := by
  intro y hy z hz h
  exact le_of_tendsto_of_tendsto' (shape_limit x hy) (shape_limit x hz) fun n =>
    div_le_div_of_nonneg_right (mu_mono _ (Nat.floor_mono
      (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)))) (Nat.cast_nonneg _)

theorem shape_horizontal (x : ℝ) : shape x 0 = |x| := by
  refine tendsto_nhds_unique (shape_limit x le_rfl) ((roundX x).abs.congr fun n => ?_)
  simp [rounded,mu_horizontal,abs_div]

theorem shape_upper (x : ℝ) {y : ℝ} (hy : 0 ≤ y) : shape x y ≤ |x| + y := by
  apply le_of_tendsto_of_tendsto' (shape_limit x hy) ((roundX x).abs.add (roundY hy))
  intro n
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n),← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  simpa [rounded] using mu_upper ⌊n*x⌋ ⌊n*y⌋₊

theorem shape_lower_x (x : ℝ) {y : ℝ} (hy : 0 ≤ y) : |x| ≤ shape x y :=
  (shape_horizontal x).symm.le.trans (shape_mono x Set.self_mem_Ici hy hy)

theorem shape_lower_y (x : ℝ) {y : ℝ} (hy : 0 ≤ y) : y / speed ≤ shape x y := by
  apply le_of_tendsto_of_tendsto' ((roundY hy).div_const speed) (shape_limit x hy)
  intro n
  rw [div_right_comm]
  exact div_le_div_of_nonneg_right ((free_speed _).trans (freeMean_le_mu _ _)) (Nat.cast_nonneg _)

theorem shape_lower (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    (1+speed)⁻¹ * (|x| + y) ≤ shape x y := by
  rw [inv_mul_le_iff₀ (add_pos zero_lt_one speed_pos)]
  have hh := (div_le_iff₀ speed_pos).mp (shape_lower_y x hy)
  linarith [shape_lower_x x hy]

theorem shape_lipschitz (x u : ℝ) {y v : ℝ} (hy : 0 ≤ y) (hv : 0 ≤ v) :
    |shape x y - shape u v| ≤ |x-u| + |y-v| := by
  apply le_of_tendsto_of_tendsto' (((shape_limit x hy).sub (shape_limit u hv)).abs)
    (((roundX x).sub (roundX u)).abs.add ((roundY hy).sub (roundY hv)).abs)
  intro n
  simp only [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n),← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  simpa [rounded] using mu_lipschitz ⌊n*x⌋ ⌊n*u⌋ ⌊n*y⌋₊ ⌊n*v⌋₊

theorem shape_le_mu (x : ℤ) (k : ℕ) : shape x k ≤ mu x k := by
  have h (n : ℕ) : mu (n*x) (n*k) ≤ n * mu x k := by
    induction n with
    | zero => simpa using mu_upper 0 0
    | succ n ih =>
      rw [Nat.cast_succ,Nat.cast_succ,add_mul,one_mul,Nat.succ_mul,add_mul,one_mul]
      exact (mu_subadd _ _ _ _).trans (add_le_add ih le_rfl)
  apply le_of_tendsto (lattice_limit x k)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < n),mul_comm (mu x k)]
  exact h n

theorem mu_iterate (n : ℕ) (x : ℤ) (k : ℕ) :
    mu x k - 4160 * shapeError (radius x k) ≤ mu (2^n*x) (2^n*k) / (2 : ℝ)^n := by
  induction n generalizing x k with
  | zero =>
    have h := shapeError_pos (show (1 : ℝ) ≤ radius x k by exact_mod_cast radius_pos x k)
    simp only [pow_zero,one_mul,div_one]
    linarith
  | succ n ih =>
    have hr : (1 : ℝ) ≤ radius x k := by exact_mod_cast radius_pos x k
    by_cases h : 2 ≤ (radius x k : ℝ)
    · have he : (radius (2*x) (2*k) : ℝ) ≤ 2 * radius x k := by
        unfold radius
        rw [Int.natAbs_mul,show (2 : ℤ).natAbs = 2 by rfl]
        push_cast
        linarith
      have h₁ := shapeError_mono
        (show (1 : ℝ) ≤ radius (2*x) (2*k) by exact_mod_cast radius_pos (2*x) (2*k)) he
      rw [pow_succ,pow_succ,pow_succ,mul_assoc,mul_assoc,← div_div]
      linarith [mu_double x k,ih (2*x) (2*k),shapeError_double h]
    · have he : radius x k < 2 := by exact_mod_cast lt_of_not_ge h
      have hz : x = 0 ∧ k = 0 := by unfold radius at he; omega
      apply le_trans _ (div_nonneg (mu_nonneg _ _) (by positivity))
      have hm := mu_upper x k
      rw [show x.natAbs = 0 by omega,hz.2,Nat.cast_zero,add_zero] at hm
      rw [← hz.2] at hm
      linarith [shapeError_pos hr]

theorem mean_shape (x : ℤ) (k : ℕ) :
    0 ≤ mu x k - shape x k ∧ mu x k - shape x k ≤ 4160 * shapeError (radius x k) := by
  refine ⟨sub_nonneg.mpr (shape_le_mu x k),?_⟩
  have h := (lattice_limit x k).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 2))
  have hu : mu x k - 4160 * shapeError (radius x k) ≤ shape x k := by
    apply ge_of_tendsto h
    exact Eventually.of_forall fun n => by simpa [Function.comp] using mu_iterate n x k
  linarith

end
end KPZ
