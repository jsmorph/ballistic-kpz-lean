module

public import KPZ.Targets
public import Mathlib.Analysis.Subadditive
public import Mathlib.Topology.Algebra.Order.Floor

@[expose] public section

namespace KPZ

open Filter Topology Real
noncomputable section

def rounded (x y : ℝ) (n : ℕ) := mu ⌊n*x⌋ ⌊n*y⌋₊

def shape (x y : ℝ) := limUnder atTop (fun n : ℕ => rounded x y n / n)

theorem rounded_subadd (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    Subadditive (fun n => rounded x y n + 4) := by
  intro m n
  simp only [rounded]
  generalize h : (m : ℝ)*x = a
  generalize g : (n : ℝ)*x = b
  generalize i : (m : ℝ)*y = c
  generalize j : (n : ℝ)*y = d
  rw [Nat.cast_add,add_mul,add_mul,h,g,i,j]
  have hc : 0 ≤ c := i ▸ mul_nonneg (Nat.cast_nonneg _) hy
  have hd : 0 ≤ d := j ▸ mul_nonneg (Nat.cast_nonneg _) hy
  have hx : |(↑(⌊a+b⌋ : ℤ) : ℝ) - (↑⌊a⌋ + ↑⌊b⌋)| ≤ 2 := by
    apply abs_le.mpr
    constructor <;> linarith [Int.floor_le a,Int.floor_le b,Int.floor_le (a+b),
      Int.lt_floor_add_one a,Int.lt_floor_add_one b,Int.lt_floor_add_one (a+b)]
  have hv : |(↑⌊c+d⌋₊ : ℝ) - (↑⌊c⌋₊ + ↑⌊d⌋₊)| ≤ 2 := by
    apply abs_le.mpr
    constructor <;> linarith [Nat.floor_le hc,Nat.floor_le hd,Nat.floor_le (add_nonneg hc hd),
      Nat.lt_floor_add_one c,Nat.lt_floor_add_one d,Nat.lt_floor_add_one (c+d)]
  have hl := (le_abs_self _).trans (mu_lipschitz ⌊a+b⌋ (⌊a⌋+⌊b⌋) ⌊c+d⌋₊ (⌊c⌋₊+⌊d⌋₊))
  simp at hl
  linarith [mu_subadd ⌊a⌋ ⌊b⌋ ⌊c⌋₊ ⌊d⌋₊]

theorem shape_limit (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    Tendsto (fun n : ℕ => rounded x y n / n) atTop (𝓝 (shape x y)) := by
  have hb : BddBelow (Set.range fun n : ℕ => (rounded x y n + 4) / n) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    exact div_nonneg (add_nonneg (mu_nonneg _ _) (by norm_num)) (Nat.cast_nonneg _)
  have hl := ((rounded_subadd x hy).tendsto_lim hb).sub
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 4)
  simp only [add_div,add_sub_cancel_right,sub_zero] at hl
  rw [shape,hl.limUnder_eq]
  exact hl

theorem rounded_limit {x : ℝ} {a : ℕ → ℝ}
    (ha : ∀ n, a n ≤ n*x) (hb : ∀ n, n*x < a n + 1) :
    Tendsto (fun n : ℕ => a n / n) atTop (𝓝 x) := by
  have hl := ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1).const_sub x
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [le_div_iff₀ (by positivity),sub_mul,div_mul_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)]
    linarith [hb n]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact ha _

theorem roundX (x : ℝ) :
    Tendsto (fun n : ℕ => (⌊n*x⌋ : ℝ) / n) atTop (𝓝 x) :=
  rounded_limit (fun _ => Int.floor_le _) fun _ => Int.lt_floor_add_one _

theorem roundY {y : ℝ} (hy : 0 ≤ y) :
    Tendsto (fun n : ℕ => (⌊n*y⌋₊ : ℝ) / n) atTop (𝓝 y) :=
  rounded_limit (fun _ => Nat.floor_le (by positivity)) fun _ => Nat.lt_floor_add_one _

theorem shape_along {x y : ℝ} (hy : 0 ≤ y) {i : ℕ → ℤ} {j : ℕ → ℕ}
    (hi : Tendsto (fun n : ℕ => (i n : ℝ) / n) atTop (𝓝 x))
    (hj : Tendsto (fun n : ℕ => (j n : ℝ) / n) atTop (𝓝 y)) :
    Tendsto (fun n : ℕ => mu (i n) (j n) / n) atTop (𝓝 (shape x y)) := by
  have he := ((hi.sub (roundX x)).abs).add (hj.sub (roundY hy)).abs
  simp only [sub_self,abs_zero,add_zero] at he
  have h : Tendsto (fun n : ℕ => mu (i n) (j n) / (n : ℝ) - rounded x y n / n) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero,Real.norm_eq_abs]
    refine squeeze_zero (fun _ => abs_nonneg _) (fun n => ?_) he
    simp only [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n),← add_div]
    exact div_le_div_of_nonneg_right (by
      simpa [rounded] using mu_lipschitz (i n) ⌊n*x⌋ (j n) ⌊n*y⌋₊) (Nat.cast_nonneg _)
  simpa only [zero_add,sub_add_cancel] using h.add (shape_limit x hy)

theorem lattice_limit (x : ℤ) (k : ℕ) :
    Tendsto (fun n : ℕ => mu (n*x) (n*k) / n) atTop (𝓝 (shape x k)) := by
  apply shape_along (Nat.cast_nonneg _)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    push_cast
    field_simp
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    push_cast
    field_simp

theorem shape_subadd (x u : ℝ) {y v : ℝ} (hy : 0 ≤ y) (hv : 0 ≤ v) :
    shape (x+u) (y+v) ≤ shape x y + shape u v := by
  have hx := (roundX x).add (roundX u)
  have hz := (roundY hy).add (roundY hv)
  simp only [← add_div,← Int.cast_add] at hx
  simp only [← add_div,← Nat.cast_add] at hz
  apply le_of_tendsto_of_tendsto' (shape_along (add_nonneg hy hv) hx hz)
    ((shape_limit x hy).add (shape_limit u hv))
  intro n
  rw [← add_div]
  exact div_le_div_of_nonneg_right (mu_subadd _ _ _ _) (Nat.cast_nonneg n)

theorem shape_zero : shape 0 0 = 0 := by
  have he : mu 0 0 = 0 := le_antisymm (by simpa using mu_upper 0 0) (mu_nonneg _ _)
  have hl := shape_limit 0 le_rfl
  simp [rounded,he] at hl
  exact hl.symm

theorem rescale_limit {z a : ℝ} (hz : 0 < z) {f : ℕ → ℝ}
    (hf : Tendsto (fun n : ℕ => f n / n) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => f ⌊n*z⌋₊ / n) atTop (𝓝 (z*a)) := by
  have ht := tendsto_nat_floor_atTop.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hz)
  refine ((roundY hz.le).mul (hf.comp ht)).congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
  change 0 < ⌊(n : ℝ)*z⌋₊ at hn
  simp only [Function.comp_apply]
  rw [div_mul_eq_mul_div,mul_div_cancel₀ _ (by positivity)]

theorem shape_smul (x : ℝ) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    shape (z*x) (z*y) = z * shape x y := by
  rcases hz.eq_or_lt with h|h
  · simp [← h,shape_zero]
  exact tendsto_nhds_unique
    (shape_along (i := fun n => ⌊(↑⌊(n : ℝ)*z⌋₊ : ℝ)*x⌋)
      (j := fun n => ⌊(↑⌊(n : ℝ)*z⌋₊ : ℝ)*y⌋₊) (mul_nonneg hz hy)
      (rescale_limit (f := fun n => ⌊n*x⌋) h (roundX x))
      (rescale_limit (f := fun n => ⌊n*y⌋₊) h (roundY hy)))
    (rescale_limit h (shape_limit x hy))

theorem shape_convex :
    ConvexOn ℝ {p : ℝ × ℝ | 0 ≤ p.2} (fun p => shape p.1 p.2) := by
  constructor
  · intro x hx y hy a b ha hb _
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  intro x hx y hy a b ha hb _
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  rw [← shape_smul _ hx ha,← shape_smul _ hy hb]
  exact shape_subadd _ _ (mul_nonneg ha hx) (mul_nonneg hb hy)

end
end KPZ
