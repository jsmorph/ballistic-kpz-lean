module

public import KPZ.Fields.LossDoubling
public import KPZ.Fields.Cone

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration

theorem loss_abs (z : ℝ) : loss |z| = loss z := by
  rcases le_total 0 z with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,loss_even]

theorem WindowTail.angle_small (hw : WindowTail) (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ≥0 in atTop, K * angularWidth t ≤ ε := by
  have h := (tendsto_nhdsWithin_iff.mp hw.angular_tendsto).1.const_mul K
  rw [mul_zero] at h
  exact (h.eventually (gt_mem_nhds hε)).mono fun _ hi => hi.le

theorem WindowTail.loss_multiple (hw : WindowTail) {K : ℝ} (hK : 0 < K) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ t : ℝ≥0 in atTop,
      loss (K * angularWidth t) ≤ D * (beta t / (t : ℝ)) := by
  obtain ⟨A,hA,h⟩ := hw.doubling
  have hd (n : ℕ) : ∀ᶠ t : ℝ≥0 in atTop,
      loss (2^n * angularWidth t) ≤ A^n * (beta t / (t : ℝ)) := by
    induction n with
    | zero =>
      filter_upwards [eventually_gt_atTop 0] with t ht
      rw [pow_zero,pow_zero,one_mul,one_mul]
      exact loss_width_le (beta_div_pos ht).le
    | succ n ih =>
      filter_upwards [ih,eventually_gt_atTop 0,hw.angle_small (2^n) (half_pos zero_lt_one)]
        with t hi ht hm
      rw [pow_succ',pow_succ',mul_assoc,mul_assoc]
      exact (h _ (mul_pos (by positivity) (angularWidth_pos ht)) hm).trans
        (mul_le_mul_of_nonneg_left hi hA.le)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt K (by norm_num : (1 : ℝ) < 2)
  refine ⟨A^n,by positivity,?_⟩
  filter_upwards [hd n,eventually_gt_atTop 0,hw.angle_small (2^n) zero_lt_one] with t he ht hm
  have hp := angularWidth_pos ht
  have hl := mul_le_mul_of_nonneg_right hn.le hp.le
  exact (loss_mono ⟨by positivity,hl.trans hm⟩ ⟨by positivity,hm⟩ hl).trans he

private theorem loss_scale {r s A η ε : ℝ}
    (h : ∀ z : ℝ, 0 < z → z ≤ 1/2 → loss (2*z) ≤ A * loss z)
    (hr : 0 < r) (hr' : r ≤ 1/2) (hs : |s| ≤ (1+η)*r)
    (hη : 0 < η) (hη' : η ≤ 1) (he : η*A ≤ ε) :
    loss s ≤ (1+ε) * loss r := by
  have hl := loss_convex.2
    (show r ∈ Set.Icc (-1) 1 from ⟨by linarith,by linarith⟩)
    (show 2*r ∈ Set.Icc (-1) 1 from ⟨by linarith,by linarith⟩)
    (sub_nonneg.mpr hη') hη.le (sub_add_cancel _ _)
  simp only [smul_eq_mul] at hl
  rw [show (1-η)*r + η*(2*r) = (1+η)*r by ring] at hl
  have hu : (1+η)*r ≤ 1 := by nlinarith
  rw [← loss_abs s]
  apply (loss_mono ⟨abs_nonneg _,hs.trans hu⟩ ⟨by positivity,hu⟩ hs).trans
  have hn := loss_nonneg (show |r| ≤ 1 by rw [abs_of_pos hr]; linarith)
  linarith only [hl,mul_le_mul_of_nonneg_left (h r hr hr') hη.le,
    mul_le_mul_of_nonneg_right he hn,mul_nonneg hη.le hn]

theorem WindowTail.loss_change (hw : WindowTail) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ x y : ℝ,
      |x| ≤ 1/2 → |y-x| ≤ R*angularWidth t →
      loss y ≤ (1+ε) * loss x + D * (beta t / (t : ℝ)) := by
  obtain ⟨A,hA,h⟩ := hw.doubling
  let η := min (ε/A) 1
  have hη : 0 < η := lt_min (div_pos hε hA) zero_lt_one
  let K := R/η
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨D,hD,hd⟩ := hw.loss_multiple hK
  refine ⟨(1+ε)*D,by positivity,?_⟩
  filter_upwards [hd,eventually_gt_atTop 0,hw.angle_small K (half_pos zero_lt_one)]
    with t he ht hm x y hx hy
  let r := max |x| (K*angularWidth t)
  have hr : 0 < r := lt_of_lt_of_le (mul_pos hK (angularWidth_pos ht)) (le_max_right _ _)
  have hr' : r ≤ 1/2 := max_le hx hm
  have hh : |y| ≤ (1+η)*r := by
    have hd := mul_le_mul_of_nonneg_left (show K*angularWidth t ≤ r from le_max_right _ _) hη.le
    rw [← mul_assoc,show η*K = R from mul_div_cancel₀ _ hη.ne'] at hd
    linarith only [hd,hy,abs_sub_abs_le_abs_sub y x,show |x| ≤ r from le_max_left _ _]
  apply (loss_scale h hr hr' hh hη (min_le_right _ _)
    ((le_div_iff₀ hA).mp (show η ≤ ε/A from min_le_left _ _))).trans
  rw [mul_assoc,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases max_choice |x| (K * angularWidth t) with h₁|h₂
  · rw [show r = |x| from h₁,loss_abs]
    exact le_add_of_nonneg_right (mul_pos hD (beta_div_pos ht)).le
  · rw [show r = K * angularWidth t from h₂]
    exact he.trans (le_add_of_nonneg_left (loss_nonneg (by linarith)))

theorem WindowTail.loss_modulus (hw : WindowTail) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ x y : ℝ,
      |x| ≤ 1/2 → |y-x| ≤ 2*angularWidth t →
      loss y ≤ (1+ε) * loss x + D * (beta t / (t : ℝ)) :=
  hw.loss_change (by norm_num) hε

variable {t : ℝ≥0} {i j x y a b : ℤ}

theorem in_cell_close (hx : x ∈ cell (cellSize t) i) (ha : a ∈ cell (cellSize t) i) :
    |(x : ℝ)-a| ≤ spatialWidth t := by
  let start := i*(cellSize t : ℤ)
  have h {u : ℤ} (hu : u ∈ cell (cellSize t) i) :
      0 ≤ (u : ℝ)-start ∧ (u : ℝ)-start < spatialWidth t := by
    have hv : u-start ∈ cell (cellSize t) 0 := by
      simp only [cell,Finset.mem_Ico,zero_mul,zero_add] at hu ⊢
      unfold start
      omega
    simpa using cellSize_mem hv
  rw [abs_le]
  constructor <;> linarith [h hx,h ha]

theorem displacements_close (ht : 0 < t)
    (hx : x ∈ cell (cellSize t) i) (hy : y ∈ cell (cellSize t) j)
    (ha : a ∈ cell (cellSize t) i) (hb : b ∈ cell (cellSize t) j) :
    |((b : ℝ)-a)/t - ((y : ℝ)-x)/t| ≤ 2 * angularWidth t := by
  have hp := NNReal.coe_pos.mpr ht
  rw [← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_assoc,mul_comm (angularWidth t),
    ← spatialWidth,abs_le]
  constructor <;> linarith [abs_le.mp (in_cell_close hx ha),abs_le.mp (in_cell_close hy hb)]

def CellShape (t : ℝ≥0) (ε D : ℝ) : Prop :=
  ∀ {i j x y a b : ℤ}, x ∈ cell (cellSize t) i → y ∈ cell (cellSize t) j →
    a ∈ cell (cellSize t) i → b ∈ cell (cellSize t) j → |((y : ℝ)-x)/t| ≤ 1/4 →
    |((b : ℝ)-a)/t| ≤ 1/2 ∧
    shapeCost t a b ≤ (1+ε) * shapeCost t x y + D * beta t ∧
    shapeCost t x y ≤ (1+ε) * shapeCost t a b + D * beta t

theorem WindowTail.cell_shape (hw : WindowTail) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ t : ℝ≥0 in atTop, CellShape t ε D := by
  obtain ⟨D,hD,h⟩ := hw.loss_modulus hε
  refine ⟨D,hD,?_⟩
  filter_upwards [h,eventually_gt_atTop 0,hw.angle_small 2 (by norm_num : (0 : ℝ) < 1/4)]
    with t hm ht he
  intro i j x y a b hx hy ha hb hz
  have hd := displacements_close ht hx hy ha hb
  have hz' : |((b : ℝ)-a)/t| ≤ 1/2 :=
    by linarith [abs_sub_abs_le_abs_sub (((b : ℝ)-a)/t) (((y : ℝ)-x)/t)]
  have h₁ := hm _ _ (show |((y : ℝ)-x)/t| ≤ 1/2 by linarith) hd
  have h₂ := hm _ _ hz' (displacements_close ht ha hb hx hy)
  have hc (u v : ℝ) (hu : loss v ≤ (1+ε) * loss u + D * (beta t / (t : ℝ))) :
      t * loss v ≤ (1+ε) * (t * loss u) + D * beta t := by
    apply (mul_le_mul_of_nonneg_left hu t.coe_nonneg).trans
    rw [mul_add,mul_left_comm _ D,mul_div_cancel₀ _ (NNReal.coe_pos.mpr ht).ne',
      mul_left_comm (t : ℝ)]
  exact ⟨hz',hc _ _ h₁,hc _ _ h₂⟩

end
end KPZ.Fields
