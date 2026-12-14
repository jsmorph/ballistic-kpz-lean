module

public import KPZ.Profile
public import Mathlib.Analysis.Convex.Continuous

@[expose] public section

namespace KPZ

open Filter Set Topology
noncomputable section

theorem profile_endpoint {a : ℝ} (ha : |a| ≤ 1) : profile 1 ≤ profile a := by
  have hx := abs_le.mp ha
  have h := profile_concave.2 (x := 1) (y := -1)
    (by norm_num) (by norm_num)
    (show 0 ≤ (1+a)/2 by linarith [hx.1]) (show 0 ≤ (1-a)/2 by linarith [hx.2])
    (by ring)
  simp only [smul_eq_mul,profile_even] at h
  rw [show (1+a)/2 * 1 + (1-a)/2 * (-1) = a by ring] at h
  linarith

theorem profile_continuous : ContinuousOn profile (Icc (-1) 1) := by
  intro a ha
  have hx := abs_le.mpr ha
  rcases hx.eq_or_lt with he | hi
  · have he' : profile a = profile 1 := by
      rcases le_total 0 a with h|h
      · rw [abs_of_nonneg h] at he
        exact congrArg profile he
      · rw [abs_of_nonpos h] at he
        rw [← he,profile_even]
    apply tendsto_order.mpr
    constructor
    · intro y hy
      filter_upwards [self_mem_nhdsWithin] with x h
      exact hy.trans_le (he'.le.trans (profile_endpoint (abs_le.mpr h)))
    · intro y hy
      have hp := (profile_nonneg hx).trans hy.le
      have hg : 1 < shape a y := lt_of_not_ge (fun h => hy.not_ge (le_profile hp h))
      have hn := Metric.ball_mem_nhds a (sub_pos.mpr hg)
      filter_upwards [mem_nhdsWithin_of_mem_nhds hn,self_mem_nhdsWithin] with x h h'
      rw [Metric.mem_ball,Real.dist_eq,abs_sub_comm] at h
      have hl := (abs_le.mp (shape_lipschitz a x hp hp)).2
      rw [sub_self,abs_zero] at hl
      by_contra! hxy
      have hu := shape_mono x hp (profile_nonneg (abs_le.mpr h')) hxy
      rw [shape_profile (abs_le.mpr h')] at hu
      linarith
  · have hn : a ∈ interior (Icc (-1 : ℝ) 1) := by
      rw [interior_Icc]
      exact abs_lt.mp hi
    exact (profile_concave.continuousOn_interior.continuousAt
      (isOpen_interior.mem_nhds hn)).continuousWithinAt

def dual (p : ℝ) := sSup ((fun a => profile a + p*a) '' Icc (-1 : ℝ) 1)

theorem dual_isGreatest (p : ℝ) :
    IsGreatest ((fun a => profile a + p*a) '' Icc (-1 : ℝ) 1) (dual p) := by
  have h : IsCompact ((fun a => profile a + p*a) '' Icc (-1 : ℝ) 1) :=
    isCompact_Icc.image_of_continuousOn (profile_continuous.add
      ((continuousOn_const (c := p)).mul continuousOn_id))
  have hn : ((fun a => profile a + p*a) '' Icc (-1 : ℝ) 1).Nonempty :=
    ⟨_,0,by norm_num,rfl⟩
  exact h.isGreatest_sSup hn

theorem dual_max (p : ℝ) : ∃ a, |a| ≤ 1 ∧ dual p = profile a + p*a := by
  obtain ⟨a,ha,he⟩ := (dual_isGreatest p).1
  exact ⟨a,abs_le.mpr ha,he.symm⟩

theorem le_dual (p : ℝ) {a : ℝ} (ha : |a| ≤ 1) : profile a + p*a ≤ dual p :=
  (dual_isGreatest p).2 ⟨a,abs_le.mp ha,rfl⟩

theorem speed_le_dual (p : ℝ) : speed ≤ dual p := by
  simpa [profile_zero] using le_dual p (a := 0) (by simp)

theorem dual_pos (p : ℝ) : 0 < dual p := speed_pos.trans_le (speed_le_dual p)

theorem dual_zero : dual 0 = speed := by
  obtain ⟨a,ha,he⟩ := dual_max 0
  exact le_antisymm (by simpa [he] using profile_upper ha) (speed_le_dual _)

theorem dual_even (p : ℝ) : dual (-p) = dual p := by
  apply le_antisymm
  · obtain ⟨a,ha,he⟩ := dual_max (-p)
    rw [he]
    simpa [profile_even] using le_dual p (a := -a) (by simpa using ha)
  · obtain ⟨a,ha,he⟩ := dual_max p
    rw [he]
    simpa [profile_even] using le_dual (-p) (a := -a) (by simpa using ha)

theorem dual_lipschitz (p q : ℝ) : |dual p - dual q| ≤ |p-q| := by
  have h (u v : ℝ) : dual u - dual v ≤ |u-v| := by
    obtain ⟨a,ha,he⟩ := dual_max u
    have hl : (u-v)*a ≤ |u-v| := by
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) ha
    linarith [le_dual v ha]
  exact abs_sub_le_iff.mpr ⟨h p q,(h q p).trans_eq (abs_sub_comm _ _)⟩

theorem dual_convex : ConvexOn ℝ univ dual := by
  refine ⟨convex_univ,?_⟩
  intro p _ q _ a b ha hb he
  simp only [smul_eq_mul]
  obtain ⟨x,hx,hu⟩ := dual_max (a*p+b*q)
  linarith [mul_le_mul_of_nonneg_left (le_dual p hx) ha,
    mul_le_mul_of_nonneg_left (le_dual q hx) hb,congrArg (· * profile x) he]

theorem dual_bound (p x : ℝ) {y : ℝ} (hy : 0 ≤ y) : y + p*x ≤ dual p * shape x y := by
  let s := shape x y
  have hx : |x| ≤ s := shape_lower_x x hy
  rcases (le_trans (abs_nonneg x) hx).eq_or_lt with h|h
  · have h₁ : x = 0 := abs_nonpos_iff.mp (hx.trans h.ge)
    have h₂ := (div_le_iff₀ speed_pos).mp (shape_lower_y x hy)
    change y ≤ s * speed at h₂
    change y + p*x ≤ dual p * s
    rw [h₁,← h] at *
    linarith
  have h₁ : |x/s| ≤ 1 := by rw [abs_div,abs_of_pos h,div_le_iff₀ h,one_mul]; exact hx
  have h₂ : shape (x/s) (y/s) ≤ 1 := by
    apply le_of_mul_le_mul_left _ h
    rw [← shape_smul (x/s) (div_nonneg hy h.le) h.le,mul_div_cancel₀ _ h.ne',
      mul_div_cancel₀ _ h.ne',mul_one]
  have hu := (add_le_add_left (le_profile (div_nonneg hy h.le) h₂) (p*(x/s))).trans
    (le_dual p h₁)
  rw [← mul_div_assoc,← add_div] at hu
  exact (div_le_iff₀ h).mp hu

theorem dual_le_of_interior {p c : ℝ} (h : ∀ a : ℝ, |a| < 1 → profile a + p*a ≤ c) :
    dual p ≤ c := by
  obtain ⟨a,ha,he⟩ := dual_max p
  have hc : ContinuousOn (fun x => profile x + p*x) (Icc (-1 : ℝ) 1) :=
    profile_continuous.add ((continuousOn_const (c := p)).mul continuousOn_id)
  have hh := isClosed_Icc.isClosed_le hc (continuousOn_const (c := c))
  have hs : Ioo (-1 : ℝ) 1 ⊆ {x | x ∈ Icc (-1 : ℝ) 1 ∧ profile x + p*x ≤ c} :=
    fun x hx => ⟨Ioo_subset_Icc_self hx,h x (abs_lt.mpr hx)⟩
  have ht := closure_minimal hs hh
  rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)] at ht
  rw [he]
  exact (ht (abs_le.mp ha)).2

theorem profile_continuousAt {b : ℝ} (hb : |b| < 1) : ContinuousAt profile b :=
  profile_continuous.continuousAt (Icc_mem_nhds (abs_lt.mp hb).1 (abs_lt.mp hb).2)

end
end KPZ
