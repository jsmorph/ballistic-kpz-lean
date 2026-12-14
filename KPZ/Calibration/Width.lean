module

public import KPZ.Profile

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

def loss (x : ℝ) := speed - profile x

def width (b : ℝ) := sSup {x ∈ Set.Icc (0 : ℝ) 1 | loss x ≤ b}

theorem loss_zero : loss 0 = 0 := by simp [loss,profile_zero]

theorem loss_even (x : ℝ) : loss (-x) = loss x := by simp [loss,profile_even]

theorem loss_nonneg {x : ℝ} (hx : |x| ≤ 1) : 0 ≤ loss x := sub_nonneg.mpr (profile_upper hx)

theorem loss_upper {x : ℝ} (hx : |x| ≤ 1) : loss x ≤ speed :=
  sub_le_self _ (profile_nonneg hx)

theorem loss_convex : ConvexOn ℝ (Set.Icc (-1) 1) loss :=
  (convexOn_const speed (convex_Icc _ _)).sub profile_concave

theorem loss_secant {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1) :
    loss x / x ≤ loss y / y := by
  have h := loss_convex.secant_mono (a := 0) (by simp)
    (show x ∈ Set.Icc (-1) 1 from ⟨by linarith,hxy.trans hy⟩)
    (show y ∈ Set.Icc (-1) 1 from ⟨by linarith,hy⟩) hx.ne' (hx.trans_le hxy).ne' hxy
  simpa [loss_zero] using h

theorem loss_mono : MonotoneOn loss (Set.Icc 0 1) := by
  intro x hx y hy hxy
  have hn := loss_nonneg (by rw [abs_of_nonneg hy.1]; exact hy.2)
  rcases hx.1.eq_or_lt with h|h
  · rw [← h,loss_zero]; exact hn
  have hp := h.trans_le hxy
  apply le_of_mul_le_mul_right _ hp
  exact ((div_le_div_iff₀ h hp).mp (loss_secant h hxy hy.2)).trans
    (mul_le_mul_of_nonneg_left hxy hn)

theorem loss_level {x : ℝ} (hx : |x| ≤ 1) (b : ℝ) :
    loss x ≤ b ↔ shape x (max 0 (speed-b)) ≤ 1 := by
  rw [loss,sub_le_comm]
  have hh := profile_nonneg hx
  have hn := le_max_left 0 (speed-b)
  constructor
  · intro h
    exact (shape_mono x hn hh (max_le hh h)).trans_eq (shape_profile hx)
  · intro h
    exact (le_max_right _ _).trans (le_profile hn h)

theorem loss_sublevel_compact (b : ℝ) :
    IsCompact {x ∈ Set.Icc (0 : ℝ) 1 | loss x ≤ b} := by
  have hl : LipschitzWith 1 (fun x => shape x (max 0 (speed-b))) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa [Real.dist_eq] using shape_lipschitz x y (le_max_left 0 (speed-b)) (le_max_left 0 (speed-b))
  have he : {x ∈ Set.Icc (0 : ℝ) 1 | loss x ≤ b} =
      Set.Icc 0 1 ∩ {x | shape x (max 0 (speed-b)) ≤ 1} := by
    ext x
    exact and_congr_right fun hx => loss_level (by rw [abs_of_nonneg hx.1]; exact hx.2) b
  rw [he]
  exact isCompact_Icc.inter_right (isClosed_le hl.continuous continuous_const)

theorem width_max {b : ℝ} (hb : 0 ≤ b) :
    IsGreatest {x ∈ Set.Icc (0 : ℝ) 1 | loss x ≤ b} (width b) :=
  (loss_sublevel_compact b).isGreatest_sSup ⟨0,⟨le_rfl,zero_le_one⟩,loss_zero.le.trans hb⟩

theorem width_mem {b : ℝ} (hb : 0 ≤ b) : width b ∈ Set.Icc 0 1 := (width_max hb).1.1

theorem loss_width_le {b : ℝ} (hb : 0 ≤ b) : loss (width b) ≤ b := (width_max hb).1.2

theorem le_width {x b : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (h : loss x ≤ b) : x ≤ width b :=
  (width_max ((loss_nonneg (by rw [abs_of_nonneg hx.1]; exact hx.2)).trans h)).2 ⟨hx,h⟩

theorem width_mono : MonotoneOn width (Set.Ici 0) := by
  intro a ha b _ h
  exact le_width (width_mem ha) ((loss_width_le ha).trans h)

theorem width_concave : ConcaveOn ℝ (Set.Ici 0) width := by
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy a b ha hb he
  have hx' := width_mem hx
  have hy' := width_mem hy
  have hs : Set.Icc (0 : ℝ) 1 ⊆ Set.Icc (-1) 1 := Set.Icc_subset_Icc (by norm_num) le_rfl
  apply le_width (convex_Icc _ _ hx' hy' ha hb he)
  apply (loss_convex.2 (hs hx') (hs hy') ha hb he).trans
  exact add_le_add (mul_le_mul_of_nonneg_left (loss_width_le hx) ha)
    (mul_le_mul_of_nonneg_left (loss_width_le hy) hb)

theorem width_one {b : ℝ} (hb : loss 1 ≤ b) : width b = 1 := by
  have h := (loss_nonneg (by simp : |(1 : ℝ)| ≤ 1)).trans hb
  exact le_antisymm (width_mem h).2 (le_width ⟨zero_le_one,le_rfl⟩ hb)

theorem loss_width {b : ℝ} (hb : 0 ≤ b) (hu : b ≤ loss 1) : loss (width b) = b := by
  apply le_antisymm (loss_width_le hb)
  by_contra! h
  have hw := width_mem hb
  have hlt : width b < 1 := hw.2.lt_of_ne fun he => by rw [he] at h; exact hu.not_gt h
  let a := (b - loss (width b)) / (loss 1 - loss (width b))
  have hp := sub_pos.mpr (h.trans_le hu)
  have ha : 0 < a := div_pos (sub_pos.mpr h) hp
  have ha' : a ≤ 1 := (div_le_one hp).mpr (sub_le_sub_right hu _)
  have he : 1-a+a = 1 := sub_add_cancel _ _
  have h1 : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have hs : Set.Icc (0 : ℝ) 1 ⊆ Set.Icc (-1) 1 := Set.Icc_subset_Icc (by norm_num) le_rfl
  have hi := convex_Icc _ _ hw h1 (sub_nonneg.mpr ha') ha.le he
  have hd := loss_convex.2 (hs hw) (hs h1) (sub_nonneg.mpr ha') ha.le he
  have hm : a * (loss 1 - loss (width b)) = b - loss (width b) := div_mul_cancel₀ _ hp.ne'
  simp only [smul_eq_mul] at hi hd
  have hw' := le_width (b := b) hi (hd.trans (by linarith))
  linarith [mul_pos ha (sub_pos.mpr hlt)]

theorem width_ratio {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    width q / q ≤ width p / p := by
  have hq := hp.trans_le hpq
  have h₁ := (div_pos hp hq).le
  have h₂ := sub_nonneg.mpr ((div_le_one hq).mpr hpq)
  have h := width_concave.2 hq.le (le_refl 0) h₁ h₂ (by ring)
  simp only [smul_eq_mul,div_mul_cancel₀ _ hq.ne',mul_zero,add_zero] at h
  have h' := (le_add_of_nonneg_right (mul_nonneg h₂ (width_mem (le_refl 0)).1)).trans h
  rw [div_mul_eq_mul_div,div_le_iff₀ hq,mul_comm p] at h'
  exact (div_le_div_iff₀ hq hp).mpr h'

theorem width_lower {b : ℝ} (hb : 0 ≤ b) : min 1 (b / loss 1) ≤ width b := by
  rcases le_or_gt (loss 1) b with h|h
  · exact (min_le_left _ _).trans_eq (width_one h).symm
  apply le_trans (min_le_right _ _)
  rcases hb.eq_or_lt with he|he
  · rw [← he,zero_div]
    exact (width_mem (le_refl 0)).1
  have hr := width_ratio he h.le
  rw [width_one le_rfl,div_le_div_iff₀ (he.trans h) he,one_mul] at hr
  exact (div_le_iff₀ (he.trans h)).mpr hr

theorem width_pos {b : ℝ} (hb : 0 < b) : 0 < width b := by
  rcases le_or_gt (loss 1) b with h|h
  · rw [width_one h]; exact one_pos
  exact (lt_min one_pos (div_pos hb (hb.trans h))).trans_le (width_lower hb.le)

end
end KPZ
