module

public import KPZ.Pressure
public import Mathlib.Analysis.Convex.Continuous

@[expose] public section

namespace KPZ

open MeasureTheory Real Filter Topology
open scoped NNReal
noncomputable section

theorem logPartition_convex (t : ℝ≥0) : ConvexOn ℝ (Set.Ici 0) (fun z => logPartition z t) := by
  refine ⟨convex_Ici _,?_⟩
  intro z hz w hw a b ha hb hab
  simp only [Set.mem_Ici] at hz hw
  simp only [smul_eq_mul]
  let u := a*z + b*w
  let d := a*logPartition z t + b*logPartition w t
  have hu : 0 ≤ u := by unfold u; positivity
  have h := partition_pos hu t
  change log (partition u t) ≤ d
  rw [log_le_iff_le_exp h, ← div_le_one (exp_pos d)]
  unfold partition
  rw [← integral_div]
  let E (x : ℝ) (ω : Slice) := exp (x * seed 0 ω) / partition x t
  have hE (x : ℝ) (hx : 0 ≤ x) : Integrable (E x) (clocks t) :=
    (seed_exp_integrable t 0 hx).div_const _
  have hI (x : ℝ) (hx : 0 ≤ x) : ∫ ω, E x ω ∂clocks t = 1 := by
    unfold E
    rw [integral_div]
    exact div_self (partition_pos hx t).ne'
  calc
    _ ≤ ∫ ω, a * E z ω + b * E w ω ∂clocks t := by
      apply integral_mono ((seed_exp_integrable t 0 hu).div_const _)
        (((hE z hz).const_mul _).add ((hE w hw).const_mul _))
      intro ω
      change exp (u * seed 0 ω) / exp d ≤ a * E z ω + b * E w ω
      have he := convexOn_exp.2 (Set.mem_univ (z * seed 0 ω - logPartition z t))
        (Set.mem_univ (w * seed 0 ω - logPartition w t)) ha hb hab
      simp only [smul_eq_mul] at he
      rw [← exp_sub,show u * seed 0 ω - d =
        a * (z * seed 0 ω - logPartition z t) + b * (w * seed 0 ω - logPartition w t) by
          unfold u d; ring]
      simp only [exp_sub,logPartition,exp_log (partition_pos hz t),
        exp_log (partition_pos hw t)] at he
      exact he
    _ = 1 := by
      rw [integral_add ((hE z hz).const_mul a) ((hE w hw).const_mul b),
        integral_const_mul,integral_const_mul,hI z hz,hI w hw,mul_one,mul_one,hab]

theorem pressure_convex : ConvexOn ℝ (Set.Ici 0) pressure := by
  refine ⟨convex_Ici _,?_⟩
  intro z hz w hw a b ha hb hab
  simp only [Set.mem_Ici] at hz hw
  simp only [smul_eq_mul]
  have h := le_of_tendsto_of_tendsto' (logPartition_limit (by positivity : 0 ≤ a*z + b*w))
    (((logPartition_limit hz).const_mul a).add ((logPartition_limit hw).const_mul b))
    (fun t => by
      simp only [← mul_div_assoc,← add_div]
      exact div_le_div_of_nonneg_right ((logPartition_convex t).2 hz hw ha hb hab) t.coe_nonneg)
  linarith

variable {x y : ℝ}

theorem pressure_ratio (hx : 0 < x) (hxy : x ≤ y) : pressure x / x ≤ pressure y / y := by
  have hy := hx.trans_le hxy
  simpa [pressure_zero] using pressure_convex.secant_mono
    (Set.self_mem_Ici : (0 : ℝ) ∈ Set.Ici 0) hx.le hy.le hx.ne' hy.ne' hxy

theorem pressure_chord (hx : 0 ≤ x) (hxy : x ≤ y) : pressure x ≤ x * (pressure y / y) := by
  rcases hx.eq_or_lt with h|h
  · simp [← h,pressure_zero]
  rw [mul_comm]
  exact (div_le_iff₀ h).mp (pressure_ratio h hxy)

theorem pressure_mono : MonotoneOn pressure (Set.Ici 0) := by
  intro x hx y hy hxy
  rcases eq_or_ne y 0 with h|h
  · have : x = 0 := le_antisymm (hxy.trans_eq h) hx
    simp [this,h]
  calc
    _ ≤ x * (pressure y / y) := pressure_chord hx hxy
    _ ≤ y * (pressure y / y) :=
      mul_le_mul_of_nonneg_right hxy (div_nonneg (pressure_nonneg hy) hy)
    _ = _ := mul_div_cancel₀ _ h

theorem pressure_lt (hx : 0 ≤ x) (hxy : x < y) (hy : 0 < pressure y) :
    pressure x < pressure y := by
  have hp := hx.trans_lt hxy
  calc
    _ ≤ x * (pressure y / y) := pressure_chord hx hxy.le
    _ < y * (pressure y / y) := mul_lt_mul_of_pos_right hxy (div_pos hy hp)
    _ = _ := mul_div_cancel₀ _ hp.ne'

theorem pressure_continuous : ContinuousOn pressure (Set.Ici 0) := by
  intro x hx
  rcases (show 0 ≤ x from hx).eq_or_lt with h|h
  · subst x
    rw [ContinuousWithinAt,pressure_zero]
    have hl : Tendsto (fun x : ℝ => x * (pressure 1 / 1)) (𝓝[Set.Ici 0] 0) (𝓝 0) := by
      simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ici 0) (a := (0 : ℝ)))).mul_const
        (pressure 1 / 1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact pressure_nonneg hy
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (one_pos : (0 : ℝ) < 1))] with y hy hu
      exact pressure_chord hy (le_of_lt hu)
  · have hc := pressure_convex.continuousOn_interior
    rw [interior_Ici] at hc
    exact (hc.continuousAt (isOpen_Ioi.mem_nhds h)).continuousWithinAt

theorem pressure_unbounded (b : ℝ) (hb : 0 < b) : ∃ x : ℝ, 0 < x ∧ b ≤ pressure x := by
  let u := b + speed + 1
  have hs := speed_pos
  have hu : 0 < u := by unfold u; positivity
  refine ⟨2*u, by positivity, le_trans ?_ (pressure_lower (by positivity))⟩
  have he := pow_div_factorial_le_exp (2*u) (by positivity) 2
  norm_num [Nat.factorial] at he
  unfold u at he ⊢
  nlinarith [mul_pos hb hs]

theorem pressure_inverse (b : ℝ) (hb : 0 < b) : ∃! z : ℝ, 0 < z ∧ pressure z = b := by
  obtain ⟨x,hx,hu⟩ := pressure_unbounded b hb
  obtain ⟨z,hz,h⟩ := intermediate_value_Icc hx.le
    (pressure_continuous.mono Set.Icc_subset_Ici_self)
    (show b ∈ Set.Icc (pressure 0) (pressure x) from ⟨by rw [pressure_zero]; exact hb.le,hu⟩)
  have hp : 0 < z := hz.1.lt_of_ne (by
    rintro rfl
    exact hb.ne (pressure_zero.symm.trans h))
  refine ⟨z,⟨hp,h⟩,?_⟩
  rintro y ⟨hy,he⟩
  rcases lt_trichotomy y z with hlt|eq|hgt
  · exact False.elim ((pressure_lt hy.le hlt (h.symm ▸ hb)).ne (he.trans h.symm))
  · exact eq
  · exact False.elim ((pressure_lt hp.le hgt (he.symm ▸ hb)).ne (h.trans he.symm))

def tilt (s : ℝ≥0) : ℝ :=
  if h : 0 < s then (pressure_inverse (1 / s) (by positivity)).choose else 0

def beta (s : ℝ≥0) := max 1 (1 / tilt s)

variable {s t : ℝ≥0}

theorem tilt_spec (hs : 0 < s) : 0 < tilt s ∧ pressure (tilt s) = 1 / s := by
  rw [tilt,dite_eq_left hs]
  exact (pressure_inverse (1 / s) (by positivity)).choose_spec.1

theorem tilt_antitone (hs : 0 < s) (hst : s ≤ t) : tilt t ≤ tilt s := by
  have ht := hs.trans_le hst
  obtain ⟨h1,e1⟩ := tilt_spec hs
  obtain ⟨h2,e2⟩ := tilt_spec ht
  by_contra! h
  have hlt := pressure_lt h1.le h (by rw [e2]; positivity)
  rw [e1,e2] at hlt
  exact hlt.not_ge (one_div_le_one_div_of_le (NNReal.coe_pos.mpr hs) (NNReal.coe_le_coe.mpr hst))

theorem tilt_ratio (hs : 0 < s) (hst : s ≤ t) :
    (t : ℝ) * tilt t ≥ (s : ℝ) * tilt s := by
  have ht := hs.trans_le hst
  obtain ⟨h1,e1⟩ := tilt_spec hs
  obtain ⟨h2,e2⟩ := tilt_spec ht
  have h := pressure_ratio h2 (tilt_antitone hs hst)
  rw [e1,e2] at h
  field_simp at h
  linarith

theorem beta_one_le (s : ℝ≥0) : 1 ≤ beta s := le_max_left _ _

theorem beta_mono (hs : 0 < s) (hst : s ≤ t) : beta s ≤ beta t :=
  max_le_max le_rfl (one_div_le_one_div_of_le (tilt_spec (hs.trans_le hst)).1 (tilt_antitone hs hst))

theorem beta_doubling (hs : 0 < s) : beta (2*s) ≤ 2 * beta s := by
  have h := tilt_ratio hs (show s ≤ 2*s from by rw [two_mul]; exact le_self_add)
  have h1 := (tilt_spec hs).1
  have h2 := (tilt_spec (show 0 < 2*s by positivity)).1
  have h3 : tilt s ≤ 2 * tilt (2*s) := by
    apply le_of_mul_le_mul_left _ (NNReal.coe_pos.mpr hs)
    push_cast at h
    linarith
  refine max_le (by linarith [beta_one_le s]) ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right 1 (1 / tilt s)) (by norm_num : (0 : ℝ) ≤ 2))
  field_simp
  linarith

end
end KPZ
