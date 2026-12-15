module

public import KPZ.Response.PrefixOrder

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

variable {κ : RightList}

open Marks

namespace Experiment

open scoped Classical

def capped (e : Experiment κ) (L : ℝ) (z j y : ℤ) (b : ℝ) (p : Slices) :=
  if |b - e.freeGap p| ≤ L ∧ e.Seam z b p.1 then
    min L (max (e.extra z y b p - max (e.G b (after j p)) (e.benchmark b p - L)) 0)
  else 0

def truncatedDensity (e : Experiment κ) (L : ℝ) (z : ℤ) (b : ℝ) (p : Slices) :=
  e.capped L z z (z+1) b p + e.capped L z (z+1) z b p

/-- The weight X after restricting prices, raising the competing score to
the floor, and capping each gain as in Proposition (plc-local). -/
def truncatedX (e : Experiment κ) (L : ℝ) (z : ℤ) (p : Slices) :=
  ∫ b, e.truncatedDensity L z b p

variable {e : Experiment κ} {z j y : ℤ} {b L R : ℝ} {p : Slices}

theorem capped_measurable (e : Experiment κ) (L : ℝ) (z j y : ℤ) :
    Measurable (fun r : ℝ × Slices => e.capped L z j y r.1 r.2) := by
  have hg := e.G_joint.comp (show Measurable (fun r : ℝ × Slices => (r.1,after j r.2)) from
    measurable_fst.prodMk ((measurable_after j).comp measurable_snd))
  have hm : Measurable (fun r : ℝ × Slices => |r.1 - e.freeGap r.2|) := by
    simp only [← Real.norm_eq_abs]
    exact (measurable_fst.sub (e.freeGap_measurable.comp measurable_snd)).norm
  have hs := measurableSet_le hm (measurable_const (a := L))
  exact Measurable.ite (hs.inter (e.seam_measurable z)) (measurable_const.inf
    (((e.extra_measurable z y).sub (hg.sup (e.benchmark_measurable.sub measurable_const))).sup
      measurable_const)) measurable_const

theorem truncatedDensity_measurable (e : Experiment κ) (L : ℝ) (z : ℤ) :
    Measurable (fun r : ℝ × Slices => e.truncatedDensity L z r.1 r.2) :=
  (e.capped_measurable L _ _ _).add (e.capped_measurable L _ _ _)

theorem truncatedX_measurable (e : Experiment κ) (L : ℝ) (z : ℤ) :
    Measurable (e.truncatedX L z) :=
  (StronglyMeasurable.integral_prod_left (μ := volume) (f := e.truncatedDensity L z)
    (e.truncatedDensity_measurable L z).stronglyMeasurable).measurable

theorem capped_nonneg (e : Experiment κ) (hL : 0 ≤ L) (z j y : ℤ) (b : ℝ) (p : Slices) :
    0 ≤ e.capped L z j y b p := by
  unfold capped
  split
  · exact le_min hL (le_max_right _ _)
  · exact le_rfl

theorem capped_le (e : Experiment κ) (L : ℝ) (z j y : ℤ) (b : ℝ) (p : Slices) :
    e.capped L z j y b p ≤ e.xTerm z j y b p := by
  unfold capped
  split
  next h =>
    rw [xTerm,ite_eq_left h.2]
    exact (min_le_right _ _).trans (max_le_max (sub_le_sub_left (le_max_left _ _) _) le_rfl)
  next => exact e.xTerm_nonneg _ _ _ _ _

theorem truncatedDensity_nonneg (e : Experiment κ) (hL : 0 ≤ L) (z : ℤ) (b : ℝ) (p : Slices) :
    0 ≤ e.truncatedDensity L z b p :=
  add_nonneg (e.capped_nonneg hL _ _ _ _ _) (e.capped_nonneg hL _ _ _ _ _)

theorem truncatedDensity_le (e : Experiment κ) (L : ℝ) (z : ℤ) (b : ℝ) (p : Slices) :
    e.truncatedDensity L z b p ≤ e.density z b p :=
  add_le_add (e.capped_le _ _ _ _ _ _) (e.capped_le _ _ _ _ _ _)

theorem truncatedX_nonneg (e : Experiment κ) (hL : 0 ≤ L) (z : ℤ) (p : Slices) :
    0 ≤ e.truncatedX L z p := integral_nonneg fun _ => e.truncatedDensity_nonneg hL _ _ _

def priceBand (e : Experiment κ) (p : Slices) (L : ℝ) :=
  Set.Icc (e.freeGap p - L) (e.freeGap p + L)

theorem truncatedDensity_bound (e : Experiment κ) (hL : 0 ≤ L) (z : ℤ) (b : ℝ) (p : Slices) :
    e.truncatedDensity L z b p ≤ (e.priceBand p L).indicator (fun _ => 2*L) b := by
  by_cases hb : b ∈ e.priceBand p L
  · have h (j y : ℤ) : e.capped L z j y b p ≤ L := by
      unfold capped
      split
      · exact min_le_left _ _
      · exact hL
    rw [Set.indicator_of_mem hb,truncatedDensity,two_mul]
    exact add_le_add (h _ _) (h _ _)
  · have hn : ¬ |b - e.freeGap p| ≤ L := by
      intro h
      rw [abs_le] at h
      exact hb ⟨by linarith,by linarith⟩
    simp [hb,truncatedDensity,capped,hn]

theorem truncatedDensity_integrable (e : Experiment κ) (hL : 0 ≤ L) (z : ℤ) (p : Slices) :
    Integrable (fun b => e.truncatedDensity L z b p) volume := by
  have hi : Integrable ((e.priceBand p L).indicator (fun _ => 2*L)) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  exact hi.mono_nonneg ((e.truncatedDensity_measurable L z).comp
    (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun _ => e.truncatedDensity_nonneg hL _ _ _)
      (ae_of_all _ fun _ => e.truncatedDensity_bound hL _ _ _)

theorem truncatedX_bound (e : Experiment κ) (hL : 0 ≤ L) (z : ℤ) (p : Slices) :
    e.truncatedX L z p ≤ 4*L^2 := by
  have hi : Integrable ((e.priceBand p L).indicator (fun _ => 2*L)) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  apply (integral_mono (e.truncatedDensity_integrable hL z p) hi
    (fun b => e.truncatedDensity_bound hL z b p)).trans
  rw [priceBand,integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul,
    volume_real_Icc,max_eq_left (by linarith)]
  exact le_of_eq (by ring)

theorem truncatedX_le (e : Experiment κ) (hL : 0 ≤ L) (h : Marked p) (z : ℤ) :
    e.truncatedX L z p ≤ e.X z p :=
  integral_mono (e.truncatedDensity_integrable hL z p) (e.density_integrable h z)
    (fun _ => e.truncatedDensity_le _ _ _ _)

theorem capped_eq (hg : e.Gradient p R) (h : Marked p) (hL : R+2*P z p ≤ L)
    (hjy : j = z ∧ y = z+1 ∨ j = z+1 ∧ y = z) (b : ℝ) :
    e.capped L z j y b p = e.xTerm z j y b p := by
  have hp := P_pos z p
  have hr := hg.1
  have hL' : 0 ≤ L := by linarith
  apply le_antisymm (e.capped_le _ _ _ _ _ _)
  by_cases hx : 0 < e.xTerm z j y b p
  · have hb := (xTerm_pos hg h (by omega : y = z ∨ y = z+1) hx).2.trans hL
    have hs : e.Seam z b p.1 := by
      by_contra hn
      simp [xTerm,hn] at hx
    have hf : e.benchmark b p - L ≤ e.G b (after j p) :=
      (sub_le_sub_left (by linarith : R ≤ L) _).trans (hg.lower h j b)
    rw [capped,ite_eq_left ⟨hb,hs⟩,max_eq_left hf,xTerm,ite_eq_left hs]
    refine le_min (max_le ?_ hL') le_rfl
    linarith only [hs.extra_bound h hjy,hL,hr,abs_nonneg (e.v z b p.1 - e.u z p.1)]
  · exact (not_lt.mp hx).trans (e.capped_nonneg hL' _ _ _ _ _)

theorem truncatedX_eq (hg : e.Gradient p R) (h : Marked p) (hL : R+2*P z p ≤ L) :
    e.truncatedX L z p = e.X z p := by
  unfold truncatedX X
  apply integral_congr_ae
  exact ae_of_all _ fun b => congrArg₂ (· + ·) (capped_eq hg h hL (Or.inl ⟨rfl,rfl⟩) b)
    (capped_eq hg h hL (Or.inr ⟨rfl,rfl⟩) b)

theorem truncated_weight_bound (e : Experiment κ) (hL : 1 ≤ L) (z : ℤ) (p : Slices) :
    e.truncatedX L z p + e.Y z p ≤ 6*L^2 := by
  linarith only [e.truncatedX_bound (zero_le_one.trans hL) z p,e.Y_bound z p,
    one_le_pow₀ hL (n := 2)]

end Experiment

end Response

end
end KPZ
