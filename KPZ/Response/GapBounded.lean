module

public import KPZ.Response.GapGain

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

variable {κ : RightList}

open Marks

namespace Experiment

variable {e : Experiment κ} {z j y : ℤ} {b : ℝ} {p : Slices}

def P (z : ℤ) (p : Slices) :=
  2 + (window z 2).sup' (show (window z 2).Nonempty from ⟨z,by simp⟩)
    (fun w => |flatLevel w p.2 - flatLevel z p.2|)

def X (e : Experiment κ) (z : ℤ) (p : Slices) := ∫ b, e.density z b p

theorem P_le (p : Slices) (z : ℤ) {w : ℤ} (hw : z-2 ≤ w ∧ w ≤ z+2) :
    |flatLevel w p.2 - flatLevel z p.2| + 2 ≤ P z p := by
  rw [P,add_comm _ (2:ℝ)]
  apply add_le_add_right
  exact Finset.le_sup' (fun x => |flatLevel x p.2 - flatLevel z p.2|) (show w ∈ window z 2 from mem_window.mpr (by omega))

theorem P_two (z : ℤ) (p : Slices) : 2 ≤ P z p := by
  simpa using P_le p z (w := z) (by omega)

theorem P_pos (z : ℤ) (p : Slices) : 0 < P z p :=
  lt_of_lt_of_le (by norm_num) (P_two z p)

theorem Seam.neighbor_value (hs : e.Seam z b p.1) (h : Marked p)
    (hjy : j = z ∧ y = z+1 ∨ j = z+1 ∧ y = z) :
    (e.offer b y (after j p).1).value = ↑(max (e.u z p.1) (e.v z b p.1)) := by
  have he : y = j-1 ∨ y = j+1 := by omega
  rw [e.offer_neighbor h b he,WithBot.coe_max,← hs.left_eq,← hs.right_eq]
  have hm (a b : Offer) : (a.combine b).value = max a.value b.value :=
    max_max_max_comm _ _ _ _
  rw [hm]
  rcases hjy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact max_comm _ _

theorem Seam.neighbor_lower (hs : e.Seam z b p.1) (h : Marked p)
    (hjy : j = z ∧ y = z+1 ∨ j = z+1 ∧ y = z) :
    max (e.u z p.1) (e.v z b p.1) + flatLevel z p.2 - P z p ≤ e.G b (after j p) := by
  have hh := e.le_G b (h.after j).left y
  rw [candidate, Offer.payoff,hs.neighbor_value h hjy,← WithBot.coe_add,
    WithBot.coe_le_coe] at hh
  let w := (e.offer b y (after j p).1).target y
  have hw : z-2 ≤ w ∧ w ≤ z+2 := by
    have := (e.offer b y (after j p).1).target_le y
    unfold w
    omega
  have he := P_le p z hw
  change max (e.u z p.1) (e.v z b p.1) + flatLevel w p.2 ≤ _ at hh
  linarith [neg_le_abs (flatLevel w p.2 - flatLevel z p.2)]

theorem Seam.extra_bound (hs : e.Seam z b p.1) (h : Marked p)
    (hjy : j = z ∧ y = z+1 ∨ j = z+1 ∧ y = z) :
    e.extra z y b p - e.G b (after j p) ≤ 2*P z p - |e.v z b p.1 - e.u z p.1| := by
  let w := e.vacancy z y b p.1
  have hw : z-2 ≤ w ∧ w ≤ z+2 := by
    unfold w vacancy
    split <;> omega
  have he := P_le p z hw
  change min (e.u z p.1) (e.v z b p.1) + flatLevel w p.2 - _ ≤ _
  rw [← max_sub_min_eq_abs]
  linarith [hs.neighbor_lower h hjy,le_abs_self (flatLevel w p.2 - flatLevel z p.2)]

def band (e : Experiment κ) (z : ℤ) (p : Slices) : Set ℝ :=
  let d := e.u z p.1 - e.v z 0 p.1
  Set.Icc (d - 2*P z p) (d + 2*P z p)

theorem band_measurable (e : Experiment κ) (z : ℤ) (p : Slices) :
    MeasurableSet (e.band z p) := measurableSet_Icc

theorem xTerm_bound (e : Experiment κ) (h : Marked p) (b : ℝ)
    (hjy : j = z ∧ y = z+1 ∨ j = z+1 ∧ y = z) :
    e.xTerm z j y b p ≤ (e.band z p).indicator (fun _ => 2*P z p) b := by
  have hp := P_pos z p
  unfold xTerm
  split
  next hs =>
    have he := hs.extra_bound h hjy
    by_cases hb : b ∈ e.band z p
    · rw [Set.indicator_of_mem hb]
      exact max_le (he.trans (sub_le_self _ (abs_nonneg _))) (by positivity)
    · rw [Set.indicator_of_notMem hb]
      apply max_le _ le_rfl
      by_contra! ha
      apply hb
      have h' : |e.v z b p.1 - e.u z p.1| ≤ 2*P z p := by linarith
      rw [abs_le] at h'
      simp only [band,v,Set.mem_Icc,add_zero] at h' ⊢
      constructor <;> linarith
  next => exact Set.indicator_nonneg (fun _ _ => by positivity) _

theorem density_bound (e : Experiment κ) (h : Marked p) (z : ℤ) (b : ℝ) :
    e.density z b p ≤ (e.band z p).indicator (fun _ => 4*P z p) b := by
  apply (add_le_add (e.xTerm_bound h b (Or.inl ⟨rfl,rfl⟩)) (e.xTerm_bound h b
    (Or.inr ⟨rfl,rfl⟩))).trans
  by_cases hb : b ∈ e.band z p
  · rw [Set.indicator_of_mem hb,Set.indicator_of_mem hb]
    linarith
  · simp [hb]

theorem X_measurable (e : Experiment κ) (z : ℤ) : Measurable (e.X z) :=
  (StronglyMeasurable.integral_prod_left (μ := volume) (f := e.density z)
    (e.density_measurable z).stronglyMeasurable).measurable

theorem X_nonneg (e : Experiment κ) (z : ℤ) (p : Slices) : 0 ≤ e.X z p :=
  integral_nonneg (fun _ => e.density_nonneg _ _ _)

theorem density_integrable (e : Experiment κ) (h : Marked p) (z : ℤ) :
    Integrable (fun b => e.density z b p) volume := by
  have hi : Integrable ((e.band z p).indicator (fun _ => 4*P z p)) volume :=
    (integrable_indicator_iff (e.band_measurable z p)).mpr (integrableOn_const (isCompact_Icc.measure_lt_top.ne))
  apply hi.mono' ((e.density_measurable z).comp
    (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  refine Eventually.of_forall fun b => ?_
  change ‖e.density z b p‖ ≤ _
  rw [Real.norm_of_nonneg (e.density_nonneg z b p)]
  exact e.density_bound h _ _

theorem X_bound (e : Experiment κ) (h : Marked p) (z : ℤ) : e.X z p ≤ 16 * (P z p)^2 := by
  have hi : Integrable ((e.band z p).indicator (fun _ => 4*P z p)) volume :=
    (integrable_indicator_iff (e.band_measurable z p)).mpr (integrableOn_const (isCompact_Icc.measure_lt_top.ne))
  apply (integral_mono (e.density_integrable h z) hi (e.density_bound h z)).trans
  rw [integral_indicator (e.band_measurable _ _),setIntegral_const,smul_eq_mul]
  unfold band
  simp only [volume_real_Icc]
  rw [max_eq_left (by linarith [P_pos z p])]
  exact le_of_eq (by ring)

end Experiment

end Response

end
end KPZ
