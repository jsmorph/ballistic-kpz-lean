module

public import KPZ.Calibration.KernelScale
public import KPZ.Calibration.LocalKernel

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Calibration

def costSlope (t : ℝ≥0) (c : ℝ) := c * (beta t / spatialWidth t)

def GoodSite (t : ℝ≥0) (c u : ℝ) (x : ℤ) (ω : Slice) : Prop :=
  (∀ y : ℤ, ∀ k : ℕ, passageScore x y ω = ↑k →
    k + costSlope t c * |(y:ℝ)-x| ≤ speed*t + u*beta t) ∧
  (speed*t ≤ u*beta t ∨ ∃ k : ℕ, passageScore x x ω = ↑k ∧ speed*t ≤ k + u*beta t)

def GoodCell (t : ℝ≥0) (c u : ℝ) (j : ℤ) (ω : Slice) : Prop :=
  ∀ x ∈ cell (cellSize t) j, GoodSite t c u x ω

theorem goodSite_measurable (t : ℝ≥0) (c u : ℝ) (x : ℤ) :
    MeasurableSet {ω | GoodSite t c u x ω} := by
  simp only [GoodSite,Set.ofPred_and,Set.ofPred_or,Set.ofPred_forall,Set.ofPred_exists]
  refine (MeasurableSet.iInter fun y => MeasurableSet.iInter fun k => ?_).inter
    ((MeasurableSet.const _).union (MeasurableSet.iUnion fun k =>
      (passageScore_measurable x x k).inter (MeasurableSet.const _)))
  simp only [imp_iff_not_or,Set.ofPred_or]
  exact (passageScore_measurable x y k).compl.union (MeasurableSet.const _)

theorem goodCell_measurable (t : ℝ≥0) (c u : ℝ) (j : ℤ) :
    MeasurableSet {ω | GoodCell t c u j ω} := by
  simp only [GoodCell,Set.ofPred_forall]
  exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun _ => goodSite_measurable _ _ _ x

variable {s t : ℝ≥0} {c u : ℝ}

theorem costSlope_pos (ht : 0 < t) (hc : 0 < c) : 0 < costSlope t c :=
  mul_pos hc (div_pos (beta_pos t) (spatialWidth_pos ht))

theorem costSlope_le (ht : 1 ≤ t) (hc : 0 ≤ c) : costSlope t c ≤ 9*c := by
  have hw := spatialWidth_pos (zero_lt_one.trans_le ht)
  have hb := (div_le_iff₀ speed_pos).mp (spatialWidth_lower ht)
  rw [costSlope,mul_comm]
  apply mul_le_mul_of_nonneg_right _ hc
  exact ((div_le_iff₀ hw).mpr (hb.trans_eq (mul_comm _ _))).trans speed_le_nine

theorem costSlope_antitone (hs : 0 < s) (ht : s ≤ t) (hc : 0 ≤ c) :
    costSlope t c ≤ costSlope s c := by
  apply mul_le_mul_of_nonneg_left _ hc
  rw [div_le_div_iff₀ (spatialWidth_pos (hs.trans_le ht)) (spatialWidth_pos hs)]
  rw [mul_comm (beta t)]
  exact (div_le_div_iff₀ (spatialWidth_pos (hs.trans_le ht)) (beta_pos t)).mp
    (spatialWidth_ratio hs ht).2

theorem GoodSite.translate {x a : ℤ} {ω : Slice}
    (h : GoodSite t c u (x-a) (relabel (Equiv.addRight a) ω)) :
    GoodSite t c u x ω := by
  constructor
  · intro y k hk
    have hu := h.1 (y-a) k (by rw [passageScore_shift,sub_add_cancel,sub_add_cancel]; exact hk)
    rw [Int.cast_sub,Int.cast_sub,sub_sub_sub_cancel_right] at hu
    exact hu
  rcases h.2 with he|⟨k,hk,he⟩
  · exact Or.inl he
  · rw [passageScore_shift,sub_add_cancel] at hk
    exact Or.inr ⟨k,hk,he⟩

theorem goodCell_failure_le (t : ℝ≥0) (c u : ℝ) (j : ℤ) :
    (clocks t).real {ω | ¬GoodCell t c u j ω} ≤
      (clocks t).real {ω | ¬GoodCell t c u 0 ω} := by
  let a := j * (cellSize t : ℤ)
  have h := (relabel_clocks (Equiv.addRight a) t).measureReal_preimage
    (goodCell_measurable t c u 0).compl.nullMeasurableSet
  refine le_trans (measureReal_mono ?_) h.le
  intro ω hn hh
  apply hn
  intro x hx
  apply GoodSite.translate (a := a)
  apply hh
  simp only [cell,Finset.mem_Ico,zero_mul,zero_add] at hx ⊢
  unfold a
  omega

theorem length_displacement {x y : ℤ} {w : List Move} {k : ℕ}
    (he : endpoint x w = y) (hs : score w = k) :
    |(y:ℝ)-x| + k ≤ w.length := by
  rw [← he,← hs,← Int.cast_sub,← cast_abs_int]
  exact_mod_cast decision_bound x w

def LongCell (t : ℝ≥0) (a : ℝ) : Set Slice :=
  ⋃ x ∈ cell (cellSize t) 0, {ω | ∃ B w, Path (ω B) x w ∧ a < (w.length:ℝ)}

theorem LongCell.le {a : ℝ} {ω : Slice} (h : ω ∉ LongCell t a)
    {x y : ℤ} {k : ℕ} (hx : x ∈ cell (cellSize t) 0) (hk : passageScore x y ω = ↑k) :
    |(y:ℝ)-x| + k ≤ a := by
  obtain ⟨B,w,hw,he,hs⟩ := score_has_path hk
  apply (length_displacement he hs).trans
  exact le_of_not_gt fun hh => h (Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨hx,B,w,hw,hh⟩⟩)

theorem GoodCell.of_length (ht : 1 ≤ t) (hc : 0 ≤ c) (hc' : 9*c ≤ 1)
    (hu : 20*t ≤ u) {ω : Slice} (h : ω ∉ LongCell t u) :
    GoodCell t c u 0 ω := by
  have hv := speed_pos
  have ht' := t.coe_nonneg
  have hu' : u ≤ u*beta t := le_mul_of_one_le_right (by linarith) (beta_one_le _)
  intro x hx
  constructor
  · intro y k hk
    have hs := (costSlope_le ht hc).trans hc'
    have hh := mul_le_of_le_one_left (abs_nonneg ((y:ℝ)-x)) hs
    linarith [LongCell.le h hx hk,mul_nonneg hv.le ht']
  exact Or.inl (by linarith [mul_le_mul_of_nonneg_right speed_le_nine ht'])

private theorem penalty_le_loss (ht : 0 < t) (hc' : c ≤ 1/2)
    {d : ℝ} (hd : |d/t| ≤ 1) :
    costSlope t c * |d| ≤ t*loss (d/t) / 2 + beta t := by
  have hw := spatialWidth_pos ht
  have ha := beta_pos t
  have hp := NNReal.coe_pos.mpr ht
  rw [costSlope]
  rcases le_or_gt |d| (spatialWidth t) with he|he
  · have hs := mul_le_mul hc' (le_refl (beta t / spatialWidth t)) (by positivity) (by norm_num)
    have h := mul_le_mul hs he (abs_nonneg _) (by positivity)
    rw [mul_assoc (1/2:ℝ),div_mul_cancel₀ _ hw.ne'] at h
    linarith [mul_nonneg hp.le (loss_nonneg hd)]
  have hh := cost_lower ht hd ((one_lt_div hw).mpr he) (by
    rw [div_mul_cancel₀ _ hw.ne',abs_div,abs_of_pos hp,div_mul_cancel₀ _ hp.ne'])
  calc
    _ = c * (|d| / spatialWidth t * beta t) := by ring
    _ ≤ 1/2 * (t*loss (d/t)) :=
      mul_le_mul hc' hh (by positivity) (by norm_num)
    _ ≤ _ := by linarith

theorem GoodCell.of_kernel {q b C p v : ℝ} {ω : Slice}
    (ht : 1 ≤ t) (hc : 0 ≤ c) (hc' : c ≤ 1/2) (hcb : 180*c ≤ b)
    (hq : 0 < q) (hq' : q < 1) (hC : 0 < C) (hp : 0 < p) (hv : 1 ≤ v)
    (hu : 1 + C*(v+log 3)^p ≤ u) (hl : ω ∉ LongCell t (20*t))
    (h : KernelBounds t 21 q b C p v ω) :
    GoodCell t c u 0 ω := by
  have ht' := zero_lt_one.trans_le ht
  have hw := spatialWidth_pos ht'
  have ha := beta_pos t
  have ht₀ := t.coe_nonneg
  intro x hx
  obtain ⟨hx₀,hx'⟩ := cellSize_mem hx
  have hx₁ : |(x:ℝ)| ≤ t := by rw [abs_of_nonneg hx₀]; exact hx'.le.trans (spatialWidth_le _)
  have hx₂ : |(x:ℝ)| ≤ 21*t := by linarith
  have he : beta t + C*beta t*(v+log (2+|(x:ℝ)|/spatialWidth t))^p ≤ u*beta t := by
    have hr : |(x:ℝ)| / spatialWidth t ≤ 1 := (div_le_one hw).mpr
      (by rw [abs_of_nonneg hx₀]; exact hx'.le)
    have hr' := div_nonneg (abs_nonneg (x:ℝ)) hw.le
    have hs : v + log (2+|(x:ℝ)|/spatialWidth t) ≤ v + log 3 :=
      add_le_add_right (log_le_log (by positivity) (by linarith)) _
    have hs' : 0 ≤ v + log (2+|(x:ℝ)|/spatialWidth t) :=
      add_nonneg (by linarith) (log_nonneg (by linarith))
    have h₁ := mul_le_mul_of_nonneg_left (rpow_le_rpow hs' hs hp.le) (mul_pos hC ha).le
    linarith [mul_le_mul_of_nonneg_right hu ha.le]
  constructor
  · intro y k hk
    have hdy := LongCell.le hl hx hk
    have hy : |(y:ℝ)| ≤ 21*t := by
      linarith [abs_sub_le (y:ℝ) x 0,show |(y:ℝ)-0| = |(y:ℝ)| by rw [sub_zero],
        show |(x:ℝ)-0| = |(x:ℝ)| by rw [sub_zero],Nat.cast_nonneg (α := ℝ) k]
    rcases le_or_gt |((y:ℝ)-x)/t| q with hz|hz
    · obtain ⟨m,hm,hs⟩ := (h x y hx₂ hy).1 hz
      have hm' : m = k := (passageScore_eq.mp hm).unique (passageScore_eq.mp hk)
      subst m
      have h₁ := penalty_le_loss ht' hc' (hz.trans hq'.le)
      linarith [(abs_le.mp hs).1]
    have h₁ := (h x y hx₂ hy).2 hz k hk
    have h₂ := mul_le_mul (costSlope_le ht hc)
      (le_trans (le_add_of_nonneg_right (Nat.cast_nonneg k)) hdy) (abs_nonneg _) (by positivity)
    have hu₀ : 0 < u := lt_of_lt_of_le (by positivity) hu
    linarith [mul_le_mul_of_nonneg_right hcb ht₀,mul_pos hu₀ ha]
  · obtain ⟨k,hk,hk'⟩ := (h x x hx₂ hx₂).1 (by simpa using hq.le)
    simp only [sub_self,zero_div,loss_zero,mul_zero,sub_zero,zero_add] at hk'
    exact Or.inr ⟨k,hk,by linarith [(abs_le.mp hk').2]⟩

end Response

end
end KPZ
