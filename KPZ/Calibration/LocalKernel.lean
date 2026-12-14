module

public import KPZ.Calibration.FarDirection
public import Mathlib.Analysis.PSeries

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

theorem fromSite_shift (x y a : ℤ) (k : ℕ) (ω : Slice) :
    (fromSite x y k).arrived (relabel (Equiv.addRight a) ω) ↔
      (fromSite (x+a) y k).arrived ω := by
  constructor
  · rintro ⟨B,w,hw,he,hs⟩
    refine ⟨boxes (Equiv.addRight a) B,w,?_,he,hs⟩
    simpa [relabel] using hw.shift a
  · rintro ⟨B,w,hw,he,hs⟩
    refine ⟨(boxes (Equiv.addRight a)).symm B,w,?_,he,hs⟩
    simpa [relabel] using hw.shift (-a)

theorem passageScore_shift (x y a : ℤ) (ω : Slice) (k : ℕ) :
    passageScore x y (relabel (Equiv.addRight a) ω) = ↑k ↔
      passageScore (x+a) (y+a) ω = ↑k := by
  simp only [passageScore_eq,ExactScore,fromSite_shift,add_sub_add_right_eq_sub]

open Calibration

def cellAccurate (t : ℝ≥0) (q b : ℝ) (j : ℤ) (ω : Slice) : Prop :=
  ∀ x ∈ cell (cellSize t) j, ∀ y : ℤ, |((y : ℝ)-x)/t| ≤ q →
    ∃ k : ℕ, passageScore x y ω = ↑k ∧
      |speed*t - (k : ℝ) - t*loss (((y : ℝ)-x)/t)| ≤ t*loss (((y : ℝ)-x)/t) / 2 + b

def LocalKernel (q : ℝ) : Prop :=
  ∃ C p δ : ℝ, 0 < C ∧ 0 < p ∧ 0 < δ ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ u : ℝ, 1 ≤ u → u ≤ (t : ℝ)^δ →
    (clocks t).real {ω | ¬cellAccurate t q (C * beta t * u^p) 0 ω} ≤ C * exp (-u)

theorem cellAccurate_measurable (t : ℝ≥0) (q b : ℝ) (j : ℤ) :
    MeasurableSet {ω | cellAccurate t q b j ω} := by
  simp only [cellAccurate,Set.ofPred_forall,Set.ofPred_exists]
  exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun y => MeasurableSet.iInter fun _ =>
      MeasurableSet.iUnion fun k => (passageScore_measurable x y k).inter (MeasurableSet.const _)

theorem cellAccurate_shift (t : ℝ≥0) (q b : ℝ) (j : ℤ) (ω : Slice)
    (h : cellAccurate t q b 0 (relabel (Equiv.addRight (j*cellSize t)) ω)) :
    cellAccurate t q b j ω := by
  intro x hx y hy
  let a := j*(cellSize t : ℤ)
  have hx' : x-a ∈ cell (cellSize t) 0 := by
    simp only [cell,Finset.mem_Ico,zero_mul,zero_add] at hx ⊢
    unfold a
    omega
  have he : ((y-a : ℤ) : ℝ) - ((x-a : ℤ) : ℝ) = y - (x : ℝ) := by push_cast; ring
  obtain ⟨k,hk,hd⟩ := h (x-a) hx' (y-a) (by rwa [he])
  rw [passageScore_shift,show j*(cellSize t : ℤ) = a from rfl,sub_add_cancel,sub_add_cancel] at hk
  exact ⟨k,hk,by rwa [he] at hd⟩

theorem cellAccurate_failure_le (t : ℝ≥0) (q b : ℝ) (j : ℤ) :
    (clocks t).real {ω | ¬cellAccurate t q b j ω} ≤ (clocks t).real {ω | ¬cellAccurate t q b 0 ω} := by
  have h := (relabel_clocks (Equiv.addRight (j * cellSize t)) t).measureReal_preimage
    (cellAccurate_measurable t q b 0).compl.nullMeasurableSet
  refine le_trans (measureReal_mono ?_) h.le
  exact fun ω hω hh => hω (cellAccurate_shift t q b j ω hh)

namespace Calibration

def cellWeightTail (j : ℤ) := 1 / (1 + |(j : ℝ)|)^2

theorem cellWeightTail_nonneg (j : ℤ) : 0 ≤ cellWeightTail j := by
  unfold cellWeightTail
  positivity

theorem cellWeightTail_summable : Summable cellWeightTail := by
  have hs := (summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa [cellWeightTail,rpow_two,add_comm] using hs

def cellParameter (u : ℝ) (j : ℤ) := u + 2*log (1 + |(j : ℝ)|)

theorem cellParameter_ge (u : ℝ) (j : ℤ) : u ≤ cellParameter u j :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num)
    (log_nonneg (le_add_of_nonneg_right (abs_nonneg _))))

theorem cellParameter_exp (u : ℝ) (j : ℤ) :
    exp (-cellParameter u j) = exp (-u) * cellWeightTail j := by
  unfold cellParameter cellWeightTail
  have hp : 0 < 1 + |(j : ℝ)| := by positivity
  rw [neg_add,exp_add,exp_neg (2 * _),two_mul,exp_add,exp_log hp,sq,one_div]

theorem cell_index_bound {m : ℕ} (hm : 0 < m) {x j : ℤ} (hx : x ∈ cell m j)
    {w : ℝ} (hw : 0 < w) (hw' : w ≤ m) :
    |(j : ℝ)| ≤ 1 + |(x : ℝ)|/w := by
  rw [cell,Finset.mem_Ico] at hx
  have h₁ : (j : ℝ)*m ≤ x := by exact_mod_cast hx.1
  have h₂ : (x : ℝ) < j*m + (m : ℝ) := by exact_mod_cast hx.2
  apply le_trans _ (add_le_add_right (div_le_div_of_nonneg_left (abs_nonneg _) hw hw') _)
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  rcases le_total 0 (j : ℝ) with h|h
  · rw [abs_of_nonneg h]
    linarith [le_abs_self (x : ℝ)]
  · rw [abs_of_nonpos h]
    linarith [neg_le_abs (x : ℝ)]

end Calibration

end
end KPZ
