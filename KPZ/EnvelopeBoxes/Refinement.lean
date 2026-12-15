module

public import KPZ.EnvelopeBoxes.Moment
public import KPZ.BoxBounds.Maximum

@[expose] public section

namespace KPZ.EnvelopeBoxes

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Barrier PressureBlocks BoxBounds Intervals
noncomputable section

variable {t : ℝ≥0} {m D u s a : ℝ} {x y : ℤ}

variable {r : ℝ≥0} {k T : ℝ} {B : Box}

/-- A fixed refinement factor keeps both time and space nets finite,
and reduces the amplitude by a factor of eight. -/
structure Refines (k : ℝ) (t r : ℝ≥0) (a : ℝ) : Prop where
  coarse : Admissible t a
  fine : Admissible r (a/8)
  large : 128 ≤ k
  ratio : (t:ℝ) = k*r
  minimum : 16 ≤ (r:ℝ)

theorem refinement :
    ∃ k : ℝ, 128 ≤ k ∧ ∀ {t : ℝ≥0} {a : ℝ}, Admissible t a → 16*k ≤ t →
      ∃ r : ℝ≥0, Refines k t r a := by
  obtain ⟨c,η,hc,hη,h⟩ := beta_growth
  obtain ⟨k,hk,he⟩ := ((eventually_ge_atTop 128).and
    ((tendsto_rpow_atTop hη).eventually_ge_atTop (16/c))).exists
  have hk' : 0 < k := by linarith
  refine ⟨k,hk,?_⟩
  intro t a ha ht
  let r := t/k.toNNReal
  have hr : (r:ℝ) = t/k := by rw [show r = _ from rfl,NNReal.coe_div,Real.coe_toNNReal _ hk'.le]
  have hl : 16 ≤ (r:ℝ) := by rw [hr]; exact (le_div_iff₀ hk').mpr ht
  have hl' : 1 ≤ r := by exact_mod_cast (by linarith : 1 ≤ (r:ℝ))
  have htr : (t:ℝ) = k*r := by rw [hr,mul_div_cancel₀ _ hk'.ne']
  have ht' : r ≤ t := NNReal.coe_le_coe.mp (htr.symm ▸
    le_mul_of_one_le_left r.coe_nonneg (show 1 ≤ k by linarith))
  have h₁ : (t:ℝ)/r = k := (div_eq_iff (by linarith : (r:ℝ) ≠ 0)).mpr htr
  have h₂ := h _ _ hl' ht'
  rw [h₁] at h₂
  have h₃ := (le_div_iff₀ (beta_pos _)).mp ((div_le_iff₀' hc).mp he |>.trans h₂)
  refine ⟨r,ha,⟨hl',?_,?_⟩,hk,htr,hl⟩ <;> linarith only [h₃,ha.lower,beta_one_le r]

theorem Refines.smaller (h : Refines k t r a) : (r:ℝ)+1 ≤ t := by
  rw [h.ratio]
  linarith only [h.minimum,mul_le_mul_of_nonneg_right h.large r.coe_nonneg]

theorem Refines.width (h : Refines k t r a) : widthAt t a / k ≤ widthAt r (a/8) := by
  have hp : 0 < k := by linarith only [h.large]
  have hh : a/t ≤ (a/8)/r := by
    rw [div_le_div_iff₀ h.coarse.time h.fine.time,h.ratio]
    linarith only [mul_le_mul_of_nonneg_right h.large (mul_pos h.coarse.pos h.fine.time).le,
      mul_pos h.coarse.pos h.fine.time]
  have he := (div_pos h.coarse.pos h.coarse.time).le
  exact le_trans (le_of_eq (by rw [widthAt,div_eq_iff hp.ne',← mul_right_comm,mul_comm (r:ℝ) k,← h.ratio] :
    widthAt t a / k = (r:ℝ) * KPZ.width (a/t)))
    (mul_le_mul_of_nonneg_left (width_mono he (he.trans hh) hh) r.coe_nonneg)

def timeCount (k T : ℝ) := ⌊8*k*(T+2)⌋₊+1

def siteCount (k D : ℝ) := PressureBlocks.count (1/(64*k*D))

def cellBox (t : ℝ≥0) (a k : ℝ) (x : ℤ) := band x (widthAt t a / k / 64)

theorem Refines.cover (h : Refines k t r a) (hD : 1 ≤ D)
    (hB : Short B (D * widthAt t a)) :
    ∃ z : Fin (siteCount k D) → ℤ, ∀ x ∈ B, ∃ i, x ∈ cellBox t a k (z i) := by
  have hk : 0 < k := by linarith only [h.large]
  have hp := zero_lt_one.trans_le hD
  obtain ⟨X,hX⟩ := hB.anchors (mul_pos hp h.coarse.width_pos)
    (by positivity : 0 < 1/(64*k*D))
  choose z hz using hX
  refine ⟨z,?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := X.cover x hx
  rw [hz] at hi
  refine ⟨i,mem_band.mpr ?_⟩
  rw [← show X.move x = z i from hi,abs_sub_comm]
  exact (X.close _ hx).trans_eq (by field_simp)

theorem Refines.cellBox_short (h : Refines k t r a) (hD : 1 ≤ D) (x : ℤ) :
    Short (cellBox t a k x) (D * widthAt r (a/8)) := by
  let W := widthAt t a / k / 64
  have he : 2*W ≤ D * widthAt r (a/8) := by
    apply le_trans _ (le_mul_of_one_le_left h.fine.width_pos.le hD)
    unfold W
    linarith only [h.width,h.fine.width_pos]
  refine ⟨⌈(x:ℝ)-W⌉,?_⟩
  intro y hy
  have hh : |(y:ℝ)-x| ≤ W := mem_band.mp hy
  refine ⟨by exact_mod_cast (Int.ceil_le.mpr (by linarith only [(abs_le.mp hh).1] :
    (x:ℝ)-W ≤ y)),?_⟩
  linarith only [he,(abs_le.mp hh).2,Int.le_ceil ((x:ℝ)-W)]

theorem Refines.center (h : Refines k t r a) (x : ℤ) : x ∈ cellBox t a k x := by
  have hk : 0 < k := by linarith only [h.large]
  have hw := h.coarse.width_pos
  rw [cellBox,mem_band,sub_self,abs_zero]
  positivity

end
end KPZ.EnvelopeBoxes
