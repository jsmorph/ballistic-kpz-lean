module

public import KPZ.Comparison.Shape.Finite

@[expose] public section

namespace KPZ.Comparison.Shape

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals Endpoint

variable {q r z x y p v w b α ε η δ D M A H C R K L U E : ℝ} {t h T : ℝ≥0}
  {i j k : ℤ} {ω : Slice} {ρ : Timeline}

structure Estimate (q ε : ℝ) (t : ℝ≥0) (L E : ℝ) (i j : ℤ) (ω : Slice) : Prop where
  lower : passageScore i j ω ≠ ⊥ → (1-ε)*bill q t ((j:ℝ)-i) ≤ Q0 t i j ω + E
  upper : |(j:ℝ)-i| ≤ q*t → Q0 t i j ω ≤ (1+ε)*bill q t ((j:ℝ)-i) + E
  truePath : |(j:ℝ)-i| ≤ q*t → L ≤ t → passageScore i j ω ≠ ⊥

theorem Estimate.mono (h : Estimate q ε t L E i j ω) (hl : L ≤ M) (he : E ≤ H) :
    Estimate q ε t M H i j ω where
  lower hh := (h.lower hh).trans (add_le_add le_rfl he)
  upper hh := (h.upper hh).trans (add_le_add le_rfl he)
  truePath hh hm := h.truePath hh (hl.trans hm)

def Panel (q ε : ℝ) (t : ℝ≥0) (L E : ℝ) (k : ℤ) (ω : Slice) :=
  ∀ i ∈ cell (cellSize t) k, ∀ j, Estimate q ε t L E i j ω

theorem near_panel (he : 0 ≤ E) (ht : 0 < t) (h : CellRelative ε t q E 0 ω)
    (hr : ∀ i ∈ cell (cellSize t) 0, Raw false i (maxSpeed*t+r) ω)
    (hu : r ≤ t) (ho : ∀ i ∈ rangeBox (maxSpeed+2) t, ∀ j ∈ rangeBox (maxSpeed+2) t,
      Outer q ε t i j ω) (L : ℝ) :
    Panel q ε t L E 0 ω := by
  intro i hi j
  have hp := NNReal.coe_pos.mpr ht
  rcases le_or_gt |(j:ℝ)-i| (q*t) with hz|hz
  · have hv : |((j:ℝ)-i)/t| ≤ q := by rwa [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    obtain ⟨hg,hb⟩ := AccuratePair.iff.mp (h i hi j hv)
    refine ⟨fun _ => ?_,fun _ => ?_,fun _ _ => hg⟩ <;> rw [bill_inside hv] <;>
      unfold shapeCost at hb <;> linarith only [abs_le.mp hb]
  refine ⟨?_,fun hh => (hz.not_ge hh).elim,fun hh => (hz.not_ge hh).elim⟩
  intro h₁
  have h₂ := (hr _ hi).travel h₁
  have h₃ := origin_cell hi
  have h₄ : i ∈ rangeBox (maxSpeed+2) t := range_mem (by linarith [mul_pos maxSpeed_pos hp])
  have h₅ : j ∈ rangeBox (maxSpeed+2) t := range_mem (by
    linarith only [abs_sub_abs_le_abs_sub (j:ℝ) i,h₂,h₃,hu])
  exact ((ho _ h₄ _ h₅).2 hz h₁).trans (le_add_of_nonneg_right he)

def cap (q : ℝ) := 1+incline q+speed

theorem Cone.cap_pos (hq : Cone q) : 0 < cap q := by
  unfold cap
  linarith [hq.incline_nonneg,speed_pos]

theorem rough_panel (hq : Cone q) (hε : 0 < ε) (ht : 0 < t)
    (hr : ∀ i ∈ cell (cellSize t) 0, Raw false i (maxSpeed*t+r) ω)
    (hu : 0 ≤ r) (he : cap q*(maxSpeed*t+r) ≤ E)
    (ho : L ≤ t → r ≤ t ∧ ∀ i ∈ rangeBox (maxSpeed+2) t, ∀ j ∈ rangeBox (maxSpeed+2) t,
      Outer q ε t i j ω) : Panel q ε t L E 0 ω := by
  intro i hi j
  have hp := NNReal.coe_pos.mpr ht
  have hm := mul_le_mul_of_nonneg_right maxSpeed_one hp.le
  have hv : 0 ≤ maxSpeed*t+r := by have := maxSpeed_pos; positivity
  have hh := hq.bill_nonneg hp.le ((j:ℝ)-i)
  have hd := mul_nonneg hq.incline_nonneg hv
  unfold cap at he
  constructor
  · intro hg
    have h₁ := (hr _ hi).travel hg
    have h₂ := (hr _ hi).bound hv t j
    change -(maxSpeed*t+r) ≤ Q0 t i j ω at h₂
    linarith only [h₂,he,hq.bill_upper hp ((j:ℝ)-i),mul_nonneg hε.le hh,
      mul_nonneg speed_pos.le hv,mul_le_mul_of_nonneg_left h₁ hq.incline_nonneg]
  · intro _
    linarith only [show Q0 t i j ω ≤ speed*t from cost_upper false _ _ _ _,he,hd,hv,hh,
      mul_nonneg hε.le hh,mul_le_mul_of_nonneg_left (by linarith : (t:ℝ) ≤ maxSpeed*t+r)
        speed_pos.le]
  intro hz hl
  obtain ⟨hu,ho⟩ := ho hl
  have h₃ := origin_cell hi
  have h₄ : i ∈ rangeBox (maxSpeed+2) t := range_mem (by linarith [mul_pos maxSpeed_pos hp])
  have h₅ : j ∈ rangeBox (maxSpeed+2) t := range_mem (by
    linarith only [abs_sub_abs_le_abs_sub (j:ℝ) i,hz,h₃,
      mul_pos maxSpeed_pos hp,mul_le_mul_of_nonneg_right hq.lt.le hp.le])
  exact (ho _ h₄ _ h₅).1 hz

end
end KPZ.Comparison.Shape
