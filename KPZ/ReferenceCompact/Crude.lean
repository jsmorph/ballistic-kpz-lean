module

public import KPZ.ReferenceCompact.Window
public import KPZ.ReferenceSpatial.Walk
public import KPZ.Reference.Mixture

@[expose] public section

namespace KPZ.ReferenceCompact

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference ReferenceSpatial ReferenceShape Set Comparison.Endpoint
open Response (walk)

variable {i j k l : ℤ} {n m r s t : ℕ} {a b c d p q u v x y A B C D K M R : ℝ}
  {z z' : Environment}
variable {α β : Rate} {w : State}
variable {X : ℝ}

def margin (K : ℝ) := (10:ℝ)^12*K^6

theorem margin_pos (h : 1 ≤ K) : 0 < margin K := by
  have : 0 < K := by linarith
  unfold margin
  positivity

theorem nonnegative : ∀ᵐ z ∂field, ∀ i j, 0 ≤ z i j :=
  ae_all_iff.mpr fun i => (measurePreserving_eval_infinitePi
    (fun _ : ℤ => iid (expMeasure 1)) i).quasiMeasurePreserving.ae
      (ae_all_iff.mpr fun j => (measurePreserving_eval_infinitePi
        (fun _ : ℤ => expMeasure 1) j).quasiMeasurePreserving.ae Reference.ae_nonneg)

theorem point_min (hz : ∀ i j, 0 ≤ z i j) (hl : i ≤ j) (hu : j ≤ i+m) :
    -2*(m:ℝ) ≤ Reference.point z i m j := by
  obtain ⟨f,hf⟩ := optimal z hl hu
  rw [← hf.score,price]
  convert Finset.sum_le_sum (s := Finset.range m) (f := fun _ => (-2:ℝ))
    (g := fun k : ℕ => z k (f (k+1))-2) (fun k _ => by linarith only [hz k (f (k+1))]) using 1
  simp [Finset.sum_const]
  ring

namespace Window
variable (h : Window K X m j)

include h in
theorem crude (hu : 1 ≤ u) :
    Except field (2*exp (-u)) (fun z => Reference.point z 0 m j ≤ 776*u^2*(K*X)) := by
  have hx := zero_lt_one.trans_le h.unit
  have hk := zero_lt_one.trans_le h.big
  have hv := zero_lt_one.trans_le hu
  have hb : Near (K*X) u centered :=
    ⟨by norm_num [centered,ReferenceShape.bulk],by simp [centered]; positivity⟩
  have hh : (m:ℝ) ≤ (K*X)^3 := by
    rw [mul_pow]
    exact h.short.trans (mul_le_mul_of_nonneg_right
      (le_self_pow₀ h.big (by decide)) (by positivity))
  have hj : |(j:ℝ)-m/2| ≤ (K*X)^2 := by
    rw [mul_pow]
    exact h.close.trans (mul_le_mul_of_nonneg_right
      (le_self_pow₀ h.big (by decide)) (by positivity))
  have e := stationary_upper hb (one_le_mul_of_one_le_of_one_le h.big h.unit)
    hu hh hj (Or.inr h.feasible.1)
  apply push (measurePreserving_snd (μ := iid (stepLaw centered)) (ν := field))
    (measurableSet_le (continuous_point _ _ _).measurable measurable_const)
  apply e.imp
  intro w hw
  have hp := height_point w (show (0:ℤ) ∈ Icc (j-m) j from ⟨sub_nonpos.mpr h.feasible.2,h.feasible.1⟩)
  simpa only [Response.walk_zero,zero_add] using hp.trans hw

include h in
theorem large (hu : 1 ≤ u) (hs : 1/4096 ≤ K*u/X) :
    Except field (2*exp (-u)) (fun z => |Reference.point z 0 m j| ≤ margin K*u^3/2) := by
  have hx := zero_lt_one.trans_le h.unit
  have hk := zero_lt_one.trans_le h.big
  have hv := zero_lt_one.trans_le hu
  have hb : X ≤ 4096*K*u := by field_simp at hs;linarith only [hs]
  apply (h.crude hu).eventually
  filter_upwards [nonnegative] with z hz hh
  have hm := point_min hz h.feasible.1 (show j ≤ (0:ℤ)+m by simpa using h.feasible.2)
  rw [abs_le]
  unfold margin
  constructor
  · apply le_trans _ hm
    have ha := h.short.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hx.le hb 3) hk.le)
    have he := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.big (show 4 ≤ 6 by decide))
      (show 0 ≤ u^3 by positivity)
    linarith only [ha,he,show 0 ≤ K^6*u^3 by positivity]
  apply hh.trans
  have he := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.big (show 2 ≤ 6 by decide))
    (show 0 ≤ u^3 by positivity)
  linarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ 776*u^2*K by positivity),
    he,show 0 ≤ K^6*u^3 by positivity]

end Window

end
end KPZ.ReferenceCompact
