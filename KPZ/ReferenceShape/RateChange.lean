module

public import KPZ.ReferenceShape.Direction

@[expose] public section

namespace KPZ.ReferenceShape

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability
open Reference Set Comparison.Endpoint
open Response (walk)

variable {m : ℕ} {i j k : ℤ} {x y z r s d t u v : ℝ} {a b c : Rate}

namespace Direction

variable (D : Direction m j)

def energy (x : ℝ) := potential m j x - D.center*x

theorem energy_change (hx : x ∈ bulk) (hy : y ∈ bulk) (h : x < y) :
    ∃ u ∈ Ioo x y, D.energy y - D.energy x =
      (tangent m j u - D.center)*(y-x) := by
  have hd : ∀ t ∈ Icc x y,
      HasDerivAt D.energy (tangent m j t - D.center) t := by
    intro t ht
    have h' :=
      (potential_deriv m j (bulk_inside (bulk_segment hx hy ht))).sub
        ((hasDerivAt_id' t).const_mul D.center)
    rw [mul_one] at h'
    exact h'
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope _ _ h
    (fun _ hu => (hd _ hu).continuousAt.continuousWithinAt)
    (fun _ hu => hd _ (Ioo_subset_Icc_self hu))
  exact ⟨t,ht,((eq_div_iff (sub_ne_zero.mpr h.ne')).mp he).symm⟩

theorem energy_lower (hx : x ∈ bulk) (hy : y ∈ bulk) (h : x < y)
    (hr : ∀ u ∈ Ioo x y, r ≤ (u-D.rate.val)^2) :
    4*m*r*(y-x) ≤ D.energy y - D.energy x := by
  obtain ⟨u,hu,he⟩ := D.energy_change hx hy h
  rw [he]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr h.le)
  exact (mul_le_mul_of_nonneg_left (hr u hu) (by positivity)).trans
    (D.tangent_bounds (bulk_segment hx hy (Ioo_subset_Icc_self hu))).1

theorem energy_upper (hx : x ∈ bulk) (hy : y ∈ bulk) (h : x < y)
    (h₁ : |x-D.rate.val| ≤ r) (h₂ : |y-D.rate.val| ≤ r) :
    D.energy y - D.energy x ≤ 32*m*r^2*(y-x) := by
  obtain ⟨u,hu,he⟩ := D.energy_change hx hy h
  rw [he]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr h.le)
  apply (D.tangent_bounds (bulk_segment hx hy (Ioo_subset_Icc_self hu))).2.trans
  have hh : |u-D.rate.val| ≤ r :=
    abs_le.mpr ⟨(abs_le.mp h₁).1.trans (by linarith [hu.1]),
      le_trans (by linarith [hu.2] : u-D.rate.val ≤ y-D.rate.val) (abs_le.mp h₂).2⟩
  rw [← sq_abs (u-D.rate.val)]
  gcongr

theorem energy_gap (hx : x ∈ bulk) (hy : y ∈ bulk) (hs : 0 < s)
    (he : y-x = 16*s) (hr : x = D.rate.val ∨ y = D.rate.val) :
    2048*m*s^3 ≤ D.energy y - D.energy x := by
  let t := x+8*s
  have h₁ : x < t := by unfold t; linarith
  have h₂ : t < y := by unfold t; linarith
  have ht := bulk_segment hx hy ⟨h₁.le,h₂.le⟩
  have hh : t-x = 8*s := by unfold t; ring
  rcases hr with h|h
  · have ha := D.energy_lower hx ht h₁ (r := 0) (fun _ _ => sq_nonneg _)
    have hb := D.energy_lower ht hy h₂ (r := (8*s)^2) (fun u hu => by
      exact pow_le_pow_left₀ (by positivity) (by linarith [hu.1]) _)
    rw [show y-t = 8*s by linarith] at hb
    linarith only [ha,hb]
  have ha := D.energy_lower hx ht h₁ (r := (8*s)^2) (fun u hu => by
    rw [← neg_sq (u-D.rate.val)]
    exact pow_le_pow_left₀ (by positivity) (by linarith [hu.2]) _)
  have hb := D.energy_lower ht hy h₂ (r := 0) (fun _ _ => sq_nonneg _)
  rw [hh] at ha
  linarith only [ha,hb]

theorem cost_energy (a b : Rate) :
    log (rainsFactor a b m j) - (b.val-a.val)*(2*m+D.center) =
      D.energy b.val - D.energy a.val := by
  unfold energy
  linarith only [cost_log a b m D.endpoints.1]

end Direction

end
end KPZ.ReferenceShape
