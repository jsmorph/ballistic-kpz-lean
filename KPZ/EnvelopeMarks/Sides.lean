module

public import KPZ.EnvelopeMarks.Interior
public import KPZ.EnvelopeMarks.Exterior

@[expose] public section

namespace KPZ.EnvelopeMarks

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Barrier Centered
noncomputable section

variable {t s : ℝ≥0} {x y : ℤ} {n : ℕ} {ξ q p δ L u a : ℝ}

open Fields.Contact Comparison.Endpoint

variable {α A C D v K b : ℝ} {ω : Slice}

theorem weaken (h : Rates α ξ) (hK : 1 ≤ K) (hK' : K ≤ A)
    (hp : 1 ≤ p) (hp' : p ≤ q) (hu : 1 ≤ u) (hv : u ≤ v) (x : ℤ) :
    K*u^p*weight α ξ t x ≤ A*v^q*weight α ξ t x := by
  have hw := (realScale_pos α t).le.trans (le_weight h.pos.le α t x)
  exact mul_le_mul_of_nonneg_right (mul_le_mul hK' ((rpow_le_rpow_of_exponent_le hu hp').trans
    (rpow_le_rpow (zero_le_one.trans hu) hv (zero_le_one.trans (hp.trans hp'))))
      (by positivity) (zero_le_one.trans (hK.trans hK'))) hw

theorem Cheap.crude (h : Rates α ξ) (ht : 1 ≤ t) (hc : Cheap α t C u ω) (hC : 1 ≤ C)
    (hu : 1 ≤ u) (hp : 1 ≤ p) (hD : 1 ≤ D) (hv : (t:ℝ) ≤ D*u^p)
    (hx : |(x:ℝ)| ≤ radius α t) (hy : |(y:ℝ)-x| ≤ t) :
    |Q0 t x y ω-B t (y-x)| ≤ (speed*D+C)*u^p*weight α ξ t (y-x) := by
  have hs := speed_pos
  have hh := le_weight h.pos.le α t (y-x)
  have hw := scale_le h ht (y-x)
  apply (hc.absolute hC hu hx hy).trans
  rw [add_mul,add_mul, mul_assoc speed D, mul_assoc C u, mul_assoc C]
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_left hv hs.le).trans (le_mul_of_one_le_right (by positivity) hw)
  exact mul_le_mul_of_nonneg_left (mul_le_mul (self_le_rpow_of_one_le hu hp) hh
    (realScale_pos _ _).le (by positivity)) (zero_le_one.trans hC)

def Far (α ξ b : ℝ) (t : ℝ≥0) (K p u : ℝ) (ω : Slice) : Prop :=
  ∀ x y : ℤ, |(x:ℝ)| ≤ radius α t → (t:ℝ)/2 ≤ |(y:ℝ)-x| → |(y:ℝ)-x| ≤ b*t →
    |Q0 t x y ω-B t (y-x)| ≤ K*u^p*weight α ξ t (y-x)

theorem Rates.far_tail (h : Rates α ξ) (hb : b < 1) (hC : 1 ≤ C) :
    ∃ K p : ℝ, 1 ≤ K ∧ 1 ≤ p ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ u : ℝ, 1 ≤ u →
      Except (clocks t) (30*exp (-u)) (fun ω => Cheap α t C u ω → Far α ξ b t K p u ω) := by
  obtain ⟨A,δ,hA,hδ,he⟩ := exterior h hb
  let K := max A (speed*1+C)
  let p := max 1 (1/δ)
  have hp : 1 ≤ p := le_max_left _ _
  have hK : 1 ≤ K := hA.trans (le_max_left _ _)
  refine ⟨K,p,hK,hp,?_⟩
  filter_upwards [he,eventually_ge_atTop 1] with t he ht u hu
  rcases le_total u ((t:ℝ)^δ) with hv|hv
  · have hh : Except (clocks t) (30*exp (-u)) (Exterior α ξ b t A) := he u hu hv
    refine hh.imp fun ω hw _ x y hx hy hy' =>
      (hw x y (hx.trans (h.radius_le ht)) hy hy').trans ?_
    have hw := weaken (t := t) h hA (show A ≤ K from le_max_left _ _)
      le_rfl hp le_rfl hu (y-x)
    rwa [one_rpow,mul_one] at hw
  have he : (t:ℝ) ≤ 1*u^p := by
    rw [one_mul]
    exact power_large hδ (le_max_right _ _) ht hv
  have hh : Except (clocks t) (30*exp (-u)) (fun _ => True) := by
    simp only [Comparison.Endpoint.Except,not_true_eq_false,Set.ofPred_false,measureReal_empty]
    positivity
  refine hh.imp fun ω _ hc x y hx _ hy =>
    (hc.crude h ht hC hu hp le_rfl he hx
      (hy.trans (mul_le_of_le_one_left t.coe_nonneg hb.le))).trans ?_
  exact weaken h (by linarith [speed_pos] : 1 ≤ speed*1+C) (le_max_right _ _)
    hp le_rfl hu le_rfl _

theorem Rates.fixed_tail (h : Rates α ξ) :
    ∃ K p : ℝ, 1 ≤ K ∧ 1 ≤ p ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ u : ℝ, 1 ≤ u → ∀ z : ℤ,
      Except (clocks t) (10*exp (-u)) (fun ω => |(z:ℝ)| ≤ t/2 →
        |Q0 t 0 z ω - B t z| ≤ K*u^p*weight α ξ t z) := by
  obtain ⟨η,ρ,D,hη,hη',hρ,_,hD,hk⟩ := h.convert
  obtain ⟨A,p,hA,hp,he⟩ := EnvelopeMarks.strong_tail hη hη'
  refine ⟨A*D,p,one_le_mul_of_one_le_of_one_le hA hD,hp,?_⟩
  filter_upwards [he,eventually_ge_atTop 1] with t he ht u hu z
  by_cases hz : |(z:ℝ)| ≤ t/2
  · have hh : Except (clocks t) (10*exp (-u)) (fun ω =>
        |Q0 t 0 z ω - B t z| ≤ A*u^p*strongCost t η z) := by
      simpa only [Comparison.Endpoint.Except,not_le] using he u hu z hz
    refine hh.imp fun ω hw _ => hw.trans ?_
    have hv := one_le_rpow (h.ratio_one ht) hρ.le
    have hg := (beta_pos t).trans_le ((strong_admissible t (by linarith : 0 ≤ η)
      (by linarith)).lower z)
    have hl := (le_mul_of_one_le_left hg.le hv).trans (hk t ht z)
    linarith only [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ A*u^p)]
  simp only [Comparison.Endpoint.Except,hz,false_implies,not_true_eq_false,Set.ofPred_false,measureReal_empty]
  positivity

end
end KPZ.EnvelopeMarks
