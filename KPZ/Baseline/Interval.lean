module

public import KPZ.Baseline.Shorten

@[expose] public section

namespace KPZ.Baseline

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Intervals Fields Comparison.Shape Comparison.Endpoint Comparison.Motion Avoidance

variable {a b q : ℝ}

def Controlled (t : ℝ≥0) (d a C : ℝ) (ρ : Timeline) :=
  ∀ x : ℤ, |(x:ℝ)| ≤ a*t →
    score0 0 x (ρ (0,t)) - score0 0 x (ρ (0,d)) ≤ C*(t-d) + 2*√(t:ℝ)

theorem controlled (ha : 0 ≤ a) (hab : a < b) (hbq : b < q) (hq : Cone q)
    (hd : deriv loss a < deriv loss b) :
    ∀ᶠ t : ℝ≥0 in atTop, ∀ d : ℝ, d ≤ t → (t:ℝ)-d ≤ (t:ℝ)^(3/5:ℝ) →
      Except process (2*exp (-((t:ℝ)^(3/320:ℝ))/24)) (Controlled t d a (margin q)) := by
  have ht := NNReal.tendsto_coe_atTop.mpr (tendsto_id (α := ℝ≥0))
  have h₁ := Bounds.eventually_avoids ha hab hbq.le hq hd (by norm_num : (0:ℝ) < 3/4)
  have h₂ := probability hq (by norm_num : (0:ℝ) < 3/4) (by norm_num)
  have h₃ := smaller (A := q) (sub_pos.mpr hbq) (by norm_num : (3/5:ℝ) < 3/4)
  have h₄ := smaller (A := 2) zero_lt_one (by norm_num : (3/5:ℝ) < 3/4)
  filter_upwards [ht.eventually h₁,h₂,ht.eventually h₃,ht.eventually h₄,eventually_gt_atTop 1]
    with t h₁ h₂ h₃ h₄ ht d hdt htd
  have ht' : 1 < (t:ℝ) := by exact_mod_cast ht
  let L := (t:ℝ)^(3/4:ℝ)
  let u := (t:ℝ)-L
  let S := insert (0:ℝ) (insert (t:ℝ) (insert d (insert u (Set.range ((↑) : ℕ → ℝ)))))
  have hg : Grid S t := ⟨.inl rfl,.inr (.inl rfl),fun k => .inr (.inr (.inr (.inr ⟨k,rfl⟩)))⟩
  have hc : S.Countable := ((((Set.countable_range _).insert _).insert _).insert _).insert _
  have hh := h₂ S hc hg
  rw [show (3/4:ℝ)/80 = 3/320 by norm_num] at hh
  apply hh.imp
  intro ρ h x hx
  have he : (t:ℝ)-u = L := by unfold u;ring
  have hu : 0 < u := sub_pos.mpr (by
    simpa only [rpow_one] using rpow_lt_rpow_of_exponent_lt ht' (by norm_num : (3/4:ℝ) < 1))
  have hm : (t:ℝ)^((3/4:ℝ)/2) ≤ d-u := by
    change 2*(t:ℝ)^(3/5:ℝ) < 1*L at h₄
    linarith only [he,htd,h₄,rpow_le_rpow_of_exponent_le ht'.le
      (by norm_num : (3/4:ℝ)/2 ≤ 3/5)]
  have hud : u < d :=
    sub_pos.mp ((rpow_pos_of_pos (zero_lt_one.trans ht') _).trans_le hm)
  have hgap : b*((t:ℝ)-u) ≤ q*(d-u) := by
    change q*(t:ℝ)^(3/5:ℝ) < (q-b)*L at h₃
    rw [he]
    linarith only [h₃,mul_le_mul_of_nonneg_left htd hq.pos.le,congrArg (q * ·) he]
  have hs : Avoids S t a b ((t:ℝ)-u) ρ := by rw [he]; exact h₁ h
  have hc' := shorten h hq hs (.inr (.inr (.inr (.inl rfl)))) (.inr (.inr (.inl rfl)))
    hu hud hdt hm hgap hx
  rw [he,show L = (t:ℝ)^(3/4:ℝ) from rfl,← rpow_mul t.coe_nonneg,
    show (3/4:ℝ)*(2/3) = (1:ℝ)/2 by norm_num,← sqrt_eq_rpow] at hc'
  exact hc'

end
end KPZ.Baseline
