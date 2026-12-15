module

public import KPZ.Profiles.Windows

@[expose] public section

namespace KPZ.Profiles

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Equilibrium Fields Intervals Response
variable {ρ : ProbabilityMeasure Profile} {s t : ℝ≥0} {m n k : ℕ}
  {x y j : ℤ} {a b c₀ C A D R L p q η ε δ u v : ℝ}

open Interpolation Set
open KPZDirectedLandscape KPZDirectedLandscape.FieldProbability
variable {α d h l r u₁ u₂ : ℝ} {i : ℤ} {p₀ : ℝ≥0∞} {κ : ℕ → ℕ} {ν : FieldLaw}

open scoped Intrinsic
variable {σ : LineLaw} {A₀ W₀ : Curve} {τ : Time}

open Comparison.Endpoint Comparison.Shape
variable {f : Line} {z z₁ z₂ : ℝ}

open Geodesics
variable {F : Intrinsic.Passage} {ξ : Timeline} {w : ℝ} {l₀ : ℕ → ℕ}

namespace ShapeLimit

theorem at_origin (hl : Converges ρ κ A₀ W₀ σ ν) (hd : CostLimit κ f)
    (hr : 1 ≤ r) (hs : SamplesAlong κ (fun n => spatialWidth n) (fun n => beta n)
      (event ε C p r τ) F) (x y : ℝ) (hu : u = x ∨ u = y) :
    |F (vert τ x y) + τ.val*f ((y-x)/τ.val)| ≤
      ε*(τ.val*f ((y-x)/τ.val)) + C*(room W₀ τ u r)^p*A₀ τ := by
  obtain ⟨l,ω,hll,he,ht⟩ := hs
  have ha := (fee hl hd τ x y).comp hll
  have hw := ht.eval ((vertex hl τ x y).comp hll)
  have hb := (hl.rounded τ amplitude hl.height).comp hll
  apply le_of_tendsto_of_tendsto (hw.add ha |>.abs)
    ((ha.const_mul ε).add (hb.const_mul _))
  have hk := (hl.steps_large τ).comp hll
  have hg : Tendsto (fun j => (steps (κ (l j)) τ:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hk
  filter_upwards [hll.eventually hl.positive,hk.eventually_gt_atTop 0,
    hll.eventually (room_large hl τ u hr),hg.eventually_ge_atTop (C*room W₀ τ u r),
    hll.eventually (cone hl τ x y)] with j hn hs hu' ht hx
  exact window (he j) hn hs x y hu hu' (by rw [NNReal.coe_natCast];exact ht) hx

theorem shift_eq (F : Intrinsic.Passage) (τ : Time) (x y z : ℝ) :
    shiftField z 0 F (vert τ (x-z) (y-z)) = fieldAt F 0 τ.val τ.property x y := by
  simp [shiftField,vert,fieldAt]

end ShapeLimit

open ShapeLimit

def ShapeAt (A₀ W₀ : Curve) (f : Line) (ε C p : ℝ) (τ : Time) (z r : ℝ)
    (F : Intrinsic.Passage) : Prop :=
  ∀ x y u : ℝ, u = x ∨ u = y →
    |fieldAt F 0 τ.val τ.property x y + τ.val*f ((y-x)/τ.val)| ≤
      ε*(τ.val*f ((y-x)/τ.val)) + C*(r+log (2+|u-z|/W₀ τ))^p*A₀ τ

/-- The continuous shape estimate at a fixed duration, simultaneously for
all endpoints and either endpoint in the logarithm. -/
theorem cont_shape (hε : 0 < ε) :
    ∃ C p : ℝ, 1 ≤ C ∧ 1 ≤ p ∧
    ∀ {ρ : ProbabilityMeasure Profile} {κ : ℕ → ℕ} {A₀ W₀ : Curve}
      {σ : LineLaw} {ν : FieldLaw} {f : Line},
      Converges ρ κ A₀ W₀ σ ν → CostLimit κ f →
      ∀ (τ : Time) (z r : ℝ), 1 ≤ r → Except (ν : Measure Intrinsic.Passage)
        (C*exp (-r)) (ShapeAt A₀ W₀ f ε C p τ z r) := by
  obtain ⟨C,p,hC,hp,h⟩ :=
    master estimates half_cone (lt_min hε zero_lt_one) (min_le_right _ _)
  have hc := zero_lt_one.trans_le hC
  have h₄ : C ≤ C*(4:ℝ)^p := le_mul_of_one_le_right hc.le
    (one_le_rpow (by norm_num) (zero_le_one.trans hp))
  refine ⟨_,p,hC.trans h₄,hp,?_⟩
  intro ρ κ A₀ W₀ σ ν f hl hd τ z r hr
  have ht : ∀ᶠ j in atTop, Except process (C*exp (-r))
      (event (min ε 1) C p r τ (κ j)) := by
    filter_upwards [(hl.steps_large τ).eventually_ge_atTop 1] with j hj
    exact h gridTimes countable_grid _ (by exact_mod_cast hj) r hr
  have hs := samples_along (k := κ) (W := fun n => spatialWidth n) (A := fun n => beta n)
    (P := event (min ε 1) C p r τ) hl.kernel (by positivity) ht
  apply ((hs.pull (hl.field.translations z 0)).mono
    (mul_le_mul_of_nonneg_right h₄ (exp_pos _).le)).imp
  intro F hF x y u hu
  have ha := at_origin hl hd hr hF (x-z) (y-z) (u := u-z)
    (hu.imp (fun hx => by rw [hx]) (fun hy => by rw [hy]))
  have hw := hl.width_pos τ
  have hl' : 0 ≤ r+log (2+|u-z|/W₀ τ) := add_nonneg (zero_le_one.trans hr)
    (log_two_add (by positivity))
  rw [shift_eq,sub_sub_sub_cancel_right,room,mul_rpow (by norm_num) hl',
    ← mul_assoc C] at ha
  exact ha.trans (add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _)
    (mul_nonneg (le_of_lt τ.property) (hd.nonneg _))) le_rfl)

end
end KPZ.Profiles
