module

public import KPZ.EnvelopeMarks.Tests

@[expose] public section

namespace KPZ.EnvelopeMarks

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Barrier Centered
noncomputable section

variable {t s : ℝ≥0} {x y : ℤ} {n : ℕ} {ξ q p δ L u a : ℝ}

open Fields.Contact Range

variable {α η ρ A C r K D v : ℝ} {ω : Slice}

theorem power_large (hδ : 0 < δ) (hp : 1/δ ≤ p)
    (ht : 1 ≤ t) (hv : (t:ℝ)^δ ≤ v) : (t:ℝ) ≤ v^p := by
  have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have hv' := (one_le_rpow ht' hδ.le).trans hv
  refine le_trans ?_ (rpow_le_rpow_of_exponent_le hv' hp)
  refine le_trans ?_ (rpow_le_rpow (by positivity) hv (by positivity))
  rw [←rpow_mul t.coe_nonneg,mul_one_div_cancel hδ.ne',rpow_one]

theorem scale_le (h : Rates α ξ) (ht : 1 ≤ t) (x : ℤ) :
    1 ≤ weight α ξ t x := (h.allowed ht).one.trans (le_weight h.pos.le _ _ _)

theorem linear_le (h : Rates α ξ) (hp : 1 ≤ p) (hu : 1 ≤ u) (x : ℤ) :
    u*realScale α t ≤ (u+charge α t x)^p*weight α ξ t x :=
  mul_le_mul ((self_le_rpow_of_one_le hu hp).trans (rpow_le_rpow (zero_le_one.trans hu)
    (le_add_of_nonneg_right (charge_nonneg _ _ _)) (zero_le_one.trans hp)))
    (le_weight h.pos.le _ _ _) (realScale_pos _ _).le
    (rpow_nonneg (add_nonneg (zero_le_one.trans hu) (charge_nonneg _ _ _)) _)

def Inner (α ξ : ℝ) (t : ℝ≥0) (K p u : ℝ) (ω : Slice) : Prop :=
  ∀ x y : ℤ, |(x:ℝ)| ≤ radius α t → |(y:ℝ)-x| ≤ t/2 →
    |Q0 t x y ω-B t (y-x)| ≤ K*(u+charge α t (y-x))^p*weight α ξ t (y-x)

private theorem raw (hη : 1/4 < η) (hη' : η < 1/2)
    (ht : 1 ≤ t) (hδ : 0 < δ) (hA : 1 ≤ A) (hC : 1 ≤ C) (hr : 1 ≤ r)
    (hu : 1 ≤ u) (hp : q ≤ p) (hp' : 1/δ ≤ p)
    (hc : Cheap α t C u ω) (hw : Tests t η A q r δ u (cutoff α t) ω)
    (hx : |(x:ℝ)| ≤ radius α t) (hy : |(y:ℝ)-x| ≤ t/2)
    (k : Fin (cutoff α t))
    (he : |(x:ℝ)| ≤ (k.val+2)*spatialWidth t)
    (hf : |(y:ℝ)| ≤ (k.val+2)*spatialWidth t) :
    |Q0 t x y ω-B t (y-x)| ≤
      (A+speed)*adjust r u (k.val+2)^p * strongCost t η (y-x) + C*u*realScale α t := by
  let v := adjust r u (k.val+2)
  have hk : 1 ≤ (k.val:ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) k.val]
  have hv : 1 ≤ v :=
    hu.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (log_nonneg hk)))
  have hq₀ := speed_pos
  have hb : 1 ≤ strongCost t η (y-x) :=
    (beta_one_le _).trans ((strong_admissible t (by linarith : 0 ≤ η)
      (by linarith)).lower _)
  have ha := realScale_pos α t
  have hh : 0 ≤ C*u*realScale α t := by positivity
  rcases le_total v ((t:ℝ)^δ) with h' | h'
  · apply (hw k h' x y he hf hy).2.trans
    apply le_add_of_le_of_nonneg _ hh
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (le_add_of_nonneg_right hq₀.le)
        (rpow_le_rpow_of_exponent_le hv hp) (by positivity) (by positivity))
      (zero_le_one.trans hb)
  apply (hc.absolute hC hu hx (hy.trans (by linarith [t.coe_nonneg]))).trans
  have ht' := power_large hδ hp' ht h'
  exact add_le_add ((mul_le_mul (le_add_of_nonneg_left (zero_le_one.trans hA))
    ht' t.coe_nonneg (by positivity)).trans (le_mul_of_one_le_right
      (mul_nonneg (by positivity) (t.coe_nonneg.trans ht')) hb)) le_rfl

private theorem inner (h : Rates α ξ) (hη : 1/4 < η) (hη' : η < 1/2)
    (ht : 1 ≤ t) (hδ : 0 < δ) (hA : 1 ≤ A) (hC : 1 ≤ C) (hr : 1 ≤ r)
    (hu : 1 ≤ u) (hq : 1 ≤ q) (hp : q ≤ p) (hp' : 1/δ ≤ p)
    (hρ : 0 < ρ) (hk : ∀ z : ℤ, ratio α t ^ ρ * strongCost t η z ≤ K*weight α ξ t z)
    (hh : 1 ≤ spatialWidth t) (hb : Centered.Wide t)
    (hc : Cheap α t C u ω) (hw : Tests t η A q r δ u (cutoff α t) ω) :
    Inner α ξ t ((A+speed)*multiplier r p ρ*K + C) p u ω := by
  intro x y hx hy
  obtain ⟨k,he,hf,hg⟩ := h.cover ht hh hb hx hy
  apply (raw hη hη' ht hδ hA hC hr hu hp hp' hc hw hx hy k he hf).trans
  have hd : 1 ≤ (k.val:ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) k.val]
  have hm := h.adjust ht hr (hq.trans hp) hρ hu hd hg
  have h₁ := (beta_pos t).trans_le ((strong_admissible t (by linarith : 0 ≤ η)
    (by linarith)).lower (y-x))
  have h₂ := speed_pos
  have h₃ := multiplier_pos hr (hq.trans hp) hρ
  have h₄ := charge_nonneg α t (y-x)
  conv_rhs => rw [add_mul,add_mul]
  apply add_le_add
  · apply (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ A+speed)) h₁.le).trans
    have hh := mul_le_mul_of_nonneg_left (hk (y-x))
      (by positivity : 0 ≤ (A+speed)*multiplier r p ρ*(u+charge α t (y-x))^p)
    linarith only [hh]
  · rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (linear_le h (hq.trans hp) hu _) (zero_le_one.trans hC)

theorem Rates.inner_tail (h : Rates α ξ) (hC : 1 ≤ C) :
    ∃ K p H : ℝ, 1 ≤ K ∧ 1 ≤ p ∧ 1 ≤ H ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ u : ℝ, 1 ≤ u →
      (clocks t).real {ω | ¬(Cheap α t C u ω → Inner α ξ t K p u ω)} ≤ H*exp (-u) := by
  obtain ⟨η,ρ,K,hη,hη',hρ,_,hK,hk⟩ := h.convert
  obtain ⟨A,q,r,δ,hA,hq,hr,hδ,hf⟩ := strong_uniform hη hη'
  let p := max q (1/δ)
  have hp : q ≤ p := le_max_left _ _
  have hp' : 1/δ ≤ p := le_max_right _ _
  have hf' := multiplier_pos hr (hq.trans hp) hρ
  have hs := speed_pos
  have hu : 0 < (A+speed)*multiplier r p ρ*K := by positivity
  refine ⟨(A+speed)*multiplier r p ρ*K+C,p,A,by linarith,hq.trans hp,hA,?_⟩
  filter_upwards [hf,eventually_ge_atTop 1,wide_eventually,
    (spatialWidth_tendsto beta_growth).eventually_ge_atTop 1] with t hf ht hw hh u hu
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (test_tail hA hr hu (cutoff α t) hf)
  exact fun _ hn hg => hn fun hc =>
    inner h hη hη' ht hδ hA hC hr hu hq hp hp' hρ (hk t ht) hh hw hc hg

end
end KPZ.EnvelopeMarks
