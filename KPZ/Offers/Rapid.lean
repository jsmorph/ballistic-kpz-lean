module

public import KPZ.Offers.Ready

@[expose] public section

namespace KPZ.Offers

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Intervals Response Response.Ramp Response.Exposure
noncomputable section

variable {t S N a : ℝ≥0} {x y z : ℤ} {n m R L : ℕ} {A C D K M p q u v : ℝ} {B : Box}

open Coordinates Coordinates.Annulus Band
open Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {T : Set ℝ} {J : Prizes} {s : ℝ≥0} {H r b c l : ℝ} {i j k : ℤ} {ω : Input}
    {w f g : List Move}

private theorem bracket_bound (hC : 1 ≤ C) (hp : 1 ≤ p) (m : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℝ in atTop, ∀ {s N : ℝ≥0}, (N:ℝ)/s ≤ X^m →
      C*bracket N s (X^δ)^p ≤ X/2 := by
  let δ := 1/(2*p)
  have hp₀ := zero_lt_one.trans_le hp
  have hd : 0 < δ := by unfold δ; positivity
  have he : δ*p = 1/2 := by unfold δ; field_simp
  refine ⟨δ,hd,?_⟩
  have hl := (isLittleO_log_rpow_atTop hd).def
    (show (0:ℝ) < 1/((m:ℝ)+1) by positivity)
  filter_upwards [hl,(tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).eventually_ge_atTop
    (2*C*2^p),eventually_ge_atTop 3] with X h₁ h₂ hX s N h
  have hx : 1 ≤ X := by linarith
  have hx₀ := zero_lt_one.trans_le hx
  have ht : 2+(N:ℝ)/s ≤ X^(m+1) := by
    rw [pow_succ]
    linarith only [h,one_le_pow₀ hx (n := m),mul_le_mul_of_nonneg_left hX (pow_nonneg hx₀.le m)]
  have hlog := (log_le_log (show 0 < 2 + (N:ℝ)/s by positivity) ht)
  rw [log_pow,Nat.cast_add,Nat.cast_one] at hlog
  rw [Real.norm_eq_abs,abs_of_nonneg (log_nonneg hx),Real.norm_eq_abs,
    abs_of_nonneg (rpow_nonneg hx₀.le _),one_div,inv_mul_eq_div,
    le_div_iff₀ (by positivity)] at h₁
  have hbr : bracket N s (X^δ) ≤ 2*X^δ := by
    unfold bracket
    linarith only [hlog,h₁]
  have hbr₀ := (rpow_nonneg hx₀.le δ).trans (bracket_ge N s _)
  apply (mul_le_mul_of_nonneg_left (rpow_le_rpow hbr₀ hbr (zero_le_one.trans hp))
    (zero_le_one.trans hC)).trans
  rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity),← rpow_mul hx₀.le,he]
  have hh := mul_le_mul_of_nonneg_right h₂ (rpow_nonneg hx₀.le (1/2))
  rw [← rpow_add hx₀,show (1:ℝ)/2+1/2 = 1 by norm_num,rpow_one] at hh
  linarith only [hh]

theorem rapid_control (m k : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ {T : Set ℝ} {s N : ℝ≥0} {J : Prizes},
    T.Countable → 0 ∈ T → (N:ℝ) ∈ T → 1 ≤ s → s ≤ N →
    (N:ℝ)/s ≤ X^m → (J.indices.card:ℝ) ≤ X^m →
      Except Coordinates.law (1/X^k) (Control (Band.cuts T) J s N (X/2)) := by
  obtain ⟨C,p,hC,hp,h⟩ := control
  obtain ⟨δ,hδ,hb⟩ := bracket_bound hC hp m
  filter_upwards [hb,polynomial_tail hδ zero_lt_one (m+1+k),eventually_ge_atTop C]
    with X hX hu hc T s N J hT h₀ hn hs hv hN hJ
  have h₁ := hC.trans hc
  have h₂ := zero_lt_one.trans_le h₁
  apply (h hT h₀ hn hs hv (one_le_rpow h₁ hδ.le) (hX hN) J).mono
  rw [neg_one_mul] at hu
  apply (mul_le_mul hJ (mul_le_mul hc hu (exp_pos _).le h₂.le)
    (mul_nonneg (zero_le_one.trans hC) (exp_pos _).le) (by positivity)).trans
  rw [pow_add,pow_succ]
  exact le_of_eq (by field_simp)

theorem ready_failure (m k : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ {a S N t : ℝ≥0} {J : Prizes} {A D : ℝ},
    1 ≤ t → 2*(t:ℝ) ≤ S → a+S ≤ N → (N:ℝ)/t ≤ X^m →
    (J.indices.card:ℝ) ≤ X^m → A ≤ beta t → X*beta S ≤ D →
    process.real {ξ | ¬ Ready J a S N A D (Diameter.span X S)
      (labels J S N (Diameter.span X S)) ξ} ≤ 1/X^k := by
  filter_upwards [rapid_control m k,eventually_ge_atTop 2]
    with X h hx a S N t J A D ht hS hN hn hJ hA hD
  have htS : t ≤ S := NNReal.coe_le_coe.mp (by linarith [t.coe_nonneg])
  have htN := htS.trans ((le_add_of_nonneg_left a.coe_nonneg).trans hN)
  let T : Set ℝ := {0,(N:ℝ),(a:ℝ),((a+S:ℝ≥0):ℝ)}
  have hT : T.Countable := by simp [T]
  have hh := h hT (by simp [T]) (by simp [T]) ht htN hn hJ
  change process.real {ξ | Ready J a S N A D (Diameter.span X S)
    (labels J S N (Diameter.span X S)) ξ}ᶜ ≤ _
  rw [← timeline_law.measureReal_preimage
    (ready_measurable _ _ _ _ _ _ _ _).compl.nullMeasurableSet]
  apply le_trans _ hh
  refine measureReal_mono ?_
  intro ω hn hω
  have hr := hω.ready (a := a) (S := S) (by linarith) (subset_cuts _ (by simp [T]))
    (subset_cuts _ (by simp [T])) hS hN hA (D := D) (by rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)])
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hr
  exact hn hr

end
end KPZ.Offers
