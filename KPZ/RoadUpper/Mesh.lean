module

public import KPZ.RoadUpper.Error
public import KPZ.Fields.RoadBand

@[expose] public section

namespace KPZ.RoadUpper

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad Barrier
open scoped Witness

variable {α r s t p q : ℝ} {i j n h H R : ℕ} {x y z : ℤ} {ω : Sample n} {D : Box}

open Separation hiding duration

variable {σ v δ C : ℝ} {a : PriceScales} {w : ℕ → ℝ} {J k Λ : ℕ}

theorem levels (h : discount a * price α j ≤ q) (hj : j ≤ i+i)
    (hn : duration j ≤ n) (ha : 1/discount a ≤ amplitude α j) :
    discount a *(1/4:ℝ)^i ≤ q ∧ 1 ≤ q*n := by
  have hd := discount_pos a
  refine ⟨(mul_le_mul_of_nonneg_left (price_floor α hj) hd.le).trans h,?_⟩
  rw [price,← mul_div_assoc,div_le_iff₀ (by positivity)] at h
  have hp : 0 ≤ q := nonneg_of_mul_nonneg_left ((mul_pos hd (amplitude_pos _ _)).le.trans h)
    (by positivity)
  have hh := Nat.cast_le (α := ℝ) |>.mpr hn
  rw [cast_duration] at hh
  rw [div_le_iff₀ hd,mul_comm] at ha
  exact ha.trans (h.trans (mul_le_mul_of_nonneg_left hh hp))

theorem level_range (a : PriceScales)
    (hl : a.f * price α j ≤ a.rate k) (hu : a.rate k ≤ price α j) :
    discount a * price α j ≤ level a.f (k+1) ∧ level a.f (k+1) ≤ price α j := by
  have hr := a.ratio_pos
  rw [PriceScales.rate] at hl hu
  constructor
  · rw [Fields.Contact.discount,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [hl,mul_pos hr (level_pos a.factor (k+1))]
  exact (le_mul_of_one_le_left (level_pos a.factor _).le
    (show 1 ≤ a.ratio by linarith [a.large,a.ratio_lower])).trans hu

theorem mesh_charge (hΛ : 0 < Λ) (hn : 0 < n) (hv : v ≤ 199/200) (hv' : 0 < v)
    (hσ : 0 < σ) (hx : |(x:ℝ)| ≤ (1-σ)*(n*v)) (hr : x.natAbs ≤ R)
    (he : error Λ n R (199/200)*((speed+Λ)*n) ≤ 1)
    (hs : Penalty.v Λ ≤ speed+q) (hq : 1 ≤ q*n)
    (hm : (∫ ω, stripCost (window 0 R) {0} {x} ω ∂grid 1 n) ≤ C*q*n) :
    Penalty.v Λ*n-Road.bridgeMean Λ (n*Λ^10) (R+1) x ≤ (C+2)*q*n := by
  have h : |(x:ℝ)| ≤ 199/200*n := by
    linarith only [hx,mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg n),
      show 0 ≤ σ*(n*v) by positivity]
  have hb := bridge_cost hΛ hn hr (by norm_num : (199:ℝ)/200 < 1) h
  linarith only [hb,hm,he,hq,mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg n)]

def MeshCharge (Λ n : ℕ) (B W σ C q v : ℝ) :=
  ∃ R : ℕ, (R:ℝ) ≤ B*W ∧
    ∀ x : ℤ, |(x:ℝ)| ≤ (1-σ)*(n*v) → x.natAbs ≤ R ∧
      Penalty.v Λ*n-Road.bridgeMean Λ (n*Λ^10) (R+1) x ≤ C*q*n


theorem mesh_bound (A : Setup α) (hσ : 0 < σ) (h : ModelBound α σ C (discount a)) :
    ∃ (J : ℕ) (B : ℝ), 0 < J ∧ 1 ≤ B ∧ ∀ᶠ i : ℕ in atTop, ∀ w,
      Widths (penalty i) a.f w → ∀ j, i ≤ j → j ≤ i+i →
      ∀ n : ℕ, duration (j+J) ≤ 2*n → n ≤ duration (j+J) →
      MeshCharge (penalty i) n B (Dyad.radius α j) σ (C+2)
        (level a.f (index a α j+1)) (w (index a α j+1)) := by
  obtain ⟨J,B,hJ,hB,h⟩ := h
  have hd := discount_pos a
  have hh : Tendsto duration atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ)<2)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (transfer_error (by norm_num : (199:ℝ)/200 < 1))
  obtain ⟨M,hM⟩ := eventually_atTop.mp (h.and ((amplitude_large A.alpha).eventually_ge_atTop
    (1/discount a)))
  refine ⟨J,B,hJ,hB,?_⟩
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop J,price_mesh a A.half,
    speed_accuracy hd,mesh_accuracy hd,hh.eventually_ge_atTop N]
    with i hi hi' hp hs he hi₀ w hw j hj hj' n hn hn'
  have hnj := longer hJ hn
  have hni := (show duration i ≤ duration j from
    pow_le_pow_right₀ (by norm_num) hj).trans hnj
  have hn₀ := (duration_pos i).trans_le hni
  obtain ⟨hΛ,hΛ'⟩ := penalty_range hi' hj hj' hnj hn'
  obtain ⟨hm,ha⟩ := hM j (hi.trans hj)
  obtain ⟨R,hR,hR',hm⟩ := hm n hn hn'
  obtain ⟨_,hl,hu,hv,hv'⟩ := hp w hw j hj hj'
  obtain ⟨hq,hq'⟩ := level_range a hl hu
  obtain ⟨h₁,h₂⟩ := levels hq hj' hnj ha
  let k := index a α j
  have hf := (abs_le.mp (he (w (k+1)) (by rw [abs_of_pos (hw.pos _)]; exact hw.upper _))).2
  rw [hw.value] at hf
  have hg : loss (w (k+1)) ≤ 2 * level a.f (k+1) := by
    change _ ≤ level a.f (k+1) at h₁
    linarith only [hf,h₁]
  refine ⟨R,hR,?_⟩
  intro x hx
  obtain ⟨hr,hm⟩ := hm _ _ hq hq' hv hv' hg x hx
  exact ⟨hr,mesh_charge (hn₀.trans_le hΛ) hn₀ (hw.upper _) (hw.pos _) hσ hx hr
    (hN n (hi₀.trans hni) _ _ hΛ hΛ' hR')
    (hs.trans (add_le_add_right h₁ _)) h₂ hm⟩

end
end KPZ.RoadUpper
