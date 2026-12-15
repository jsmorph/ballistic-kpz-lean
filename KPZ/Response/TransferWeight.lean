module

public import KPZ.Response.CellRates

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Calibration
open scoped ENNReal

namespace Usable

def gain (t : ℝ≥0) (k : ℕ) := ((k:ℝ) - speed*t) / beta t

def charge (t : ℝ≥0) (r : ℝ) (j : ℤ) (k : ℕ) :=
  gain t k / 2 + max (gain t k) 0 / 2 + |(j:ℝ)|^r / 4

def mass (r C : ℝ) (j : ℤ) := exp (-(1/4 * |(j:ℝ)|^r)) * C

theorem mass_summable {C r : ℝ} (hr : 0 < r) : Summable (mass r C) := by
  exact (summable_stretched_exp (by norm_num : (0:ℝ) < 1/4) hr).mul_right C

variable {t : ℝ≥0} {r A B : ℝ} {j : ℤ}

private theorem charge_le {k : ℕ} {u v : ℝ}
    (hu : exp ((1/2) / beta t * ((k:ℝ)-speed*t)) ≤ u)
    (hv : exp (1 / beta t * ((k:ℝ)-speed*t)) ≤ v) :
    exp (charge t r j k) ≤ exp (|(j:ℝ)|^r / 4) * (u+v) := by
  rw [charge,exp_add,mul_comm]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rcases le_total (gain t k) 0 with h|h
  · rw [max_eq_right h,zero_div,add_zero,gain,
      show ((k:ℝ)-speed*t) / beta t / 2 = 1/2 / beta t * ((k:ℝ)-speed*t) by ring]
    exact hu.trans (le_add_of_nonneg_right ((exp_pos _).le.trans hv))
  · rw [max_eq_left h,add_halves,gain,div_eq_inv_mul]
    rw [one_div] at hv
    exact hv.trans (le_add_of_nonneg_left ((exp_pos _).le.trans hu))

theorem transfer_origin (ha : Rates r (1/2) A t) (hb : Rates r 1 B t) (j : ℤ) :
    ∃ F : Slice → ℝ≥0∞, Measurable F ∧
      (∫⁻ ω, F ω ∂clocks t) ≤ ENNReal.ofReal (mass r (A+B) j) ∧
      ∀ᵐ ω ∂clocks t, ∀ x ∈ cell (cellSize t) 0, ∀ y ∈ cell (cellSize t) j,
        ∀ k : ℕ, passageScore x y ω = ↑k → ENNReal.ofReal (exp (charge t r j k)) ≤ F ω := by
  obtain ⟨U,hi,hu,h₁,hx⟩ := ha j
  obtain ⟨V,hj,hv,h₂,hy⟩ := hb j
  let G (ω : Slice) := exp (|(j:ℝ)|^r / 4) * (U ω + V ω)
  have hG : Integrable G (clocks t) := (hi.add hj).const_mul _
  let F := hG.aemeasurable.mk G
  have hF : Measurable F := hG.aemeasurable.measurable_mk
  have he : G =ᵐ[clocks t] F := hG.aemeasurable.ae_eq_mk
  refine ⟨fun ω => ENNReal.ofReal (F ω),hF.ennreal_ofReal,?_,?_⟩
  · have hn : ∀ᵐ ω ∂clocks t, 0 ≤ F ω := by
      filter_upwards [he] with ω hω
      rw [← hω]
      exact mul_nonneg (exp_pos _).le (add_nonneg (hu _) (hv _))
    rw [← ofReal_integral_eq_lintegral_ofReal (hG.congr he) hn,← integral_congr_ae he,
      show G = fun ω => exp (|(j:ℝ)|^r / 4) * (U ω + V ω) from rfl,
      integral_const_mul,integral_add hi hj]
    apply ENNReal.ofReal_le_ofReal
    apply (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (exp_pos _).le).trans
    rw [← mul_add,← mul_assoc,← exp_add,mass]
    exact le_of_eq (by ring_nf)
  · filter_upwards [he,hx,hy] with ω hω h₁ h₂ x hx y hy k hk
    rw [← hω]
    exact ENNReal.ofReal_le_ofReal (charge_le (h₁ x y k hx hy hk) (h₂ x y k hx hy hk))

def Transfer (r C : ℝ) (t : ℝ≥0) : Prop :=
  ∀ i j : ℤ, ∃ F : Slice → ℝ≥0∞, Measurable F ∧
    (∫⁻ ω, F ω ∂clocks t) ≤ ENNReal.ofReal (mass r C j) ∧
    ∀ᵐ ω ∂clocks t, ∀ x ∈ cell (cellSize t) i, ∀ y ∈ cell (cellSize t) (i+j),
      ∀ k : ℕ, (k : WithBot ℕ) ≤ passageScore x y ω →
        ENNReal.ofReal (exp (charge t r j k)) ≤ F ω

private theorem in_shift {m : ℕ} {x i j : ℤ} (hx : x ∈ cell m (i+j)) :
    x-i*m ∈ cell m j := by
  simp only [cell,Finset.mem_Ico,add_mul] at hx ⊢
  omega

theorem charge_mono (t : ℝ≥0) (r : ℝ) (j : ℤ) : Monotone (charge t r j) := by
  intro k l h
  have hg : gain t k ≤ gain t l :=
    div_le_div_of_nonneg_right (sub_le_sub_right (Nat.cast_le.mpr h) _) (beta_pos _).le
  unfold charge
  gcongr

theorem transfer (hg : BetaGrowth) (hk : LocalKernel 0.99) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ᶠ t : ℝ≥0 in atTop, Transfer r C t := by
  obtain ⟨r,A,B,hr,hA,hB,h⟩ := pair_rates hg hk.estimates_of_fixed
  refine ⟨r,A+B,hr,by positivity,?_⟩
  filter_upwards [h] with t ht i j
  obtain ⟨F,hF,h₁,h₂⟩ := transfer_origin ht.1 ht.2 j
  let a := i*(cellSize t:ℤ)
  let e := Equiv.addRight a
  have he := relabel_clocks e t
  refine ⟨F ∘ relabel e,hF.comp he.measurable,(he.lintegral_comp hF).le.trans h₁,?_⟩
  filter_upwards [he.quasiMeasurePreserving.ae h₂] with ω hω x hx y hy k hk
  have hx' : x-a ∈ cell (cellSize t) 0 := in_shift (i := i) (by simpa)
  have hy' : y-a ∈ cell (cellSize t) j := in_shift hy
  obtain ⟨l,hl⟩ : ∃ l : ℕ, passageScore x y ω = ↑l := by
    cases hxy : passageScore x y ω with
    | bot => exact (WithBot.not_coe_le_bot _ (hxy ▸ hk)).elim
    | coe l => exact ⟨l,rfl⟩
  rw [hl] at hk
  have hkl : k ≤ l := WithBot.coe_le_coe.mp hk
  apply le_trans (ENNReal.ofReal_le_ofReal (exp_monotone (charge_mono t r j hkl)))
  apply hω _ hx' _ hy'
  exact (passageScore_shift _ _ _ _ _).mpr (by simpa using hl)

end Usable

end Response

end
end KPZ
