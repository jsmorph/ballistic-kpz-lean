module

public import KPZ.RoadLower.Paid

@[expose] public section

namespace KPZ.RoadLower

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad
open scoped Witness

variable {α a b c p q s t u : ℝ} {i j k m n r N R Λ : ℕ}
  {x y z w : ℤ} {D : Box}

open Penalty Road Barrier

variable {h l : ℤ} {Z : Environment} {X : ℤ → ℤ} {B : Block n}

variable {S U : Set ℤ} {θ : ℝ}

theorem rounding_bound (hθ : 0 ≤ θ) (hp : θ*speed ≤ 1)
    (hv : θ*|speed-Penalty.v Λ| * n ≤ 1) (ht : t ≤ n) (ht' : 0 ≤ t)
    (hm : (m:ℝ) ≤ t+2)
    (hq : Penalty.v Λ*t-k ≤ q) :
    -(θ*q) ≤ 3+θ*(k-speed*m) := by
  have hh := (mul_le_mul_of_nonneg_left
    (le_abs_self (speed-Penalty.v Λ)) hθ)
  have hh' : θ*(speed-Penalty.v Λ)*t ≤ 1 :=
    (mul_le_mul hh ht ht' (by positivity)).trans hv
  linarith only [hh',mul_le_mul_of_nonneg_left hq hθ,
    mul_le_mul_of_nonneg_left hm (mul_nonneg hθ speed_pos.le),hp]

theorem weight_bounded {ω : Sample (n*Λ^10)} (hc : Coherent ω)
    (hΛ : 0 < Λ) (hθ : 0 ≤ θ) (hp : θ*speed ≤ 1)
    (hv : θ*|speed-Penalty.v Λ| * n ≤ 1) (D : Box) (S U : Set ℤ) :
    weight Λ θ S U (sample D (layers ω)) ≤ factor 3 *
      PressureBlocks.free θ S U (slices (bundle (Λ^10) n ω) D) := by
  apply iSup_le
  intro q
  apply iSup_le
  rintro ⟨Z,X,h,i,j,hb,hij,hj,hpaid,hx,hy,rfl⟩
  obtain ⟨k,hk,ht⟩ := paid_leg hc hb hij hj hpaid Λ
  obtain ⟨m,hm,hv'⟩ := bundle_visit (by positivity : 0 < Λ^10) hij hj hx hy hk
  apply le_trans _ (mul_le_mul_right (hv'.weight θ) _)
  rw [PressureBlocks.gain,← factor_add]
  have h₁ : (j-i:ℕ) * (tau Λ:ℝ) ≤ n := by
    apply le_trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((Nat.sub_le j i).trans hj)) (by positivity))
    rw [Nat.cast_mul,Nat.cast_pow,mul_assoc,mul_comm _ (tau Λ:ℝ),tau_mul hΛ,mul_one]
  have h₂ : (m:ℝ) ≤ (j-i:ℕ)*(tau Λ:ℝ)+2 := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < Λ^10 by positivity)
    rw [add_mul,mul_assoc,tau_mul hΛ,mul_one]
    exact_mod_cast hm
  rw [mul_assoc,mul_comm (tau Λ:ℝ)] at ht
  exact factor_mono (rounding_bound hθ hp hv h₁ (by positivity) h₂ ht)

def expectedWeight (Λ n : ℕ) (D : Box) (θ : ℝ) (S U : Set ℤ) :=
  ∫⁻ B, weight Λ θ S U (sample D B) ∂Penalty.law Λ n

theorem weight_bound (hΛ : 0 < Λ) (hθ : 0 ≤ θ) (hp : θ*speed ≤ 1)
    (hv : θ*|speed-Penalty.v Λ| * n ≤ 1) (D : Box) (S U : Set ℤ) :
    expectedWeight Λ (n*Λ^10) D θ S U ≤ factor 3 * meanFree D n θ S U := by
  rw [expectedWeight,meanFree,← (Penalty.bits_law Λ (n*Λ^10)).lintegral_comp
    (f := fun B => weight Λ θ S U (sample D B)) ((Measurable.of_discrete (f := weight Λ θ S U)).comp (measurable_sample _ _)),
    ← (bundle_rows hΛ n D).lintegral_comp Measurable.of_discrete,
    ← lintegral_const_mul _ (f := fun ω => PressureBlocks.free θ S U
      (slices (bundle (Λ^10) n ω) D)) ((Measurable.of_discrete
        (f := PressureBlocks.free θ S U)).comp (bundle_rows hΛ n D).measurable)]
  exact lintegral_mono_ae ((grid_consistent _ _).mono fun _ hc =>
    weight_bounded hc hΛ hθ hp hv D S U)

end
end KPZ.RoadLower
